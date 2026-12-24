import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1.H4.R1.H4.R1.H2`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2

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
    ClosedP 1 [(145, false), (133, true), (155, false), (115, true), (179, true), (112, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, false), (92, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, true), (155, false), (115, true), (179, false), (95, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, true), (155, false), (115, true), (179, false), (95, false), (158, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, true), (155, false), (115, true), (179, false), (95, false), (158, false), (144, false), (116, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, true), (155, false), (115, false), (175, true), (99, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, true), (155, false), (115, false), (175, true), (99, false), (147, true), (103, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, true), (155, true), (95, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, true), (155, true), (95, false), (99, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, true), (155, false), (115, false), (160, true), (175, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, true), (155, false), (115, false), (160, true), (175, false), (167, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, true), (155, false), (115, false), (160, true), (175, false), (167, false), (159, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, true), (155, false), (115, false), (160, true), (175, false), (167, false), (159, false), (151, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, true), (103, true), (135, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, true), (103, true), (135, false), (140, true), (147, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, true), (103, true), (135, false), (140, true), (147, false), (163, true)] (rootT 1) :=
  ⟨(brp 145
(vacF 145)
(brp 133
(brp 155
(vacF 155)
(brp 115
(brp 179
(brp 112
(up (br 99
(k 9 16 0x5345a85346e8b51e44e81ba5a8f22748708f0c533d63574214b186ea1ea286457f0ac96b33cc3a1a16610e2accf21e6eaa2049afe33c47a7a2be4e9792d216650ca68f28e8275592d2948af8af9ba56c08f57cb32b633cb54f55d04c855abaa68aea3a6c84c8559a20ab5fcaf8b4a8e8e9330c5abe9eaa20b35745a96b00be3c92a598ab94328416623cb59a6214990792ae5ac4785a4795b4b533c18a374479321ba9981ba4994223cb543d453540c3aa2868a8a3a5a44c458cab05a9ba354a889d2cd5d50c023c794746e9662d55d2a2a381baa88c52643741324a956aea9a08f0c2a526255d2d4534c2aa29ea2216a4f42d4d314d27a34c504654888610f6a693d2755d06a8c516a598a91612e40de2645aca08965993a34d4511d0ae9695349eb3e1692baa68b4a7ac58930b514313d67c0792cc58a9ac5aba1a22655123d7f05585a98b2ee59aba0d330e558ae91d27a59ad254429aae9511774cc1aaae9512cc5f14d27a1a6b48598a693d5a41a2a69855458b23d5f3cc1a66442d57d57434c5282757d2cd4105a4791ccbba86095574544995349e96658c3f8ab09e96a16a0792a24a8b12cd5d23d7f15d16a3162844ca820b5a8a58cae93213227452a8204ca8a98941099534d30172a2ad64c95d16a14aa08f64382e4872ec55a1e27a192a0829ab590e1472d4a0859b5610ec38f20479694f4b32ee11ea69a6ae85ad8b0a6b16604995455f3f454428a5349d2a243816ab495123c73033ea28a527416a9e94558c2d257cfd23aa897209d1faa895d28a29a0b9514ae93acf8528b518a28a16a5a4a0a7a5cac6478f613a0d5574254474d513aa88be13121c1744c84887913a6a81e54d0da264fd17ca12acdf)
(br 103
(br 111
(k 8 12 0x31a4386b62c21c4a46b39404a88718ca905c8d642b168683147290a1ca548a296a3d81ca439221ca2147920c2c2a291923a4a87f10a5682a2869b2514b908e93d13d3944757d2d29e96d58ca296a2d22d23642d54558c0f24a91d1aaa89723d8c0aae58cb4a7a51429d6d015a8a488990632a428a72a324a95a0b696a9e82155128a869726991e2c43688512a0b54f4588c60b52c43c8a510c8f0488c620ca718b33e20cb188e8214488b51ace529c534b181e56328a2191ea781e4b191e0d51e414e285591412babe9ca35a761522443c8e517cab02d2514952a50d023d3d04c88d0da50a8a13d23c53a527296214553c204ae84aa8a9d8ae8534ac9732fab188ca9e2c29da8a588a53148b)
(k 9 16 0x16a2385a9669f84f4a293b2cd57055862a8a4884ed451632acb50ab3644f055d0d20c598b92ec0b521cb314516a0b521d912ec8785acbe8aa378810da4785146f14e8687f0a8a3a3941652d64c9762d44a4be9caa290e1762d65f414ebea52729621515ac302624b516b3957d4f55709f8d35146c88688f3942f2728d9294514a89191b2b5855c24430a8a0fe2ec1bc688a7245291792a4e55f54d2b428a4c84ca7627e294276574aba8a4f4992d4364488a29692c6574b52ac2d6a28ac95d4ec2ba9e84c8abadaa296a13d2c44f44f4b12842d255c2baacb3e9e8ae8a69590becf85ad9f2ae43a8a2fe514174b0aae9d966729161b215d2cc478f2214488564be96623d4d0b516623d7f04895a2d406f244ad1324182c25f4795741bcb52cc2a228a6c8368d9574b313d28a5a916ab82cd4d1572ba5453d01bc7916a598574a10ae8d92545088d132598b522d455acd30a2a9e2644f48e96a0ab86d16a7290e1225895a28a1222b55d16a6e816aa293d2a228ab594a27a03790e6993b514992ccbb35416aae8ddad20ae9692d47289e0b923c598474b52a243aaea182ccb515a0874a45582d257d292cd5d3946e853a1a1b25741793125a4d512aae8b92d51d4fc0992ac479ca3743646995a0a1214c55342c64fc27eaf899574b54f511))
(br 83
(k 9 15 0x18a21a1193155d0c5192a293a21a514a917727a5342ccc53942d421e439760b51ca0f622c8e90e1caae94534c4596213a2d53d4fc16a9e8548c9514dd55c11915243976344089394b10be698c5534ad03145aaba16ab49511cc13c2d45a4628d35741cc69a8acf91e0c923ab486e91d2d4a885355d0c929a2d45ca8a5449d13128a534d330ea79e60bb929574b496a27e27e599ca21a0dd23aae93a2d4c9023c9f94f56427e53d6921e55d4d394c515727e4c40abafea68a6a7e599ca434d34441fc15155d8b21e43828a5853f2e416b51428ab5a7e5cb1613231e574a08a69412ba5a59f23c1571bda109d18b2d51111a594a28812e4a08a289d0c88e637932b5a7e598234b913f29a594a090e1729e8950b090d252378a6ad6504262b494151cb1224d3011a3da7e11a22c419ba2cd4505f4dd5145293a13f132b294534c1854fc59a525a9922f4fd0e51452d221455ca28993942d2c58893f53f0a290a10a7ea6228a4f4448558b92527e9620ae93d62d3f2d41592d22754529414f5749d16a5143944e8b52542fa5ccb0aba394535691e47b3145042ba2c29e9ca10a3150d5a40b49ca3d98aa688e8b293d3942acb1021a42ad23d98a03daba9493d23a5aa7e688868fd04ea1a2d47e9e615251428a868fd4fd61324df)
(br 105
(k 9 14 0x1410872c4514a093d10e5a85147e8a089e94521d9f2c628a3f53b2e40aba529e9452ba438514aba7a5753b2d48f06f82d2a29aa15a729265881bcad0873164197603f46c92a3945d23c1fa354e92ec5f5341571bcad10a1422d4569e618b37cab0ad2ec28a0ee728ad514b495d354b10f32d417262c4a9be38cab05acb12b45ace92ec6d0459412b451428a2b46d37c316ab8f324cb917a0c5a8a354e92ec5f4fc0b1534a893d354254ae8d90429721d2354bb5450d0b48b137cae853cb923c534bb3f455c2c22f8a39625584c8fd29a162569760584b95a53d29a479ca4482a4a29e6444514438a29566f828ab591e5fc6351108f28a6f96a0870be6f853d692a22e25f5451472fa5a91e29e2d6a28b52ecfd0f304792a17d22d8516a7e97a988274bea9a4c42c22d26aaae9e8ab8abafe1413f46a93d05f4e51aaa693d55c2827e8ae8b5355690e91b4951020be569162d65a85e42055d644b59326a80ded097d574a09faa2b3e478282cf91e0875ac18d3556b17c13d67d8d23d5d0c5b0ea8abe18b17c5144caf21b25a55d0de2d4d51d23f42d462c2b5293949e862cfd15a4f4d54445311128a3a45345653d0ad0da264b6a8a6a82e46a94521c09516a5c89e9aa5148713c4c44594128a2f8a69511c650413298941664b09451bcfd5ac3f4a28b5b1610e3443f4254514d9b426a8ad2c2458be062c9d2b4e505755966c6656b15d2da515b30ae93d2daac94d13d29a5156b62cd50d09b3514fd1bd574fcb3)
(br 85
(k 9 19 0x5040ee4cc5dd4710e6a8fd0d5172315114fc17ca68728d92a258c15117cd518a45af21b204e9662ec5f3540e658d3f3155d0459ca2a43947f3457f29e2fa3642665e4e51223643646294f176a68ae88b1511b25a4ae8bebf8b509e94567c8793f13f13f17d7f17417917d3f0c8885514b4a7e545791452d2a7a9a4f4a53540be5485a9450fe5d82b2ae92215a53c9fa8a06e8b35655d29e4e8ae9452d4d50b4a7e629d209e95117d8f27e09fa8abc93306e976a094a27a2e45e8b5204fd023a59a7e4f4a789f94f2d4d50b51ca688a798a888f629e0d528a332514dd2d416a688d69f828a4e8b53550f07e8ad2e42d2a783e89909322228a5296a9f85aa1e6a829ac3a9e11911958c3711953c394734fc514d98d9a9e58d0f3147707e94a5142e4d914529e0991e415d1cd3f274b30374b4aba3e83c93230e5a4ae9730bb95d4fcb4b26999766a8c393f1ca5e8bea1850439eae93a5445f30e28a30e628bd073d4d5746bd452a24e8a916aa784f4b513a14a24cd50c50790c515a9995d0d516930662a9e6c8a91dc2ba6a8bd023a3c9aa598b93645f4fcf3021ce567ca89631631ca1693950f53c2645a4b50529aa31498ac654413227a5a9aa3142d4d13944f0a69a23f843cbd0ae96903caba6c9aa2f59f10f14d60d4f03547e88e8fd6659f5a4a2a760b529e534d506aad2534d108894d4c45298ab1916478294b28a894525412aa89454342151d0a38f210a434e51452a221a515592c23d81e45f2941b23ca7e6a97221a2d258417d3f39406b4f41ad4d27e7296208ea7e4383956923cb5344df)
(br 111
(k 0 0 0x0)
(br 89
(k 9 15 0x2d4bea3a4c49eb3e1812c26253d286c38534aea5247422c16a688d561d3d55c2d4ae94d06caba1fa27a51cd52d47915727606aa3a3f5791475759f14d61c8b0fd14d039b169e9aa72ad208eb6a27ab0b6614d3545db16a88688ab94162c2762765342d4aea7a5447355d7f06ca9a3949e8a08a096a1aa18a3554d2765049e93a1192faa394127a72aba0d52d4574a09b217d4ec18ab08b52fade87eb324588c93d28272ad20234b92d41e48b08b16a2d2aea761ccc50c89692d42940956455d16a5acd91cc0a43c85745aa8e1cab58a212a2745aa76459aaa2b3e4781a173d5d4ec13d394a89aa43830a5349d5745756b1ca2ba276bf84eccdad2394a6a86c383953d0f313d3544ed2957429ac5aa2e78be0628d52746c8b5276c581cf3cc9d1fa3958509d5359f0a68a0b3228272b3eb48c5aa247abe16a09d16a4c8e93142d42c4e535450c9996b1612ba26499929594a295d1fa252514e92d5a70c91aa718274d504e98a3543f1cd7705a55d30e2d4c50a93241452755d16a6aa760504e9514bb0ae96a13d2d4b92c2129444e53440f3574574312ac98b5a53d15d2522651d05655d14a2045696d645452d424c624a505147b5dcb5394d521c10e7484a4b5161056a9a4f4aea52729a23641322b51d1452527e99229a574a28ad12961c1cc254f31d2b498a1452ba1451e51d15d61c15d2852928a475692d411d6442d6a2a322c2665890c8ad6c58962525145acabb0e28a8c8e64e82d4a2ad650cbb01191ecbf86e3caee6c9aa3788e86c8e50394d1444748fd2758b0889ca3f5290b29ba1927e84449e9a22ec5e9cab08574529412d6748d906c9fa64a8a1332d65289e91d1572524cd5d1915144a4fd2740f24c8948b6a324e9ca0fa1454648b06446f2644e89506f1322844e8f614d28a5291d2ba2844c91662c79364d517d3f)
(k 8 16 0xa88bba9e0a50a51ed4543c28a4e84e8a91f4dd0a28e51742c4fd0a29ba748fe08743c3943f4b4945374394bb828a4e9aa3f4dd21d4f1bc18a3654d15f1630ae9455ac5c85ac488b51bcad21c9da7e04597735eb5993374528b9514a890e878b58b906c46d12228a8ea7e43cad0dd0a894a5c8f229a5a4b153cd50dd08795f374872fe4f4fd0a114a28a8685f49d0a095d4fca7a1a06dd775acc9a1e53d4537414aa89290b54f40ad2d4aea1e53d4535421ea298a748ee1fa0a52e4274dd2d26a8394a2a7e1fa214a294a252464a284fd57326728949225685149d15d15222cad0ad1527e9ba438a283e93a28a4349e972264790295453f427433e52a8a8684e8528a7aa21852caa895d5050d15d2d620c29e3794162c2e221ec98f62e25dcc78a550c6e4529415ad33514dd05689d5742449eaa20a513a418b90c897d274ad514d53a45f)))))))))
(vacT 112))
(vacT 179))
(vacT 115)))
(vacT 133))),
(brp 145
(vacF 145)
(brp 133
(brp 155
(vacF 155)
(brp 115
(brp 179
(brp 112
(vacF 112)
(brp 142
(vacF 142)
(brp 92
(up (br 162
(br 103
(k 8 13 0x9901f56b14eba8b55f4b69e62b223412aba8835f417d2c5b15b4df314568c88b289f8428be21cbb11e699711f56b0c69715ccbe96b2d29e89e3160792c6dbaf25d56d2d417d55c8f05c5912d29f85acb8906ab9760b15f4b48b68a19572c2c897d5949753c20c2145a8488b509116ac68c8ac2214d323c17553da707b0530c66991e0d35f4a89591ac36421cf31592e2594a790a5848325cdf3543243246449950c0639e2b5ae204b94e6989918e12e5a992132ac8c596b504f305a992504df4345049497d08521a2fa5a9921aa5c4a095921aa885c4ac9aa0368b55acb89aa0ba948868b5565b30d52525045f486ab24a84290d0a72d4c934d25)
(br 159
(k 8 14 0x1ccb33f45ac12e2fcfd16aca9921e63a5591da2865844c84c92937c2e26fae250c6fb5a2d4342a784890625cd937c5ab1a16a1626fada6a8ab97503cdb337d650a19923a5594345945956d0b29bed085e4d32ca0df34d290b1354b705dca7af2b294a0ca8df2344c9a632a67c9d19529c6f979594654999794a426653cbc8f2b892e649fac88b8834ab89da4a4c52b204c8b33a4569da1a61712ee4b9667e992043ae22041922d4c8ae22b6ac92e5983d82947b2864b8ad2ac16a6448705d17c6bc17c2dacf8ad21db916d5c54f2ecd543c4a42c2c698a16b18353dad08104b8ad254e51b2c6837237c5dad660ca3b42b69aa8c8654d52520df29e7eae2064a8eca93d5845c4aca86b4864cd5b5a2c22ca5696d37c17e7483a4799a616217e2dcf33256b43413a4182c4b09d237cc93b541)
(br 111
(k 8 16 0x1750274875d4b19062fa13221c952ca69858c504b197567cc71752c210c1566aaa2395691ec19151ced0ed1b35cd711914a46347690d5642b251d73072a4abea7a5045d421c4c93a25250464ada5a80d621cc71ec4193b0872c64ecd356c31c58961064aea314430ac9aaa886a9ca276336252c7b3e08558c1acb88da254b11520da7988690acfaea584504ac9711414359334d6925c2eac89691592ca0855656305497e218e52ac21423c58c2f9b25582fa7999253821c7989917c5044396316a4798e3d83956b16b24aac9410cf97ead8564a08e56e479ad24194a17d322314b10b52fab288697d3243152928232218a18a7eafa0ed1627e83b48350cbaae2505630c95444340855a4c897d5c4949fa19329c594be92925cc534d31)
(k 9 15 0x505251fa2ac1fa0e67994e13a3b476b565c45a88d12c5644c8e65998a2c63946542d499ae25ac2fa1ccb51b23c8b5959394b33542d62d4a09e61da7e86ccd0ae23b45f5292d61fa0f65d449a52504768f21855f4a093a9298e2d65647e89486aaf211a92892a824b85652512516a264d51fa598505294c4d3097049497174b28b50b567cb305a52925c2664b81e4b51cacf9666a89984b9ca2ae32a4949703cca725db30a0853a522e90d67cd30a50b4991174d52ca504d917c1a6a08a758c294a083f42657928205d4a40ba3f58562c4ca4a4b9a6063252265250bba861fa2145f2ec2b42b43da4a2522c4fd29c1291da2645912a4b9312dcc91fd8f08309289e0fd5ac1328692512516a5946b3ccc704988f3cc5d9aa528798639fa9897e0d558455c0d9584d51fa55d915c40e7992d388f1b292a823223b4be81b35d59173c7b0c8b9ea1aee06ca4aa08c883d82ad1950c975dca51410628fd3cc7b05d8f6929610ab17d1aa3f45c5252c2dd8355b350c975a42fa6285f4c53cc18a4ba860b59a6588ed3f53153c0872cc2eab885d132929da10e1913b4b5ae2040aea275254a4fd0ed08f05a9667485987e92e58ae2023c4eafa4aa4a058afa2e85d57d0b48ba1cd252044c9fa9498a0992d64780a75c56b3f4a0a6216a2fa504b8847ab29285f440a527e9666981762cc773a4166749da1761291325d87325c09d2d4398bb87325cc71291325d8f60855b4769669280b31cca792e26453ae209726626453b2655c29c7b4a4fd32425c3c95103594311e4b8a53941712523b85f15408d53c970234b695121d6b294792ec698928c68ed654998c9b060f25446995613d2d4399323061251e4479571253949713d16a635734a41756443992e1751e4b504c88f494d35c4b33550f))))
(br 152
(k 8 13 0x2ca3ccc72a21515acd304445a48d0889475d490932699d21874a4528c6a220a55a4b5933564c12d4594a79330a1ac64fc18e5aa7a59581031669d8d18eb2982a88a89433c4ed1a516a1874a437d7d314ba837cb4afa2d29e82526f8b51dab68b59295d53f56c0a561d7d05a4810a72c4c5191187444be96b615710be94e05fa22c897d176b58698bf16214e88ae2baa9e2fa0a798abea664fc29e0c52ea6f94f5f4b10a72f56951c5ac322ca9daa89fa0a70a9504f30c914a6f85e8a53f42b4ba8d90a097d204d31565a8d937c53ca0a222864ec29c5d8bf53cfd58c05e91e1926faeaa3837d752b258cc3a86031464ae2a1b0ea7a422d25043d89910e2fc559be444b509919f1415a4f33c40b5645113644a4fd4fc1755acb297a13253c6fab20df31ced5450d)
(br 157
(k 9 15 0x504ac9610634d8afe67d7d2829e816d305652e2564684c12b6c08fd1ca182395615f414e608df61d250b298204697d305251fad08c083f4df5b55b4a41826141e247afe0d52d46085aa4a67867836982394df5f434253b0e9eaae079a1a58541055cc6aca7296d0b2b222da5859516d61cfd4a53f034cc3aaeb28abab20c3aae53d650c28c153c6fac27e8be98d0df30e17d684372c397d17d5858555d650abada2fa0478df67d7d17d4357b302c2ab2928be837d7d34cb1861d7d3041aa2c57d17d57ca3b0a0c13446f8595870bd5f5256853d4842fe6a86fa821a63442ac38a62d892fa6b4a515f18d2c21615ed5f304df3541a619f624b095615914a5591229c252bf9411625857b37ce515914a2fe55cc38bf354748528559aa1572feac947312428625591895f58d37c2fa355b12827996a9e8644df057cdf3553d09fb2a30e5a83d8d30d316e3149f9e609716e69ab66fa5253cfd0d516253c5288d16a17b17f6ad59072b42ab8c49a105290a0c116a4291aacb3216a94ada0a503cc5f9aa3cab25a85298d2c260816e3fafe0a1564df3953d0d90b8aae5b8a50598a71e429cd3324fd0c69a615b34ccc9fa1be7280da30472b3eac87298757d7b05298234c7995f0c15fc304698a08b1394df1cc33e2946a94215767ccc9872b6d7abe6acc38c11aa56c52b1a5dc5f8598bf30e33c698973ccb5061cfd1cada8c10728c16ed8d53d7d49569)
(br 172
(k 9 14 0x4fc2ad3329e6a8624df5056d1da17618b1894cd6937cb889531ab497d0ab852bcaab99f312c6ad26896b18d31a57cc78f3624abad29998213f57cbe86889926616b615732fac0855cb195b27e4c9e21aa0f3304a19574cca081ec5594a1d24699f3164cc8f12e2fcd537d692d42d418e5aae65f4a88304b53c4ed05a57f2d6585832be4a413229c50cab3042523d814ac4ad24fcab37c5a4ad93f1694a4b73442be27e4c92937cd30a185a4b19bebf9576fcb58439691432ac5f4b4b06342614b4abe999aa72a7a30a2d264cccada0c157c0cc8bf6e4c15a472afa0ddb723ccbbb32b6a9e05fd696656d1da0c10f30e56d4c4b6616a3054f5a4bbafaa187297d16d1933b551504185664e50c10dcb4272aae0f3354638bf0d534c2be2ac6794a354c10d50c2a52428688df18f166d997f2c4e55a45a4d98c2819e4294a355692b6cc8624bfb6a69473cab8654d6bc25a57b61467b16a8a7a928bf969037d7f614c9aa232a2c6544cf2ee0cf1566f8afb2a53c36657ca7b5619b4a4ca95f394a8a4ab4a8605a8e5615570af95718e3b5852b6a882d4d50c494a2ae624d502acd51d2469892d4354e537d694f466408537c2d4f362434ce924ab4831c31c316dcb265295b19ebd808537d891d2494a55a5515043a450cb5abe19529e6a97f3123a5690e50b55a591062d5731ac882858d57c31260cc59be53d695443c4a88798e95a5414fd0d)
(k 8 13 0x2da13f61c3041e641a7e5f9fa4641a56ccd5aca18728eb8ad257d0d13f1750df4fced2d230a0d330e798e5064b0ea1ad21ca2d4b4a7e86a82067ae2a884b8a50afb0a30a5b5513240ab987584c9614608c6ad2b89653f5210b58cf6bcc28d598b17d0c94345e8fd182b8ad221e2fa356bb92e05fb72769825a56103057d55d6505e92e0d933d511611ca5f41925a8e54341bed99a11925f56d5a54149416d5442e669d112ea0c12d233cb51695d42fa6086f99e16ab49aaa18ba99530eb0a7ab882dac881a6314b76542ac5f9beb49fa2d2868182538bead22d2b69fa0c918e3546fad286a8616916a6a8b48abafa728beaea31e5c41b155d9f09731e5bad25a4ba95b2d42c26095b394c2afa6f85a4ad9aa18f2fa6f9ca6158705f4b9aea5a9211facaa7a948b483d9be28644416adc8c70b71be9faea768143222ba96a678394df05b9cab0867a86b4a7a1ca3a433cb4a864450d50563))))))
(vacT 92))))
(vacT 179))
(vacT 115)))
(vacT 133))),
(brp 145
(vacF 145)
(brp 133
(brp 155
(vacF 155)
(brp 115
(brp 179
(vacF 179)
(brp 95
(up (br 147
(br 91
(k 9 20 0x2b20ae8f2379aa5144353102c88e95b2b25248b35489059ab64fc2ba598c51123385145a8c5574a08b64e8354868a09614fc5f0314b31252246f05853f434166ae9aa2f8f21125a81423a9fa166628d50ab1aa434850112119663793a3387e90d04e9fa5145650d0868d52144e8be9f8b66c8b28d51a228a5946285946f08b2d4b59aa288ac822d3b5f40ab2b45e8be05eaee275331a51422acae95b69450b0e5a427591282928a29492b26445648e83aaca3c9412646704c9fa21a6283a8771412649d13cd90b4941494d12cc1368683f4ab1415142b24ca1a6ca6208eaca1565053509d2d25dc38d5b494d9062c6f06f1a23393609e4988e94922cd52243145f4718ab15d4ed251493f41c623c9916524a214ab15d24a9da3a0524b5933624ae91e4586888b2acd5304910a28434d1364344a917c1454ccd94c4262434d913a4487685c48317124c5f0558768ea2649313cc12e429223d3b02d9aa4d869559099ab25589b2921332ac13923c4d8b63b492a766a93a23a434a904293119c264558628ce4ec83304a5)
(br 51
(br 72
(k 9 16 0x17d276c382049889d544a290d57cbe9911824c54f0c3951434789454fd6b09a9d23f409953d3127e44460ad6c583049895b0568bd4d48e92533dd7060ad256d5f23c4d48885153f50423a62965141514991a20c15dc3a55b495a70d517f23c4c46eafa15b1ba5a49f93b35421a354368dd265930d51622649891eac82f4fd1aa0b156d254d427429e9889d3146e8d54449b03549a8dd0dd4454f0dd4cc610c114a2224c4869453740b25290d3549904e8c13545dcb994f33d250524d52824e4a50ce90d3549c8ce90d49559344ab0a2a823542ee4fca094f20c6f16523a1aaac8354810a7a6288b0e0dd3f460cbda8aa093203646097d685771595fd3b16953d2538c27e7e9350a2aee15661dcf0c557d33052b2a23a434c50609ba3f486aca2ca5cc3f54151499165272688282b09a238c2d22f42f440b4ab089da1a276504e314111d5dd453645ac889612b2504444a0935114694be98a2826893a0994e4156275352b22653b305252cc2b474856cb12627e853d350b156cb494514523a9f9aa04c8bd5acb9892abe598628a29bac985cd450c528ac09350749ba58ab61393141d2ae9aa292504fd28a9f93a23a4d42ca8691d26ac68c19732d6a283a89a94918a514b29ba7e95224a23a56453cbfa6ab08af8750c533c374ab0c52757d06e8ad1fab292538c2c41449d0909352664eb3a1322ba1b4b13141bc99935284d53048b)
(br 82
(k 8 12 0x494378869a22222fa7e89298a1514e4929a24e8ba8be9fa0a7aeabe8993144e4d12a411ebe87e9e26088687e91111e628d13543094124a3446285928a494d518a112524d11ac3442f468a4ab993a4d8688515251324ccd51914f4a894529299941132266272909a24e8264e922209d374a09fa549661da494a28a49752e61913b4a7a722e692a42292514fd0314692740e4628453041b44f4c11512744f4a93441641b44c4790b2608a93b5b50c10a298a374990a93b41da435393442741b4c14958115f02da5cd395657764d332ac49413aa88af941266748a08afafa7e9ba21a0ed4e47e93324a558b9899514c504cc790c29c826c5248728a2c8198892cc24aaf93b1dc550af8ee0cc439022662b2266a894549573354bb)
(k 9 14 0x57c3127e8b5a8a9f9aa0a1354cf07485595a6e8b497d62cc3a9e5dc484524a79fa27e5cd4569c4fcc39732650d15a13259ad66a97626629e3f4a2ab608b3f4a2a7e27e6885243f45962c8685dca7a8a1da445a7326749ba4e8434d108691d3451115a3a47e8a084354f4d44349a8a79732eea29d26e95214f5846e925053c5d2ac478b5925284d51250c5b0e57ca79aa9981562be219773b5a72b264c2742be9e9512ca53cd55ad210b1ae25ac3555f1a7022da73555f52416526ad39c65ac284b49aaa78474d51569f9fa608ad8444d973c73d5f0688ed1251fac593f2be5cd11364ab18b1395f4bd11a628909351fa6e8689253649d0ed1323a44d4fd3c45a49f97313f1665d8564a4846a72368fd0b34849d04754f1595746f26a26a929b26aafe15d292514b307e8e922d310ae9452ccd50a29d23f4dd0e595b53c09d1e258ab64586ca4a9a8789450d522428a749ba4c4ed0be8dd08b354fd06a9256443065ccab13aa09b288b4e0ac98a4d53913528a6a93f0dd2824fca28928ed4849d07687698a74868969444a90ada4a23a3543746a93223559125282889b2c993604fd5d29e3793524a7e8468812724ec51420cbe8751bd4f09caee57ca7a660a2902598479829298a06f26c3584a89b13906f484a2a4a0de4c9332cc4cc27a4d4aea663084a8de133564284598de4c9821fa5140e1b064d94238d690318b298326cac8ab5fcb5a9e1953f4a29329f9aa1820c1475110369362f6484b49332ccd504e4a093a5982d29e9392ccd521a2ad25344af)))
(br 71
(br 175
(k 9 19 0x27a4946051d2ca181474b294a0b54f42925aa3a27253d255f4525110b2a92322624bea7a2725954f020da34f4a897227a5249c9810909334e42fa9c9492caa794a2e44302945ca7a13d2a2594a55249331c459da27224abe88b11d21a8899e1394349e88b24a0aea72869411fa0bd133354991a29e8bf88b15d1b29d8ae8af07931d3d2829296627216d2ea908529b518e674629652ba9c9da2ba2942ca529da7e82fe6446d5d4b29812f27699d2fa2b25f55d4e4574bea76928294990b114a2baac97d4945645c8a51a22b2459aa0862fa20c558638d65286397222ced4f4c16840c721c4586285ed6b354af2cc4f4ae9511a327a2196b0fd24a47466cd193d5645251113d0aca7a5f55d0ac97d4f52529ebf96b2bc564a896b2760929332d6499aa1da63a7a5c9820fd5249994105aa9250499b1227a545750c10c75d4c0a4a09087ea7a4957b304a089e9a329eba89087f18ea8b4e0c09632a2a49da49413a3045aa4a3b4494c709298e0c72ea3585b355a34f41fa62a9ebf85d5411212ea9ead652b0a31627a5249291d3042827e857a4a5285d54f2920b54953d5f43a43226097530692ab234606896d1161a59f305492ea1faa0a2219d17a574bea4a2826445a94f4748686785852534467cdb8b51b731667cb31166aa7ab584f48ead636e68ce1ab22a28883f49c8b18af354b51514942a29e857975494d12941624584953923a16a1aa564d14f49330409e95e545c312c2182bd3d5ac27ac191659afeb481593056931a9299f0c19fa1825451d5242fe09b31c22cb50dad3aea5943b4b586b55133e0ed3057569d251993f539175031ced66416a3b4b12faba95169c2d47682c5af31c68afe0c4982b498d3325d40ed6657b31a2e2a88edaead3b461aa1b75fcaf22c30469d750d118e354db99b5456b4f55b)
(br 167
(k 8 14 0x7e95e5145a822c578914d4a286a94aad8354929222a45a88b33c2fe9296d2d65c48e9650a12a21fa2d4e317b1162d4cf4d4c11712b2594678d94c45c4c182c62188b3f45a89169cbf8234a50fd11a1d72bd5d4c422c498529332ac5fd71304c502bc5a89121ca51bc7e88b16a2444e5af0fd2c42d4bd8c617b306d7a66609aa0b5b3e5ecc10a916c5a84449293960cb196b22ccf5f4272494cf0b19b298a822ca5ec459cb07e91d62de317524a304e58ba88b182b5b3e282564282bd88b6ec3043052508e8d96546092617a45ad6eb8ac8b297a23a4c5715fd69)
(k 9 16 0x1932f62820a9544b314522d6b0b2aa20d194ac98cf504076a62c8aa251418e528cf116a0ad6e78a496109aac24e4475491390a5093136988d93f54158c5c416a9aaea11623a4f48885e4b8b265ed352d41513549ca7a6889a8a91fa2d414a7e84f304a28a89392e26388b3b5910a291127a5a8d104f56128ac1993495690fd0cab7a5d445982294438cf68ca293b0e94f4b51992ea4f49d95128a4c4ed16927a515255f55b6bc584ac95d0cc89d5046082ea5996931c4e8b498214166460922ae8608a519e09293a2d46092210e60c4e460b262e29298e598608ba90e19321d952e249860916acad60d397526c8b0499754e49e88b5ac28a23a60b26171304ba845a8a1825d5395ad690b5b4e0459da4f56b19b19e22d354e4a2857535052af29c9614ed9156d9f1391594f41daa895d262be8b297d2b2b48166c89320ae95eb88990ae95e598304d52fa45a7a1a21da2b45e8d94c5515ac3229a83b53511d2e2b4826ced15d1bc1da6a916bea9215d5acb281d45eb369aa720304931663a85accd9262cc4d9322f4c719b0c713a22c599362e4264be94a6a816a6a9362b216a22cd524ace9a29eab6182116ad9510688ed544434769255643789c816a9e9352725455b1226a8c122d9113904e5252cc16a2d94a6a8c15f415914a6a9a2474664be86ccaf18266559495694ed7f)))
(br 181
(br 31
(k 8 14 0x2744f2e4314378629a257821a6e952274274608cf374a08cf182594a8925264689220ad36454876982434749312e5a704d4ba97d2d22bd3153c3744e8cf5043f46e8cf5140ca9453a4609522bd690ed4c55162c30429e4e87e95113a869ba13d26a789452bc2fa629450dd10233c6086289a9ba4e8ad8cf28a78b4e4891604e8504a93f46084e90d0be9412a44ea8a749ba438cf018a988dd664a8a8a1ba4e8988514fd3750d0569514c46e98e48810667a1a1323b5312e4bb)
(br 11
(k 9 13 0xfd0e915a265514fc2a53104a976679060991aa3f4264afa1a9f8265a70ad1fab8a62498648d504e902254b304c95f1641d411cbd132ef91607493a6482724093a629062622b42725a4b33541aa8e8c72cc62a4a3f44fcad95a0b335463abaaf818a748fd0b33558b5c42ba7e8d126231c1874f49c9452cc9f9aa4c9265784c8cf10d0dd2741329297d2a26a8e78929512824f55f0992be12d7f31c12c4c8a8b16379661d20c52745d8af4e413a58c993f44e413a434dd3a55104e8ad3b57d0a297618a6446493a929060d5274be8b524a54456874874a622b4750c70baa724f4a094567c3c4ad0c54c49924ca5098b3e26267c930fd2a25982f49924a2b4cf1d213f4341772150d4944747689d05aa7286a22688275510a7a1a274b513111617d2d22654f28a8682a53f18e599fa0a926a869451df29e2823b488b4e14510c8318b32a141242544ed102445a72ec9d3a4dd0514bb5f42a253c9f87e89c93f2d5b515929e4fcb12ed0d09d15129e5293f14509d16a6e93f22c5142b4a5112499d205f545665a70c715e27a545a757c272514b518e13256c30eaea7a5144ab525f59f0a88af4f45a5456fc61cd39454fcb335487)
(br 69
(k 7 10 0xd56dc2be2f43053d27e6a8f128aef9872d25f46649fbc6cf8d521a305b90cf1823755f6fc262ad82755b2342b657cd5305b70cf09e8b9a726a8ca8cf5145cd0d6dddf0c10f11a2514514dd0b094f2a2d49aa4c82d4bd182344644a29c11853424fd0d3553969c8709fabe33c3747f0be15a3041aa9f941173282a293217a2ca688c1099182628ad93f3553969c91)
(k 9 13 0x409b23049105049d1e2488810a50d528a4c95e3585293f06a93a13a514a098e28a2a28684e98e489323b861cb51a21e2578c10a11323225949c95e30e30457caf2d4d50264608dacf8af2a215eaf98e4387e8ad0a51713146895e27e56c264578a52fa628a084ca7e56cd109e945264132439512faca85f4a510eaf9ba4e85e8ad0991944084c93a13f2a25e9250ad33cb936409e21d5f2e213e344494cf2e4264438cf3c4c120c15e9e89d1825d4aea7a638c89a71a21424953956c14a27a53cc167c5043553d21adb83f4868c3a4a5289e94f305bf5a421ad48d54fc4442e4fd0d3a7a2be9c98211d3048890d3444fc28a4e4b52cc1e45c8e90c5a8a4fd772955129e2e49c89c9422541a53d27eb495906d4e4b3304d521c3049290d0a11820c169dbf31cfd23a434c121a475a90c72849e876aa221a31d2557c09e1acc10c721c1fac595eb88a20c72a22b53904f4f4a295e494b2a72504a292259a723f46c8c513921a23ac8b26284274354d928aa8a7e0ed18a9c831c871729e9820fd0c73b4594ba9514359128261c62a620c74e48e843539564a29410c728427a4358915a4c55105953969c8694128a9294a4c9262821aa31c5c98b34e9e8a08b529e4e56927e2ea544294608794945a93f2cc294a893f434d50a88fd182b483044ea223555904f8a0945275a92baa293527a5057d09113e275513a4dd21c2bc3785f05b1771bc60c3555f10e2fb7e09d2143749e8ed06510a869d235421c6a86f305a903551d27a4356906ab661aac69451b29f874a62a88a21aa122294508de17258cb50c1494cf0d506a90e17cb313d30418ad48d90d50d56346c961544a2a7e0be0d528a4a8b318ed4821c2f96630467a4ac28638ae94f2a2869454c46ecb9850a7e51577264bb))))
(k 9 16 0x1632b609d354a28fd2826e818ea095b3f488a6215172c5243549284e4928d618cc1565771412b22723f44289890e304ed58c2f26084c8d11da9c860a4a9d956016d416bc8709889d21d5b38c1823759f0a08e36bc524a0b4eb18b29590c54ec09c9021829a911244c5262d383b47e8af5e4e356c8b0988988ee5d8a78224468d6609312ac12a264c11762249882624c85e8fd224ab1ac0d5304869310be98221a5f5391b5690314d530498a422b6179524a79824c4fd22caf0dd26256c5249a8a4b5e4c42fa4e89a9e21392a25749a93a292574b13555b69c494608928d522c0fd26468aca132344d526a29e928d65581ba2d93e29e494770b49aa4c41312ad4f3748b2ec910c71e23643f46c95111a3c4b49aa2d2c587885a5251da4d49e9aa7482ba4849d3544c8fd06a9115249a98a1355744f49d13d13a4d4d53a4dd0ed1d20c51baa7a222e218e9a9fa989361255648883755923a24a2d42d4dd4455f17d2f49a85a8305a722c71a7616524c9284347eacad088e8274639821b5255642be584a8b4a21a474a8b2a1c631c86aca495112643f48684c9a231431d310b50fd22c2644685a89a91a2648b0d615a2d49e92518c3591d57c2549924ce309331cc10498bd1acb32bc30415a2144ca6212a23a4d49290a0b52147688d13d57c4c8d660926077132a793f1825d97212529e2641646f1021fc6b03c4639323b96603fabe288990774ecbb0609da474688214664fd18263a720d131d3d027acfab21c6c387694923aafb0216556c5455f66c9924ca50ad7f)))))
(br 159
(br 91
(k 9 15 0x129055a824a55d141514fd0d90b498ac58574b29b2bba1a10630e458292458d13554d05b11620c62a8a0d516ac88b68b2aa208b2d4354d9575874353b0cab16a89495acd38c562cbb824ca118ac3aba56cb186ca820d55fc9d8b594d28ab1862862a52434a2aeeb482d2bf8ab62c354a6ac60d51c62ac6c8b55a577564344163535453641bcbb8933542d416a498831166a9121b2598254e31561592ac2854d354c16451d1691873225653906c8c596918a6f9aaa68b6846aca16136416cb55dd0d05e85a5832ea5a8b33145ea527e80c960d5d05ab16ac9b237d0d4c41aab48fd0ae9aa3249d10d0575293546f0ae5a82745ab162ba284d5159434d903444c94119c2f26a9166c96614e08913a58cd537c05937cd521a6c8be8e860cae8992826c8a08b510d07eac698845867574df0bb8fd16a2f2574d564437cae8b55a4a09b22884e8fd09d35408513a409be264a09b22fa8a4d87e9592ca4f458cbb8ef27a8e82b22b2a896347423a6f8c55344c4fd2ad8b09893b5442d5594341222c89e9690b494e3b45b20ce3177099a9a5dcab16a09d122c68474df5a45aa766a81da548851361d2559be16a6aa8a528768990fe0d10fd1312ca2feb1a3a2b2869be2f84348511d27a434790d517a23a2f4a090a6c89d16c9b10d0429611455dd331a26c8c381d421499544acb1656c28a35452b224e447476a621293f4e958cdf09eb163a429c7e8a89653b5313048303c87e8b60a91fa10a988ae419be05f10a0be419be344a09b2304ab0ac91d2ca2849898243415928a5858b5c4565771a2504d924cb9)
(br 121
(k 9 16 0x274354b502f95f2ea4d88737d0d06453967caf9692fe2722ba4e4999aaa681be2d4b5881266509513553d02cca118a5a8408912d2bf9770b557cd5192ae82443c86d16aaf97f37ca0a1a57814278a9a5942a2b28a8ad28683c4fd14d35424cc79771650a1306a6b0e192a0a1a578355392ca046acaa89591835050d2e54f04a55b2a22940df26c57a52629fa182504549ba15d192504af05dd690e1ad2b5a9e54821d6b15e26c2cac397f2d6a79be86a622622d450829e528af2d26286f9ba15206b294c11226882a2564df4c4b966430426c13650ad26282d44eaea574d14a415118a489be1a218a6455d27429ea88af9692a2ba9522be2d2322c98a156426c578d1574b54342be574ac93212221c5296a043859b4a5e5592a25d4a50a513610e26cb302e8ea124932d44a9a27885b58f0af166b58bf84355d2cc63c75754093244574a49fa37849a6610e16b21ca795d24c2ccaf2d4a1064486b123222d5795745e45a85acf12bac8ab25259304995e0ae9327e9692cc2d2488644af969244af4341223227e8de4cca1544d547413e9986a9320bbb26ac96b0af56cb5037d652bad981aa5a93364d770578a90409aa5aaf257414a32454aca564df56c366366b891d63cc194d2eea7b2229e15d35460cbb98a57866d5b306294489be05aab2ad9830102578a531418a579922e48d2bab5b5204089b60c2a448b1e6f8b8a9ea8ad20cfb4ead8c698505c8b521c598af126c9ad60af1fa648a786495926cdd60d415145a46356d16d2d2bf9450c5099514434a28515690b2a1a475873146f6845345a4544d516916a78a3a13957ca794d2ca2d50d0b51bea294a15d4343224c9411bea2992065591434a6afe56c17916acd9a34355f5653b)
(br 111
(br 85
(k 8 13 0x32250458929136988948fd1652be6a9722c64c4515412be4a409b5054508704caca48a626e8b29751b228a6ea3a4085149d04d8b2ac6428c587498b60d453741693742e4d92143226c8dd11a0d9172c896958d454345e44cc48942434434bc8bfb1a5141222bd7f5a44355f5742848689b1726c9aaac86a8869722d21222e50d1baa78ac848848aca6e8fd4c457c12abc8850b8afe98b321693650d0305512146149e836460ababa8ea2ba5a49562c31ab896905a4915746ca1a10a245793551d444316998fd1874c4a28609331fa514b93b418b2b2a682a2b4b168e93d1645347e93d3a4152b48fd43428a7691d1112725642daa258d8d1391895456928a869021452724086d2b45d4634bab0e2d25158b0dd1fa2ca33afe1451fac885c969505634c4a5)
(br 69
(k 8 14 0x2b4bc8d513a28a2b50d0ad10215a9486ea1a988534d51ba18a0a95a43695d2d2c194d2be1b4d94346aa3a18a2c666d0d4c427663cac9751592cac9ab605f36269db329ec1832aa09652525c58f306081192a0b4eb1a8a4d89494d1835645146e8d5057d6d3065fcbc9aa515594ec1a750494a8a25221d0d4c42b2b282a4568d959462a1a18aa281bc6e85e46f644ad3551d2441923141715a4c520545036860d4d514c51110c51832c6a29927ea5216d514a68ad1fa5745143f4b12845748e82345146309c378da629aa0d10a295a648d517c324890b2945204514c92be16518a489455646d434af)
(br 77
(k 9 15 0x9d95927a16a1fa564aea9e1ba9d8648448c619c2fb066c8322469b205f214c91ac081574ac8a262a3ac593a0ea2844c4fd1512b21fa36410a7e8af9592d46b62c08925452aa21712b2c5a9e1fab1a628e97229e27a8e9590b89596459314d2b29d89d83aa3a29a474c89591657909caba5345755927a204a114f1394ec5c461d5d2be09d18c5286f60caca3a629aa262314574d505fc9157418a48ad22b25aa3a0c7ab69883245c8be3143aa3a7ea5219d62c4e4ba9691b2db83cabe0b4b1269d5d0d92d2a68b29792da1b2d3aa21a9564ae8baaa2c58ae9691b22ea2ea888ea2d21aa6caa2afa3a4c42d236eaf8624409614a58f0ec29a2b2535b76444a4c195929a306535b75a42d2c4abec587e8b5031b2629450b220c9364c68a157da758c63c08114aa8aca312a6b0e2d22da5a5ab16d2f2b18b2b0614d5a4a8b16a0a9e868684ba96569c64cb0b1e2765d59b14d1652d25d4d89a72bad98504b8aa2081545752ba14aa6b16c186cd9117534ea082e240ac21d35c41d5b35d58f1912eac194d53c2e21191d4c8aea67450b1e35e19d504ac9832ea4a58f62cc982045286132a2e45aa82645a758d45)
(k 8 12 0x2622745b463d452be5284c51d21a4f42d6a09712c2a2972262514af10d26251428a4e90d2943046c89d28a2c653c852c25c8a795f14f2bec595e14a6cc2ea5858f70c98929336c39af31ead826486972295630c7b2229a1da2eaa68a561d4f62c5f754099374911822141baa08c921a548434a91822751d0535915144e47e85a56b29aa2a1a5285345ac40971514c51452527e90d053463314534535632be86b16578768fd0529fa7485a4a0a9e1596445a54158cafa1a5cb5211d21a354af29e262514ca97111d0988c8b8eb584351d57d9b08689d1aa8eb0e4381752650d6cc21ad28d52e2c78c3b46a78ae0b90c6ad648a3a14113ab5a8a0ba9722942e5414345ad3153da705c8d51694351d08693d2e469c5497116929457a8a0b928a2c8c69450376ccb4a1a8e8654b928a98ad61915acb88b597114aba86a90d5654f62d51))))
(br 51
(k 9 14 0x4a44e8ab3054d0c995613a86a223f41d4264869760992cc2aca130409d9062cb164e9aa17a3043f4868548fd514dd4c41166a8748d5514315310e909d3f43227e95d2d21952ba508c51326c9aa378748d118a1a26a823a6cb2215d35468ad2bfab204caba53c869b23141913642a4d12ac364c98c52d2868274d91fa5a4d54751126c0de7e823440ad213b20c4d8534a2ad230a9e1569998a09538c50b761361c626d595fd6930e08315d2ad692b2654419c62ec1449b1bd4f08d1fa2045ad4526453cc9a666a86a90d0b493335462ab21aa4451d344af0419ba3542824a54512916d2c6a0a620a29b23545fc6f3f51d63c4c48e8c786a9455dc276c191618a3554d1fa4d88b5fc6f11d28a40b421661413f460a62071aca514d918a304594628c88c138cfd0b484489d6448b0e32a2419aa8ead621a2ac3745750d4c42a2868559aa18b2ac6286ea1a2d26ab068ea2213b28aa68a28c12226e87192915631688a3a1d23145051143431abf874a9e17f434af1792ee2bac98116deaf25757f0ae8d95356b474a2853cab11615e13b29a45a9e3457f2d6b495f355592441410f2a28a093a276102a28b29454c4a93a409d544bb122888b48a293a7e8608b49394347894533c1fa4189b07ead23084eca9182106488fd28a4c87e9453b4274b494529e57c55a666289e818d26635969534ab304564b296927a1825a58b169435113445142eec589920c598ab0ab5fc091624ab136508564a4a3a5149cb2626621aa78558bc9332d25990d47429ec8a8aa88244ab14d2ca10d2ca9cb1a514991873b53b354a5)
(br 181
(k 9 14 0x165354504569693f4504504bbad2748434bb1451821fa3b4f10992d286b521823f46a862c9d24c514b4976a88182a69261fa354c590d20ce353c4e44e4a88574b4a72594913543544e4a09faa7814a2354d1166282ba45ad229aa78992ca6aa8a578162294dd5a41713066ea827e89e8fd3c420ca889c9761ba2b48706ca2248a1a1451fa4c84c9822ca5149115e71a621452ca6c84898d544a510a04caca4885a4910da529c621c10e429773c4c10af94d2a25288709113a2d2548d9435110c918a2d2364bba8a2a222c6c9e2099294214d938cfd0304b321c21c4c926322322ef9a722c30462c6454f2441792458d0b3214af06086f15d2158b29e0852cc86b8e43aa213a5a45341dc9915f32a5a48b24422c4c94f2bce33551d0bd0fd1242650d1d209929e15e4296170c4c44c46a90d53da70a51d251453c6790a28ab0b16a88608438d521a2ca4c486932c986a8992841aa4389e8fd2ca514868d52655124c1d2868ed0d523a132504a2a1ac983650d1823b5a90ed0c8a1a6aaa25d83051d27a1da748768fd4c41daaf83b9324983f4991450fe768d6719721ba1872ec4e9aa10d2f45042a40f25aa22869ba98823a514fd3243f427445a9a1d2162a6a8a62876c8b1593a4498ae8b2a8a1911bcc6a3a599aa1261162723f45a926bc85148b3a42ba5a80de3cb228e8b4a8a599c65782ccfd16a23a7889c8a91d23f43f499434a284388694524c2d44e58d28a5db260e91aa8686aad204e9aa5994f2627e81066e9d23f46aa8aa882d46f0a90ac9492d44eaee3b8af07ea1a3a413d514992a4579060d52d4264af24ce329421c21d930870ee29d511111fa3647488e96d27a51413aac8d93a45686a8d94343f531544830990ed1327487ea62718a28fd0d562c444568d91fa3550d0d94c4932e417)
(k 7 9 0x1694450d0aca9a14d2b474a1a9d9b2304b48629fa5641b286a228e8594a7a3a21ac896515153cfd3242224289517a6884454d21a21a2b2ac94f4454d24429c53c8b3f4c52bc2eaa887698229e7e8768fd059a9a8e9e21225a49930e5354f5a4bb1fa16529e4c926868868fd30e15e30e13a9d8b653824d8b3051d14d3f54f1da7194a1fa4747685a50d2ec364868ed171252264fd24cb9))))))
(br 167
(br 111
(br 77
(k 9 16 0x1394d42e4b49626a87e96318718371cd3ababe8ae99f5143f4768b91632ea574d50fd04ab162d51d0fd10a2d456539435692242da58d3928a2725444e4fd242c489a95106d1fa9c886a422c6a28aa11e19c5158156c514868811251893f486b6ab494a2d2574574d513a1655d4b497d51426a574489562743065959104e95d21c48885654b4a8a74816ab48b48fd122a8a8216950545434dd17d1da1da374ab0be93558c18abe91d26a3b43146e9223166caba4e82226c8a12ac4c97d15f2c661cbe91a8689c9630da18b574b1b225d40be57aba5d58b1692fe73cbab462eac186f55d2d25d59f0bfaba5d5ab56430e909da2fe11aad861c8d2feae9634d4d51690611520628d51ba4889d5757d62c56c5f56369c23432a4e8a93b583514484a2819cab21a23c23ca2ac65484e4909752d26a890981434790bea720c5b0e6441e454afab19fa1523a545274a553456c29ad39891451fa2d57558c2fe6e8ed09a9fa5943645a9712c68e972151594312535215c46249c94d58d0d61c1652a4dd1da1513b4b90c5a9a2b662cb1b4ea2b22054aca574dd17218f5d54506e8c51922d58927230e6d5754356918f0fd1b531a2d57562c5147e8c89722d4bf85d4a694e1451fa528dd6445abaeb185fdb30aeaeac58535d758d9f05c9fa4e421ab496367c748396da8b15a49caea1d25d47e8b5575875f531)
(br 85
(k 9 17 0x29a08560c469632d211a1512d299a22c5982182434dd0cfafa2fab48d985f4dd21ab483757d1da3692161c152222609ba434568609632a2514ed62d310749350d1afe5ecc59830be06d4e4a2a6a6aa9a4c4184214c5ad2234235352226095e1aa43426a5696505a53924aac91126a6a8c5a3a6082545f486a4a6d48697d2f2bd8da90d31ad184e8c12fac589cb066aab208d30e5645b45e55d28ac89aa3a460a6a4454d035440ad22fab1a3a3a4a2858d4d434dd05753528a568b49594344444d57f2c630e2feb1830ec5afea8945594222ca840aca51569375312442b24790d1590478a15b446a6a30658cc5a3a0478da9a95a26a1591b5390ba95124a584c6abe2725d57d4cced30406cac69a9452b45a50d058c6d266609da989721454341aa57854aea23a4d4c123c1813045a5455342a4608e95d43542350d4e4870345391b41aab48dd1d248823a4d551164851512741841335b4593b4b481335a45962d1d30462c5f4bca3a4d410e7694d26a7488e96526a534b491e2a258c90969434a96241b4ad0544b494543419ce9374810b4833922175322b48438c2549ba1653b4b485a475474c14c4a5)
(br 69
(k 7 12 0x688549ba868c10dd21a988324988988c530640a8a28a4e40dabe9352b2a685753b29a18a368aca42609aa17f17d2b2af8a2b06a6931434232218568c52043146a9620c52c4568d512c4c8608c64795e0beaba4749d04689926aa68dd0994c50d0578d910229a58ad21ba9a97f3065654d18329a5e55b5745f4aca726a829a46ad656c535835145f49a9312c65141baae8408b14c55b69c15ea68989020a69826a9452625889923c91)
(k 9 15 0x6884e9822d4b493108e9aa1aa10d316ae93918a5149d53423d5b08730428a5f46098a989220ba91e61d5b02b299a3a4398215a2a2214be9fa989721452642ca5a4265452a4568ed182438a28c118b24aa6857c569ba408d5098aa24c87e94509985c53362cc127421a3c89d182538a28254b49824797912128a5a50d0dd4c4a921d1d0a693a20411a3698a23a26a5f48d3040895a50d13a6484e51902444b5f43a83698b2354d0951220962ba6291a609aa5784747eaa21fa484b48851632424e4b48be2725a461c305693152515b2d2a89aa29a2ca2c65ecc5a9ac884c4dd192a0a8a1510eaa095f09c965165312a892161c3f4a29395040da3746a90e3ccafad2da8b296b2b257d810d495f2f65053928a3126ad691652f618b2f6d588d312af9694854d434152ba8989fa3125d4324fd5445ec434ac91a57ccaa7224a4340f29c9aa305690ca88d23cb48b19692725650d0ed515810acbae1592d2234f363cafa6628a58c548d51a258d392f21524e48d1d739668cc4ad2cf8435a3316ac82a49d28a152304b491e28a98aeaa6afa528bc83544a885434891591515e44e4a292143417d2724e8da1d48f08f56c214204795a4a50ac9712fa9291d069c6d21c31a6a0ed2d29296b2e25948e8bea6ad7814ac8899afa9aaf21692fa5c51d62cc107693231658cc39412d2528b48ea2ca03c94a8e8fd07928a76b221fab4aa203a89998d294c147414a1d4c13b4a283b45290e7e814a60ac6515355f5312e483))))
(br 181
(br 87
(k 9 16 0xa294d2d22725a4c10b48a2b3ead8444fd0c547458c9c88f4d4c1023cb111a628382c888d1793043048f67c18247b466aa9a1e228a5f4c54c48b1e60204438da309aa0b497d3554d0a69aa5f5253440b4a9a309aa22c534d16bc1e62d26b5192e2a2921534a89aa0be9aaa29774d47eb160f11aa38ca51391693f49a98233e2b623ab494a19128a6aa9a09c9aaa68fd1e660bae272515775e4324a28bd1fa9883089294d5a414a908960fc4686a87897d5345a57130453456c989af5f40a73c4478d524a5286a8da0c6a9a6a8f1305690ef1024c4d7a42e182eed4a9a3f45a4535452423f4750fd13129aa29752ee58d7d62cc520c49428a5296906f1165a5af2ee7e8534af92520c4598a0993f49292128a10eb49770b4af2314c1169083314458c89d208b4e4ad534d52ec47449424251499474264515790544a2b5e4c97762cfd32424aaf9351324741fa528ad12aa69c628a29a515691450df995534a2965485632a209ca9a3f4590a53cc60833ea68fd305f71395dd7904e8912d217d4e4908b4a8a36a9a2fa264af9691392422d2a2a9a529d26a80d1534d55a4af86a8ea2d2304b1afa011aa28da79afa046a8a36a4a2b98a099474262304b53143042043a96a13256c57cb889930413928acf8ad184515255346d3541b41b4d519106d30525121474d123c93)
(br 207
(k 9 16 0x9c97a304a28548b50c138c5a4162be9412a45aa8a6e82d25f58d434a685a50d29aca8bea6a0ad1fabe96902a4ad1e6be91aa29221951ba4c446ac61aa2d56928a1aa1aacc86354d304694274be9690b538cc10a4a9a4c4fd050ad25f4c89aab183328c97d235452451d17509308f175435692240be9251c65aaea3582c61e50d21cbb106678a29352fa28a4d56317d11d1fa71aea9888e8ed06892609357ced4e43cc36abeac69a9825c82745a86a8608be046a6a6089d5f406e538f29c8515750d5305690ba8c123ce31ac322b181329888f5d4c888d2a433238c7e862a8aad8628d50be8e34e4a4b2a2926048d5349d05cafa49471818abe91d3c46a89aa727985a5b919e4d4a6afa38c6d24216c2d23a89913c8f304830d52721aab18d116919156c98aea3220e95357d0e91e66445b1450909392fa469410d51d2c8a9a2793a29a29a9a94909294d1426a8e306aa9a1a292abe1c629a47afa9c86a8b94844948e8628be9aa1e70dce3535693049313528a5b45086a8e95f49283f57d0fd272534272be9aac88a758c3f46a8e902f9d2c892514eba82345398a121164389ba4e821cf124a27418a41887354c12eca5)
(k 9 16 0x811b2b486d4c15446d5630508b5234588990c558d3113a5a5252fa38ca889909d1825a4a89e63766bc24c719693041c65a4be982479515ec13acc951204b18494be8e353429a4e85f48f3053928a0c59e6b4aa2182544a28a29512fa5a4545916bc5f4c51992a286af6099645636d410623cc10418b489923cc158d312944e4a286d49d086a7244b324c42da5f498a726082d2798d618213298906a886a86d50d1d24e9511392d25448912526a60af6047b22da93158cb90634a299975d7d2d23ae71d6315128a28ab48c5ac64882a56918354431a62d4d306b18c19692b6346b190e8e86085edbf0f319e0dd24a2f56946428ac59632f6a6bae71c830c531610d262e198b33cbb294bb8548c12722a24e5910a95a4272be9912d2b184d59128a5a422cc8ac6488cc8adaa25a423415ad3b2a5a56306099524a3548b1315442354504193221a31498916b19228e83544f9825144e4a893a1392d2be89c9454945a43058b21a4c5510c112531486af61315442b498afab190621a18a4089c8fd2f618aa295a17d2d2cc9634c4bb295e719c534bb9310928b8a6a6083b45ab22989722f63f4628991aa064a1a3149d2621825344c85614d0ea4e8c123c830a291e35e419c624a0c527460906514a89e60d54e4908fd0d12d4644a29411453224847e8e3534bb9512743cc6d54d11d46462c29abd8fd6bd5f3049329418332262d63534bb815a71b22515310a893a304195484b1b165444e4a894521a9290621a3c4544d52eca519dcf)))
(br 121
(br 87
(k 8 13 0x7ead25141852ba5458b3f4a293124a4348309d0a28b27e9251694349305148d534988c1145169434750a28da928a284e88f534528a288f4c460afa26606d204611452b214553423d692945d531182e187e85d57d51408d5346d182ae8a68fd0c929a2950d5a58b20c3c415957447afa2d22d2a6a1a26a306a6a8a3693608d2d2a689a94509a8ea0ce5089894514abea9a308514a5494ab3144d4c39450ae9454940f25a58b13928a13a6455d086926b48b20f24a8de048a1a41893184183564c4922ae83a4b4afaa2a4a09d12a2d24d8f217d3145a49b035316499223785645f4ac9062d25f493244611b54d0a2a9a5d4654b4a664e423d252a21fa2fa29a5dc56a8a7482d2bd9774e4a8a1a06d494a886123c28ab48999452ea2f95162c930991454943bc4e4a8b123095652830862c6f3144d4574534ae8b2bc85a4ae8de629262842644e453535184ab304d5)
(br 195
(k 8 13 0x26a988a514d26a41833936628b495d26a0831565f4a54e4d50b91aa4742ee8688e935354890d510d1fa9c91d2ca4d4a515d374b50628b4a62788b49612ea5450d1720fd23a5344c4a68a5434435510989cb5dd75434c88ceb482950d1fa4d53926c14a8684e4a531408714abaafa10d47459531544dd2aca91510d54e42da9c91d534324a8912312544dd074a9a1a50fd354c54e42bec295b544a52745a4b29510b22842ca4d4614c43549884e9691693551d244272be84e57d23a4d4ab0428d621c5348e93520cf10831514749a8309354e4d529409aaa22665451d1ac3f579139284d52e4c1)
(k 9 13 0x20c685bd2a2514535690294c15f423ab4ab2babae0a52342949d1360aeafaebb960a5304a299ec18b088ead2c784d58b11e43462c56cbb9693148682d2bbb125594abd84e4b4951224609310d524a434a6af656c544a6abe4e8314ab3554d62cc7ad226abd9825284e5611775641a2a68dd57457424c4796a1ba5749d664a884747e8d526a3585742ac6aad2c590626a5757b30491067aba4ccb489987ea721baa89521061774cd1d0a8ab22a25355f294534184dd26c9d099969474274559222ca2d227d330b495162c98906169266a69352625594a608cef387e9450c12a25942f64e96528ac885dcbd8fd4e460cd1a66af94a17b4e4a88a8aca29a3745ed91574060b0662d4d564345a157c911391824c42745ecc58c5aee595910ac93a13a305390c15455f2942a249486af6316bb8c897b574322ae95159430418b2754d5642746096529ad0abe4889ee789c95d0cf14a23a272514b494a4989c8dd26cb516914a1ba4d8ad8a52d2374832a40dd56c2fab49912945c90615b5141b93604389f33cad97219110c3c94a17d1aa528b924c4d96aba85653928a5d4af82b268a4a3f46a8c1991282a28a2abaad84355d2ea2949c82f53b0bea725298a28a5645b4af97d4e43225f491136ae8c895d5d4d5534534ae89b0ca88526d453749d0b6a6a26a5c8b097547498808d106558d52954d06294e2d51d5a41e25281263094a6a86a8be98a9aa723161569882753506293a2d2314509aa8e9312455d3059f)))
(br 191
(br 71
(k 8 11 0x612622d22646b262369213041aa5f45755b0ba95d3554d27456c9a84c8bd224989b24d88b26a494cf29a4c40866a8ad3045342f4892624d85652521a5f4132b19cf474e314d182163474cf0d3ac6ad8be90d4c48b244152be85f53126a5c89100523689d5349329424c2745a51d24a609c652891052a4a4d8b61192c65a458d4d0929391aa67a764c49122d9f0b508b1d29284d4692da7e84586347429aae9690988c124cb50ab1844598a17d24ce18264be8909ab2d292926a689c96909924c1acab2940c63585742646b1b43195613209918c6d1fa13957cb524c2322644322cc135456c868574d521a2f56904d9aa4341822fa9c8da10d4952124d4d344af)
(k 9 16 0x60956358a695b1ba1765f44d46e9522153126c4584d8ab1161354eca6959092a76b4bee0d658c2c6be916d3922cf86e95b29a060b662f8be93516c5a46a97636645a761763c44d422cdd2ad310a682d26aa9a7495b2243a4dd0a909a9d23f4f14c49b13106a9824c4ab076a625d972c3861cd99360631bc22498936c588b0b4a2230422cc509a8d622cbe88888b11a609aa55812a21474982318191354993046b1167195e06b0b4bee2fad38e322c396a69261265c84f86b027460b4ea692652b3e29a0dd2d25d88b4ec22c6e8f14c44c4b90e5862c5b27c5349d8ee5d86b04c9720c59cb3054d38c932958706f0633142fa434a51824988b04981ad4d4449a9fa1162952523a7195e1586a88902ba5a4d52344a8855648884684698a609312ac11a2154d08d12a1fa2b48e9420fd2646b08d2acc138c2225484d4e9222494d90c58e9364628dd27414d314e90c53f4f111d2b21d258cb498b1692ac4d47697d1692faac98a2c6564bc8e95749c96970c1a23a89962c5f5345a4748b4b1644861c9d374d526c13e3585649a86457b5654d4ecd5088b0e5f4b4a1a374354354992d28e82baac9691b2868cf1823a5251350c38ad594994c4ab0a69aa4d4574b49a7314bc90d0c39569d8629351564353122c1d26e8bd24a3443146e93a1353f4f10c58e922430e58d7d0c59ab08d57cbeaba156b4ab21c32b2ae9634d54d1ba6a936488628908fd0909aa748c527431426a534c53c41bac39694340ec1989b354bb09c932494608a4898a9a494264688ed4e46d0c11855442044690d4e57b0c11251d24c55102c8d135539244312a683549111a204d113910a0da60a4ab48e79870c12d26456302d2164d52444295e18a2be544d5274354928591a2608d60993146e9022723a531484ab29467))
(br 71
(br 211
(k 8 13 0x29a2fa9884d4c12625c8af849b5626a2627e86086092618298a9ab194a1310ab2944db1e0914745289b60c1065284da62d583f4a6a3a2fa6444d54d27298820c4da9a17d20cc89fa52ac6338ba8322a88b293558cba9633b48e8fd0ceaf94a1fa4749a972608222ae9452c64d831a5d55f484a282749315619d632954d06cb2298b9e141322ad83053116a26256c9b14d1aa2c69a95b0afaba889222b61634d4c115b4c4b915f0ada72608adaea1822445488358ca510c56c444b197d5345f4b195b4c41351da9c9824c4b904996a068899534ad9060c51a2a695b24c9d0ad97d0ed29a5f55f4e429a4d4931312ad63304a513d9f)
(br 251
(k 9 13 0xf224a3684e94a0ed29a47488abe24ab49821c62224d4c133c58c33cc12be31eb48a69364584d4c118326c504c1a620a28e35349d15f26a60ca68e3304a510c4742da4e963356a68444b4a3a609310d524a3f4494b28fd23a4d4c12625c815f58c4c9265a83447e89092638d4d27424aa693b0bd963534bab5aa69255ecc1b9e14d5ecb189291d5a41c6a69254e59f57c1aaa691d24a8c9825289e26260c1e762d4d1694c49b0cf0609ab28a58d832f6a688e8bd11d63cbdad22d2989220a95ec544a693b62c2be2c6a693a5a49b0a68ad2c62f663cc59992ea58d5f1255a4c12aca519c24a544baabe2f662c2f660cd5316ac828a628c29a85e9123562346282c9ab344a553463ce593b17b0629a2c5a9a0a6af649852b4263c1aaae91d17b11a62d4d56429abd8aeb1688abe6093111d11d24a514b08df8bd89367cc5a9a628245590a28c22d49294a33e62cc79826a814a62cbd9aaa690d0b0af6929a21aa1fa514b114d584434a296163c159222a68fd314574418b894d24cd562dbb5a4af)
(br 243
(k 9 14 0x528b8b9622c430ab0988c160c8b0b49124c44d4c12e418b20d4d3062722fa1a2b4a9a60cc12944f17b04e59960c29a60af65588b19c5c4a29590ac87e90d444514be8868d507e8c168d7d24d4d6fc31a0d15f493535d75ec17d5c4b29693f4a28be96903146a926d5b7e2f62f649baea6b162ba2665148b60caf0afab258cb28c1824a4d57b316ac9712cac882c2929da444b89650574af14a92b421721fa5751124ac2abe608111574a2b062e2c5963474608c88d518a2f6604d117b3229a983139444050af6afa424e462c868bd9833555d564af19136a3c4306c898530218256ac630a0a14e44952131a27271af603158b356cfa42c0abe28ab294aa68a69712c698b9e11633c5785c9591da1696bc574b4b168e9820be982988c198b26c5649a9ab2442d2608558ea2c65a458cb4982be94a38c4e8a92944889b06119e5a414a309693045b09b22d9f17d1c617d2d2b1921304182529222789a8be8b19a33064585644d883234528c2628294992d2169346be890ab22fa9a8c22c668cc19166a82fa609262faac81ad7d294d12bd4d0e7b0667cc58c115e2fa9886acc5a622942948e98210d4c4ae8608d1534af5a45a4062b0223ab495d2bc5759f3057d169585334440a52754d19e0b94ccae96930406a8c55ec9317b4d54d10d2ba4482f6a6a4216a3f45ed4d5a4a5022c35afac0860dc15742f6a6a422b2584be85f4c8af6a6ad26095e2d23042f6499352b621a44856474aba0d55ed6926a6095e0895a46097215f4842be908558bda9ab495e17b5a4c12944f495e3)
(k 8 14 0x2ba316b4b5614a514baaf623a584ba8c5852b56a6ac60c5ad2575ab0a6ad212621814a56a8a0935355d56d7b0234528d1116a698a0d7b1660c45a9a6aac65780c5534c15a414d3057d32a60d630b49822d44199e0a55ec50433c60a6a0a524c3449b5356314560c431832c626c8b0c12764c4106c59832f6a68989720bea9ab1824aa69822d49dad25289e2d21795ed4d0a694158c0928d15ec3158b24d4d5a6030a68fd5a4c188e9352c226a5f54d58daf2bd9f1ab1ab62cbd8295990a6982ba8b4af65588b15b16928a53463cc18c610dab0be8990ab3145f45f4c521a68a9abd95edd80933226acaf53427672d91574625515e4195575a91c654414a29a57acad7aea13b644191574ac95ea689c95129426a534c16bd7b0a8aca2a20a6936c8abae5b062ca0af5d4c18c49752954d01b5391393045e8a9294769c6316514a1116a6b220933654158dcf))))
(br 221
(k 9 16 0x998998b49fac597715d2d2c385147e9ba0fd2ec608ab62cbb855b0e988a68609aa2240b1534468c13548306a93120c810d62ac0469566098a139242469690ab1322f8316469061ac5a4ab304ad9aaac95e0d55949a860ac20b49aaac9870bcb0e9aa9a1aa4d5390b4a1a3a4608cf494ae9872fa5a4999aa5141aa3795926aa68fd0c11fa2723f4564b4a9a6aaf2276534be892939204574a2a6a15e2744cab2628ac86a9123750d17d2723f460a624180acbcee19cf5741aae19cf4e45346e9314cd8317d26a1562f84d55d2d2ad85958f2fa4d53161c8b2442bc9885f57b2442bc48ada24a595450548c10a9182c3aca24aaca4214d043891534d13542441b4c110a18a40a4ab48b485157d3141332bc3149093a6a862d2103162c8c5344d5156b4982a68564be8acb322bcc51694342d262a629c8b286a89d17cb48b488717abe9fa1213545584c93a17b18f5a4d50b48da55982242514b4a1a929062f64c430478a6648418f17cbba8a5f492aca1421451fa4cd7d3143f50d5b43f46a43a57d5d4355390d5b163866ac35486af6eb886b0e316bba9a0bba9abd987495692eca5)
(k 8 13 0x18a28a2e298b2223a4c44d888aa218a4c474a8a4e57d60c4c45b4a5136c78c198b1914c49c84449298f316c89361022ee8889893622c910a2aca1833229c9195b4a56ac3226e8be8c11fa5351d054afa4d41d2be9913f49ca6217d3223c4908be96d5154d04c90629a5d9fa52ac604ea8a368fd262262888a893906eabe60c9c841ac65dcfd06089d18b27581182558bb57c3124c4ab106b1a42514a509a9112f2242316c8aee4184e410d632942c662c614d460d112ac4d88b245cf06a9fa4842ca76911061099304dd1169884c46e9fa11a354ba8ae9633a4d926c544a68364bca9aae9210608dd5f429a4955d15b116185394d53b09aac62222229aaba06e9b28886ca9ab2a62488355511314e45445458d1392c624ac89064884e4c514d17d1429c951354fd13b2a249427231258d4d274548c12ad2129587)))))))
(br 175
(br 142
(br 153
(k 6 11 0x2841e23554d5ac68c10d9f0b09a213d6bc322a6b8e63ad609d6443043b4c12ea5448f224534b4b22559be438c285e8c15a430e63a9a03548f2d637d694f4b515113d614b48b0929535912bc322da8354af58577)
(k 9 15 0x7997f0c3b222d22d23745a5915fcdf0bc97f2d26a8df5842fab49e6a882fab49be1915f52557415ec186fb3e16a18b2d476afe69ccfaee2c25ac648c52bcfd1aa1e65fcb596a18b15ec199f37d691652d669c5fc79aee1ba37c614fd604585694840df69c305656bcb48c585293e0ee65467b4ed6862d6560d510b534e17f69cd50dd0ed2b2bf9692d66f85fcb5b0a2febb9693f56352437469cca8b5b0ead96330a57458cba8cf96330e2d56b02bcc596a638bd1ba798648434a916a5d4dd14a6fad2a085ac2b2bfb1a60817d5c4b59826148f5d41aa6085acd50c12d65d4f32d430e6a96b17112a0b523cbe96167cc1494374528174ab16a294c137d69063ad60295a35d48f17530e4345a9695fc58c2658505a916b4ad66a826cb51a25a4f30d798237462d8716b1aa2956937d2113b0608df354d2b165d415237cdd0df0529a21566f8ba9da9085acd11753b4928df31cc16bc3446e8bf96b36e61c57b1a04c942e398ead83042b2558af354529be495695453d0c115a0c1264304ba9a2478f305d5a93025e4c71fa5a437d2129418261d5d0b0982b48c09490d55449096962c654628d5126b1836a694c3aa25a58b0d3a925a56329430e43454919544166e1aba0c75444f4908d161c6f96962c2325255d1755a59f0498e323c5090d58c870bd1a20bd1aab49c730ec895eb58b08a90ab14ac585d4d943418e5a462ccfa926097918b33e2742749b3655d0ba96904c98e5a4a92ba6085945e57526cd9545110608d509b15e47aba1b23042c6c89aab58bf8cd98b3461aabfaba0cfb225d4d515d2a258cc89753056b2645d41aac897557422d6304e86d5913045794a254644448c890d244d5544d104a9821910c51aa4d8e19a32bdcf02bd0d5fcbcb56ae82fe6a9361a221a6a95ea8a4a15162c1e762d512c6c8821d5d2a25d458ca89752ac1aa3695e09d544a5434df5654d))
(br 157
(k 8 13 0x92966374304598dd5f491056ced4e4a09252942bcb18bc8bc9651727689c8aea4ad0b9e1da0a53b424a3388b2cda10aeb3ec289cab6d391e0a506098258cc3b5a2e5654e4ed1391855450d05a4dd3a42d22d49b0768ce5285a95e6aa7a34261c6855915b4e415e9e8f3b5661d694957f1392d2544c38c10ad93a304830354649069289916a578a0830e3596a2ba92afa1695741665789d495592442b2324890ac8c92bc316c39ab0dcb3054b0e19c4e9ba4d89e84f4b2a424e4b504e8c14f4274a8a1a6884f459af661c9c8579875a525294f30928d5076b0e9c84953904f5592ba6aad244867d391512d213ac4a7a13a9294a15d2745a4909632a26a9ba4d81aa5789d3046e8608dd6bc18720476a725455b22c2a224ab494a13d272ac8a504e8a5565250ad1512e4ae9da60826d3d15117d24452aca574dd2acdf)
(k 9 15 0xdf2d633d0d5045ac16a9c99e1da0ed5d49c96b20c3b4688c724c5fc5ac8f62c126479422d637ce93042fa3457f0b50d5182182499a2b58608a537d694f40b691ead97703044eada1755b48f7046b4e94943225fd691752febba1a9c8494ba9da0df614b4a1aa08354929820b5ac66086089d2fe49551614199304a89d2ad8c28428c48a12665acc11766a874a4a1aa494b584988f10e60836a47a725ac6fac65aad29e86f8999421bebe85ac1622357f5748b12914a6f8d14e418a9c9511490b498a5dd39234524356bb9694e4b31512c65748d12221459ad637c6b16b1be4187191e2d62d66893324d7b06f96b35a3685f4df2d69085fc8f14206d22ce91952fa16335645afe62aba0be94a598c534539534d50ae9821512c6574d131c284468c28d1a9a1b51beb490aa886896b3c45ac478b59a237c2cd333057b05acae93259868a9a0d131d5b08b1be345694e4304354608df5743a4468b111a3188b126608a517f1e65acb35a40df6945fc798df6653956cb54f430a56d510d50d5182c2868cd51a330406323c798df2d5ab5a431c16656d7b355514f460418e67dc7346ae8d5aa22241915a4d29820bfa525f4c508311e24cd5574624d19b554408d315610b310623c23c93355215ed4d0c515d354574c10d19ab5fd770d10daad8ae8bf9ab4f42346aa520b314a6895d5f5694e52500d52d585574b30b50d51d237d7f0b51bec4ad20c54942d46ad250d124a2d57f5dc24a68cf30d10bbb56ae8468d54957f0a537d694e42cc3446f8c95a541008d162ae9211b5253140935fc59847916ae8c1849aba17d2d2368c28c4afeaea42929aa1213eecf9512ba2cc23c24a4e93214a22c5d49321422c1322f8931663c84990a6aafe6882144194a04d88b234c51a20f258c2346ac915f4d51b4df5350d2bd59)))
(k 8 12 0xa69310ed0ed4c53917d16ea28a494529a26c4e531169098936a68a68ed2629cafe29a29a5143709e5bac60af1da4c5590419693545a490a4a1da2f43b4e30c53c53116924258cba862c8718a4e8909691212d2b095e8ea9a14d35418220c439825d59f5f4b4a622d216e5344c8f348462c988c55751d52419d2f26a8d949415e0ba594a519e41ae617556c18a748f34c458c594a696364cba94a0d620c5d99ebe81aa5a925294494cf09295e5d54d5a5455ac0d6488ae9452bc514ae8ed73c27258d492d226a2944da9abf8b70b495d2d456cae93a083354c10dd8a720caf3cd3b))))))
(vacT 95)))
(vacT 115)))
(vacT 133))),
(brp 145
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
(up (br 159
(br 180
(br 111
(k 8 13 0x588564b1394af23a050b1672862d452d4e109490d1567082524345295e7094e374cf06250d294588b51612522525a852a1a709a213102c94a3751d2ac11d15e5396a9498204a89b2a4e11590d3564529472c25588696126ce118912e56425c4d96e949ca16e15621ce10c28e52845b9627e826ce102ea5226ca104da523a96a02945a8b216a35b162c65ad313051d2e405f2bd591ba17f17c28e5798316aa28e128462cb194505fd592da62d8928e11d2e2d792e2f8c48971dcb9012ed7a1a1d4b91592c6514515832dc16e51c752d414a51ce12b2514b126cd5)
(br 104
(k 8 11 0x3944a4b898218b2866089496539421c4d96a6a89489496a434156529821262542545f1432d67784d8b118b2864aafe6a8272948c13945a8428bf94317f2ccc102f95e728b5354b95641665a8136a1855cb5b16316ac9665a83a817c93136254af394d53840578c13545a9655ac5bbbe3060bd6240fa6aae20d561cb198321ab296ed785e9710608be1822d43c8b12cc1e44a95e6a83c4608852cc2cd513cc0ab684ac971304d51f4354529661aa2f452965434b75fd27)
(k 9 17 0x50c2ae294c14741ca5096538430424c4d9aa0d990e2bd8313904dab2156a39aabf8f62521564a4d3055ab21295fd1d354b702da564af3549b0d53bcf30304c59b56ccebab216e0b76ccdfab2b18c498b57d43070a8e23a1aa475472dc1821366aa3a62d57286c396a17a14a2dd1d0588e13f48e8b896516e5e8709ca698cf02e5af0933bcaf09310251cb30b31652b24745c5452bce30709663224e4af070b1649cfd1832e2a29422e22f451c7794d17a578e511d2b26096e2ecd50950bd165474af0bd0bd49c12a60a3a1452c4548bd384d319e28a6e838d7f0be3bc15ebf8dcbbe598bd1762f8528ee9387e8bb3843042ccf147463ccd99d30aa29aa4582c40e6588729652e4e13f417a474e30bd16278961304a7035a594e3384fd043ab21b538ca29c2748f31ba28a6788e8595310b7474ac9c62b2789821715148e8498cf1dc778b70474c59662bc5b94a0b33849338c2bc514b718b2fe51414733eb89b9514c5b5e5989391d2c651477284d52d56b02acc119e5a8e509c8f360c3eea1abe1422545aad61621361e6508f228e4aafe6a8b598b16b67cc1a8a16b28ab885acbf96aac9654c437428a5a8dd2c4584bd0af8be16d61c5ad5f1dc1f42d460ab262cb6afe6aa4e1a60b534c5e9d216b2ae5889496a7e8c58598f20a12cc1664a8a11e4af1760a12bc5d87d3942cc4d8c48a3afe26ca1074afe524af8ee5a9aa70aba05c8952bc5a8634c58be16e77ab206095e2dc5a94215e598608bb16a0b52cdaf156c5a3a0bb0c5b5e63caf5ad453541aa8e8e10ab1aa3058b37533)))
(br 135
(k 7 12 0x3e8a11d216ec187682dced16a1da345436bcc8ae21a23b55f0b6a860c1a72394d50c1344ed15f316998444b505aa7262cd5654344608e916e19e344ca9632fea18a19393121e21434e4b5654c19632fec68b197f2c55d15f316999aa17f50ca6961394af5642942e4d304ca866782dca195e16332258571161564b9355450b2b0e1432b22b4609112d4cf17117f2d45e9a637531)
(br 175
(k 9 15 0x5ac6f9ca31a6a83046b05ac6b50ce31430d532a1c662c355956356b77c5ac38d433bcb5021cd5634a88ab8635a350cc5ada60c1e2395a52a20af10e608b519f434434c59cac6ad62f8c115a3a4d31aa578cf1760578c13f571139182ac9322d61c65adaf1112d634c678ee16b17531acaa863a4ef2d4182b59110af1563e8b5a1a0873bd4334476826daf0ee6fac65c80b31727e9aa2865a8df5c43123a4e30579c66a42f93a0b52cc2d4695af0be699fa1a615a688bb1bea88d79613956b15d3161fa575852e20698bb15eda9aa434c58316a48e95749c9c6b5ac616b306624c29aa1323a46ab16a19890c593ab596a0bb1aab5aa21be316624c28b5b1a316a89aa7280b568cd55acb0a72ac81ba644d8aae4ccd505acabab24a4d53126c4b51611be3121c328559050b92c685ab626a9ca149172316c496616605f166b58df62cd33f41566a92918f69c344578df02bd8d5ac2bd8731e5aa860af16ac398331e67cb34e56d38416d62ddf05f0c4ad64a82f90e068ab2a197109f5ac6b71c0d51be88ae2d78688bd1ba2ae1336646a8e36443126a8e3374c10ce90d66466461da95c46bc38e7199950c352a1991435890e31366bd292d5750344c3aeac787982d5b1266a18ed05c9e6b5ae22ae0d196a60a861572d65ab4aac9e22223541a23045d8af2942742e48565418b55cc69662ec579aab58599c718d435755451d1a30cf8ac96a6aaba3160ab3447e82996a17676b8e1dcd7b4e07e95e358bb0b50c58d6578bb0d8b122723a46ab1aef88e0af3a46a8c11fa1aa0d53f587336ef8be1a617613930e69cb52ccd51dd6b07e9aa2c20b33f4d55ac17a3059d166688b5809ed79665acd51753c4b53cd27)
(br 200
(k 9 16 0x1c65a85a9a20a715a7e8a116a6fb1e34e37ca1ae22ae2ae8685d47eb2a68d435945c471c5c5af1f4508354fd0b89c65aa864356b0b5ac21721425c4d33f4ae8535612a257471c6ab12ae9611ad3123126b5a50fd1ba4e8fd55d955456b04eb121aa7eae2c586c4584b93945ac2ae5ab163126a9fa32aa8ada16a3942d4729720e3072b1686ad658416ad48e3594a9063cad0ad2ca8896a94b027085c4bd2222b69484a5752ba4a83042f4e35aca505ea525c40e32657157405e9c643478b2ab585ba52ad82f4af136a396a0e32525aaca988654c485bac2544d50b50ae9fa2d4d55c42ba6aa8e0e32d40ae966c49aa7eaca938688d50b89722d65c4c48da4ccc1094afe1c6c0999199075cb75d5292d6b19470265891724a575302ad96a2ea2d65a863d29354f1474182ae89c94a182728d5037cc12725282865c9826a8c195d37e16e30471d8b1aab59cac68b58bb0d5176ae85acd51be728304df2d62723c50d053ad672972ab82d66094a3742d6c59613953306aaba3c45ad390a398234c3cc608e30ab2525b9a20bf95eae8bfb3e5ac2b63bb1a55cd524c24e0b30e3142bf9aa1aa2865598257aba0529722acc10af17288b0215e37655d6d04cb862e45799f34ab5a723c850cb58df2ae0a150cc59aa18b354e357462c71b0270813270afe286d18e3ad628633ebf9562fe16ec098b1e217f4a42e5b54e59504dbae62c4c58f086b8e62d8d2ae6fac65aab2056aae09950c56cf32d42e24caba31614ec79be60ccf07098b16aab8f30ab932ae814e5c8e163cdf34c5c4ba860d595742dc2e2d7b1e60c5c4ac98362cdf35545)
(k 9 14 0x16b17233c5742d4af3542b6b882f46a8beb5a4e19530ab59294c425265476aae1e650ca6ae22ea5c4c29a91aab5a3a04c962868e516a1825142e55734c2fe7290d07996a2548b2a26885a97f0b35ac9389b05996a579aaac8574b0afe1aa386c48cfb0221a272624d5574354b89955441aa7eac2b58574b5b121aab886aac2a383626ab1216e9c82d4b09b91ba6a9fab28c482d57f5c4b295d2e2544d52c243416a6a9613a56b07282e47e8d5655515ac1513f4ae9aa1d25aae2c5862cb50b925215e9c95a189394a885a856cb56dc57a726a84a4c496a17f2bc4e8b52cc2d42c2b5966252c59a67eada2ba0e56844caae13a9985758b2ca1392ae568b59573a4e30df4a4b5604e10e31e21d216acc82d4e938d712521c2a8838c1c269a1a3c56b0fd17a2ea5fcb54a55b0304b71b35ace315d4a5654c43445e8dd0abb0a59410aab8e30e3375750b696b55cad971634c1063d29352ba9712d6788b69750625295b431294aeaab8948e3302665652e25a8688d51be2d6332b89322d65c4a906ab161432e56d0b91e23126aad6998c58d982e5a962d6b55d5147587)))))
(br 147
(br 103
(br 146
(k 8 12 0xd51eca165c5a4beb5e05aad2d791e33e5f5a756c07d6845297d1722ead7b4e18e14a9086390a0af2ccb53cc5a4ac85a95921c16a699751825c8ba85f5392a25a4c12948f57c3160f60c13548b28426a594b920d9706a881684be935060ad23949c8fa2ca5ccbe8b2a7218210a7182d48b1826aad25288e860975594be85aa6a5cb5e0a515a2d56526a5645b4baabe16a2e422ca56bcc7aca1822d51d0ccb36acad213e2d49c959172be91eab8638ad05788b354a2860afa50822cd50c0afa51428aac8608b55a4d52859d1720afaba604a8b122ae594d3484ba860557304a28a0aa25c80d6579aa2d431c5a8af34465cb28b50d316a47972b4b1606390a5143545ca422d41aa439caef82f4d31161722645d4458ba5a8a097d3948f2cd6b)
(k 9 14 0x2d634421cb565c6241ca2a46396668b5e19515d594b59356441c25aafa4785d51d17a5644d55d08f1591914d55d55c5f44d416ab497a7883d98e02645323c3d96a5cad660869d5b2be2922926240ae4588765c242c891eabb2a0e518231c8f052ab6394638b51822948f57d750b50c10a52d48b0c7159394624a49592d25a966ab9a217169cb996917326a57d750b4822d9b316af91e2ca1912e65988f5646453565d5757432257cb495e22c03e9423d95e0fa5d8a28578708892859d21a458be0b5644bd8b557ca8b1669c72b525f59f21c1e23e85a9ca5447b19f22ddf090975644be8a28b51f4d32eab487882bca12d44c8f62425ccbe94516aef8af2d4a28ae5d478ad245b2e598b482d4d31160f24845a96616a5cb5232257c22d695442e42d5695f48f5acd50ba8478ad5f55f0a515e1aa86ab20d7b126558f18f05a94a23d95594294578ab0b5655593440395a91c2afb424081422cc5ab2e0b166cbd91eabab2ae808b69c579aa0b535472a8a37a614d09e25084585e8639aa508be95a15a11e22c5d9aa3e8544bb08f1a24594a17a10a2945aab21766a972868264bd16a17d2d45e94216a5f4c895a98833e18e3e8b528457ca517332217c990a8ae6644be8cf8be56bbe17d434638868e53224c8684c4942352c89732fa6ab2e0b55a4c882f46aad2645a91a731ea8865cc8b4261498afa47966b5a722d2574c496102d4f115d354b31422fa09caba6ab423e868959159504b901166a9669c88f0c7344a557c1162b2688598508b33555d65c21c5293905a91668b5eab85788705794520c45b8e15e22c37ac895f0ae982cfbbe2f89c8f12d216616645aae05785a916599aaaeb2e0be8f2544d517a22c5d4b515d15a1322d4b934c8f5acf3))
(br 110
(k 8 15 0xf30559fa159514e92ec0c13ccab2d62ec05f3ccab16b31ca102947093a14a2b44cc9d3545f3a421c30e574d51dc35432a6a8d155c608f36bc62cfd61c60ad63cc30472aae2aee583556b5a5df0a896915a394608caa66ab8274d13cdaf17cb357c1aa21cb08f60a13b4aeaae15f2ba584998f62bed3824256487354294ac8529aa688bd997575572cc0afaea584b31ecc743c0c162c3f9560de09d3545f06a9d21da2f94a5d873d6b3566bc13a638a9182394990a509d182399a21522640d5654b50c713262d6b0f3344a502d49d2ec1165a85655d274a89aa13a3f4c73846f0d509961c1326a9a2879660fe13a0c18992d46f354b3037a760dec19760a1132574d51fa4c4c726d7f04389d30408b0872d49d16b514e91563161c2b09453f4bb0c104ca62284fd31c9f)
(br 96
(br 87
(k 9 13 0x6b0ac926c88f10595a55847897a047823c5125591584558f116a8e8a503a8ab23a156528b15fc5e85a84c81d4b547452abe15a2945e8991ec8f01d49528417d4cc9287d2b47b1562f82fa5cd711d417d56ca389996b28eaf8ea8e85a9325998e12526662cb583c9a23e8ae84f12a0a38de2dc730f63a942147266574591721691d4508b122c4ccae87516255821c21cd157c624a38ae9473457124c8f0d798f2be4782d2c4959674c5ad60935a4ad857c9d94723daf5fc2fe5583e96d164bd95d2fe5a8bea723d94205ab5eaf95b24c9991e28e3d96b2e46b15d1472b62b651c7b6ec126af94723c65cc7824ddf18331e47abeb58ba95117b2beae9e62d62d2a386f2ba2ba5ac37b0609319c264ae8f635afe599aa0ac93901d55f24c3596ad18acaba1a357cada4a4782d46895d58c126d7ab615d5ec2423f45ab5ec3a8e5b8559590a39255a53b04c95914a689252bac18b49510b5564346ac89318b2f670c68c8f2955f1c330e1a22d56951c6b5fce3)
(br 175
(k 9 13 0x5fd5928e5ac23cb50d119f494b5ac20c891e3e9625989713e2d6166bf85ecbab4e5acbf91e6380bb18eb58f317dc70b90a567474afe09924a4ccc70ab21c4945ac558b335476851c991da639720652b2644564a131c5594a47b0a16d2ae5acc3bbe0d517a1527698e1a324cac96b5843b4ab23c1333ccab1c61392846898e52816162cc7aae0c71565e850b524e4b32ea6a9e61aa56431cacb3a17b5258b1d2bf8be0ab9a62423f499966162354768bd31da9072a72306aeab2478fa13205088d5fc5f11e6a84949991e11e508ed74c748495650b59fa07d6a5213326a8639dac5972d082ba2958b052b6a2d431e66c5f3556b77c6245d4c71a65ab462ea9995d1710c5b6a67d7d17d36a1aaaeab292834c63b360589260d0b3e6394a9295d62d570c198f316242cf8b535462c5f5a30bd1aab09a60a516a8e8b10750a521cd517a63ad64782cc558be3465aca395d23c2946fc2ac638a114ae18be1722f40d2c58b131c5591e3589f0b09662ec62cac9252ba5589f60d7f5a41574947692e17b31668858a4a3b493156358a105c92655c18b55c93494b331c3b4528428c70355a12fa4986394a92809e5c98e34ced76c0ccafa2f5392945f4928f617d1425281aced2e45841ad7f4749305a8359aa5c9a6d18528d089c8b95f40d6498ed6a4c74cc8f06a9721268e80d5625692e279b7e0b4b42272be9aa31e5a4bea3a9981724e4b49aa1752e4b4a3a4983229c96931ca54942ac31c8f0bb55ced17daf)
(k 9 18 0xe32dca11832cc38cb58f31320be9421d46b31c1a23984e96911a2844a9c65b8bb0574ba97d56d831490a1144354995c42e66397d3cc24abe8abb169d9663e85ac6b05a4e31423988b2dc5d94a12e4c42fad3825d692f55728e0b3644b48ab07515612e51cb33542c65ac992e2699720ab0b52424cd7d0ab5a4b72942d6699593062ac58c2945895701cca51d45e98e2aced1752ae928ad9632ae5aafa1894ecc198911618e5c5db3b492b5e574b5835b3a0b5947264c74c5910a3ad60b72f4558d516216e2acac868a76dd8354589592dd831f4474584d19aa5c8458c715652ad2bf85c4b5926564564b59a62ac1daa396b0b527269c9daaebe85ad711591712b2588495712b25ad612642b2ae8aca4a9d8ab8d0ad610eb884956b2b22b6494b5ae24c98e15d5c4574b0a76698a3956c880bd2d547276d185a8b893b2b26a8bd57460c16ada9c35c45c57d5ac0d55acad8b95c4584aba3a276be8b893b56452a4ab4b3e47817255ced142574928be24a5f4b48be96924c8f092849942528ab8768994c4b95fc24a2f8b591e13259859afe0adbba11e1e25f5975c56b02f9422cc16a9d96b23d5721cd327c08f2dcbe9aa2b62b676ae2171156928ed56458c495592ae9a85f5a708f35e61d5b0b1b5eb98cd9af2c21da9d8d788f0b9495352b2ab90e0689695c563169564132b29352d2565570b097d5941dabf8b75c413292ab2ad8fa2ae1c62ad650a89653125a4d54ec18e38c55b064ed592950f)))
(br 104
(k 9 14 0x4790f264e505948f3945eaae10f1e4c88c4857d332ae43c793942925ac9d0b58f257a420af9733224cab2789aa17508f5749d0459aa789e615f23c578b286aabe575210664c8932ac83c9aa72a4a11e16e5789283e9623c4172928f362cb5011ebf96e5a81f4ac96a639aa1652dc11e5a9aa86815e928b72f42822f5251e65a810251c8f2e46383845649b1bc5d48f07098b5ac51cac96b23caf2d45b4ac9e26a9661122be5fd59282069355211634e46d4a895902ac69484d51591aa2b286a725781c6ba84786f2cc3164790d2dc5501644491e6a90d22c2b24353924a5796a1654e4a92956906448f51cb58ba8b515e9c82b45a9a717247a4a15e1da2bc2c45aab24786bc5a91e9285a9aa2c217f43c2f46a8b56bc8f17f434b72243941ca22c8f08b4357f02be9c8b4a4a479c62728695e1590af4e454ad21365a98e528699750729aa4e4b5b223321aa868788b538c2c22747d0d5384c70cca8e5ac1f44d8cee185750d0d524a2d5af199594529324ec709c24ecba9511ca3c81bcc72c59123d7f0c89476bc24a18e2d4d51ad7f2bc11e67d590af2d25446389d1623952517f063afe2f81167296a479aaaf809d5c4b29aad08b886bd652e2b096e0bfb2a6a847863afe928b75650f2cd5b)
(br 106
(br 180
(k 9 13 0x1a60a524c494b331c294bb09b0fa474acae20f2798509c259822cb195926c890e11e65296a1752a2b594709295d31c16b2545c9252ccd31b51e21722ccd31a358cba96abf82d46385a9a6ae816a5f5752cc284d35ac2d41125a9a692b3e47818b1ac972e459862cb355c0b52cc638eeb582ec574a134cba966b5877cbfb7e598bb5ac8b034cb914a90a4a0bb6bd3317c5743c45a9662c66642b299aa263824caca4a166b5868cb597221c5996a6991eaf85c58b1576845655f05dabe2b22acc19712be3ca4a2be99a1e0116d191e5a9c62540a38e6478478d65a94231e0748a12d5af2dc284316266d7abe479e64b8998bf96b1ac0b521449afe08d5ac5f2e44ecb5963164a396a102384bd0514b18b25a94216a35e9983e8b55acb923c6d4be85b97d6bca38bfaba16a1e52526c7b0cb9472be3cc3661bb6f4d99872d5475fd5d05aab60908b51ad7f1f330679abe929331c317b36eef8b097363c65dbf070d5f1c22f457caeaf651cb08d60d66d46d4e918962dbb5fd6b2ccaf)
(br 194
(k 9 16 0xd6644beafe57cb51fa11e2e50f2bc63821c5c9a619123caf90f31c8915b15b6442ae1dac8972c78b19872662ca51daf2bc1a65c8748a118e1722ed5717c3ccaf02f4c726c16aac95e2661ca545251da5c91eaf855daf1390b1ae257ce92bc1ca7682d55f494565332e50f25c2b44d8b702d44c9265098e05aafe508ad03d88b0d6508be38caf0b918e0b51acaf0bb09d31c5f57c0d6c5855d8927218e3945aab25080ee5dabe74a1e0ac95e5d4b52a22a26384e8e50cfab24845ad392d57d0c715f13a9293315f2ca55c515592725aa1e1252d65b84e98e2b24e45c96ac891e528ad94705acc71ca508abb72099292e19b52d5731e22d65745a8a3b5ec888e8a89e60a4a725a9c2be82d6c3b2e292564a895d6cce19835cc5745ab2216abeafe6bcaf1592722ca564ada4a4ccb582d58f15d24acf8ae8ab9516bd7f6448f090ad62421893f4908e55ac6455d2641d20f2d48be97231a52a429283d8574e78d65d4c3afe0c695d30ee1ad62d6d39af13c5d4624e535e17b2d6c4959172c891e5a80beabb5e17b7dcd791e99abe15f2bc2ae7489c8f261cae96a2fe61c594acaae0bea42544e915d624acabe9293343cb3)
(k 9 13 0x4e4bd8c3a8e55c55c5d56b2fe2ae07931c0995759f4856b6448f0645592ba61d6b0c8abaa395e0c590e2fe5cc991735755743c4e4478fd19514a908484b90b09756a469ce199f2e6bea723e82f88f15e624bab225b5ab30633eb989c9591592722f8c591e3eaba04f69c6fc2c29c8fd2ead4ad633a07924dcd079272485915749915916d1e42ba584be93a9c85650f1392f6ab9ca31a5742344e57d2745745c8f290a4a045bee5f48f1732da1ca664d5987585df17517311ed38be8ca8beabb5e99abe09b2d40923f4be93a2ea5a96616624c1392d4b3384d307b04c97d1f413a545912fa70966638394788b52eabe87931c6996b13a33aae85281e4b322c638598b934cb56440c713527659aba1591ca598d32d4b5b22cf91e18e16631d6b0634ba9a65a8fd0beaea66425d5131c8f57c28e2f8599872d6cb83f49c9911872d56b57c0c4b464793904b2721bcb72d423c31c5a96e92b5e0f657461cc89660ae9667e8b19752d5831bd274c395170cdd81f4fd19c0fa638de96a3d8284fd1752725a9512946b5fcaf05c91e0a52d4ae8acb760b51ecaeafe5783d847942638564b89421bb5fc16ab89656bc8f2dc2b261cb50b517f564b885457f57d251a1574b343d5b)))
(k 9 16 0x2feb58428e52642b2594991572ba5e96e3a42725e82e4b11572fa584bd3952509291e2ba79876a4251418b23cb955c2c45e85fd5f2d65c8588aea1a2b4264478ac95f5acb53a49c856423d251352d4b590e08f132929722e65ac5fd5d385572cd8503a45bad6869250b58468478478de709d25996a2d62ba2a4428b52dc22c5a9e60b72cc478b091210a5ca4a5ead22925ac5ace117217a2d45c95905ab2a3b55f0ad15e2e459ad69c80af514a1166588b51352e45f4bd4943841b455cb595f21c708af2c4494568992e41da4d4604878d791abe91e224234564a28c397f5f4e126a5996a7482cc6ed612fabf90f0b52bc5ac43d252e4b756c2feb282fa5e8e15fd6b0b581acaf5fc2d227258d7d384564b59324796a3b4e902e56b2f4f34c42ca285250a09fa7882be2bd6b3f4e10c89352d66259f0c48993b45eafe0568a15acbd0b2ad6564b50b913657cb5aea34c7d03c8fa2feaf96b2b45acb28664790a554469abe479da9c8579752ba2e24d458c294af384b519d0f13321e2218bfac615a2d45c8f2479da7e82d4bd0c1afe03eacad7a1e7696e26a0af91e3c97d3b42d42d4b5a72284285512f52556c2ba4959f2be0bd132788e16741c2bf89cb3e57d0d0aca723f492826cbd1c244942017acdaae56c8f67c58d0f1af0b93f4172768a12fa565250c58b50936bcb93cd5f25c494b595f027551624548b58a14e4bd07917f2dc478c588f4942923c9fa7683f423d392d4a09c2528af96b16b057c9d1892725796a798b58b596a7e9c210a0b52d6ac9412645aca096278966c28574bd0ba87095ead85acd3975505633f458c3b42feb196aac8544c897d5fccfad69ca622821fa15e7996a1e6175494b89fa5c82bcb52662ae2c65d45aafe5b857d3316a7985a8a52d63425f4b5aea2845acd30850b896b2dd8b2daa8a4a5e82ba579632d40ae9665a95e544f315f05287b2d4af3f4e15a4c7))))))
(br 135
(br 152
(k 8 11 0x1992d4ae9655cc5c4bd19e34c31cdd57416a5c852aca16aac9be17a3c431cfd505630578c72dc2ba2d4af276dd85659f2c65f4df56c0b52b65c9be0b1a865a8bd33c28a529bac7818ed382d55d44429c5b86e9bea6ac60ab052a9a719822825f4ca94d0b1b5e575a731c29a69cc73754302d4c74a42bcbe8a516edd84d8be98e6fab6c38b19952ba29a5c4b284d4bd57415d654aca8656cb531c17d23cb517a2b25c9a615b2a2564b901eca52d4c137c132c595b0b2932b185c4b29320990991d4a537c9b3757f)
(br 157
(k 9 13 0x15d0aca8655c9d0a8b16a29760728b52cc5baae1ba2d4b4a861622d4159274b1374df3442b45b8bd0b716a7482b4bf99750ccf182047ac657cac9452d40e9624a1b2e61d5d35417d16e2b6162b4ab2bf9aa1876bcd08354e55a543344af068ada00b2bf94e609be28668868817cc137d8b2ac2d22b4664c0aca68982a1847aae3a411e6881ec5591e274c137d7d0ca9ba37d450a284c989485951632ca6642fe4caa228aac9da5a415a57cab37c0bead2a1abe159132a88728b2869305695fc05f274564b52d2598b496eab9a216e0b31764c8e95443a44ca420af0ab15e72835982688bb5a587354a506a86f8d157c56c14a316be9be26468abea8b122d21b56043058758c0d53456957d430bead23b5610ac95b35e3025654358c04786b2ac5b9aa2b229c5b89b394df02ac598af304d518b1662b262543394d15a461c0578d6609aa6880be23cab16e6a93537c23cc295b3b5515fc34c11e698cf2d40fd15a538b534d8704b96630a5d9da08f6bc10e2648f16929cd31366f8395a10d508914e2dce55a4151655af56cd155cb9)
(k 9 15 0x4e55b34410a2fa9c9a215615f5fca19c604fad24e55f2e663982528a1860b0a0345291c69283a5996553956cb5092a722d4b19330ab2dc58d43169068a72ad96316350d9715d05995b7dd7b16a1330be508d11661820b562492b0a5348f73c1ab316b49636445a53916aa1abe059ab69c8c88ad93a0c71ac4a8b15a45a8ad8e92869ca4a34256c3043c85592a2c56934433cb4ababf9aa24a059abe56d25060956a19a2143494cf0cbad20d6bf86157f5741622556915f5452505aabe999aa728608b50cb95ea18728b98c6abe6083b4c105ccc59a234a9296672aae09d4941e4429aa9cb4212519b2e643aae0e555c31a6a86397f3b45ed255455f614304a89990d106f933544850df1714cc37c99b1a609aa0589891be5fd2557c0588811aac591292aae3161aaafa8672ad227213965cbf98f76c15e478b774c3b4274439a6354e956c2b2ab8d3a2222263c394baafa2eab89570b096ea08ba9a72fe1be4d55723c5c45c5112ae504a16bc30469c8710660b4215955d850acaae0d53446fafeb4855c6f97f33c3547e9571592e26fad23e8608970678c155c304c2a222984dafe50837c69aae5d414a25cdf282b4813c5fc5b2ac4198247b160df304304a09a62b65a4d53a468469d990d38c6975644d508f10e5aae25641a2558df57c0ee6a83b87f14e5a86a90614e5642b46a8b56542b45aa823d99e0d51bebe86aae21aaac855831cb72f5415a54358cb901da375710dd5957558c594be8b4ab20cf5c45a55958d4305796e5f44d85789b1beb285a8ed0b995e26d255655b0cf28658c58d650a182dd5b4945cd33354af0af1be2eab186ecb08df56cb19435640e95d4b0ac60d533d435c4b9136c785d46782cce55f4b90264d519e302ca94ab2861432e6a99e5c82e65989935429c1666a8e565ccf2955955d45)))
(br 163
(br 162
(k 7 9 0x599522d423c4c4ad9be5c8598df0b54c4e10359be5ac1ca3a4df25c162b89950b59d22dcb54c45995e1612d6578df0c89325f45a4fd05a56b23cf319107b15626c9d2d26fb3e6385accdaaec295b17b384b8ad6b4b3e0b496a5aca518e778584b89852d59733eb88599e6b4ad630a37e598cfb3abdad26455d2bc1ba2959902faccab6ceab2142b48b937cd5)
(br 174
(k 7 12 0x16a1913545a50d624354728bdb0a0cf9aac4ad2af8355912be1aa608234b51ca16212a12a608b13cc70d5f355695fc2c2434d119130e2d2af9aa09a9c63c4b0982187594ac8bdb12c28e1b4666cd599f57cc39615a416923d9f56caf4ec2f45a83956118e18e6a82c45e9cab49120ad8920f20de5098e6a811e748c738c1496d5851492be0d61e4af5a4d52d42da15f15eb4ab26a9ca5980cfaae31d5f3549d0fd15a26474826c6f354b5374e1)
(br 144
(k 9 12 0x2cc6faae1872d5693541952757f30e604b49a203554d182b2b0e074afec38c297f57d7b0b11a21a25e8254df1871bed49aab495e30e18730259aca18230ab2aae5842f40daafeb896a37cd55a4b908f0b5344624d5061cd11bebe8578d19872d418916247af65fcdf355690c1060afa2fab49a231230e624abb0a1621bec4ad26aabe528ba8c115e2d6312ba815e608b51bec485e9d2c3aca02d6718a75c4af2d4c11ba5885a82e2cfaea5956b2f5694c41893454d06397a0a915ea68b5344b716938cb0b3e2c29d8ab85ad692c2cf91e2c231c528b927c2c29d8ab96b16b2c247b3eaf8b58b5aea5841c65856b5a42e45a84998e29c594b09c6c395e60815ec394d1bab082e5872fa0b565477ae6ab8312664c11895d5af0c4932a68ba96b30e2e58557c61cc485c85aabe19f6854d5ad693542d426cdd0c71ba2d4d11721912645a8b92d26a85587305a5312e45f0558e61322acaf1723585a4b29562e4a715f17d2becf82c2bfaae5ed3b23cc137d1d)
(k 9 15 0x1ca61426cb097d05a982374372b0886b12664beb3e1953445e831cdd2d49b5d430430ead8af98730433260b025659f3c51d0beb3e26c5840be354b314ecf82facf9a23549b39461c34d813f4e11991870b30b32e43449b6642b6614b91c2d8b123322fad8ac203045aaca5b587624fd0599722d44f8344344b916a5989f5fcbd9873c43446989f05b9c61996fcc106096a78b220d13bc6f99f5f41c63c45c93e1726fb0ec0a761821a20f321ac497f0d198274b3e26cb5037d9f57ce502be2ac2154d344c13541beaf868cd5182468a51aa6fafe2be5fd430c101e48f136d18b3354f32d40df624bfabe2fa4343542944aafa224869a2a69ca5782c45c96a1722945898e05ace32d4b10b5294c10f31d21c616b14e7195e6097a9881425e8bf9751571be1be5acaf136af8478af2f4b53542c26f83cab591e5e855c53b0e18957c354baa9ab58b095f29a6fb3e17f2d431cb08cfabe0f4bca7181ec6931cb0a9ab58df2bcc147414a6f8bf829459ab2312b69aa1666244a8479d237c14a2cd59355b51870df1aa302564e92bc4c430e699d21856acf30a494a30e5acb33559f5f4b5161057b122926156d09b15ec098e354fd00b92957d2c24d868ca1afa558be9a66f85c8c497d3445a8578579be15ed1ab26a9ca708172bf8af3045b80a5624af97f38cc114316e5fc0f626cf302791e1ac74b122faa18358c106b1ed7f2bcd5078aae57c5b8af0b91e21d21b33554316e5786f5fd872d42f411e674f30d1abe5fd432d42fe5b9ca182182598bd97f2dc62467c665572d48f04a8b13942544288f2c26081ed5f0478d62c57f2d4af354d105796a3945291d06094a474b905a8e5344294c103122ada33046896a478304b51ca5cafa33e5fd6105f0a113615e6ac5ba86bf85c82bcd11a65a8c49852fe584d18b13048f354df4ed69))))
(br 175
(br 112
(br 114
(k 8 14 0x5a45a45296a0529be1de3e88f294b55a4a695602d4b913c7b08f294af00be5c8fab494d2ec5742bd330c295b6256b0a8ad60b56255d62c544b48a896962416ac4985574312b4a66ac85295d4ecb3354272a683a8478872e40891748f2c56916116216a6a82249d8ba089624a537c15a5a57d534ab139094ac6564a89395341b41ec529aa0891625748f37d692bc26655cae96919f14ac49aa272568ab9512d2c58112c49aa0f24cab216935456a76599a207e8589beb491211e0772c4a153411e574bf821c6a88f5a423d5d2aeb5b165b410e1625fd5d355592ccd303125759f2c647a7205fc8b15eb4ab216310e588af344166458af176b5822cd10a50872d262d6b2ba598ab869ac64796a6a852822cb123c23c558af284df15d15d2f6312a8b162fa55cbd95d4ec11e5493918f4a5632b4cf)
(k 9 17 0xbe2bca111a1e55905088f31d8b35431c6ab0a12a3124441dc0c762dcf30e2fb42614d53742926258b0479665b4b198705acc4b166a99d1d2ac818e599a658cc3a22c296a1ba0951892950d37c2fe50d7d17d316b5826d7d18ece84d88f14a11e69b122ae356bf9e12c66acc3afe18b61c13646ac6ab8c58af30e30eb1a86be81bec5afe55c2fe62c21caf6acb1a86ac82e5630b361d6b35431c13cd506a99d312c58c4b6a3126c4ceafad58d33cc057aba6aab20b33546eb0e7496ab48c582956916a5742c2c386eaba0c294a5958716a2bd6962c14a2bce309488f284684b496b38da306b56b5a4b958cc716b18561c524c4845b423755d26616a1bed582bc5ab164ed875a45245c815edaad637d6958cd50c385258b5acb32c62222ae316b5b425fd5d18b34263c6f8b51b502cc5f1be2bcd530a2d58b5ad6934cfd06f8af0cf8af5acb361c2942fa4e9aaa6828661d7d2d41fae28578b3286be9aab4831c4d85cb6a5a8be9b53546942865fda36d4a50bd0930beb46529aaa686895d08f31e0b231c58afa18e2c5692d4cf58c169345d51732f65a55d033e6ad5d684b32b64e816658cd11022844a4beb4a1d56b4ae8c497b705b55a4b5565390be93a2221726f86254d11116337d0d1ba54859837cb5b16639fa4a818731c68a1a2f4a90ac96331c5e8639ba4e8614478624991be6158b31cfd294344ae85eccd8b356c64458d7d0c89a2136c2ab2a6813d5718b132638bb2666e93a2c62ec5985ac9962cfd35551))
(br 142
(br 180
(k 8 11 0x504950cf2d417531d6b2f42d65aa4a3746f82bcc70b32ae564b505298e14a579e9254b88bd67c2958b634b08c755c126c5afe9284182948f0950fa0a512a4b91e18f2d46b62cb937c316ac837d8b624b18ba831d712c2928b567d6b304564b58a512e5c9be0b92b2284af4cc0a52d65c9be14a0b358450af699a420cf98b2cd6b3c46443e80d6bd95e99818eb88aa29414ac88956352502b2294ab62cb915e6f98204f2bc68d631362ae5fc928df5b4c38ab989102494ea8bfb0ebe8ab97f1ab6246ac67571495590a133a62d6b2d4d5)
(k 9 14 0x30a61cd78d48aca9a1be495851996bd8b0d7afa5ccb5b3e2fa9d81a5564a50c8ab26aa9a2d42545285f4d53442220a52e57d2924796ad78284b593237d8558c19734e5f4cc9af21ddb0a10a116a43b8e30a374be8624d49995f5af67d3306e95235e18f2fad7b3244454b5e614b88dd6a433ebeb1260816ad497d6bcc2b2ec486a4a926c6142ccd497d6246bd61252cfaae1a35f42fa6157119130adc97231e0d12d43b6479a33046eb5e615990678c16bc2d41bed1982bea52b1aea068afa0baafa3b5432d6b89822fe2b2b5b0a2d6a681266094d3440c13b585564175264c132ab0aae3522ae2b26ab0a2b2a6a6678831c42933354d29750869be4942a4d10688479be18e55da52944c9e2624c6972688ed5257d0ed2d6c89aa17162d6117262cd298d6a525078991312d4aea608624b598e37c2fa16b31c87354ba9821753046f9526eb5e11117f21a4985e90d5ac3046e952d49890598a5644c48344a51b5254c11e2374142ea90d18d13a689aaaca9a17a13a688679822e49f12e26c598494b91a23546095e2fa1664389b15edb98763430e1752b46aa1a24a50b8e638638d51e619534492afebdab6a882a45298e0b50be5582cced2fa639820c11be2d5493542e45ac31d3305998e2ac529da608312b59321892845d4b59669986649910a624166624995d4ed35443416b304b962cdf6141720993b4b3175294d51630d116a5285d4f30c496a2a4579a20a5344df5f4cf02d4b5a926a85d4c737cdd09f0a11a2528b32d4ab15e23c2ac5794a688559430fa23c2bc4f8952ae5d4b512a5c8d66f85d4c495767d335f417108f37d9f16ad48bea922fa584c5b12b585f5492ea0ab97f2ea5993217523c2655721c52b322ae67c528a897533259487624ed305af0c59a2352524a50ca9a55256b53521))
(br 157
(k 9 15 0x1612ecdd0b530e3126f82ed21055d995b4b53b42bab486fcdb9a3664d5ada58d692d45dab26a8b484e8ac9ca2a42d2cf85a8a913a5455723cb31691ba1691b4b10b5564df3445b41d25a8d12f4182908728b50b51cab6ad2588ad8b683945a96d30e6aa4a24a394d15a45fc798494bd1ca678929a2d09020c105abee65d85574a88345431be1823ccc48688c15f449481060a865fc8d2d42fe928df1a264433a62458df723c77866468b6ebf96a6aad2ac95e0b2952a09251a21a3304748c48c39026a8b28b51ca1ca608b48cf1822bcd53440d52cc67a42304354c3830e409aa5a850cbf9aa728c15a52504d8b48ba5a8ad09b39433cb10cf0b4a42394970ab304d537d7d072872b0aab95106f98249417d345251d262425c2798918b33628662457b46b682c6ab91e5fcd1354b518b0c59aaa18df2fe72ad2ac82acc10584c12ccc2aae16130455d85544ed2e4634bf8fd0fd1871be7295955c34437c689821be729870fd0df1d25ab320e92d433c394d162cb91411a21a1185564c1494e30df1a208f34415e2ac59889344e51fac48644d124a1a25fce51ad3325b436a62cc4999794b19a25aab26a834412a2c4551a21b52530437ce51a304797f37c2bc60a4a689872d57d5a41693558917b33261c6886fad2b28345656845fc1b9614d51beb296d3b43042d260a4a31a274768c396a6a83547496a6e82d454aae2bc609a20d126c25c8f37d7d4841871a2bf8c38794d15a589354a0815eb49a22fe5ecdf5642aec28688d51be3045dafe768ab8274d51826f8ab8c13b57d544a5)
(br 92
(k 9 15 0x6a9ca16117b3558d24a608634c10bd96672aae18e19955c395333540f26a99e332494729829c8b58b59a53327282656b1da7883166a8e537c31c62d573b4282bda4aa88544d50af18d2a26a9663a5336141955fcb998d06f936e1b321951aa5a8d124a3957b1252d639465c749becf84346fb1a0d51cab58d118ee186a8e55ed5156c0d14e4748664285851a252929304b50c11a205fdb5312d59a211a284c12d5250ea8850d124a5fc6fb56578b58df34c37cbf8ab8daa86cc86f90a21c40b12142645430cc8d6bf96b2bc14223ccf191224d32d443425cdf0c495e99aa2166197634d1a8616b1e6598c8a865799f16b24a11e65cdf0b53aa68b16609aa042a4a37cd317d18237c0b123c60b162cd2534417f33e929332ccb5837d892ae5acbfa1a0b12bd430df3463a61425a97b49421d6b62cd5395690d52862a26f9390d182d4d5645752a28881c6c8aea5c56b023cd52d416a5681ecb54446a8a53441aa4788337d7d05d5112fa4783466aafa34a5941f575444d106aafa44414abe818cb54448f37c3d288869cbe8c75d4daae2b5817643b4602a91e4998e6a4ed3043c49c82424ca864e4bd0852426a83bcd51ca0ba9aa3956b2ca4c82f6578c69566a9a2157354df059023c87294c715676982d08ab82e260b6a3bd6b08f18f5d414a56488b2a61d7f1112b2ab85d88895930467ad65a818247888a1a638728b51fa6a9da09719e304a11752ae1dc2a25655726d0d1d22ae5d4be831ca511114a5f4639822a8a895a1592a2ab97525c8f37d850a52ea3942ec5797d3720b897d2bc2bcb178cdcb6a6a8bf8a1b0e2b25c56b2d4346be8c78bf9a35f5292ca1592525a9820d1a865fcab049ad65fca183d902579aa689410d095955cd883948f5acba81caab97523d7d01ed97564be87e143142544a519f30e2aed7afa28655d5925cdf5a563)
(k 9 15 0x62d4d544ae9a211e0bd8d61e879142638e3055b1638c8504e9a231611e284c7305510c11a29c94a16208513a529a2868608698cf0e33055d0468bf9432d67198234c6f8699d218237c2662c4da94a929a2b485fd9531a11e5ad9f06fb4a1a2caaf62fe0a5664be9e61366f8bea4ab4ab65a85acc4aba17f2845acbf9669c86f925534ad87881e213a3ca9a688316c893a92aa21e23045ec86b0aae8166304508faae850a4a17d13a2944298d3454d0d11424955b4e4c719d2d610a2346249719e17f114b35745ec32a52b32ad96a0791429c8509820478b32d55d0beaf6a8b0a17d544345395353306d57b4cc6f85fdb52d6624d10d18c72665088d14a35268ccb97f2855d1a24cc854e45ecae88b1a2788928ae92515637cc5b222ba0f268a720d63469296b1be254688688df26642824df7356aeaf66082cd430df27250c286d18df0811a292b6e5ac624b58458a14e434cc49a3495f723c0a523cf31a3336a19de068b121e65ac8b05731234d2507b12e2c4a123c2c49b16b39259b2e1bf1e10a51991e5f770c33c59b6e359635fcb55a4d5081151264609430a537c1162d650c7d24a3456917b4ccd514d17d4e42d6b1b1a2d4ae8c294d14d2fa68a660d54947dc24a68b2ea182d4d55ac0f62948f37d6913c0d55a5252c20b496a6a98b2c2b58be8b513311e509be43814ab495b23c508478d13bc3449b2c4e5)))))
(br 112
(k 9 16 0x1951ca0605af21ccf3421af1be698e51a519e37d5162c32a635bd181342698e567d6b17f1aa1ca354cf15d1bf3946eb4231636acf98b274a29396542d467c8698b5759b2d614edfb0aac8528694a530a4e8b59aa0a13553918906f98e528d53f45ac53894b4a72a9a3124ec8e8a6b161611aa7e8509cad08cf84a96516a5994d09931c312639613749f02d49b56c638638a7534df063ab6534ef61c394c585ad81594a89452761815ac32a69cb5ac6a687295d5940c73f56b0df4ec58cb5a9a54b520d796ac09511ca1c6302395a95949d9723625745753b2a215d1ca684d7ad634ab294d62d890604605bd2d463cd09ca6786f9950df6dc515a156c3954d4a4574544ae86155108f574d50c7176354dd27415d1320d326581705852d42d605898b1e4cf574d514d08f3162c4cf37ce5565910c3807b3448f1c6b194933daf03bd636dc2a494a3a5255b05a8cfad65982d4df33c2d4acac6a28684d30c714e0dbb5e5a8a733c3554d58d3906aa720e92946e8614ca8dd2b4534c28a537c950ad1bea29520d11bead85fc6f9aaa68ac9491d26e93aa8867cd7ad608f2d6698c493b0d327211ec4ad66795a0d899e688678ef5ac999aa13b29a187294a69aa4d8d30d310610e2a42d65a9a62c48f116679be72afa2c615d34cc38638bb58cd50e904d82549b31d0d37ca90d3034c63b162e49f5ac2d6698bb2caae8354b9030e4da9a5296b31cdf3f41aada868a5205f4b33542ca7e93e37d8b23ac383a46fafa5941366fab23163bc37c6dcef6d56b58c08615d6346391e3543f4748d51bcb30d50ae86f23c4a9be679a65a85ad7d2c20b191e0b523cb122c126c68c58de26c11e5fd59276459661165745a9a60cf2cc5c9766a84785396b16a23cd33f42fa4784d8874a42ba479620a527621a23c50ab24d8d32e4df39569)
(br 142
(k 9 17 0x1a20e64e8b51291bc4c96b1ccbd93b2a22d48f3542cc24cc114d175182cf8a6936bf84d9de6382cc304a715a1fd7f0b59661725683b4b58e66091e698598b532a6785b89b0c11ba538624949420a125221cc129c09b6bd8b0182b59422b45f67cc706089931cdd27c4843454d16a18e6e81acb5b161f44585c8d52521724a5a511a37483304df0948638d55347d28677b0e0b51e2375950df06f98237467b660d319ed7b16c480dd27daf62c355495ac34467a523123126f837d8b16b524d50d10d51a2c4a1a1252fe27cc118b2dd291e2a683cc9d2521a5534304cf5445a835585514354679e2acae624a0379522948f02a48714aba9512ccd11a927626a5841be2d5216a437c9986799f2c688b325c888a921a23b4b586793b2a44ecc68b518b10e0df50c599e616a67aea5cb120b719e0ea2d4df91e688b284b89f11e5a9be0f4b1a4a8584cc91a10eba9a292a526086a8a90275a9332624c11891726aa421722b4f161461cb186ab3e2940a934c8706ab32bf89f2cc14a14a355213447899e0ba99967c8f16318b27c33a9a98d29cdf0d52ea59414a478c69752e46a9be494cf06896b18b1b3316a19be5c8b5a9279861c768a52a437c688ed2e492a7602c24a9c133246b1a5d5254a4c16842fe688d510e0a93445a8c105fd753452958c0c12dcd11a60d32c6545af1515fccf4ed5b06f84f8f330433cbfb32a4959087087304136639be549babe82d631626cc72c25b97a3745fc0e63c45c94e1e22e56b0498b531d3327c6798216a5840c599f4a47327c0cf98f4a58d2c24a8bd23c2f4c702958d0b517a948c7284176529592e4cf30525067cc717a09b6645e96a14d16acfad64cc8f13b09b16a638b93bc2d4cf35413610d11e4a8be96b484b90949733124d96a6a8a905281f58b4a4b094e0d620c294b591e14e2dc13e594cf20c29c4f8b51af2fe29c6b3cd8b2e4c137d69)
(br 92
(k 9 16 0x344ca96b21a06aa1a9c95116ab9831a6a8e56441aa394c15cda107297326c21ab9b3e06f8cf16a394a75ccbeb16c28664b51ca1aa197316cc96a394df01be344c12d4a504b9be6a9e618f2fe7285a8478be9a5494e51826882c44b9ca6fa521aa3041766a8b5182b58234b514a0c59822d48f354df03325290a60a4a67ad22d22b66885f55b2d2bf8609b3316eb98f594655592d618e34cb58a7182094b5e688b50949a2bfab6be85f45fc3558f6fd292d6b491e0a52dc2d64794331c6a8c13bc21c26cbe98e3722a2ca92e08f14ed38be83957d6bd2930426c4384d9912fab2826a5949b106c382b44db5e5fd7d4a55b17d0d55943a559050b3e2dc16e7292e94ad26f85e8564d52d417d182564b291e29c7b05b20cd102991e29c11e2b4c120c16526a5648f2d4564b29354347b37c6445a59704194e0b60ad34c6090647b160d516a5d8c897d0568b516cd323daf5accf58c5acbe89f17d1662c637c43862c8692e2cd951732d679ab2c28b28928729be94ab616a2b216ac885a8795f4d533d45195336624be8c383b472afab080dabe9be13ec3aca608494d313e0ed3bcc38494768e55f4c39be27cc1027cc1494cf6843163a4df0b31656bc16a2dcd330e3b50d64416a544928ed312d78cd9e30df1ca305635fd7d61461c11e5985957f1651953b581312d790d64421abf8ef17f76cc3826daf2fe6fafaad87799f0e51aabf85a8d562c2fe688be9a114a594ac9821aa2f45f4cf0b52cabf9a63952530e026d8b5949731218b30eb294a0a52d4588438a51627281ca4db166aafa023cd51e4354c12a23958b564df5a53b)
(k 8 14 0x50d752c654aca2649498e2ca0c792ec285a9baac9aa0a937c21c6049964452462cc098532a7681be638479aa438f306a8a916aa493933d7d5ac1e61ca67ae60e5705a10cb97331c11e3a56367c32ab1973264798644d51ca67b0aac94a09d14527cbb0a182d5691bac5afe3025f43945a822c5a95a4948f5fcb305aafe5b82b2b4a5204e8dabe95911e588b737cd102d45f59f13245966159044ad23758b1325a85fd8b2dcdf1de6a86a9990cabaedaafe6641b96bc86b2ac2ac66243047798b1beb681aa4e8d118b2d460ab26257b10d1c6354354df61c1653052530e0b5182634c5a4a09b62cdf09b61cd55a40ef14e929873042746088b073116779aa15104796a395690ca96e54afe2d216a3047296e779a216a05a91e38d69304ca99e05a91e688624ac91e62cc106249b62cd537d7d2953b))))))))))
(vacT 158))))
(vacT 115)))
(vacT 133))),
(brp 145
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
(up (br 162
(br 98
(br 180
(k 9 13 0xb502c56b65cbba1e2f29382bc7088f5ac6fa8e065cb1ad6579c232eb8a9e0409712bc7b0b8a9e4b8bb8578b51ec4ecbb8da0ea5dc9732429e5ac36a625885dd3b0792aca51f41f4ca94712728e4fd590af16a7993b29e4887d0af1a636afa17634c37cc1b5a5953f29e4d82ee778c197165ca78fa5799207d49c53c50d3f26c4d89311e4ecc1ab2488f62e22ac970a79e64ec53d7114727eac8da579aa16b4fc4f83c93f2ac29e3c8a79162d65dc4da7e5d84d8b537c08111eb5a6211e20c7b13f2cc51c62cce98556449c5ad4729ebe8da579c2ae819743db95acbc94f0bbaca0df5f53b053ca537ca7897215cd14729ec28a7abaca8494a795e12e5c82dc975dc28e4fcb729e4dae26484b837d3b5f44fc4fd5d0df2baa386984795e26d4f5c4b13f42b29f90f04d9aa2942d6a784da7e27ce12ec136a78aca7e5585289b37cdd1af2ea2942d65e4a51c2778c5862dc135a5c56b2faa78c1818b2bd632c427ce15acaca7e05acbd962162dd9522eeaeaf21de0e12bd6b1beb9815ecfad65ed4f51d4d)
(br 135
(k 9 16 0x17755cb19611616b4ed1810bb85aaae768bc857ac2649662ee52b2a14a60c0f2528dd6e427e5d83095d13a579c21c230a1521e4ba8af604122708ed524a515d15e2ba374e14c5955ac4c4cb8b0aee2626556b30216e16e204359320d6768af0559951e4a55d44c46e8af05a93f1ba70b1a1324b89c94a5b94f16155c2dc57ad6bb86f8ed29e2bc29e3c94aba82dcc905d92238457b4a05b9924d89925d7975c4c46e8cb97729e3b8374bab2e5dcb18b5a9eca8598af11653c47b56c1aca1795dcb983f5791beb18c79771721752c65b82d44b96ebb84b8694fd13a59b1ecaab604d966ca8b955c2dc65c64cb999b5dc77060da52dc64cab992caaba94853cab9fa0b18f25c9da0b72e453caf5dc1dabb98f13a5941365cd775743b45b89d09d2e5572cc2bc27416a4f8b194f25ced2e45dca78b589f16a53cb91c23ba7e17319550c6556b5741a76955d31e53cb59fa98814f1be264c965420ced26cdd5c40ca0c294a56db91e577060cbc9222885ddb91e430aa78a7a7252bae1775841e57909115216e3c936165604a53b42bc584bc8ee0bb2c65285d9c20c257b8230229e988dd6556b53456cb185d87095eb58df0489623854f0af15615d2c455d855c41932ea4db2e5dc64d630b955d2905b9361832eea795ea692e0af136b882bce11794ec2bc5ca52ad864d5b14f2bab88b88e15ad310b1b8234e67d4f1852ba3025e5c15dd4d1b4384558ed0df0bb9221e44e9c2b58b295b1be58d3b05d5c160430aa7a62a694a09115e49d5d28615d65c9397756c29a5c48b05e476a7632a94936295991a624a3b4b907695d4ec2c4b914a5ddbb14d5d5572cc29a4ec274cbae24d85ccb59160cbad63b8f22e24e9760a91227689d94d574b33757d)
(k 9 18 0x15b0ae9a6ab8a68b59a62ad4716b63c1275acd31164f8ad96b2e22d6a395e1612cc5356b14d252bc95d0acaee3ba7e12e12e5d81ec4b93a2d4b71250b55acaf04dab6614528614614b92cd9f0ef99767c25ccf8708a5116cc839929172ba8d36bc9f15b1ba0654a51724f8b720c5e5712f2e48b8b3e14a56c6eb322b6ba875c9758c9b6bc374172cf936cb8ad85892e0e65291e6f85285c97677aae05a8ed5dcaeab615709d66478ab2c28ae9770cf9935dcaf0ab9934ec5797734d7951c4c4494b595d2ccc78b588f16b2e2262aeb2e63c9f2b616b32edf9af2bd271832e23026e8cf8b296b60d31171171375af0b597160d8505e4c095e34d6b06bccf95e2ec3ccca9a6b5a62374534cc8c198f2f6578988bd92e69ab6ef84d87098356c9898517131660c6059f098b525e4b89811c2d3a9aae86e9a92f20ab17125d7518f31665caf18d58d3150c6ecb5826cbb55d7753d7d0a512e2ac13a5296e2d61cc5a9252bc26c4a4b8b2e07367c2758b136d7826cca971172d78cfb2e6f8274a50a507692e5c97677aae04b8b771ccb9be1c73ae6f9365dc2dc4f9de29a1ccb887996b16e5a83d855b262dd3307332e5f4df2bd4716b0b3262ef8b5957326cb82b2b5bbec78ac8709716bcaf49d73)))
(br 105
(k 9 14 0x19f2bd6b53c2bc6a8b551c2644d4fd035a9e0991ac41a8e579721a753c34e588b527c132564871c21325c91e17d19c4784c8ad1c2b595e9383855716e2bca7822cb486f53c12a7e84a9692449f05a56b24a37daf04a8d55a4d5a9e57853d6914f1dcbb1b54d0df32e23c0ad1acdf11ea782b66f9fa35419221c588990872ca5f55b37d570d390e2ca5049906489955cbeaee26a3541dcb11926fafa274569be23c4ca82c285c4df1aab4a9e5c8579692ee33ead8ab95b2d2a7a4e4b810d11eb497767c64cbb96963d6b0df95e16a2745ac8f67d5b05ac479326a84796b13a5a8ed51c49cc581323559149c494b967c0de7084c85a9c2ca84959f49c9f55c2ca768cb88f31e24e5dcb712731ec9ab60ac971494b90d549d5743cb3053c4396b11e36afa5742e633eb597751c6145757d2ee17d32ac59770915359153cad02e258a82b197d00ee459c2264b15ac29ab5aee2e62b66f97705a49f070ad25f4af2c42bcb75ad470ad0ad169254b11350b15f4b953cfd015b21cb523d272ee0912b447a9e76a6216b2f2ac8b29592ee1792c54d6442d67094d5a438263cb49795ac27cb4b1631e64caf0598b75acb95042bc2042cd5d0ee2e22b4b943c0fa2e45dc775e463463d6529aa7b222f253c5dcb5985316aead26a8b594103a95a5b8cd9413222d6a796201624a96670812a358b8906588b899257ad61625bad21660b490e5e4bbad653cb19622ee5b8ee16b2cab88d69651712cab49be1655e45956b09753c992e4fd077021d6b49d413b53f)
(br 106
(br 87
(k 9 17 0x16b49cb285e5632ca53c52aee19543c9394f56c2d4c8a7e1796f424451cb55a456cb88939472ee08121cbba9eb492e2763cc5242c96a0f35acbc8a496a7894a1472d41ad2923eb7243aee49ca38939e6b58b59714942e23cca3ad25dc5d4b5ab6a78dabe8a396b099ac2545271472945ccb0963161272a796b61416ab28bc933073d75644bea9e4b8b583ea9e4cca55dc524a38938a896143d6b05f47d24c2d4de97d51c32acf8ddaee87af216514726ab09396445ad7d53d5b16b06ed4f6445e47916ab2856cb1af29482ed915c53f2b458cb08bb96329e5aca11922c65c412e508b311eac96a2d64942b25857738230a65c5ac52aeecaa1e0b34cc2cd6b49c0f62dd331955ad475cc2e2a78b8a4ac885986f1492a25c56b15b53c56d255f49d14729e2e65f4799275dc1935f4c8a8e1275dca1a1e5986454f2c616b2fa8794f28ee085ad0f28e53c5dca79472b41615dcb5a1e53ca38faca85ad952fa93ab628e2eeb885b8b50bd90a2d4a79923d8b58a394f5f465cbb9475642c5711b569062cc199328eb8858cc1b2650d592cac88b59832ca5dce3b3616b306ac97116b3063ead29faba1bb326598b71692d61793223ca4a778cf864cae88f644992d208f1e5330b48ca9692e2b58fa2d29996ea38bc8614bcb82b58b58b766c5c4ae9476444cc322c198b57462cbcad6b4a7e2d62944993516b1264a89b53d4d)
(k 9 14 0xa785c85a4a18ee26d3f16917727ea19de0b9052a7e14a275771dc7b43c29e5296923cb516932212e2ba3caee14a29a5c4aeb22ab856b1e2ca09b122aeb229f81deab94718b4fc9b09727e9384d88f2949d0b491e15726c970770ef1912f25247724415cba96926d3f0564772d255822cab9de43d3b294b52dc0caab6c89692faba8384adaf65ac9d17d1792ea2e25e4bab2a2e59155c574be96b2d29384d8708b90c2b224daae5a455cb5a4ec78ae8a502956b53416e4d8e15756913a1b22d455cc198b2e271d5d6453f0b89592d41515342ee5ccdd0bba9a4ed7d5649d03b88f564b52d2528ac97d2e50f2cc0b95dd7114a594594b89ba1652944da9a1272543849395a03caaebb9721ba5347715705346310e4ba864dafa0dd2945dcb917b19750cb58ee29a5c49b5a42e2594ad29a1c758cc1927574374ae8c78b90b93257129aa785c5432d62d6ae8c198b18b5ad4d5a53f1af16b2cac5b5eab98f05cb5eb9827eaeb4e5d44ead614aab8ab92e2ddaf5dc5dd971572b22fa5c8534ac9692ca4394a5994f14f02958b5dd930a794a264708b4a9e52ac25c47093a5359f2ba2ca16137595372534ad5ac0ad6bc3759731eb5a860f230aa88bb81b44095a264e11845ac5ad852e25dd2709910e24c53c972e55717c2d64ed9716b4fc5cc13a5356b0ecc982953f2ea55aee2861af30a534bb9975d56b53c7743cbb))
(br 100
(br 87
(k 8 14 0x172be8b70b50598c26542ea585412d65f4b916aa38bea9e15b16630a4e5685a8be95d049d5b29ebe92e2949d4941695aca18be2cc1ac59b5e2d62f8f664c5baee0f622c2d2b58be28659b2e0b887d1424b8a56541be5ac4cae65f4b90b58fa37d6951c276b48ad8831691322f96e1661355e55b1255a5930a12b6294418b35ad270bbac214ab195d0b8b22306a0a4e59417137dad179594b9171282294b28292645af5c47d5a53f17108b1762756b03dae2a18ca8a192622cad04e8f60e11eca19265c815b1ec9d2b427e5dd711772b6c884eafa5c82857114a385691ac37c5f47b0ca9be50c9d26d4f3f42b2ad9612ba5a40f62dd692e23262dc2cc5b96a5a5790b9ac214a2ccd596964d41193197654b2aba14a5cc264b4ab66fa8e2d25dd4f058cbbaf257565060cdf2bac8969564a7862d7930a60c31ebc8308b29e62c58364d414fd0d)
(k 9 15 0x1472ae2829f95b24a5c8e127426a528cf81ec56a6a3c93f13a5c96a2e22144fc4293615a10d4fc8b3c427655c43439a4e3c82643a8a513686a7e0b93b4aea1e5a96615b20c16920c7d2e41411d43ea7e4d84d81cc5c89b5042c25c89b1ed3f04f8be24a3b43bd8326c12a27c5f2663bcb925c9d09f8ee0f61952ee4b9de0ad8ea4b93143c5053f26cb52dc14f2d44e97222c2945a49f8ab95b274b920c1064b82f93a5b86e8a50568771022a8a52a21691d452a7e4b8b195b097654ad16e295572d215a1dcb89694fca791617d3744a49713f2dc3069f94f1dc5284a4a78a494f14f62d8525c29e55ca387e03ba9e51c632b4dd14aca817118cc192925d852b62825c53f2e49d0b88b8ae65a49f9fa185504b297126a4a45cc832b4851752ae4fc0ab8c64a497614ad93f274b526cdf0be9ba3065c49dad2274d58b583d9772ae31971132ba8a09714fc58c9f89f96e53c29e63d0f2ee4fd430dd09492e375d724eab9361310da53c92afa0b2aee4b963087aa24289d3f453cab80fca7ae255c2ae2f932bb8b307914f545311772c25053f3b418527d572d21bb2d6b4a9e2d25aca0a7e8697213a19515410250853c571064d90a15d2825ac5f13e10f1ec32a5f50f29eb58ee20c9d3745a9c21690dd43d6b0b29413f44fca7a1a4c8b588513a087b6a614b99695acfd14129e869c22ee50cb193f12555d3b294bb))
(k 9 15 0x13f0c1a7ea085c4c293a27e568b5025c8696a15aa08ea9a827e58c4fc9d3f54120453453449d413f45a9324d8534ac8594fd13a565912649a9221575341915e53f1572ee1856453f53419d16460c9b4fc93a827e855cad2ee49c5a8a3a829a94a0429592644c4a6a6a48829aac94f0de2dc9f9322049b05595a2827e85a4b196b24a4d54f2ae4fd4d294bb06e4409be53d6528209703aaea5c53114aa0837d733f45a837c59ae686a6a5c80e117c9f65413a5d56b17555c2d655ca89c20e15ac9f63d271950a9122384594a564453470b165dca5102b48ca84e97549cb4ad62ea594e12d6308a50ed5f4b59c25d452b2a1351c2b08baad6938534a51c2b4b763722047094d2e22ca5dc7094d2e2c8aae19513549c3f13a24e2ca534b8b22ab9690a6b22654b4a864d860ccc9ab2eeb08938b494aba8ba9912ee2ea58cbbafad396b1dd4f022c872b45649d94d2ca14f5ac77294b88998b88b5a9ea88ab8a48cb8ee1a441ad6459c22c42a4508508b53842ea2f8ba94f49c65c5ad4f5a453c77294570a52e21c23b4791570528e12e22fad6459021772b25cc7b2862b2534b88ac971655570ac94d294b88408a114f32e3b8833856b2750f0610a797714f694d7ad63b85745c4a6a9e14a5c4a68409c2b5b76040ae25658b50d690b8b8a2ca7094d16929e594a564460c14a5d58307758da70645831dd93069cc190e938c59852941dc50869185274e15ad414fcdd)))))
(br 152
(br 110
(k 6 9 0xdf5a57d0a92ba52aa2488b48ba8fa549762458b2665d4b49822d23645a8b18d916a629361352ba5d8b48b55f47753c0c5564b48b556476941222c5aba5953f)
(br 126
(k 8 14 0x31257a8e58c2bd5b2d416a51caf5acae82d2c494a0bd5ad750b896aaea7e11a1a429aba93550c5c4c194d17ab5a9e16b5d4ae89f9471752e571030ea7933294ae9e2a682d4d3aba2c60b55dd5d5242eeaea9a17f17f16e3baba9fa5232669d3b574a18ae8ed2d6a482f458abaa682bd6951c29a4d8b897214a2f44d8b10a69164795ea7afa628e114d0a68a5634ada9e51c09b4ed7d0995c4b915d2ea53458d871635f52937c0a794a718264a78b59632eca50a794a629e2a6855828eba94a5b858c58cb4aea5297aa08ae81e25db0ea7a6a6c816e2fa55ababb85b97d0b7524a88bea9a16a5f54158c0b5574baa522e41c22e4951632ea5a8a698abeab61625045c94d5ac1da384b50b59622d62d25d48f2d4e302d6469823149f15a264f104a8b12eabe8baae22e2545352e54f0e12e60e3172588cc97d3856951c5a453d71141252ba82d4559c23b40daad62dce32d54106144695ad08b74a55d4fcd3)
(k 9 14 0x16b2ba87814ab19820af5acb1a721822455d53c1b2a785485754f43d7d26655804dafe5dda52fa6855d2452904e58d2bc5acb198157418d0de57ad6252244d0abac382bc5d469d8157499a1ebb9470ab15d17d2d68795e2c65d45acaf2f430e9c93317531a13645ac652a9e7886356317d4e4a885e86354f0e34fcc118d095245510b92ee9caca09b1a6a7816a165102568952454f34c629560b50c5ab26092271aba7685a8a6b0e31669c3720c56e54d75d7d075cad17ab89a763469cb55f5750bd18b17f2e4a6b0e6c831a5d54d5f45a8342c68b55f4c397a78a9e18a0b50b55c58b0f1316bf8d08315a91434ed8b05fc913145a9e2c386282b462b1a6082bc4798a488156dd9872c45e8c92225aafaa7aba1da0698df19256afa0c595a2f4ab0d92e58753d510b8959364282c68bd5d4a88574316a785aab6568bd5d4bb86cac67183158d1512c65e9e21752ba5a8ba9512ba11e48853c634ad94f23c872d4d302d55b2c67895d2a2648ae8548f12ba2d54f3157d49d35)))
(br 112
(k 9 18 0x1690be8de5983e85a49f8f64896a04489b166d28a14fcadaa217303588f5f44d98a614da8a12bd691ec59415ebb82ecad142d6ad62be142b5b4218a7342d2bfb6a0a15a5855653f09d05a45a95e5f447ad6bf84e8acafeab8da9770a115922da157c2d659456458ad257c8b16a9f9669c816a4e49dabe598598b556c3062beb19774445e4af97f5653f4a40af99927e4e96615f2fa2be0fa4e845ac64fc913545f42be4fc773545596a5daba15f2665982ad4f085049cc393f2b44d9222be53c61cafa7e4e9aaae976a882ed6902d4bb2755d504dd0282a894a5d85f421e5dc6f0578de37d7d1e41bc6d43d8b35f41a96955f1575f5592455d0ae9260b9aba6148d564574558a785749105291e3691657815e2946d23cdf0ab94f2eec285cda12fe166d4aba29e55cbba924eafa9c98a34c244b1850ab206114f1bc2d2b19590d2afaa7916368a485f45fcacb6a23c6d574910a516b29ebe96905fd6b29e574beb4a5a49106f07d294792ec162489a60a7b42ae9850af0ab95f5742eeb9a66598bd2342b2614b32842922f54f05d8fa14f55c2c50f22c55ca78deaeafa4ea726aa9a0b28b54fc2be5742eeabafa5a96669832aa7afa14a55822459b2a5943169f97d2d4d317a0dd274b2992a0856ca68b18a69775755f05a95d2cca494d55c63d3f34c15eae84297f16a58cabab62ba16aab9661872fe58c26d77594594b095f33e0af97f11a284af2145aabac2a7e64a527e83555d17916519217f2ecd51651aaafaba9f943053cbb2944a862d4f1a62f4fd04a9a609313f1692faa78de5d9aaaea9a1952caa78b289f8b3254d308507d294bd16b1be2bc2ca5d8bd53c34c14a34d952caa7ac60b33245ea7e7e84a885176aea822ba18b53cb994129429e428a559431a5984fcad16617f29e9f972b282cc750b92158534c08b294294b5883214bb2f414f5a4374b4b0e5d8d315709b0ee644b4a7e30e5a54f244d55450d)
(br 147
(br 146
(k 9 13 0x1712d21aaac85c82d569354af0b905c49d614b49aaa8810d5cd8f5acbf82bdaf17f61d5b17f32e05c982b8afa0479a6354870c11aab8b22ab8c49712ba048abaad8c15f43046ab22a7a6a1735444346a85c8d55cd5b17705db3230469afa545571a71512ea2f50d1da30a17a6294f5f4d0a1a2f457859afa2f4b71762cc57aba18d32aad991544d55ac34c628a797a10d5a417f61c69ad2d08bbafa6a8699daaf85f4c50b497f2e616a5a55f43457d7d34c1722d4d318315d57cc138c2fac185d8b52e633e53cbeb066548714f3cc684be869ad256d5f355594e40cc98a0bb67cc11a6bea72182b88665710cf98234d7d0b891e6aad2057a6ac397d0b71aa6643125a8d3182bead2ad84e95b0be97b2b6598d323c65caf0608bd1aabe8c957d5d0cb97b0d31665ec8f2b6cf89c8d91825f41852d57d5a57f06c8c12d2d095b0c1614614ad9ab5f55f5653b09d0599c60b49732d6a897a5c9b20af93a5996934d41)
(br 154
(k 9 13 0xd6b595b61c56c64c2f56b61cbb8be2c6574ad8ae95b5ad97051d33282b084593354438d952f25c45b8e30bab2218d2ead1afa4796aadb5e57855cb59820c11752d59156c0872d4d31aa2ba5ad7d282598324790ac96a608575570875acbb05a90e1f42b45f16b2b6479a64fb3e1632b2a085c8af14115eb1815e15e59ae6585935ad5103cd735454705dc631e6c886e8a55f55763c2dc5985d8fe2ba0ed2d66995d6448f0ab93b2ec71861cb5116116529660b594a3745f1fc5ac5a8bc96b2ccae91e2762b6698122608d32d4b327d9f02f55b1822ea2f49d98a5785785791613e22c2f4af2d4b308f1662bcd31ac1c63988b1572b2598bb0bb1fc22cb595d0bca7632a2f26548b56cb595d34c2b6564ab916574b323c2ea55caeafa32a4ed91059ab65758727dbb5fc1766a8c507e869ae2d38beaae4b85c8579e218a12217123cc516a698b888717f2bce35f416a2e2569a61575c45c4af38d913041975c45e811ed1afab59870bd5fcaf0ba96b21c152c695d16ab8823da70c697568d6b1713766557f5f46ecd3b0e69ab60b0b222a2be98721c544ae96115726cbd3754f)
(k 9 14 0x1aa5a81bac597d2ec548b95441a638d3f14a043a9ebe9baa080f25d8b52e42924fcbb354718634548b521cd34e413a23c6082d539244d319206858b6555f0b12d421c48aa24e97609f95f2ec9d504dd18a09d122af8bb8af9ba2cc2842cc792d4b485a49714f374916545f4374adb2a1662dd595440af13f1f5a15ac2d22cd7d342d48478af0b30892c4d0ad61620b3524c8b42afb2a15e2ae438f30cf8af614bf9662be5f5770508b337a578bf8af97f2ccd35a430658cbfb22306afa7eaca726aaba0af96214a2cc4b95d2f57d02c258d7d274dd17a013f25cb71d56114a0dead62d6c995e78aea09d6545a4b189d2957d325413f402bc891665a8428b52c55904496a769a62ba16e29e4fcb517510e6986453f10e2f4bb5ac2d411e5a8b31726985a452a9e2d4af57c169574af04496a2c59513f29e2bc4fca7b0614f2d59521c654ae8bfafa9d82b6a78bf8b491e5a95e12e2c45a8b334d5f564d51811225645c8c29b229408714ab59766e8c685996915e2d25d90a09926cd90ac95f6342ed7d244d55450d)))
(br 157
(br 92
(k 8 12 0x5dd874fcafa721570c10c916ad8a7eb282c623ca53b4c516abe818a529be09f88f2fa4098a76aca9c9fa0c92d43544c8ed544a08c28b515f15b5642d5852fa6a832a5aab26ca728680ad305612b25f54f0608c3ab6a7aa258c1a65989f17161c182be89f0608be5d89b53c2cced09b37d574d40ed17abc8305ad33ebe96517f18256cbeab2af8304ac99f5f42f4fd0234c119f3125aafa1925c461d7d187376b29faa7ad206489d27c0bec395908711e69abe598be817cbb13e37c2d27e9b2c384e57d274a516909ab3ebe85988f3b4c155d25)
(br 72
(k 9 14 0xc530e57cbeb322a414a6a8be98a4082cc5898a18a18a768b5594fd0468b28b534c1612be59afa629da09f90243d5b2d2ca96e165694c88adb2a76857afa27eac9aaae829e478ae86f14a564f131413f2dc55d595742f660cbeab22954f0c897d18aae9da6aa9a05998a5b8c11491bebe85942d581087966ca9a60ee654c557413f61cb7355290990a6b0e5b814f574ed14aa69ba076b2a5f4b515d15d2d5292a22caa69a60564be8af2ec5ba9aae815e2dd5b0af9da295776545e4574528ed6454d15f5f5390af0594aeb0e9f8c3a9e5daa26aa1a17d574b18b08bd9770ef5f42bc6fb0eaea8e1820c16455b2b205da9abd869d770f1624bcb0e0305613145a82ed61375bd14d1bad4afaae82ecdd2b6a8a9e15d027d296ec6facac38ae951026dbd2ee5d9aa37c1be574b71622d423cb334c60b221820d323c77aba0c123c2a26e94d1825da9e0c12ba628d337d7d55d3514f0ed0c15f4b295957c162be86a97d535690b72fa05dcc12c46aafa08d162608bead2acabe15914d2ecd517d2b66981aa2c57d56c0d511e578b15f54d3142fa5a4b10e3234c153d5d0a68a693561cb496e0b34a45349d3142d22f811647afe5b9aa16922416eae96953411e9a8b4962599a60b716658815d1bd59684589772fa4e82cd5d1355fd290b738cc155d25)
(br 82
(k 8 13 0x1634fca7855aca6c85a4b1afa649fa0b55a44e8b4afa6e830454afa87957314718204a48f22d4d5011e578df15729e76afa629fa1692fe5d85a4aca9e6282f2a78c2aae62afa38c2ae15e2ed4f22c769aaa6a7206254f2aea89762d40acb2a2bebe96a9c9aa27e64a1a2fa1fa5ed4f016ac8af2ada7258c045afe5da9e37d574d42fa38c6c8c8aca0e33046cab2c082ae53cfd31417a53460999364ab011e35afe50c558b73042f4d938c5f4cc8d9355690d909d0c527d9f0c51b23557f05fcc523cdf0719823146c8be9693555f067d5f5f45f46cab25a54f4e525)
(k 9 15 0x9f96a26a504928813642d4dd2f42d23d8dd3144d42beae8205392a42faa6823d574949d13543c47aba4fcb48769592529c96a6289f817d22d5d08f2ba92aae4e855d392d25a9aa21a4d427e5fc6f13e1572d2379812ba2d23bb0e5a99213226a5e8614b4ab22ae5fcaf91e15d5653f354d92cc494628ae9aa21a35418a9f90f1ec434b4855cef27e6a9125a887886a7e0ef55c87861d0d4fdd705655d21a5053f60cd92dc2f417f2d2408de27cb327e2ba4d4575250815a48681bc1e45f2d2545572be5993f32414f4d4f1195434d909caba4944d4574ab9695354f0b497f5653f3542baa795f0ae95127e869351843b8322b0aaebf969374bb12526a1292fa3745953f3f42c65752927e5a9693240f62757d2c20beaae61c4d57f1b49fa52629be0ae8564b52ba5454f4d42fab495918b2fa65c5648f5745655f49417d26a4796a6f9822ba16aa789494114f4d46149a8ae9065889f88f1665a9fa2fe11ea785b97f1625645aa7e8681665aab22d22c54f494d30b52ca08d2fe5a85758117f1f56503dabacaa520c39fa2b54f016a469e2a38ada9eae9634d492807b28659abe53d5d0c2a829fa1a648bf9950ca97d4a4588378574aca9ebea9a9c81b4564b55742faa7a729a8af94f2b60a6847982bea9e1591626097757d5d14f0a78b7234588812ad69494c50a68948da09aa8e5993f2d464c5b95943d5d2a20aca9ea686455b17d574af8ae94f564bd8da2fa2b211a6547d17d16e61c8b5750f1792ca564ae8b715f2cc5753f2d53905f48114f5655d17d053d7d564b549569354af))))
(br 167
(br 82
(k 9 17 0x26a08b10a2d52526a5e82d52526a6484e8c50a6a4a4d4c111613f2e4648ee26a0a8a4a4e85047513a869353242724d4b905a5391d44e84ea9abe98a4d9be05e89ca9a9a8a685344bad2545431431f42faa691e929c60a09fa7881ad4126a8699224a0878915349a916494b4811a3686e46d67d7f11a25d4d1fa9c85a48d12e92afa4780bd4e49d5f4116a69353c46b3140da22c2faa68d69c85f5692ca4d411e9ca1a5a9aa5780afa1a9c82fab4ab2595251632669a96a6a82d22f95214d2a259462d69494d92f45d40e35f5632b29a8478d91de2a2468be9722ca53569494c109d0c2822d85292d2822d852d26a8548baa925e4c2afaa6a724d436457d390c15a525314ab0929692fa4349aaa23c4116a690d0790da5c85fc8b0da56a7224a4d42827ea1a648504f1055b16928534bb9e22e4a0a6a31a2fe22425569534d53640489aab2aa22742ad4106c9569a85ada114d0975444e8a09513f58b434dd0b296314c3557f1412a22f40d917d631e25d54d2be10d2f43c54d5a417d2a2b4a1a16a6a90ea182656524a4d4a68534b1b22cf8316b4a1a1725a4a69953548755c9b0788ab61c9281ed3532429a2ad352d21569298a778a68a69fa12513a5594d2d20d5a9a459e212530a9c94926a0974e4b49635357d314868b28c8a6a26abe89f9a12a2869ba13a3c4be90d32459424a4d4a8a860ad2d29c9515ac870d39694e4a496557c12e5a95115124a878d92ac34e6c8f12ea0890de5a4328f615a244b48d95fd39534d51dcbb)
(br 87
(k 9 13 0x2ac8d4d4b509cafa2fab89625344e4ae97a9282d53908d0b51f45c455972bea6a719822ea5941367e8ad1721fa2d4f10c11e61e6ad97761d3515d12e06f92ebaafa5441653f430e2f4fd5a4972e5250c38b55a44fc49426cb55a541026cfd16aada6a8699211e5c479838d5b2d4a6816ab48b8a7e53447a820df25c21c5fcb5ae2ad94d4d4fd0324df1e65345f16a0c929a6f81b4b1192bf8d60b54d4a691e868a895d0975a426a2d2648bf962868b593538cbeab61695754d494d30be9692a41852345e83484886d2c406d67c9b06d23c8d5f54d4e45dca687891609116a788558b891e6084886d091534bb81a5bd3055d05ab0a0daa68a68b915660a72bea6a08f25c609690bbaba2746095617711e1925645e88f29ab492e008f2355d5a55926a55982c58136b894d17ab481f4c113a0c1122a691eae823c970b126a60a72bea4a6282faaca721592442ba6ad594e50d16b2fe6ac15d17a3596a998435592d69ca4a21a0915449ca6a376306bf8f3574524244788b54d433e9a95d4e47b56c2b69a86453921e16a43c26a5a95f21e47b0ae78be85a50d4e44e5256ec17d57ccaa721592a2868af8afab292ad2a192e2e23069c8c297f0b2ad2a8a1a9f81e569352654234931a932abeb2260dd5142c597d21aac9471a11a961c6a4d0afa9a922ae82b2ae922788b59352b204587d2f56b1263229a9597441b50d0ad0692f45a448823d75122bd84896958c7b05ecc1aba2f6b488f6ec971632d608f314910b596334ae88ae9a526ade8fa5646d5f539534d5)
(k 8 12 0x16a4fcc95041766a8df0305995f45a98a9caea3f419234a614b59a6b48698ac9b227e6aaa21b234c2ec097655695645a423cd357cd54e50d2f662d512c655cbe8469a6315951632ac5ea720d9544998ca97d2e234d570870fd34c559bec386c959017d4361d330872e217117cd355d770ab2e21d41dab89421be1fa3b58554423c4685598f2a25d4df0ab38d911572a211a151234ab1564789f08f1f47563c3142b43e8eaba8f35f4c10971b20752a221c9b37c17c10ebe8b18beaae3691e07eaea4388f0ab8fa2ea314df5c49734d5b4d45044f89b0b513a272544df0648bd5d42ed515a47b0d91594e42723c9562e29cabe5f4439366f8ba9392ae5f4d356c1571bea8b0e09d1b22f551504565331351835645ea72c28468649fa1592e26a8c94344e45aafa2f56925c5f42e2468b89fa0975c57d4d42662442c82c92e558478b295f18a3589727ced30525)))
(k 9 14 0x16a5f55f2820590ab2be548bd0af9572ec6f9029c9415941915953f052afa14a4fd654e4fd0b4a721be50cb5a822a21be6153955c31aa08769414e53f434195156be96a3b4ad821c4796a0bb5cced04688723c20cb70b888761421d5b26cdf55ca0a6a05ab2237d572822725446080bb3546d4e457d415d40c121cb8aae9a9da15f09d182a88afa727685d5570c12feb494115f332615395f5251411572c64fcb51753024e825d852ee5a45442ea428b52ee9cabe05a90ac28b4aea5953f34c2d62ed3909c8ee27251c8f050b0a5d53f2d4d505588d26a5a82be46aa24d4df0a8abe929b28685a9770b52cc60caf9914fc2c666cafa7e94969050c972fe25259a1e2ee5fc5f4daad2af80bec1b22614644b49295fd3f4e437a57c3c57b57461457c5f57313f6143e93a2c44dafa3eb6a48afeae9334e4234c085fd5f244af97b5749998215f1164f97b2455d3c4b484a4b49852fa3689f97d17d18d2d2bfabeaea7262a9a0bead2a18544c915b29a6982fa2fe48a9aae9510bb983574bea726aa1e1910d516ab4aba544a083152917d6b45dcb4aba9c84a471cbf8933555d0468cf89335469aba4e82babd98a60a9aafa4a0b54e416ab9aba9a8b49510b108d2d53929a0df71c2d57f4fc1692d5430bfb46575690bfb2aad96a15b2d5254e414d2455d16aa385e4b505949116ac882fad2aea7e6a89f8f12d216950458d3f19751cb53250d2bd59))))))))
(vacT 116))))))
(vacT 115)))
(vacT 133))),
(brp 145
(vacF 145)
(brp 133
(brp 155
(vacF 155)
(brp 115
(vacF 115)
(brp 175
(brp 99
(up (br 166
(br 122
(br 105
(k 7 13 0x35e35e608a90ca9db33ebc8b48a92524e5af1632fa8f92a32a2d22a59f05698667cc5a824a567015d1f4795fcb31733166451f35539059a4a27cd909711e2bc4f98a01e57f574d50d54e417f36494862d5d4e4d51e66186aa4a5082d64a9aa19621cab01e4ed23c6293e11f2fe0795fc47aba5ad1d24a50982ac86bd9f0c1047982448a930c688768c30bd32c2bcb1afe8782249497a1391fa61925284494768d12cc67ca955d3d)
(br 135
(k 9 16 0x17504a94a2f2674e0985564b5aa21592855d0a895d33e5e40bc92acaafe61b6e166315c75d45e4aeb0e3c8564c32853906caea5449297b3021756855d09caea1794e4c167cbb84783e9421822b46f2bc2a2ca99f1df33e5fd87092b425645fced71dc338c18661cc0aa25d4ae96b1c505eb2ad096b0ce94aaca721795d44e56d0a56554105adc561cd596302a4fd0f2d08978a92925296b654c08b59792baacbbe14130aba95d2d6175294b5b2a1a12d6ba9395b4c084e59d286186bcab2e19e20fd06caea4e59f2c6a082c5692a2928186409b2374708272408b130c5452504e4b490a2ce50cfd61c64575504a571438630c704bfa66ba850ccf14330e59d6967c5742fe9cb0e5a59504798618968ccf9871b2a0ac6d089c96718332259ca8b2a30e5d45d4c3ad2cf858941292b1ad60d525427c7896206ca4a30cb5aa23c4a508f14a5ac4cc92ad2634ba98211f3545ac9994a26660a72ac8ae835462aea3221e4c14e4ed6d430e9c82c4c319f32aa0aea1c2a881631e59506a966bd9863029992503f46c9864cd7530e186b1902d0847cd931258c31258d955449c8ba939065519282ba981047a5e4f539684c30ca963545250bab2a5dd3329417530ecf90e1625d56303599e59c47986b58548a0af25240f26a83297f0f2978c88794f5393b5a70ad0ba96311e54460b4e13623c60afe618768254a49822a4c34f430461d5d4957d)
(k 9 15 0x2a254861d47624b4aea18b545670544c69755fcb4982ac8186a4959634ba86897530e58c28468967304c5ad20c11a2ac8214ed2a5514f40951514bca5364588e31393b409536466ad214a5d5390ca94a335510b39630cf204d9684769562920a5544ae8544a558cd92d26e86c8b1ad23f431658d2f19530a335c516317962d6b5440b99c2364a534297a7250a822b214a186345630a55d4d50c3304152a883459b356c4854af25a57521c35a17f11e2bd7b294d518536a68cc15645d4c89691692b2718c32c435e159354c319f2b268ad29ea8e346322615af1511c6bc9431870c115ecf8b495d644ba8a09c658858ca8854579316bd939354658c15641392f45891e1022c4d50345632dab49492b260a7a0949aa4d8a1334ef04d9aa2520ea9c9512ac548304b19870c49912f2654ba91ea8a725285cd753163040ad11e5f5af4a5632a20ba91e5286cb421aa305594e4c31750c285eb2a52aa2342b1a82979e20b1304182e1afa0b1305470be8ad3bc67d471bc14aa88baa7257466a8205fcc156569058cb15655d1692ba2baac8cd55c17b19e608cd564b3aa2928355750c12c40a5354c1564668a895d0499822726aafe18247a3e3225746682946c8a96a4a88cd1b12babeaea0d519e608cd565570564c11673cc66ad219aa88568cd5754730d19)))
(br 142
(br 163
(k 8 11 0x11e2bcbd13d3846acba9a30c38c12ea4dbb62ea2d2b3b3e0a89872ea359be619ba1aa1ab5fc4796737c644b3830d7f2ce6f8ef02c48f67ce35745e4c886aab259d51464302608bc9a61dec38b3aea0d132aba8ba959544b48565a31751aa56466afeae95e2d62f2ab969062575574b4ace1571755a56b17518234d8930a59cbc9753555d0b315e294d123d9f0ad0dd15a1823125e4ad5d4750d119a3f46094a0a8b2a5a4c48478da9895fcc2ab2bd8ca96d69c3bcbc932b59692b223c5acaf17530e6ad7f644d530cf1)
(k 9 17 0x3c46e9110bfaba3445745ecd13c46eab209b0cd0c8ac6574ba967345112ac169304629621366a83226a8cd182b4813a4d9b209b274c1444ab0c1187544544484a88644d55a46090e0c1435632ac02c982b4b3e182182868cd58ccb04eaa2484b4b22c5860a1a23c628608cd1693144b26ca52fc21c4d975027c4db165d4b39823849516917e59cc518b0b189d2acd117e668c68635633342742c4c50bf9672ac5f99a1623142fec297518a4e982ae85d4cd0d518a60ad213a156668d10689566aaa2aca322b217e2c6544baafe0d1545670608911363a8cd10a255112ac568a90869675a459d2118118b0f2b48c496914333462d67485870628aca8666ac612159c2b2bf96750d750c8890afe3e82b2c48c35fcc8a1a35662c61acea894a6e9be16b3851f0544d117a548d90544b1969294494c2ad66694217a4b8484aeb225941aa509961b22fe314c58df2d6b485a4b5b169088896b5758706fb2232c24c659695ad630df1e614a1e65e8d51a21a21aa6fb16358668d90c5b226a9425e5512ea5f86c8cd0c38c32eab49630bcaea3225d4bf1912ea66aa2528544bd0c8aba688d94441e44945fcd154414a2a2929aa32c6f99aaca32050a4252823cbd32c55cbf8c39572f22bc5d55175c2525e57510a179704bf94ab595a14361c689331752fe12632caf1511ed6b1631b75442bc508b132c23c6885d4d15e57b564d53c4ef))
(br 112
(k 9 14 0x4e4a561c066b0eb494ac589e9da025e37dab5a46146faa2c585a48f08f37d632943bc27ac592a6156b28459cac83168f9fa3cc952ca04a89d5741e4992cc5ac18b565392642724094730ca1354d30ac967274588bc96754425e2c43c94a2b25e4954e42944a850d6350414a5e5912c65a54326c286529961be5a4a1444cd0b299558cb384aaf21772ac294b10a5334cb0ae8b3a22c2995058c9517aca985294a13f43f4185285630679852fe50ab2ae8ac9635a40af2848fab29c9aa179037ca55a5293346c8c196757433e588c38af4bd393150f0578b18b160d391b20b1b0659d7d28e36a36a37c9d2c6acaba058da15a4b39b20a51bc18b58da11635f5834e4d506898558c32c618588ab0d158cdf5a41566f86f868b2a428c5574cd46434427a5296532c61c58d5916b2546a8628951aa4eaba15d14158c464c0b0e658d5987181344b1a2266827ac494955cc084bd89302504a4ac616629403ca1a52895654284558a53542956561c59cd31cd095434be847c9514a2a5b558d693f4504ce91f21a16b59cab826d411da97b1660417f4bd8b2ce33a59cc5a2230a0a5214d543559544dd)
(br 102
(k 9 15 0x5091f644644c2b0237c6594a2f4224ed2fc3163587e9425d5410a094a6e85f85fd0f17e6f8659de1810f28786f97e768504a5375a9050a1e2fc14a5adb50bf5f4df0b58b5b225f90f3bc294595412226e8498a10a1136224c31a21a562cce8cb504f15a40d5644c29e22d62ad25034a409be1bec58b99752d6a1b222d265433d6b67541006b08ec59566f8cf375113642840d52859102adc1284314bf5fca19be142294a18c517514a689e29482ea7794a37c14a6a8cb1bebe831609562cd1252559be88a321690a115a252688ed3c414a619ba9782665e4c3afa7885f55d38c76a1e1631da5e4baafe32c14a58d251da5f8be86194a7885a4ba94a14a35465afa8c9debb82bd252ea07926c598d290a768d51b224a12a14a509aa14abf96b196284d558c5e5753bc50cb3858c9b2ce5584a563156274a137c0bbb467984489f3b52f0a10ba98b24cf319d2f2266509aa77812a62d632ac4480671659126c1792ce2c90e658204672aca537cbf0d10a514255c658b48c5ac62f25ecc5aa2929de0a8a4a5d462c5f967254ab186156284d50b197518a3c9626fa320b49516b4ae824cb312230a574a15ecd506195d2bca89753cc2142c626c91133284d52ea1da629967880b398b61468aa22ce2852137ca52ea0c58852ce284ab06d5671646289b316529be889baac818b4947984cca08d1294cb3bc71ad22425e42ce2fcdf0f32bd696acab84a4f12321c56b430c9297a08517f0af654672942ad2518a68ad20ad196788f30bfb3a38ea19793bd330c894a3925fc5fad60da8f129449481162e2ad20f1294b2a521be8ca42c385299134251cb38689670ed43c5fa220445c73650f2d2a085f8d68d117e6f8e305297a344f14a422259c6fb0a0a51bebc967345195d434a5d541121282b586ea2218b55cbe9115a42d2314a19be3c5290a094a5f46f86fa228c8ed58d6d)
(k 9 16 0x5a525266574d5060a4a7182745f9a23141a36dd512d22425a4cb04c982bd814abf9560f61e48f0650a51e4cb1428784d8930bfb169c8509965f9aa778688688cf0d119ebe8fa1261ec878ba9512f24e4990659911f49caba05f264608a894a2f22a2528cf4bc5a4ae95151cd13540bf294d1434f10ef1e211e3543c46e97f55cc087e83f4d2b4231268d4735492ad26082ca908b124aab9672721aab49a616524a9083746f94a0df59cd55a5ab07694759437c7e8f11b20d937cb4827c86ad2364fd374a50bea5e27262cb3a7a6ab0e06e9fa5282ce6aa1e34c59cdd5ac7046899121a0bd43cb39262041fab38e091f2ce8794ad0886a8e1ba5047897914114a102434d54e4ed5d415a284a1316434dd09e9422b4df0ad1427782845790f3c4779262ea2729e86ea42409aa050ad2265af23e4340793747e902434df0d53bc9505a4772848f90f04794243cdf09090f1426a9de0c29a532a4352f284879e252837c6ca1e0954343f460a7a484dd1a61872b4ba823d212941de9e8ca98535e909aa78ad610d5a41aa8c85fd0d2326e9be029521182274d517a8c9de2ea21a2326e94a2324e4d53c57d0c11e21ba9082acd11be548375211e2a485d4d312e09b294f14e4ed58c1a2608d90d92741126089d14734c574b195122425d7b24211e9c9426f85d414a47af66085d4a8afe4e847cb59792545fc8f0c12850f3bc2d2545ad18d34a6895d0d18d31e42cd3d0a5122185634614d6baa574d294235af60688d623c598a117f11e3bc7d62d393c4d50689e2868182529a211e2c44a96702f647982254449666aa1e156699da06097511c244950c12babf89d3542fe6a8a52ba5d48693209d122254ab142156b384f8ba95130255afe12a5d4bf936294484a88a894a5d47737cdd564c3)))))
(br 173
(br 156
(k 9 14 0xb537ca50d518223cdf1de5a8f11a6b582ea664609be5a8f11a67683b469ada4f4e10ca91e2f4508a505e8c52fcb28c88790e323e5a8d309b3c5750d496d18616acf91e6753d3b41aad0a4a848cf88f8bbb8210f71d9566421ecc8cc8f21863521727190f664b50b918678aea33a2cc0a130cce9be0d17045999d654b50bd86f942e08b33553d0579c616d1dae099d37d250b51a638e1a2579e21990768991d575092aea6196a6fa1aac80ed674bcafe5ad750c696d1da598708ed6755910e16614a3b59d4f416a6286a8ed33a16b67d790b521c315595d43c43c59d4f4509de0ed1a735443aea0c68ed2da6aaeaaca3e7a8ba84f4a52d42fc294b51a692816a2fd251fa528bd5941666752521aac82eab58528ca99d265594346a82c46096a0bf966ac8285955acd54f4f107197f1965e96b08f8b310eba82ccd12d69e9aa7a82b2c68ac9654245785acb334d3d38427c2d469a3e1a62ea34ca88d614a5fb4e10f1a6358bf664930bf1753c43c4d516a4dafe0bf18a698bc82fc87aeacc8788d3434935ac0d377d9b1df1b96dda333e31a33a68d751a32d6d480c53c487b32bab3e0d78a518abab324358173c2b21c65a8d34346546953d0719e243c69aeacc83048496a1594f4f106b2fc30c4f9a6e1afe0c4ada908752a2528b9624cf99112e4d8e308734cbf0d3060aea5e475052b2a346ba9c6544f1021c69aea3a8499c65ab4e47827460a1a0848b64384b08514a47c26c8f664bf04f8974342fd9934c12c1d45e9361322fc5e92e2ea3149f3c4cb3b527)
(br 158
(k 9 15 0x5c8b3b127a82d6584cb5045d47996b2d4928c30ef0c137c708b523c5096776c684374df1e6494c34242eadb8db9970d50dcb125d4b0996c3bb616737c79986b6832e6f97f2d6495db06fafe49432e6fb8661ab22c24941c3625af32e0d53c45a9deb5856484b3258423cef3cc2d46085299a564708284cd1ba849becfad204d94a6f8dd02d48f2ceba9da0479675d4ed252cf8b082fa30d6737d870ed252baada065aea7686c46e4c49daba98767c17d2d45faea61cef475210bfbae2d6ca8564df30c3b41da5f8dd6542fc6eab21963f46a892ab287b8ea881a2ba9e23740dd3b45f8be9e2ba8564f15a56b07a82f4f11c2c68ed0a51eaa8ad6068b467182d64797a344f105ad67294dd16b2fa14acc8788b56743c6ccace16a869daba9962fe2fe23c5a8342ba91e2fa2b2685955fcf130c43c5f8b51511a12b2bf8ccaea789a20dd5447a8ac8baad278ad60cc8b522434ec48529956645a932ba9da6a86e4beaea2fe614c4aa219669cbf82fd7f2cc304768bd0a50a92f47697e1753b4d31891892d2be8b4ab25a91e718ba9512d22d45086357d34cf5494524b086a8c314a172334529dacc8524d50b5384cc87095ec68664b59aa38569052aca04cb427886244c9666e9aa04391e3c41824796ad486bc791713c5993b5753f527)
(k 8 14 0x1890cf99b2feba8cf9af0cabb635ecfaeab08186bf99f0cd5ac65ac2b4a3a2fa67c3f5270cfb0a17d192768d499f322788dd5d51d032c9397f3b4798df6056519b33218249cbfb5236e65c60afa065af2baa3a0ed1be5f575435594840871aa1dabea427e81aa93b064856500c0982769fa9381da7ea4ecf97e19f5a418d2a2bf9aa17e7ea4ec181aabfa4eac8634a896f3b4798344af2a2324ef4851d52467c84832c79a3a5b42bc5f9963cd1d2da5649296776c2da6f9590b390d654b6886ab27992530c11d5accb0b0a3a3f46150d3cc928849becfad20f31fa494e3a3a18937c2f630cdf4955954541)))
(br 180
(br 158
(br 172
(br 106
(k 9 15 0xbf1366f99a18678837ccd0c59a35fc755432d417e6681ecdf2d45fc13662cb550da305fcdf25e5a90ad58f2126598d113616633c3dafe23c2cc1eccb17e798ef2d462c32ccd14a3bd0f0b307b68c3aeda9c338a6ad5d2d67895e26637c37cbf0b39860af2fcf31de5a8778b58951714cc214c8895344f11ba30a5c4688f31de5abe62ba34437c999a3312bd8c3136284529be33a55d5d28633ad1b2215e1864cc316bf94368dd51ad5b46896acc8c5830cdf4949794306fafe50c9790a0f36741866fa4a0b52bc77a86d182d59935a1ba2fc5a9a2575896acc11392fe55c25c619be35236acf9975ac30a6fa4a0bf62cdb85fcdf6fc16a2fd9f33a928d499f36eb58d633a1b53c56b0c596a17e669be4282d632d9d3c4342ce9433bc1826e461afe5ac19a5f8b56dc2725ab2e6fb46b18434910d1304254266344bf244254c16341e22fcd196b34455d330bf37c850b58df24a5f99aa88bf9972721e6374b517f31665d6b0b38ceb865ecc59ab5fc24e4b8cf3cc5fd6b0cbb365fc09730ca11622d58b55d5d0f3494d3)
(k 9 14 0x798d12048533437437ca199d017ecc8f26f90a669391820f333460939694a503c46f8ea3859d1e60d33cc33c34cf31d458c5794a42aae4bca19892d65746881dea1ada2ce6894a608294778c59c2b18d34e437c708ecb52182b38ce99a0c12ae948ce861982588e1754312294c15b43cc6f957312163356978f31bece817ece967294c134414a674c10b59a338c674ef1be286674306e091e70ac634d396d4b50708ef5ac2545a8624b538414a6747110a669e618b0cd54457a820ce94262ccd0bf9426ea129782d4dd0a12ce14ace8294a12ce674b1951214cd37c37c528b5817ece96711eea96229414a6f97f2aeb696a374c16140cf2d5630e134c14a215432d609f1122ccb10b510a52b3a0ab2d5890a54e4cb0ab8878b538cb10b50b538ca53042ce11e2ccb39862bcb512e284c58d33ccf5049cb52c45284742e4b88bf1d4b505a986529be05ab3a529de087962294e31290ea304d33d42c415e588678ba1e637c752d443c5f85f90a36a6241beb18c10abb8284afa0af182da929644b5294d10ef1c6057a1e35650b8a0892d450a3a5885ecc298b37c7786898538ca533525))
(br 182
(k 9 16 0x38c1a27e8dd5043bc7aa521ea23c304e31ba8e87a8c31fa1a330d2918b474669aa3841de6a8e31be1a230d290df1a21a26697e38419ac397537424a5d4688658df614cd504a50bd0509fa334d1956bf9e22fc879751271c2b39a2286664d5aba2ae49c65cab97f33470a661866f9aa1893cc3166ad675fc1aa6247097f6dcc5a86142ab9ea1ab182334d50cd5043342e8d51822f52949432e59c334b397e948dd0b39a24cc928cd354708e28b39975d47e989504a56841c25e877a4a1ba4a4708b10a1982624bd3d438c6f823a6f982344bf1ba528789aa1c258432cd533460c0d5b6e61da3624abb820b1a72142c49be33e978cfaaee9838d251aa3cc5fccbaae1c6978c39971826fb1617f62cd5ace077b3eb19990624a51aa384ef61cb3a865aafa175354504fd2fe23a312344d51faab86255d161504c39960cc942c49751750c4986799665fc5fd676ac1971be3f4a1624bfb460d55fc62432d870e126ddb17d2cecf82ac5a9de5fcaf50d47)
(br 177
(k 9 14 0x2d4286daa827e9ba2821854a4d694178c3168e8b925c0fa4349b05896a5048f30cdf33262cc3b7224a68cc390237da330662cc392e6ac4bd290ba9be8e8baa8271855cb5097a8261cbf8df3f46b5393841652ea66a5e2ea3d4948e12ca1ea384d534432c60a121ea1aa788e11ba0664a1354f11baab8384951a91426a8cd4bcc306a986384df06a9be5d4688354df2fc36ace871aeaa08504fd1b55d4dd295a106a8c11debf9430e5afe32c3554325ec381de6a8e11babf8354c591e304c3aae1a919a788b94bcc304a45298262d57060b0a2d477a5e848868b51c25d49c85a8cd1ba3552f1a330ea186986eafe1823558b55cd10d104a91d2c4b885a9a22f4e318716a1a6354d13d5250b506696a58817e5a9823751d0508d216a48858a3a334d509c97f1ece101edaf2ea2124b97f186eb8345752fe4e42fe4e4c375c5fca189761da304d97e284384b52e4a537d7d0cf0b517e528e11aa31668c2d4e0aea19ed29e2d78d31ba252cb8bf67c3847a83c48f182588dd30c2e4a519e23c5e9c61392866748f1aa7087a8e334c33a5297e2521822fc5c8cb2f417e579aa18b6a4354658e33d466962788c88be9712d4a19bada81724783848e91e358608589426196a1866e8bf37c2f48e8d51751ea354b1065d7119730ea0b6a33a6bca1afa5a8bf3bd6b)
(br 212
(k 9 14 0x52bae61c0c33f52f3744e4d316a14a6f859d8738a5d5252ea5ac7987997a1262ea70d47355711a12e22ae50cb3b6a7087e8c3ad61dea19255041c26986bd6b1e655cc316a16a92afa0fd2945f57f0d514aa18d0aaec59ea2ea34c2d67a92516abe8d0816a9c9a61765ad755f41c6928f35c4bd16b2c22d6928699e6a082fe5ad5d2fa2fa55cb5a661a134cbea4a7a8ba8bf9572d6618b5266788b586196b34c5f4b53ccd505ac7988f2cc5ac7b2d432c6845acb53542d659a7269951385270304f524ad085e8f514a1825a96231617e374a559416b28666b8a0f52c41be6694a2f59d2c2a08b286e8b51c4b09c284830cd524a1863bd7f092b3e3bcc59e655cc38ce8c597f2ea6f957062d6737cabb8a528668668e11828483046e89737d8701366097e6f8d2be8304c32fe2fc2945a8c31ba6f9870d51872d45f9deb5838cb11870e130c1e234cb11ba3856b3542d62d6c396a1875ad4132c2ea304b396a374df51d1d)
(k 9 14 0x3c4718b58d51e66687994aba86a8a52e22e4c11c215724a5c8e10f368cb59a621e59c3c4d11473f4182e2858afa34525092afa23d9d1662eab394a2eaa39961562845f4b51a128e5f4d33cc2eac8aae1aa28230e779261c532e33a77b0e21eba94a0c11c6c486ab0e6d5470ef1c20e132c6a8a5182688608b54957d50c17d354f11ba16632c77b0e6bc3bc718dd0949c633abe9e2ba8166be8cf0be32d9735e69ad67a892807d674c11e65a8689493d45d45a855cc11967a8ef0a53ccbd5f45d4c299d0cd1ea2d437ca56642546eac2a085a92f0f524a334ef05599a6fa520ce9af2cec48b3ac2d286f957614e14243bc3546e8df294ab8ba8df2aea386950919d382435755ac24a939570f31675d44a5252ae528608df0a542492afa1aa11e6f95751c16a3c469b2e2fc5c4cd2fa6a9251a63046fb5eb589e1753543ccb0a820bf1baba8294bf304df02944ab12c28718dd5d5091a455c12e5f85fb3a59cdf61d1d03545e982182bf9570599a223cf349c70830e5a9c224a37c494d56e47a8e1344928df0b51ba84b121be50c11e34a7e9c297a822ae5fc624d585f89b304df474384424424dd12523c689873d50f5943126f95724a3cd1d0fd10937ca1859c479c297a82e294a0595873f4dd14a0e134457492aae0d3344529e693830c34d255fc24a344a550c295573d46f85e8c1189294335651572867a925425a10608608f3495270182618b56c4c3aae12e12ec395108f14a156294588b52fcc137d1d0ab8d1354344f30c116a929ea24a34223c529e60e30b53c46e98214a344f355c3c46ea5e14a374df4257d0eb9af14a70c8f32e13934ce121230a1aa6142d55730e70a5e1872d46e8bf37c0439a66a8be312574b31091e237469afe0d5282474d30d33cc1aa2f45a9a6708cf9e2478424f12fd275ad8b)))))
(br 161
(k 9 14 0x504294df1920df4a4fd0b119217d2d6ba8c90b517a3252f38d250294b51926f8e3175182b6814a5a8c937c6c8ba9e286877939177316778e35b4aea4a0791c65a8c90c93c50d2bc6eab2061cb538c2acdf075d995d4654ba9675b5412427e8ac8df0c396a1aa294649be9486558b30ea0a1a05ab0e62d411aa0ef2bcccab2ae85798b0ac8a519f24cb518b16575c870a524d6343c2eeba85dc9361c5b4caac6649c60a561c2ad750872949b156cb827ca55fd75564644ca8c92b2b19be10e24c2f46a8b194a87817ada96524c6784994a5a82942256324c1e61ec892bcc93bd253344e425ea08c394928216624c4db56ae9ba0da859b8ab69652d49c95d2921ad17a30e51cb396a28ecaada18b4bd65504fd07e82ce7eb2a529655050d3843242c662d410484d51971aa6f9563045e967574dd047b165bc2b2588529926f8528bd2b20cd28433495324ef495090b195d15d2faa3838c68a4a5750f23c30e50484aba4a41966a8e34959712907d17a575253bc0edada58d875046a929061d972daa0877a5225232ab58a09290bd15261d953252567ccd0a52fa51c1876d5412fa49494b3e5dd670d50b52f43347199516733e58db50b19facca825f48c83425eb6a0a916a182648bd38c68afa928324ef0162be8a53c4354c915677b3e0bd1a259dc516719ad0ada58d295d4574368dd0cb1baba98b2523040c15f5332120c12c55d464344304d68d12eab695d4e40d12c4316d09923166a99a3163543429497d3456d1ab57525564f5)
(br 160
(k 9 15 0x14ab68b117a38c3645f8691753161c219f316b39b252b8a16d59c16ab6aeaa39fa0bd49c8ea2219a3f4ba90ea38bf11d19a888564ba9e23bc51cf52ac4f8778fd09297549cb19c624a5d45d45d547224599ea58808911e2859f3f4aca8e70867cb18bf6743bc47486b12888615592ce928b1a721ea38d75294cb05e9ea0a16142f4ba9ea17e3347086e8bf19a528ba8668a56147a9628e8cf9592c6869960ef4746ea220cb8bf62d5d19f3062fd1d087b3e49d753f433e5d4f518719f5d4ac9de92ad60c32c65286ad671675d432452ac614259d593340a55b4cd08912a294e13f4334335630a396b28459cc938433258d972ceaca1a09504db2e59ccd2ac10d334a51625f832e58c9b1126682fc5cace434a518718b33a84862d890c59671e56165409f654ce99a928b39795d4953245b434ab59251795d4790d299562cea9872dab196a8e84344245aab2163284cd65cba8b5961163334bab5e16d2ac62c5a8c49752951d2120a16245a83f4ab16a35986b3821c4d9960a5474ac9092c630eae9560a533429509324bf374df1670bd5b461c5792718b564cd0708bf18b15e66ada2ce5d5273f459c334b3ac22cec582fcbd19a888e28b32eab5862cb399aaca3a23a6ac2fd8b0cd12a6194743418532e5e459b3e588cd2b21622d6674b3aba04988f3444b962254fd1751625eb6a19d2ea6685a96b2b28e8558971427eb3216233419268ace3062ba5b48eab277b167a9e61c258c5b4b38bc8b19755b4cd06bc47baec5859ca55b4e13f41de59cc5b0e30c578634daaf23aec5ac618b30a59ccd565250c91875ac33a445875b433acc8344708a517ec595eac8b29951952e465425cdf1c6385d730e1af17eebb1631261ccf98b5b5634352f)
(br 163
(k 8 15 0x1095f41c2798444e117a6eaba5941111aa86a4e654346614baa1aacaa20d55ac888cbb3e0e11aa38c6fb3eb08382cc884ac2cf811e7e8df30d7b1610df5fdab59c61cd59aa3f4c0afe21a47c62ad655c354b28c8967655510c933e314c2832c6aad637d95584cd0354c370c336e1afe654c896717f0479863bc718dd2fe2ce23cdf196cdac2ba80b5186d1909356bf9aa44461411e3159710d19f5ed67624ba8d5afe6f8c49853325fd575651d0b59ea2d630acb83847196a47a3aa482ae6a8c49752fe17f6ac5d4bf9be6aa1aac8fd0578ba9ba7e81a2d19fa79a4e064959294d50508c897f16a6acb30509665d44b98732cd53c42f45a8d5374136868629672fe6e82cecc97517961c791912ce5fcc12d4df47521)
(k 9 15 0xc3485633f419a648624a519d2e2624c9061ccd1fa64b16b183bcb3992aca4a1ea1aa5ac618a50509aa648619be3360c15fcc91832ea8885fad693a3a06a9de37d251ba2d655c60cb5b5e6acd1ac25e4df2ce1e65ad2747595068a4a37459d1d5653303bcc32d47e95d15d24ac889386a8ef58d210295632d486a5e0bf2bc142708708fa6981a66882662d4a5304ba8dab6857811e65d8b2ae70cd534d5d3d433ad1869b160d34a42fe60894aea34da3316b686a837c5f9aa60819762ce19ea6a9a6aea4a07196aba8f105a9a2364654f11aab186a9a686ab29c855d0924e061afec18182d498b2ee84a5e1aa44470aba6e86497d0be9de30c424b1aae2fab59627a849d1105acaf2a270a5e0b532c2957f2fc14a6a83466a86fadabe96530d213f418a3550917f2d65a8b19be1573847196b1970cc96a479be2c25ac2c6ab96b2d4ef1611de08f32cdf2fd9f0cb1e618a67cb198b37c3547e86ad8b5742c65a9090c5b326ad5d0df30cb10659de2c66f97ebf861867cc53166fac216a2fc16a588bf37c3751f5ad830508ab96b354f317d06e8b562d572fe1ba2d56b37c19219e2bcb196b2d4d53bd2147549)))))
(br 194
(br 158
(br 110
(k 8 16 0xab8fd17ccb89397e388d38678fd55c19e2ad090b5912619be15930c84a5e0aba1258cdf0768bd14a848e14bcb588e982d786f9272fc6b0608cd2a2ac85646998755ca89c21752f6304b598b55d1d1750d52fc17365499aaed78355832d609930c99b5ebfa4e598d38bd973336ab8544ac98618725d634bc58cb59892948895931238dc315130e0cb1d452a12be8a8852a12d38529410a535488b32052b126f8d39fa17b70c37d7d55c2fab18acaa297ba6136384cd86f8fd25c095384528fd55c5f62dc709996319a2d6849be21210eb59991991bec596355d970e11862d693afe1952d642499aae19958c84a5e0d5222b19bed79423122a23328885ad5d2a261ab22a261ce10c49754851d03b55d5ac2f65955d2a2c48d398b312979754241aabf97517f2ea6584255d2f65d56b49d67)
(br 89
(k 7 15 0x15d0182769292d45749996b2ae789aa0ed2e4cd069aae70ada19a3c41aa55cce9e6444cd664698c105acd53c47995e0ab96a699c2ae93307895730c1c23b52f2aec589d54559078aae4cd1d09299a30406d5592d55d2a26a8fd38431a579751593041595742bac48b92bcb52a2709e611d0b5564991411824cc5ac7e92a5885245459530cb58bf96b4ccd53c527)
(br 82
(k 8 13 0x58cb38ef56437d9958c939fa1c22ae71858d5738c8f3bd091272c69086e5993b438d6323cb39275d458c84b0e1de047a525656337c24eac8bd38c424e12742422b2625c12840ac982ab96323d8b2ea2b249c37d2159d6d10919a15958ce303048f49443424cb1ad6609752a21fa7191e2a2848c112e4790d32ced49c798999752a2439092c65585acba9332a2438334a112912e86ac665812c8f1332a258d0d0cd2849b37c4ccb19de5f86f8658ba9c6385270df07799aac83b52549c4bce1545410cd1751fa5a8c5a4a19a04d8ee5fca117f2ea65c8f58c2c6c6951564df0b195923cef06659d1acba8908670b92b26091e17238d673b50f)
(k 9 14 0x1092a25e8588990bd32c2b44a8c33cc7e9e21fa718ef1be23a69c2e5570bd16a11d2b45a90e2e42122e4bd23c5645ca1a6585a8ba8fd2e45d51d0a092a849be0424ad55c658424ad3cd27186699da26656432cab85a936768f30575590d25b42b2ab8b1a5e3f4f112137ca130c644be8a1061aea78a3a6a8ae95121e2b22844a8ac9094bc5642f650ad66a9e22122e5572a27992f0cd37c6a85a858d7f33419ab19514bc2e4284cd3cc928544ae878a5223ca13555900a1574793355923a04a4a1574b53851175435416337d0f334708132ac90a172254f30ac9426a9e2d08698f116a0df34eae847aae22255d6306f96b1e6ae8ccaae2ae5ad631211e247b825085743845f284384b906f96b284ab89738c55d9708497a3545a8cc9095748f62c33242470aba2d6baaceb699e0a49aa1be94942076b322e4a4aae5758b129189252508b959c16a43511012e3d96a6fa5211e0ea2d46590e24ced0ef0a11a43b4b90a48b962c50ada61ac60b1962718574f11e66a81742842eaba3c4b52ba5a9911e608f674ef09b58cab9332ba509e26a82d49b3b4c302658b2ce5a8a89da5cab21a604cae25e9591331495b4b5959354f10b29595742b2588bd494e30f121e04796b3c59d2ceac82ae4789b62cac8ccaceb68b38cb2e4ed49c26438c1d4d69620e323d7d2ca4a4b50479de1e26997a17d1e22ac7502645888723ccb09938cb53b50903c95a322284b59c616b132509e60355915d4ed03548f644be9be5f81dabaae22d6ac9470a155cf1474c1))))
(br 160
(k 8 15 0x11d19e0668bf62cdf0bf23e32c50a5e6e8b6833266a5e5acf50cd1675b437c66837ccd564ed1671963129788f78cd397b19633c97b3e25eac9eabaa1e0bd4744747696637421c57ad665423a3849d0dd12a8485642844a8bf424dd5ac4246e8b38cd4757537c2ce8484799d31659cf521a2ea8e811ec59ea334618af33c599e6057ab266866987475115740a53d4d911d19a564849da37416aac96d444364f315d19a5b40a52ce6cb321ba59c374cd5d51d37d330f3052a5e24a14a3b52f62cf50f31a919d62d2f2ea848c48294799ea3b57502e48f0db97b37ca56250d0ed19a1b233421adb94a4ea4aacaa21c614a7a82122e47911e4b8d199936a2f2d394a7683b4a50b390e2fcdd5ac2d68eac20d9564b58b582ceae9b242495162334f50ad196769e6199364718dd059d7512e574791a612e295513b5110529b20c69a62b2a89b2798c68acaa22f65657538c5d46a4ac98b544ed49527)
(br 164
(k 8 14 0x384ac893a422223842124c8e1222355591110df2fc4252f594dd16d2c60569362941826e8628a532c9f55c79833a6d5592daae95144527034cb5574549c219755c2c52709d1aa17f3044b96a8f8478971ba6286e8bf9611632a2d697e0b55fd210d4ade5452f5942fe6085655709f5acdd0c115a78aba849da16b09385699e84b3e588ae8608c5a12abab207696a1a12de544ed14a6ea12979ea1634840dd544c0a5e70814a608af2fc2941da529aa3752149c7a9fa08c8c930484aae15d305110d38cb49c16b1da65ac601e4a53f4ed49dad2fc27432c9397e16b58cb7b5a2ba49c9f60c3546f8574619aa3cc274df36417b62c629be33270cbeb3a62cdf1daab8c59d323e36a2fe5ada934af486f8ed1e62fc5093eae876879aba9398206a9a6375572c25ac47c6359d5fd09564294508c91ba37c62c634b1ba6b687693a13a58c2756f31ad68634dd0cf1ba17d374df62c284bc98b5ac9f4851d)
(k 9 12 0x264648dd3b43347eac65640c938458cdf3f4384ac8cd3b5111ea1be38c3b5590ac9893b4f506749d564294aca125f8e18a51fa2f219ec5a1231630c5c8b399a33a4eab21ad1fa6087e94a25c3f5b558cc949419aca86a85c9da2ea3ccf503249d346daa4aac8928ed42406050d09768ccb2fc434dd3b4798f149d3306eab22ea33527159066cd1ab2939ba868564444b39c2ae8a8831258aba1825455955c574a89e67aa3224e3343346193366c3c46e866a4e61d6b0bf9da68c5ed331a533232e18174d3305c9e2304ed66d575642b2df87891e6041aa6185d48f67d9b0bf99b644cb9675acd52b270435461afe2cc8fb221865f4a134cb114226c5fc50ab2254c90629be3651930433eb38478edb2e3325d56766c975751d15d1e23741baae8a519a1baa89da1b75cccf97f32e3121752fedab36ae849d752c25fced1752fe6fb362a2d1a1aac85bcc3ac2574b28649a63c46f8ba9663055d0df1823aa274cb56459d6166c30261d615ad1d48547))))
(br 208
(br 110
(k 9 16 0x15917aae8ae8ae99aa1a4203f4cc99aae83f484911574950aca1a52b2a19a0a1aba8492725424eb38848a938c28666859ca9332939fa52aea0a19992ea668152c697533261ccd4bd630df163295090fd0848d933259ca532d2759419266967059d7549c669960a5192939fa1650cd5d5634bcf55040c5aae84a5e2fc908769a532a0ab927275091fa6a8979eab6837c52a120ebb5284a5eb28b58849be2125f837c6092a3d41c2ca8ed3146aab21431092c6d38cb3541026281dd092b2654939aa76a42aea9212a2221aa3055717c37c9397e15725cc39576645656330e42437c9771c55c5f0d39651aa38e69d2f58c938524f524e3342950955daf1272fc1be4255730e14973cdaac6bf8d6189424624c89972b25f4d787095962c950992223f4428bd1091fa52b2a04fad6608a09fa7a81991e5573125ad5d1991572fe5ad593c4049b16ae96330c196a4a4e7e9aa508ab8385495b433ec48aea927a83c466aae2aeaeab2132504274e10a5132384cb09995d6645acd3052932ba8ae93a6a85644c9aa60a4e598488fd0aeae22ba2a5890f1182ac9ea28244433252ab2384cd04a8f5284384cd0a538d0950c312b6857454b127a86185cd432d6aeab22c21da3845eb4a5d4528f52ca8485858303d9aa1a2264fd5fc2ea5ecd51753f56b1753365fcc482645eaea73d6b32d2759d3d)
(br 96
(k 9 14 0x93aba12149d251ea2fe1993c4ed0618af24e6a82accf3d55d0b998b57426c598b92fe1e4698bf3b5255642b290a8e1da0b6a4a5c95d5641e2ba85646795615d2acc94942b292a327a89c8f52ca0d50ab12a2ea3d992bf8b9494aea12a18ac9271652ba16549c1651aa4797e84afa324ed05f8294629da90a4e7e81095f4b12b28c8c93d549093a4a3547a849ced0ed3d46a89394a928df1aa2b213962cbaa4e7686a8ed3d5910f40b93b46aac614aac8ba8294ed38c6aa4e1594e4ba9ea3c84e49984a97137cd51c65083b43c8a12941aa37d392c657476ab20e32945885f4a53b450a1212529411e528d50a50a51b57d10a2fe10a3548f14a59c793b5272fc424355270574b117a9390938c58cac86a854afa24a354428f2939093b40f25985745d02c91e1f493284272424a12f462c598ba8f20f2be9da7a9a61da5641a2b195d0aeb521320d163455cb5aba3eab22522aeacada618cc9392b2939aa15d564be8b897a0ab96b634aeab215d1f539354f53c53d)
(br 103
(k 9 13 0x6fab290a1a57410d3246c8649ea2bc0850fe2bd9f324bb99abaa4a0b1aea574cd1b20975742c4ba8cd49cf30b199a34ab686c8ad09f167254cd5d52f0ab1953c40ad1566f99aaea1a07a9b2ba86ca4e92a820c192f364be897a127aa920d48a11f41f44a986ac8508d33849381e25898a8480e36b45ea82ba83cc3c4a0aea4a823cb1975364628408af3c43c92a12e58c3e8af284d55655d3d438c17a7a9275d43d4d30ac9a65d50949405caea32a528c5564f143539066ac619a3d55d0f513908f139354f55ac1095f4bd023d39284d53cc354272509c2084939284bd1c20a11e4489aa7aaae6982accd0559aa61815a37c79334e30668574ba8f29c9aa7aa1e17a334335950bea4e5641027999a4a82c45c8a08d12152f3d42845992715e0b39669393209556434cb1a7233450caf57458c2ac599ea0792cc57a4e6882ce35899344478564992cc5746984a4478976349c95d58c574ac939664a130cd53c53d)
(k 9 16 0xae92125e1613b46747a98b5743b4aea1a0ed21a5f98b4955910d0f54a49c83d486a5259410d564b2aea61c5d557494c9232a18798ef12f2da5740d51e632d2706a8c52fd0925d7d0c3286649da12149c4bce13f4564979eaa48354798cc843d3d192ba9da10f494948878664d53c53d0cd861b4e50c65aea4ccaea8266ada17f335752ae9293d2ba4e40af4e430cbfa7a6a8a08a5434f114124a7983225050f2740b94e4f117e3244949c8f3196a0aea34ced5644e4ae93d3841592ba87a4a464a481955d4654fd1955ecc5b4e18b5741562c4cb5d54343c19a33e1bc23cc3365754bd41016732ecf995664d49895d42c45643c9aa3b55d43d3d076aea15d565a915928415938c9e94a04e8a1575590c597f10e3c8f11429e9aa2ea1aa289413b50f06c8478d530c76a1e2852f4e4f50d599756457432a7897f4850d0cd06aabaac8e14f40cb0c315e79abaa086986a8f15753d3d54715d02d678a1a495594e417e7e8f55245d41e4689753cc3344e8d11e238cfd0479fa4e434d6b0529562c4cb0c9332156689e67aa8203c8a14e44e4d33541e45f8a115d1fa55c9c962718cc9e62ea2542acf51710c32662e24cb322fa5d53919915e5ac69ab26a9e21aa2d655d5d3853d49cb3))))
(br 187
(k 9 15 0x1253bc1125a8a51fa0d30d36546aa4e869256441c61dab690d061ac662c84afa5aa5e2fa0d33b5270699fa2f262ced30d210659575b466479b822aec583ccbfb162cc25c49cc131430452862d891995fcd50ccb3ad2ada077b526098a2ccbeafe585753b46343cc658cf2fe252e08e0b3262d6d032cb53b421ee08bf95762cd5574f502d4d138c574f118d32e76a1a0629de3d52910f1e6cba4aac81ea9c9652b25a8c12ea34412e71a4a0499c61da38cc958c17f3d48698d0f50e11c664acab1a520f11ba3b5594852f0aca725f45842f24c8cb5651d0b09594742b2ba85d466aca84a4a06aac25651d24a909920cd58c5fd0910917d58cc08cc8ba8991aab1819abaac692876925485b50a52c633d8d5641dac69654e4b53bd43065868cd5485270664cfaaeac82d46e96f4252f3d42429381aa9c9860bf67cb795742466418a69d2177cc18628c6a4260d7f09313632cbf49ced097a1218d564c592f55c9385aa727aada1e65fc1ad63465a4e5f81e62febea4e272879da9085f43b47e97d5ec2123d4b5665390bf5bd2f5942227783b46e8cb49c7997e0ef1c632ced01e76ace7b166657f1e693a22c187e8d506497d3546e85f97f2f2314ed49c55d094840b555db51ba0d4982ab9ea0b31ba658ce9e62fa6644a59d2f262d7f067b6a1296a59b37e67d57355595745649082babf8f317f2c258b060f377c3746a8b55fd5917f1952faab8b28d78af15d302bf96a798dd484136294ed0b538c294509965fa4e2122fe58479b0617f1e6ae9632fc2ae5a8196d5afe55d5d04c96a84ab20b550c2ba6485296a6a824c4b96a2bcf3484ef47549)
(br 215
(br 110
(k 9 17 0x3022cea19270be8a90649895f52104d99266855ace6f8424cd14333204da8659d0965499aea0d599b76d750a91aacaa42a3a3ab087a88489396f31a32c6f97e0d5654c68ca8608a5634424cc8c15f4df4851d06357f42458c60d272fc97acaa4825e444444cc99a19929449866a227eaca5ad63051d431beca85bd4318b4bd6542416a1b2668a937c7a837d9533e848655433223221c63354337d63033443967294649fa0a559c424cd052a124399693aeaa080ad4bd493d455c8896b60cbd97f2ce17e4857d3221836243065fdc74cd8d35459cf51673222c23c96b37c8892a4842fac19212ce4458d03c96b4446f99a2225ac55c889b21bec48909672d6a390aca8ab8c89be2cea3862d21525a547437c8892730258cc588e97d30223aa3b4a18d2fa999aa868978f5037d1d5048707d06c94137d1d1ea4d8b38f50d52ae1da5f4a096b37d1d30c3b4ca869c869da445330cb505275d423a424df17e32232a425752cea3837d951fa445410a0b162825fd630c31c32aec59634252f595510529323541863b4b5aa234d570284beb325acc3292352524e158c17e2ae58c5ec54aa23585d5892c60a95f59950c2c2619211ab1865ad5159cdf0b5b3e26c6199519b2d6aba8e8e834476b121aa618be9412d63865eced62c29454ac64cc1aa1993b4c11fac482d6c4868afa3b4355952cd4955cf50c10654ed2b460aae0bd14a358a1052b2a5d41da5d59514a56aa22d65d4594bab9e2fa0d67692eb1a5e2820a95957d0b297525cb394a2c21952ca5f5d562c2a25d4c359ced37d090529fa0214ab1365d4ed17d1eca39aa14a7eafe0ad182be85d9da1512944cc60afa5083325f4d5316ca9332cd5749d3d)
(br 103
(k 9 16 0x1ea316645634943c4938424b51a6928f5093a1a495514e40c93451d1750708e31be5a8ba9910a533464a4ab1aca24a3d470a72a189782d68496205aa12aba5ebe8a88608e2a123021e684b06588302344b53cc6481a2be96a6fa428ea9212f272568f308f04ba725ac6495a0f3324cd5d45442725686c9392f44445586f9925accd58c38c79a4e9280ee6682ac771e2979392d6b1a1a1a35d42acdf2860baac66f9433242ea3656308f1bea8a228ea82055aa26f8c59634bca184856509384245b58c8f06f89e558af10eba8708718df5d438c6faca9c96a1393cc0e32b47aa123547093924aab8152ba8c158c2e5212921ea1be3d470ac694855cef1c6162798e1424212ab85488e91e38c7aaea94921157425633441a938563034c8f3852702c4c138c142588a53cc62ce1425392d4252ba9391820f516a608f31aa6186a84a557474d10b505e9867a84a4b54e41625a8ab9ea6082e46896a79a1278afa05aaae8e8ba8cd13901a247972244708cd1ecdf09c9767796a32a69ac6888a882e56306457d58d092420e10e11e6848af5f43d45290915ebaa725a8a88caa7208f19a3d8af17630d630f519a058afa9c96a849e231658cd35ad3d)
(k 9 16 0x5a97517e9c95105a90e16a49a7a0ed4349282d56550c43492aa21be38c08737c9b1265fa7a5285fd252920d53c42d4ef094afa1714a57537d3d30c4e40b15f452a4a1621392e24797a5aa7a17d4e4a48689470c3266bea7a788525210d49aa1420a5624b89a25a8d34f4f306a4529815d464464a4a59551069581316528b923c494b297532cbf05aa42aba720876a42fd65302a484e57d16a1c627216a5f49315126cbf29412626cbf16a5c82fc93136136ab8f30ba9392d42a4b89c634c8f6a53d3b52714727202d5a92fa5fa9259c62d215940f315738d652525a81c65a8c4afaba829458c652fc38cb5594ed4f42caa185885a9de14a6fa7a92a1225e2fe4bd7d17d2928c864897aa292814aba92f59476a721aa34416331aa49aa2f571031658cd1594a51623b4b50c49392f4332ba8478d1624599da69a7a7a81965f4bf3b460c76832cbf5f4f10c318d3025f466cc19c13466b57526cdf161175192043ac6baaca6fa8604dafe544df17f49c08f2fced0bf2c66fb3e1630c917ea89be1da3cc688d949d8316f18b1575f4ed0ab8955f4b2862cc9544c682fd515fcdf485490345893cc718316b09e2295c50ba9e623c6a8929c6be8688bf1e21a9264644beb322e2524c49515fc9291e2ea2ea359e617d34d573b42ac3546b13602c8a921cab05289521c9b5f41561ac3b452936ba83585293662d511e42faab8a485ecc5aae58d7d6340b92523590e2526249b0949895f4b395767c38c6189b6a4264162be96b4a5635d4b537d3d1512c20c497d4f4b2aae2925956f0d5acea88332d893358466cb5933544166698e34f5756a41893b4788e35d41b15d4b79e217d5d4ed2d6b08b596f5259f16116159ca48768e32c58151d1d)))
(k 9 14 0x2222fe445595745fc5d4bf86f97f66cd1ab28e824e425755fc2fe86ac20bea4ebfaba90832416a8797d5643248899aae8e38bf8df06f97509b4257f19eab9335651d11d2120c91da84aba2ba42423a5a8a56d45f4ae9aa0df5f5750df33d594854300ee619bee3813a88ae62eab0a4e30e5d42ba4759d2cabf8c097517524217d36a6a9755657f49d4731618b5952f544634999270c491156466aba2c63f450d5d05bd59634b694ada87e92f3d416331649cfd28616350c7e911644cd16309398b3351160c32262cc398d17eb1875c6791162d514bd6512f1fa65c49c1fa6f92f71c6b0664c48bf69d2725e59837c67b3e1973566f8cf71d435d54109b355711895f44bc7eb221591e47eada1fa4bcabbbe0c3adaab8fd17c1895cd570df44455cb1a5e3f4770aeb1216d5f55765cbf855d1d1832fe9396d18917355c978939570b55757f564b3111052b4aac97d1c26a96508e1595759730eab8888ac97d30c8e82ac6a8d65f884b2e6f8b28acac62e2a88a8859563424bf4bc2ba26d5930e58c31a18d565b52da595634bc56484956264528e623a3b4c3061d095944c8a89212ba6a8a526cdf07697d3547ea4e1c56c4564aeb6a1da42430c529bed48574b366d575fd8b07a8e162455cb1ab21593225d4c4aba5049990917c3d4133665754745d4b2a12332424635330665c35c4609095755965c2aec59751570cc9895b433487ab2ae936322444be8ae9a30a56d55958d7f50d3d)))))))))
(vacT 99))
(vacT 175))))
(vacT 133))),
(brp 145
(vacF 145)
(brp 133
(brp 155
(vacF 155)
(brp 115
(vacF 115)
(brp 175
(brp 99
(vacF 99)
(brp 147
(brp 103
(up (br 158
(br 181
(k 8 14 0x20c2e4354f521a0b315e6a9c22f83849559c1422ccd521a3944e4609eac69853225848697d0f51ca1aa3e5910d5384354728f92fa9cb16f383e58b13e4347084f90d1c2418244d53d42a4e11ca3e58b4e49523cd30b388f2e411e9f9693540c2b124e48f5f42b2b68ad97d4e4d53947a82e5391671692fa9c9aa7096a08b166166242b39762d4d53745f87a8b505a9962d2609395f43cc6088698b0f51e612a60b425b462cb69734e57d2f4654c685a99616ace8182c2af66345aaceac85a8bd8b56145d4b498505497a2d59d18559ccb50420423c508d08d115ece8c8b162d56915b3422d2634cab165f5391912ce2d559354f1)
(br 82
(k 7 12 0x1950cc97d394109282cd97b59c2d48f38ccb04b860868b22849592d25a91e0a90b48b65a91e659c69283067196a16a6bc5f84945f4e32d48f69c05ab2a8682d595284479c6394709969c8151614ba969494e31ca0b33543947091e106163336b4834569424ca91e0be97b32a9c91ed79c65a86a9baab82ca2bcd52d4f3)
(br 172
(k 7 10 0x15d32a2d42d5834e433e0e53558d5842445aa4a478354bd9e2304166688b9932304e50b51aa2ccb521a788e10b5395390b51612fa72a4a6582842d50d71c2e46082c6b49c62f67296a32a7891eab817d32ace9573c4b50b9334584dd19523ca11662bc689250dd5745745753f2725a4b5354f3)
(k 9 16 0x11e141395610dd1621ba3c47197a1e238c72a82ba8788e51a23221422c45988f55d5d3543942443e8f51c23955d07a8e559470a129c8334e318928272a4a04a8f52e4142618af354d30a0aea0a130cd53c4f30c1a7235431a574909aa30662d3904c9a62fc50a4a47830c6882f97623cd51e2ab815e508b3354f31bc3946249c86aad25a86a9ba0d622cf11af2ce1e6598285c717359ccb0e50f116ad78cd8b559c8f30c21a6bc1e26a91eba8788b505a91eb49e6d181aa789860b53cc22c619e29cb2a07a8e523c2e4244d515a799a61753cc718e52d5250b907196a2f46eaca2c42d46e85a9e28e85a9c28486e8af1692725a8b89e260c5a9e655cb38788b52cc3c46e8b51ca658788b523cc309096916a6a86eac22ea3445c4b53cda305a8dd59432ce14242cebaa820cd38c5a50f0e31e655c62d691ca5aa4a4083c42d575354058ad25a9c616a72a4a0d5674869670b50b54949c96723dcf1091e21e2c582b4708f534c354dd05a9aa78b5eab86e82d24fc9115e5a9aa047ad25a8618af02d48f5a5a309c96aca9aa789e637b1e17508f5a4f30a9058c8f3c458ce11e69cb2a0729aab0831aa89753546553969c5d49c8e51c26582b44b8c10f132a47b5eab8b397330619d71cd7b861e234c8f06a9f2ca8ce9690788b523daf68cf330c38c0c896a38daf23c162788e33055701e2395a35d48f07896a1a13c4bd1c2ce8baace65823ce5034e708f12d42c4e523daf4e40813465e91e2722d42f5652e40812846596a789e68486090909c830c5a9422b48f1752e4d33cc1628489c98d58cba95719607c9221b4c10c12722a4d3040a122a4212d7a725a91e718b0832d8d624284424b54e4e54957d))))
(br 156
(k 8 11 0x7d16a2b45b4be94215e59834c5a91e55d8b05ad8b2c45cd593841ab564a115e1622faac96a7985ab3e2fac192a0e32d4b105a9aa3227197d56405a91e5f5832556505ab3e16b21cabab208f08f3c59f0c48a523cb52ae58ada72843da719610f69da10f134e21e5a4d55ac5045a95d2d6504d563c5a96b2b42f2674f12f421ed0ababa92a7a82d65f9593542faac8a0959157354950ab1aa16a479627283164ab067a8354ba9591595f4b51212b2509162bc5d4ac91e03592e2b2478ba5c9a679811e5f96a196a085f95d6858b2ae574c59792d59f17e5d4c1afa0fa2faabab271a4a2ae0304a52c457afa2aeac96a17929e32ca52fc3645882eebaa22294b588f14aca911052aae5ad7d2c4306ca96d0b12f6ad977564b53942d4a785e5a50a56545e4b59955d429e478cb5f4bd0ca9755acab816a635910a56d56b29e4782d56b0b518a1632d421ce52359532d593c50d)
(k 9 14 0x3d55d494a8afa2ba0c1575252a28884745aa22161474b295d05f9c63d4aca4a47b9e394b495d11e1c6c8a4a2ec7199114a9295133419b38c72a4aac8928f14855701aac4aba908e199570c68962166595212a223caea3a19209534c8f1aa2de574be8cd565253cc11e1566e86c9aaae83855d2ca2d6b4811e69ad63445d46ea2232c5fb1a868ac80acb465a97e71816ad1ab2789960cd2943c46a879564f30669675742e4f34451d4fca781095f4e32b28e8e507aafa574575590b147490aae05a8624b53551d5640c4ab26aaba1590a511e2d57d3551d484f30e511e06091eae97e1ba2d43945f91e3cd830e502d4e135432a489ba11e33a658bd99b11eab9caaeab288a9219f2c6634f12ba1520b5564439e21e216a5ac87023cb538c789627a8ae8a915a16a3c4634e321ce55d41595b4e51594756104a82545a9e22f65caea16ace866ac28e8b58ae8cfaea4085d4811752da649727a9e60cd38c5a85d8b316a0f6558e35943164797332261432a335a138c2b23e862d3f342488cd2ac1795d48712a15a38c548b33356506c4489625d5a72d609121ccb5b4e501e4b527e6144a97238d1d44458c16aba8b599a081334d93d40ac9b24a8b123c66816a635751b24a8b108b13e2bcb599a5c9e618d23c32c32cab04c8a92c46147c846b1a4a95923d6f068aea12a2c466b1a32d613942ea3345d45d4c91eda702c45287d2da565752d42c4ac8873948f02c4b55d4a88e532ce349541))))
(vacT 103))
(vacT 147)))
(vacT 175))))
(vacT 133))),
(brp 145
(vacF 145)
(brp 133
(vacF 133)
(brp 121
(brp 155
(brp 95
(up (br 117
(br 183
(br 140
(k 8 12 0xb12ca9d8274b50b73042d4a796513a574692ca5b8848c1145212d694b234c54d42d42ba2ba9a91a62a4a2fa2dc5c9412be7e82fa4e8a5165252504a895d235250599792cebe9fa6885f5590ae97d31253c9d07342428c514609091ac5995a9a85f5092a2212ae8ba8de935424ae9512b42ba5f49d8c629567514bb9891f2ce8d6674aeab24a4514bb89496e3985dd5953cc50ae8be8c6ac9412525093a928b29492ba1792faa28ca97d544b28b2aea0b38aacab0ea095f3f4c916517709d2fa5883c8c12a2182c4aca1820872d4b2837887304a893216518251992aeab21752a2514b29922caac85745d4bea8a594a30b297516a3190eb38a88baaca2745a966a08ae8b51892badf9930a291a16a6fca099362c6b09d0d25945746091a6285d46096511a6f987282574b34d4dd)
(br 134
(k 8 16 0x24a2be9e9450d698a2fa6246297a3b45fc488b718ab2aa233a314ba85a55f16e05298a2645ba12928b986f9362dd216245d45a4c51252fe091344638cd1892ea5fcc566c6917d18f2fe3357519b514146cda4a17563caf99b0bfb3663dcb0915f4c530c39e379322f4528631251322949b10e19a5bb360c512513248b46c7acaa8ab21653f42dc31660aca18b16e60ad2c485f4c78c12ee294408c35a47ea961772ca668654bbaea6283b4df1953165dc9d98a2dd891faae9594a404cb220b76455966d5117d3f45742b2a28cda4aa89770b73f5932be0a8a4a654d10275253b45645b96a6f8c295932a6eb12a0820c991513025143122b822448aa26194128c1fac4945282ca87e8265ad1d2a8945234dd05cd8128a2e28491a5942ca5f5a3326a88565a357c17355c5ccc4aa2c085d5576542ea3745caa2ac82dd591592f2ba9090a311a2a4264ba8fd2e5515159b37d35)
(br 132
(k 8 13 0x12f5f416262ab257c15a3145e9329a8564af97d058ab257cb54f42ba9495905a93659967011ec894aacaa21592a25285f48d14a9489d842ab25e98a929a21892940d646a6a0b8aa2528c4a522e2565450c311a0ae8fe61835863235d30690ad2fa5288d1cc2354f4d4c50acb4a14228a628e61351742dca29412a211e9a8e6e98ac8c513b25e5655103c88d3153508f14127a564a1625bd2ba5853b2825643169eabe12a2152f4f4949416242942944c8ad515510b70ad1521869d91e2cd356444d54f3b4df15f2a2314314a8aea0674c8b362e29793aac83155d085015d9b2ee3994f2755904d8ac94a39a5ec4a4a17905d54118c6448359c4d8b33b413aac82a4c28fe26c294d68e69798aa286549b1065e410e1fcad14a2744d8d610a598c58bd09d15a2f46b032a928fe4e8ac93625442826d9d3162dc8d314730572822340ae6b48d3154f4d4c9)
(k 9 19 0x5842ee3998a152c49da0c32ca64a6a0a93b45a8bb95d0bd56461d3b1cd504cd0b09da3e41dab095d4a44bcbb8b717aac8b48aca76a782ba5857717d60430d594a47c96a628548b089d94f5a4ae8a093d2baba8aa11a2645e8a516e3c44a4a0aea0b73241c3324631a2ac89da52ae93a2829fb1229e066b5a64b2a05b99a3b456b225c4bc815a2f450992deb2acd8644c319a5942f4314282688508c5325d308f3445e8e9192e68748d15d4324c56f42f4648748c9734674ae932c893a13614a19221cb30a53a5cd0b70b76f44d9655d46299acdab21912f2a08d199b31eb88b88b297163d810b297a0c998f336e9ae219ab294a08117a2a473132644335653b5950ed17a35633a448730bca82325bd0c78fe26d9127420c628528c917a2f23148126c102cd98f1863f99aaca5ea8818913276b2a325510ed2faa28234a90654a291a2648f0a29512344c8bd2ccd10549da6682a5951910b9b2ab38d60429a2ca8a899a514b30cd2d22a4a1325410595892945b8528b7334ae867cae9cf5dcc94a4fd02a2549da05723cb90b511a2b2ae951314df09d9595740b31d2448cd89d645950c553d51325354943f42f47695969413b6253d2940b897d294648ed4bcacaa2a28d298933215919297aa2928ac8142ac93b4949eb123f45d45d492864a8a978a2a76a8ba602ea528264ed4959554415a76a8a9792913d24a5140ad3b5455453b64419a9293d13d13b06493aaca4ac494513b2b22e2564dd27a066b3aaca4aa880df5458b302c48c79894a4ca9fa2eaaf91219a060ab276925624af85288d1be34417aaca4a32a5142ccbf99d4ec17a4c8ca8c1295593b55114901acdf1a26495d1dac58a8b2a604fd59521))))
(br 153
(k 9 17 0x30cbe93a0c597a68a7a2a276857c57d752ce76a421622eea78b505f57762c63c33ac792eb38ba84eaee63c2c4b531545464322bc96906497d39c1cec9b9e1922fa62b3e09d39c6683389730d8f59c4643159f0274e719ad58c363d5b19153c136c48356ae8d12745aa322ba14e26d9921239e53c771990d1a9e67c77136e083f93a2146b1060bd28ae78e63344d93916ad582144897a33569315774941d22a4b0aee186bf8bf8bc8c92c21816ad592d2bb8e605484e9873a4733345a4605590c311a5a54f315a50f12ba0c95dc3c58705dcc91d2ae93a39818a3a5774fc3a45655d2754f6245fc16e66c619bf5fcc38e617963c2bacd9bf31ebfb22a88a8853d8b2fe2723a57716eae8ba88d2e25e43f4ba8b72c4181304ba9be14a5d4d16255704fd8f2fa13f1e48d16e30c6b5b33140a56fd8b5446045499516e30415431cf110a52b12b485fccfb020c8a7eb4aee1796546258166c5d467d7705b8b15d45e53f655a31792ea34a5d58109c969674c8979655ab57d0d5340d626c2b2bb85bb122c255c4fd696cc732726282ba6685fcc311a62b4a29a584aeb127686284d862b125b98f07698a0cd205b3314688b5192ae82844e8c9574b4a9a0aeb565a413226dab2d2d298a13a2d5195657702755d46431eb48b49875e4b08275775fcc552c16e2fa2ddbf15d4e430c5f48d2d4c52321da3447485b8b531e1da63d393158956d250ba85f4c352c52cbbaba15d2d263c8d1622dd573142eea685d4df0beb1626cd10be86f67c5b98aabb12868ba8a697556c12a2d5790b716262ac20c166cbf8ba93f654304bab160b73341823988512e64aeeae9fa9480b54658b33eae862cbeb3aa280b76555d0fd5150d1450c92fa7ea32d98c48fd0baaba2ba584fd465771892a23f42fa7ea32ad8ce9751fa0ed2d413f674c496acaa1a27a3250957d41)
(br 173
(br 140
(k 9 16 0x2c24eab22b2050952a8b2a1be575450ae9a2565752fa5c45c48d37c28a3c8409523822349d30dbd0544a293a6186198915d67cd10a299f37a5659b37caf8e62ee654a2aca0afaeaca9774e455c14abaa725154f53415d2126486496623cad09132a4242e2cfaae52c212bc97d030cbcb9ecdaeaa298a9a85149c9692a22d2ac97513967cc505b96a0aeb0e5b85359f14d13acd9861515349a91a629be0c317d28c9506d13a2d42d4712cc14a4184e8be0c39755f4a517d2ea4e91e14d23c5345290629a5649b315c11692ca2a25154d17d5045a4a8ab2b39a22ea5442eabe95d424534ba861c631510e65d5791ac574a895915d424564bea8a628629752525093a64a4a1892facd98f32a5dc2ba6488d02155d3246f02ba2a59566caf9926f8be84a91a09d314c93454d17d1512ca16712ebc977514c9504fd0db95133ea095917530c73cd38a29873569d8514a6b2a594c3b1e29a5d4b2abe4b837c528595bf1755dcc3534514a895d504ac94633e63c504a69752b24d4504ac96a1592ea24acad482ea159124c7aca4e45645296a1ab52f2866cc982cadf8eebe8c38f21ab820ee16514adf8560df30ea695973caface598a28a2971564ae85c4baa9e1452a26488d37c2a23f84894661a9a2ea32aae94b17d51535314dd)
(k 9 16 0x2ba768c315d0b2aba4e54d3145d4b289d1da4f5890bab2a32a13a3059f5753505f4c32ee2c55912903155d2fa94b12504564b8941544af9da2ea3445e8b49852eaaf8528bd5453d037e57c2a25691ece8b32f276830c4c85c59f2359b314df0ed14a0ad17a29461c736746b05695d1712fa4687366c6185f4ba94ac498a14a2b44696664a6a848ac86f8ed33437476b121cf3243754503b4528ad5e54530e9daa21ab5d44ed3d57c63c594769755dcfd4841524e4ed16a20e5d4cd15d0992d233e5dc730ba97a9c8d398f2eea7ab204693aa294f2baa68408be91a13a66cbb98615911aa59692ba5a8aea729498a09d2d24fcc90ac96a3b44249f884966212509922fa16a2f9650ed1872eabe91e689360c95a42349f9395049494d2a442416a8491a2b421264aba063a125e8ed17717d2d4ba93aac8618a517733e48aba2d467d092342faae93a3b52909d0b294f244324a793aaea9a62b1211a3a4648cd9871cc3261ce625ab0c319b1cc625ab73da729e0c56ac66b1eac8ca95919b0de992ca94f6fc334614bc94f3b45ccbcab21ad6ac5e9732ce5c4c969d41544624be84eb3663c5949c9755dc4e46253f6545f414259c59d510d117a2a450ad26486696e5f5950d1152152bc859ae6a285156733ebba827e84e94f0c94243245e4ba98765439e37da75645d54f54418733ec4a9e31e17a849755654b4d525))
(br 83
(br 110
(k 8 13 0x1512ceac817f68caeab25d55715952c5041d452ab2bb8ae94d2ca14d33a4085d5952947315928c14a1e2d9a9a1512ea40a821516542a26adb3575591ad6705283c8609322956506088513a4cabaac828a3c91a09511a2e8812c42ca53c4e8ce52a9a09918629446aae52c2eac398f5953531519040aa22ca5d4294c55ddab182122204a2aa2b48ba8c5aa29c83c5872a2304295390812a5890b495d53413a4e4c562430c2749909120463c34e61a9e3f89b54559151151159514c54ec2a459d511faa085d4c799354414aa88a8999594aca96159595574d50d)
(br 104
(k 8 14 0x928ed5447e8a88909da514a68fd05649da42768bd5e45447e91959c590ae94549413a3b54515d2d2594106b382749b146b997f6ac2645e8ed545255642b24e9690f20e6595511770654590823985288d2ca41ace5e41bcb28294e70de39afe2fe2fe5e4410ba9876ec8353d195342ea13a39965272a68bb8a59595cc424b49755fd254a4c51650a6aae37814a5d4b2a9a21214acaa52ab8c5a9e4d8a282bab3a4a2722758956414a6cd692b24e420c4d95d186bc84e939182c4a9a063d7d55ca5b160a31bc244428811cd7f4a4c51a52f25d58f1da3483143fad24e44d94a60423454a8a2ca31262a762cea0869cc7a9e186bf85955731e4d8528bd15726c4c8b490628c28cbf96930cc5565511390b291a378574b49515f5413f50d)
(k 9 16 0x2fa4eb2aab94d0aca8a1592d213a1ccb2aba4e5770d588516e398655cf1ac41ace2b24ed570c118f5d54f53437eae84697555d354642b2948aba6a29a2f2acb562b2252ab8565295740f2aca8a4e8274588795341a4aca525149aaea26a2962f223557274132ac94d26a48aa2868252a593928a28a5a5590a6a8ad58ac9355d4791812b22049aaa2159069132564564a68996ad5d2eacf82fa695772e6ac84a4a69595dc56494afeae9510bb95914d2b2bf8d61cd4b1fc9d4940c0b0eb2a1a30e62c2ea8698b55d2902dd252d4a89f226a15716e9a8528b75950d3041574345f0ce059c8d6fc3f0a921a2345720c50821aab98b2dc730aba525641e490aca0791672e4514a89652a43f0312495712ca86972316548ae468b11aced0b98ae04a49d8d2565890792e6b28ee5b88d14f02448d2042d286965272a694559c2b2869352caab94a53c3f0acaae12926440b165cca78ae418bf9350574a8939534a290225276854484b0e5cd3523428a15139d0d56455c13a5758161cb9a6a316564ab97f4a4990a69025648496235855c55cbf967204e70812b2424b10575590a5162a696559c29ab38bfab2ab96e398358589652b2109234b29061f8ac96e26a2c4102aca4ab982c42753c9b314df)))
(br 213
(br 63
(k 9 16 0x63cd10645692cac799b4943b4c48b10c50688ed59473aa286ab20c5494849594a45643143145351958431434519595450c4a1a21a3354503150d19a688569dab28b28c51d228abcac2a88344c50c5494a889293d425694ec08114a869a20cfb666291919f4fd251195248484956928a5d49ca9a524c514929a504929fa28a48434492aea8caca0baa4ac48c480f2369a55149ca4a09d17a4e5251da43509314132a28d19ba084992a29691a292a32ac8768768d12122ca4e44fdd3494b318919a1e27eaf23a428a29a9f86d175272d2a4a0b4975325252fa3b5093156117d17d08497d565b331437492a323f417d4244258904245098a928dd465590688ed2754d5fc6b4534464d12822647693a28284b7e18934a2845b8cd4343145b8648b74a5254fd5d5dc234738649796fc7486b57711a33a314749815445d2ca06b4d16ccbe8ed5dc5b8b495d17d10ea88b71dadfa1a34e1ba5d43446e9774e4b4b122ee6cc0f213650b660f2d2a4a3365dc2dcb1424c50868c539c5b9650e924a314b28509cecd83b58527a4945d4ae93d04e96620d2566c1bee7aca1be1929297d17a73b4ea8ab205a54d2c268b1219a7e85dd5d29233e5949c975534434434b2aba4e5593152915913f5a43245e8dd18524a5d4849be2ca0ad6b468a8a0c9644d68d149484b7e1b35153f54434e2c25a5452ee929faa0ae62a25a4b29752722b25d49c8a89392eaa68baaca6e80b15f464b165d4df09d192688baa827e89c8fd27a165544ae9750509795d5593b52104e4c497d2feae8665d95d4574a099276a120ed5445449f96918d2babf89caee09c94a5d4d10c5121654ba9327385d52127258ab2139294468a895d2d22d2575592ea628204468a519c4e8468f26882755d1895449c9daa69414355f)
(k 9 16 0x29262b1218ab2863d252ba31ea2a9a1322ca2c47398a425590a2aa218a21a12e76aa2b282caa89456cd610a69be4f4a29090c50204c537cc3b6692ad29d81592ca6555137d2f0648648995655169c1ba8cb1e0a0a322827ea8a0caa4a37cd498b53461541545bf15d1255644354d2ca06296565525025cdf3b452a5e0dfa4a64a8218f324608a09ba086932325a737d595445f45f5bf25e534fd0be95937c15d6fd25165314c914118f25cdd464630c90df992be90d5149f95d504a68ac94d12f1f25645655d17f2fa63c4bc5a54d6fd4527e928a2a12628535690c52823245a8a09baa28df839cb298a37559282aea3219263c438315252347c813292aca0dd37ce75641dab2945145424324c382049d1526fa4a9782052521a2f4c298716526429adf9a725ec58928a93c541545b359c1255a54d29215d2b25d5251ba4d807956545056499574b2a52136a6a1a2d24e4ae8565cf694574574669815649f8648a50c714aac92f515b31450738e6434b2a9a0f227433ab24da4a424c5064ac20c93b54928a0a93246696121aa094d3f414d1452baac82755926d2531415d504fd02755957418e4e8aea12a2a4a648b50a295d2642c4b5375195dc5341fae287e8c53b5650c0a4a5055112510d2ee62ab20beaa2a08102469be1516442a262a1a5952553456467c648cd49490aee1455041bea88875642a2a0818a3247919aa8ab292b4e4d8544b49be5dc438434b298a19121a46965545250a28469a749484aa22a2192a290d3f5410234cd1927e8ae8a69654fcc54a427443569145212132928495a726d5105e86d1024d90d0b1424c5565b35cc1fa374df1322a2574ba9593b44e4ba93d424139654ac9be13937c2d4a0aca1925f469c5aab2ae9ba064b2a6f8544c9504529fa8c83b55127a2726246fa9a0cd26c09939d511621ce09939c794e4c55641392d2ac96a595414355f))
(br 223
(br 63
(k 9 16 0xbe93d4e55f1450c510e3344e466b165dd4b5945dc1253152952ca087e91953c4355f5a41ba3356513562c594ae8928ed52d77165141162b495d53c2ba485a3316af8ce05150d24ab8a9e1772fe948c92f22f25c45bb4a0c9534a0852cc54a58926a29a5049aa3224a4d48c8c58a59a532abba52ccaba4e8435710e7594614a2864dad322928688bd0ceb221d2c08ba594294ad1da345910e96b428a3b5910da94a9eb160a93123a43453d294beb0286a9a191076b26c586fb0286a6ab984358b092ae224ab49792fec7817a979415a49ab26a78928b2852a4a2ca2942bada876aca86b16a68bc95d29e14d30cbc8ed62d3552c68c30ad693d2d28684f431676aca9093518931a604bf85ccc5b02a686048d2fec2a1ae7abea8805f54b314df1929a8324bf98f53cb9862ccd98f4d54b5c55102b4629be3253557c18b2fe46a5e4f43245e94b13b5fcb99772529285f5292be86ad20b9afa5dcc598952c1da62464abe9d94104c8ad52c33eceabe0568c96459d0a59c3325a75cd3557509)
(br 168
(k 9 14 0x2caae94f62c624b28ed14a86a9a087515415cc3b57f18b37c1732954526a26a8696555c2ca90852a1a302655250d4ae6316b2a6ac382126494621a5f49a9410a6965604b390e0c5a9ab3992c3814d61d810c911ec5a965fcc99be0c537c64aae31828a648c08a29814354d0c7863b1686909086b12c0a6ab98b98c599553497ace21a61a9a3b48485fd0d0c3534a508d5fda33162fe59c4bd8b30c53573514064a82a29815cca7a4a13d5cca784258b52d355c43746689289290612515c4c90728cc90a30c3132568a91724953505991a1450ee548c11724c9da028c7761c26a488cd19cc329e18163cbf9872e6928668c73b4a5595cf02656529ac384c9be3164249e8c3a4a1ba37c868c78644b2b0ecaa4aa68b28b292561d4159c14d61d812ce0648a55941d25a5654354d26ac5a9619d322595b130e0ba594234c59814354d063852981625090df18e312c0a4a1874354d4d57303148d1323b50d12f2e21895cd35425576cc4bc574b2925324668bf897b460c91da97b26ab86690924a3226040f262a1aa68c09252129aae64d8638b28f294f352c68cab0a535a309aa12b98d18c88e713529a5946704787e14a3798ed9b1619568c10d645815cd5718b34e1323b44f0c919a3b4374668cee78a7864a123b4c770d5f)
(k 9 15 0x4a453cb49573f410223452a4a2527e8dd4641455954b1b31d3326b8aae9a86e89ca1a4855f18b062a8ab39570c5a6a3b43746694ab28bb84d4aeb1659cbba9655db3066aae53c9b1b313562c26a8692168d5f19c3f41e2c48fd5349a8624ae992b48cd534a5a4a0ae969534a0ace29aa5a322964ecaea421fa090b1626ac0acaa5821a62919535690a69354343747ea32ab8f21812ee3c40a53f5293354b0b29fa908628dd1e24843b49a8a53f44947e941335b30aeae655c9b19d8704d4c55141be14d6cdb714d1923f45051973d451891914654b59caf81daa6860494ae65c53543428a53d4d0ce94f296645714d51955c3246f80c90d2bca9a928be8c94a4c526a0bc98a3c54d2824d51912926a2524d5250bc9814d449529465990192a6a4a11a26464a5262892a6a04ca6ac08929923751961d5d2742ca5cd5709b5740b12caab94b4a40c08de6f91a2c452a9a2ca3021be46aae9aa1a0993f4afa421fa0c553c6fa9a1811812cac8aae0b95954b4d51930457ca093509490a1692e262a8a28a53d250beb0e53cb98b8aae57d353241572ba46a6a135094aba4ea4a648614a290a17331264d5d09b55d353b451451492a7617d17d312aea962feaba521732beae864d812e65f5574d4c537d09)))
(k 8 12 0x1da9aae25d5a71a767c2ea5c4b4a12978624dbad208d5845642325e5894d55d69c5f4ba9690aeaa25d45c4ae9650aeb26baa321712344d4a3425a762c26a4bc619461514948cad217a2a251aca2a2618b14343744e8fd464591812ca2a267c9fae227613b315092ca4fca8ad246b1ea78344caa7e67c175322b49513458f0a8a7e1515158f01ac8d2ca9f99f6cd250a29652ba6285e476886b2259492b1ea8ab239e28a17569c5b966b0969494fd0c8a8a5d40d628dcf69d5150415963d5118f34ea295d0325a754467d5d425355cc24a4fca6ad224a2ba4e8868315594950902d2a798aac95d29abab1214b4949c945033e5d4b35844fd654954129a7e8ac8a58b2aeaa68534c50ba9452ba4e8aca12648d14945d42ea64a827e8326baa821465a4be965564dd46577)))))))
(br 132
(br 154
(br 106
(br 173
(k 8 16 0x66c5458f2de5d417564cb798f1b54f15d15d5e42faae94564c1b444ade9d86995f0aeade928b7a76cf8be9852ea0a35d45d5913a415aba9660b7ab2644ba8b7afaa282decd9a76455d05189730c43851992a8b3a19b544af99f145296be8cf89da8a2d56f23def0c7b9e26c27c9717d0c7146a89913a41364e8a33142a2ce82359d5bcba8c8aba5f4b309f13616a5985194525d790c998f19331ebc8d629628ce906093630cc518c5e4274544575935f4ba867c6d28a31d6f18467d4b23dd91bd5c4a29a92f22e2624611572de6494b14b3042e65c4bc8c6c885e4b88f2644ad0b9aa216f66c52cafb3eb891ace89d89daae564235452ea0c89e24e8ce8c5166468c22558d06299d55c674bc8975145d45145e4ceb225d4632be3084394f0c7a9e5146352d7d2941572bace852d9d2ba92b3e0b355da9063d9167433eb89595bc5e55d4ed29)
(k 9 14 0x2a267caf86f57331eab8f73062a257454427448abab784e84ea52ab860d512ba28a4e95d544beade09357467d6f57c5bc13aaea525f42fa4e94aab8c2e08af9573062f262d6f2e4091634b7aba1222dea2aa20c69d231ece86098ab88d499f5cc67cc5adeab91a13e26c2cc1bf5458b17d2b24959b26d6f0ab13e37e3163155726cf7151296c1afe1735741ee24d7155cba85cd5d5e45fcb98bf9732cc31621d7305191ab894a17553c93055d712ea529eea898315904daba5e4c7b3e1892a2dfb163160448b55fc9d26c13a9d8b573cb314f0ae8872755709b10e5a982046b6a358830c504698a608b517f2749b13b2b253dcf0ce93a56409f6453b10e62d5729e3194ab7b2614f2e6ae8ae8122eaababea960d9966304948645bd31a52ae209d18ed995f05d5cd7d0b894a5d49317f1825f417f5f4c509b674ba94a7baae15d62c312a79820df234bf9662ae31c29e529822cd7d063ab253d2518b28a21c598c10c897f67cc5aae56437e52a9ec9aded0852cc3ae257c685570af97310d166c8aa21915c4bf860886b22528be926abb7e2fe53c52d5906290d294baaae7b814692ab257c57ca783cb8a6455160c19d34267ca555ca78306a89864eccf860a9ebf95f08f10a16a838911120872768697d304b95bd85))
(k 9 15 0x574265572b4628b500fe3c95627cad06913e2ac499da0991263489f31427c5bc8f2f50718209f2b4628cf91e2f55b0ab97a0c9a9e5fd5d2be2ea60411ac09ee4a44a4a755c684c9ade02b5815c5572961712fac9aba0604ad6855706299355ca5ae218164d5d235bf0a59572fe18b18d6f3b4214568768ad1dc27cae8b75fc690b8aae2fa5fc368915748d624c11852fa0b55ccb7b3a5d425c5d4bc9da2965a8c50619a75cc5bc2d462a9655d8f0a916a37e9d86fca131e5e54f64c6376415a2d46b05d5573b45a94227626c6198a9486193b18729e14b28ac7986314630bd18a8c84d92e05a8bd15aceade5d48923d5b0b887488f634be91a2fa5d53d30206b2342dd4b2de2a2488b5073316ab91a0d65bc5bd5f2b6a08479867495a17155cbc855d8b18631830d5f03689130d6f2964785a869047ade61b025e86541423f97a348be8b52641fcb996f5446255d2e25f58b15d2b65bcaf8e62a24d91a07929c478b50af91e3998662a0e698c90b905f15f60c674bcab64b808517c23c69644ad2b6598a8886aae29613a2b5512ae57c2b452cab84ca8a8694ac282b44b9791ac234234a52855b32414613646b362ea2eac48564ab9751cc564a5a1a6185085bd4537abea5e0ad6244e85bc9b4bc26c26d5729e46b261860f252ca89452355b29416f26d5109b55c2ae4689b3dcb331410d2eaab95d122bf817555ca51922dc770acaae5757f10d4f58914f19f3226055d29617f5749104189b3dcb78b70f703149d0e6df95f1ada12b6ab91a1595bc132c0818a3193218a284a529c26d6f55d2f304df))
(br 160
(k 9 14 0xc28cfb1633aad867c9d18e16919224dab25c24cb7a7eaf84fd8d0ceb1663aa23425f4b389504995a26d070f7b562c56711a1856cc6d12a2b4791674a426c8f25cd30af8ee1776342ccc70d313e2ee3f8ceaeed58b9634b383c88f31d852545bc9493f0b791e4fc12e4fd5f0b134d9f1b427c27c589a6639aa12a4a46ace098b2ce1aa1a694aee4b9070b9967624a8966ba9da18508f16914223c952f406755f2e6d997ab496a698a885bd852542cd7537c234ac8bd047ab21332dec29833b4beab62de544b33353d05bd8531aaf861429e5ddb3564d306958b2eece98557c0852f46fb0aa8ad215d2a257d730d30af9a66aace16767c978634c59ab67468cc5b12afad206a87043558967dab34d5d0674c4abad598d0d54cd5f5dc970b71aa16e355591b32dea8966026d5f37c9516a2de5a426d5f0b49676cd513553f4342d22c4468b48428ad11abb92e698df1920beaee56c7915b54427e5b8c295b27ea89be1ab59c59c2d48f56c5d57734ced0e91592bac596713b2fa59c8f12a16716733a5757768459c59d776adb30468b3902ce8ad167083ae65a59d15a04b8b327eb38358b327eb9b56c2b6630a1669f992a885bd8b027446aeece8ad59c342b38b395b5f4b78ad2cc5bc5f55b23d1935545)
(br 148
(k 9 14 0x2344a84e82ccc113aad92636662c648d9ace2b23253b31459c4f8b39a72ee27617cb3b3e499a60284bc99a5285289918262ab215b1422de5dccf8962b65dc77565a50eaab6c48234850691572346198a0ba89f21412627ca1254ef0a1157304c5334136629aa142142498993146a8850c5234c104f88d2b46a92e69aba7684b859cd11aabb96f0d5167344694314ef3345bc24cd1192628b49922dccd3bd7716f0b391a688d56255d4fc2d24997d06a91a17724d9f3155d0629266697d694294ae97d062aba688ae85a59f12a629aa33e5f4d36255b0ad96905297d6259f0c198f5a5b315d1690932faae9a2bb98a18a3440a118abb85dc6b63d692ba669de0b113eb48970adb1e4997d34d4b1770df1773345aad213a33459a965741692cccd0518c72d22d4b319a62b4a1a20b78a3674a513341c5dc266ce97328416f674a531569334ef06a8da2d41aab499a69ab292824c52852afa1792e69299d6cc2fa5dd9d0d5b1eba9a6b4818f35467c2cd95315b308d14262afa5d4ca8be975052b66ca9a23666ab12b4aae0b76243665dd4b0c48e626c9d9773040c492660866b3ebb89b4fcc516918939e5d57708d0cfa9655c9316911a5b82344f89312262afa609a6ae84b85dd6912e1be334334bbad255c5a4c08668df52cab9662fe19acea7e62b66aca1a1be344175294574b395b214ed0574ad93a598be95b2c25a90d0d9a7e1755a42150d55cb7345890ad97d2ba30c4f99a778b39692de1bf1576ccb55f42d42d4b10b527d5905a9823b5890b4aae1822d466a960ad3122d4a156c18241cb52c424a62d6908396aab8c09a53124955b2358f34d3d)
(br 151
(k 9 15 0x6f8b51ab195544bba920b7ab258461452aa26fa4218537c649672ea5bcb895a2ce5bcb305f48d67412ebe9712b56904eade838bf8c90b316f18d910beafe0c6b3b56c29aa2ee37cef1771be13623c28c4e8f26a82c57d344648b39572de2ae59c5a55165437c37c3a49d6b469446b1ab88174c90d16955904998e37ced08d2ee338a318e6a8a793934459c1cc694b794ec28b7ad208329cb7b266fafa528be8be9a216f274639aa8398aa2828474afa0629aa5c4c48e92958d0c50648bd6240d160c25d775f4ef5a54b05a4bc9aa01be58b8236ad2be852ae262a8a0b334468417a335ab5a46accd9073425a56f57c19a2f5790669422d231ce96acef0d519a1450cd5a45dc736ac1cd6f2945998aac8d983224d94ab794f00fe274a5324df17a0c891e2e22746b294599aac282de528c933460cb78b7ab25c4d541c6cc2f5892e235663cc996f16f31e31e31567335595a551494294688c28b4936af8634a52960bf94a5dc31c6fb56b482e6b79a21a262b1216f5dc136d596f5a55f565250564bb9a2c48ba97757d390ac94a5c4564b89a2a2a1a10757c57ca88b49510a53bd590baabe0c7295513b4cd055cb521ab48af8295570b55a4bd5f40b3a4ab497a1511dec985fcc5aa23bc62cb397f57d692955934414a2de668c15640a5545930af8ef55ca2951614ed37d3d)
(br 172
(br 158
(k 8 11 0x316af82d256c872c4ef16a28cab9332dc3a4ef1262ad5f3a492985544778608769332dc7793ecd8768778b487f2b67494a6199a24a12a5a567166928ad93f1665ab12167494c319121a59c36ab49a56242ce2cd5b17f1252fe6695f5a4c329413a16e26cca96ac482d49fb2a16959d2557cb134414ac28929a215b294c3055d85085272529453b4b137c2ba1b425c852f45a8304ed15b2f49f05a9da18f33ead8b4ade5e98615b5144a8358399425e90d0ca912304b52c4d3)
(br 134
(k 8 16 0xba868a8abb8214bb96206518f5a4beaea5e8488bb9626a92e00f26a98e3346fad22fe2d2b9966928a29690d50bb962a292e69b660a316a928852ea55cc996f27e5a4b510a28cd504b992214768429aa6f810a5a9a237cb704e9a237c5a43689d0f14e4a527e6285885ead2356bb9a6c484983357530a3546acc696a2de3066ad3929467cba98d0244d14945a8d56ac975dc5dc618d5037d894946ac4d9aa528929751aa1aac686ab564bad20d559d3f57c2fa6a86a93e2ced9860dd116e66d7f18913e354d9866cb75fcb30911120c3294df06194a66837c4d9322445fc4c852922be889355851890b7986312688e92940973ddb32be5bc15f29463136c89830930c6083294c5136d59aab48bc8a2b561365197f0c69a2c489f0a318a26cd54fd51)
(br 146
(k 9 16 0x34cb50a534437c2b6698b495b37c2b64d9a25898a1220b4afed58c56246acd30b113214f2fe5194a8c8306cf9ab5a49cabe6a81336249b0a292e2951918a6a8599a22840b32c4d11d2c08588810b5095192694b898a57cb797f31e60c99b2628a52d850c516f18c1b4a294abba321922ce57cb7a322dec8aa26a8294c91932a2296c295f1512bead9aa6fb3a4e83dc284b3b5635612a24442b12b492e13630cb7a0e0d598f6258156c26c41cb48d227c448ad9864784997f04889d30c58afa2de56c42861aa22ee16aada322dcb30d317d28c5f4bb8c3274c51770d230c30d95193051a66bbb5a1ab5dc5bd5b5f56734412e225191a620e5dc26c4b89a12e2324e85a4891025a8a318c6b068889464b30369066284e8d31461a6488518b530c2d2ad96f0b35fc9b23cd517709f1cc314d53a4bd06197a1462f4479a22be23c17f5bc4993a244c535409d2c41865dc9d1465e9a20c5274519aa18a354df2cc344748b397f2be02fae659848ace688e92f41367b8d38c8abe5ddab3549757417c2cc9f2d20e60ce27451a0e2ccb49861a21a2af8508892d277aee0e617c5185d55f0c28b4b3ad583f8731065a56f14b2debc9debb819c5a56f3bc9f1690b4b064cc5dcb4ade77851969544af83f8999693bc7930ca50a113a177284a52ce2ccc90cead257433ab493608f1665a4811120b493330a3259d35a5289d1c55109f1692d4d3354cd)
(k 9 15 0xc289d27cd394f0b49ee4e4af9362ce63457dab0519822cd4931425c4f96f079182589a61672fe57c59b0a41c9faa209f94f314af97f6342be5dcc51aa2be63b5618ab7827cb30d5305211732ee5f45dcd518d6ad391bd15b69c26cd52ee15b2d41e44792a698bb85a8bb8b518e529dea48608b518d34c5f4df0d514a14a6298e9caea768d98b50c5b0a1833564b933675510b10a32951902e9363225f46497f6145f4c88c8992ce8bb8276d5ace5dd850c99572fec2afa31630a2ee4aace09b56cbf91e2cd8d09998317f6ad852de19f30621cc794ac98c985f1861a537a99acebbb3a8c93a1672d25dcb157435a344b11920c713e2446ccf7354749392940a530cdf1a21a264814a649a52ee59dab2ee64cd29516b47900da3cb3a5289f4642cc32656c590e0b0a64dab2ee5283c88f41d7d3549d0b113e2646a86aa0e1624e44f8d519259aba62823cc52a219113e31c5fc9d614628b5354314588ad9926f806b6acd52ea5882725d4b116a3c8c55dc32a5a8b156cd33b545))))
(k 9 16 0x59b2a1664a85f56f08f56c3dc608c497d56cd30c497d56d5106b1912fa27cc157cd51772fa5bc5dcb782be4a8c56b58d3b549057cd11a615b2d22ce57cad96a688e9624bd0beaae17f2955117d2c20a8b2a5f4cd19534d930bf986c2ade76a7a09b1a66a85c418aab96f5f4a50d30afafe6ab0aa885f5572a25753d4340d32c25c58156c0d11a6adafa16635464ac2b78334bd05a96219f2f467c8d052b3e61863d6f33e58ae21be334c90bd30a34457ca519235664cc398f192be85298f1a2b89aa17d2c43822ccb39a23a4bd062835922c78628bd2fa61ccf94625c4891a4f8b535464b12ad85e83a57d354448be8a108d0d52eeb883559f5f4c51d252a9eb48b38b715b1666284b9a60b3344c906896634c4b85184b9a65e86f992be8598970ad8b334456cd32f45bcad992b88af8c936609d2d22be4b8a3192e29b362457cc696f15f1a65eafa6aaba928688e90c510d18a69856cdf0ad834c62b3eb3a4a688e95f4b10c521a0234b38b15f4a5314df3242dea88a4b1a30a2d2699a515b1262c25e4812928c8c89ad544ad0c9064af2192b7aa24e95d0b79a615a15aab97f545710ab97f2eebc9ab2b65bc11e4b9a61ab59cab8c796f56d19064ab65fc37c488d35bd515f4d502b46449d544d50ab8a72dec28294a70c5166b7b2618a23d5b37c59c59cb085fd672257716f2ce5e45897756cd33b545))))))
(br 157
(br 162
(br 140
(k 8 13 0x29a6898a0a316a4d8518b5294d5165035ace56cb78b78c52ce53b2a136689ba66479030cd518a5686a83c84f8b29363698aa686189318b09314ece8c316407933e4d8c3126ca98a6e9a60c328c12e468ad37c14ac98972b64786182349b37cb3027d572fea688d15a628b797f3161ab5fcad8ce99331e5fd6f564dd5440f96ac619aa1ad6ac29cbcafeb08a08d0935282b08354b30d518a494f9141375595bc30a564c097d1a2b7839ca51f21265f4b79aabcaae14a1ba4945f45bc619aa47b8219b5bc585ad1a35dcc09362959f15a5f45f4c331424a648d3052b3e628d10b518618a67ca53557956c34c5c821c529ce64867c61afa534d1019cf930c5298a2820c529cad986294dd03c97d18abc85e59d2fa6452515b30cd559c9d)
(k 9 14 0x2b666824c7692e0c32f26a8204b5186669f22ee14e24c2c46aab230d67024c9110e5a8c33a4dd1592ca354768bc8b233e3b4c991e2fa3b4e956cd302f2c996f55ca509714abb81aa3259d1ac5f4e956cef0f90668ad1dabc97164c5e5850ed13229cb286f9ba33476ae2595bf1656ad7f0c58b3324768be89f1ba19244b260c32f26a830c6fb166e9f2b78769590ceab2bc85e4d50ceadee6afaadaa211a3b56f2ca2cabf9ba19d1dab2aee2fe2caaba9a17956409d5e59329aab8534a5029d95564c09bab3859cb297f37431ebc8628d111ab3868afea69a6d98594c51da5346e864cb7a82186769a6d2839c9d1a630cab9650614c0b2a30cb29ba34d6f4d40d1294668c35c4b281a2738ed5e4b2aae0469a259876959282594dd5bd51434838cf8c99ab5645a414ebfa9a18a7cace2b2b785bcc096967c1f23b4acade2debe8b797d315cd04e9f2ccab60cf8d55a43556113ad58668b31f23325a4cf8338f76aca559c2b45a4b0b5608d342cf8ad06a92221d4d0b910e7cace69b6603b4832cc8399a0cd1aa3c8a686a9f24e8b381e4409f2ad9ee628d596106749d3e56f06a8975a414e2a5ab5347cace17d1591d23e56f6b433e7cb02ad9a6d2813a3144fb26528d585e561275773bd25))
(br 168
(k 9 13 0xc28c50c306298666d5955c56429c619bf55c1bf30c6f98ab4afe1223341bab797f17f614850519ba06f58b5bd5737ca54f40312b7b164e9ba618df0df0b78b318a489ba2e5ad030cd3244549d29a8c598753d7109ab166756f2be1595f4c6afe15955c2fe748bfab248aca1aa5fc564c48334a55f55706fd792feabae25746a9723746686a94a14a564669573141ba295b50d535a66d352456f64c5642ca76862cac98a0d55e491345575340c31326e9460a734c6a8cd55c1da30c66afe326334bfa9e57c7715913a304548738ed1aa528c319a628304990a734c2be5fcc539c594bf8afab22a4dd245854345840489bed596f5fcabab21ba314063d7168cbc89f3146aab2ab8336de89f3146a8bcb56186345915fd4d464316528970a52cc5c45943245995b3546546a89f3756f2beae81ba3b59521430c5c4c49be344234619da5284c98b09f322af87b9915bc55db30c5b2227d7f3553d0910c5848932c99aa5943545bcbf9323b58543521)
(br 144
(k 9 16 0x17714a564ca856cd361c19962c59b0a34aadaae1a62cc57c9706095f37c304d326c34c598c133424c649ab1ee1593056f09156c24c2ce4998216a5f476ab6698768c92fa13a4b8b78a116f1da3246b304ef0b798930409334660aaeb4864aeeaf9aa0c95bcce8b30790b11aa5645a4acace2c8244d53a4d303056f62c2de244c11a6136d5b12af9baae86a8d31da0375951824db1202557718959c933046e9a6185182c4abeae80c9adeca936c48ca985356afab28686985f45e4ad4641a137ca51a12458919ac385f461cbe9aa3426fa3214a244d51be3458705e9a2354f76246695f0d0b3e1f2594beb0e2dcd35a41e44e8698ed5e5610d33563343443e4d319ab382f4f930a3355f0d599f2f4166e08beace688cd56c1da664868f22b66847c93a1aa7bade05a8d32ce3ddab3546686ac5fc8f2ce6997ab4ab20991d26980d12649b1921aa4eb12342122275ab19a6155f2cc0c913aad8f76247795f02ddcf33ead95f34c97575250c31821da304df0ae820cd51a23755b2fe05996a434d10c113a6a82cd8b3755726d8902458932acf9ab0b496117d31eb3b561696fd931693025c59f56cbf87c8bf9856545a4c0b421a26042dcbf98f245891811a26557d0dfafeb2aae698b786a8ed19aad8528c12de1aa5955b3a4ef0c2aca5f42c25f437c688d514ac4ab631e7cade0c4982c2aba05fcdf6ac7906a9a214a162488b92d4c10494916a42ca928b52e43e4cd34d6957d3d)
(br 174
(k 9 15 0x1a7051af2605cf0bc96a5a5870ef26a1355e49d0ef3124d4c167c0cab9e4e8c10584cd255a53b577030eb89aa9a8cd0bc93a7785a8cf9362446698aab8252669a12fa498be8d369416931469afa344568b923c628628d3254b2b42c48314691d206a8d362474ade5f4910a11d25ca6a0335b361cbb8488cd59d69062aceac82b653cc51aa488cd3a42f2192564a12ce3a49d04d4d51a24e87485eace699222fa9a19a19acf96702dccd61c670668234b53146ab4a18756d350ac9220c9594cd57c7906b2b22522deac93615f34416a629be4886295f3349d2cc18167cc505e4b526c628c39226a8244c534466813ac4b3e3341924e9debb86a8c91770c96ac9d57d0705e58773c136c48bca6acf84d8d15dc09314e2faad92269ace0932742745a8b90d3245ab57c974940c12523dcac93629a30494922334c503b4aba52608dd1790d59c12eebc8f2093244e9534d30b505998a4e96f00b5234d31aa949825c82c46a977192608519812b2628bb86e94d27478b2a4db1219f5dc2f2cf9a130a5982e58930434cdd57d0d)
(k 9 14 0x599671d234d114f437c634d311137483a6a1a63750d0698ce9be2b2316b79653753502349a8a537c68a229e8ad98b2f2a6819367cd32ca9a93d1a20d1594bca9a868594d506898a3749e8314df4d5110d129a2ca565354641aa9a8d125286b1a6085f53d05498a29456d8116f1821f2698beabe9ea220c296a9ea1a66856c34cbd02949d30eb895937424418661d712954d4649e83125c4c0b269a8295795350d3c4182ac9870698668a7979304c56cc19a698c1694126699ab04ab2a5945282958704d89129cd3314a902455914a344c52ca0a524cd5305195343553d05f4b53542b6be9a23341862e4df1a235615f5f48d15a17d31eafa7a5a8315a516f3bc534b286f8d5694778bf991654b2852bd2ce8bf98f4f55f6ac53587334790778bc97730263d5f3345346a8cd61c1653147799acc8ce15b2f42b63698a15f67420caface3a41865e9f239a3140e62359f0b96ad5f56cb50d50ad29a499e20fe2fe59c59d8724c2e263cc3926326ac96556c2be2be47b3a1265bc57d5b59c2e2469d24499a69826c668a561cc782a54d19ab386a8912b2335a50a908f18a56cb504998f2fa5a8ad17a5c85e8c38a695931eb3b662b2d29222b22ce4986a8b392663c89334d30628ad14a59d4d0294c537cc7811e59d4d294d12a42b2ce8b38e92e467474834c8359c62922294b5624f749569)))))
(br 162
(br 151
(k 9 14 0x63cc90acb56bb8c184eaeebc81772949d564665693a45340e62b277aee528ac96126c0c35e5673565bcf9192b0b0236b563567796f1ab6955914d2ce53d712742b253ca55d4c50528598736cc3344b90e1a2bbace53cfd1930c91ccd115a2a4b48b31412b25c8db8f1035b6e438648e652b6609770c19a3385a4a6b06db8df6ccc301aa528d6306398b319d16660c9b71c324c1986b7832ab494aa7aa21251da528dd0bc86194e6ad592e24e9750b79be16f264dd1572cacc85bc5bcc31726f830cc1b5264cdd5d53505dda15949a82954d0499a2a08648bb969344668dd664791411952cea693a15714d2ee375652d24d8cd5d4fd4345cc0cd565d30528cd5645f5656ad770a555c0ad2957918b6147c8ba971374166e3837c689ba3b4b2b16316192c2986b78528644d51dac28f90c5ae2564294618528ed1aac5975654dd59d514842ca4caf23446fb162ca5e54f0dd0f914f534d126c29a688df334534ac8a7306618498b30730b2af214eb4a9e528b49610b514e29a68ae655c9b16931e29cbf8b4b0661b6636666c0feba97962c1951be6fdcf62c1ba53986b38d18528a9066ae27c9690b896537466b7ec599353d510306a689726c29e4986154f1aca535437cc50c1a9a669de1851931932d249a9e504d514e2d2054b16b2a9e504dd08d06494f12eb48598b9a9aab9362e4d13f51b)
(br 154
(k 8 14 0x1be08f56c59b2656cad93a7c86f966738d3314648518971a62d416f324a30a79593e44bafe4e83c8df16a469aa34209d60cdfade15d5bd8b2b65759b2b662cc798315d11a2756f2cc29eb795b1575f4ae98a6e83558b15a5c8c19651bf57418a6e8c79832eaa6a9e19b2cc595bf03e443314a755c33e599831832fa33eba98a1cebcab66182ea534c553c14f534b7af25f413a1e45aaf2322a797d5d4d516f2b66542ca5d4c553cdd29437c32429e738ac9832de544df2959305a8c31925286185bcb9192528ab92e6f8619a6c28306ba8b8aae09b60d5917f2eab28be29e17553c60d5926d930a91321325282de4e93261aa26e837d7317153c5e4a78b897937ca506493a56437e60c392645bf73c3a454b6ea8ae661a9a86907)
(br 160
(br 140
(k 7 11 0x56cba8b791e32434c689772d425c598599a27e8b797933a2d43cb3a5bc5dcb78b79f2c58d62de2f2ad89723c04e8f2acb3e13a3f4beade1792eee093acf8bea36ad9666a8cf9592ea1652ba7e8e762cad8cf96f2b6599ba17d59c0f2be8ad354b91670688b91324e8b556c09d5dcb3b060bc91e2cc5f5672745aab66a85658b0beaee56c62cc1ace4e8b5374c3)
(k 9 15 0x36667c60c344fd0649fa35869cdd06eb7e7e9662ba5c8548ef1a62cc2344fc0f2df93f53469cc5b9ea88fd1accd5cc0e93bd9f0be9362e65f4b31732fa748568e799a33e7eaf2d382e6cf99a19f11ee087e9a116623d9d0324fd19acfaf24db7ead8b48b89690cd1bad38334f91ba1fab48334f92d2375656fd8b0d0af22fa5e5930c899f1fabcb4eada9e1712f25bcb98b397369c59db32fa6984e86cd6711e568b7854af23a425d673b5510a88fd5cc5f4bbab60d32742e4ed1fabc8b78c9a9e2d2674c1834d9f5e55b23c09d1925bcd554416f584b995b3446f9fa599360bcae653cad96f34c3a4ef0598e95cc166b9b4e53cb3864adea89861922f22a22dc8112a3c8d105bae60ab3b46b1d207790227c6b08116e748be9f85cc812ee5d45488f0d3614468f116e2a4baaa21927eace13f3bc5485445bb6632454ae2749122de5d4ac856d592d2ce8644c2b66564618ac9a63f5670b898d21cba8c32a45c8933b4409d2368b78b396f20c60c0d110edbae6d984fd731ab56d9b06fc871522ddb359cb78c35443b4649fa5999a9289f827e488b49652a48d16f2ce5dc8516a688bb9673342d2c59732de69c332335d927e29a4e4d15dc1395dcb718b2de39a254a6aee408ed6942b2cf85cb7e4fc2bac9969064cd167c565cf7642d249a7ebb85a58b326a786859309333467cc359db334c08d4fc215690c8ae6a69a209960cac96f3742e6e794f2de61859c9704693a08766cb29b334e688d34fcb90b79692ce5cc2ce5a5836cd3f026c4ccb760cb79734fc5ccb79663a99aa882de5b97716924cd10b49266e862d732f212ebb86fb065bc6e84b8df2344e9920871662a462c892dc1ba54889324cd3f50d))
(br 172
(br 140
(k 9 13 0x1b4913454d29437cbb8b39722ce1772ce359ce648bf86449b186598a68619c134a64469cbbb02beace6893a13a2d417d5e4698d1274f903489f162a684e8ae89d37cb317d2fe928a697f344b793a2d416a3686193a699f24d8a68ce97d053aae6957915b4cc9d049461afa2649d06d2ee27459cbe9eea69a25298a051b5634d251be4cc166c58cfab624a16656c4b9a2d58791bc40895112324a304b9255dcb7afe2ee5fc634ba99f17d112518ba99f7055b0894ccc30baa6632224a4fafa177494619332f224a1867c8f21f2a8b3a5293a06b274598970c712e214a51860f20a32fe4e98626c9f04e9860c28c32eeb393a92912a69aa31e132d095d0df2ba4cc9d2ee4c8c91623e4574693422ba5bcbb9332758b06b13a2deca8bb96f574b30b509d5f4a88f93145f45a80f26a9f2358c516714e33a3dc62d752d59518b0c2b16ba867d8567533294306604a32fa5fc56cbf8ad97f5f5751771772ae342b394e56cbf9a619559c59c9d0b33455130cdd)
(br 119
(k 7 10 0x2de2babb8614d506a94a5dced0838973559d1ac69cbb830c5a93a334d50164d52ee529dabc827ccd33a62d5b27eca95d09d5e4b517918a62cdf13d18a689aa8d833422444b566849d355770224c18f26a8c95bc5bc1e4649aa73c19252b564eaeebc83024499a2d25dc648b499316f2ee2f893334a53a45dc8384189312a27c5dcb79791cca531525)
(br 168
(k 8 12 0x1a209b186688a71bea687c89f0d315b1cc4f9864e87c8ad97f30c16e315832b66f99a15b30c688688c565427c6444f93a335793542d2528990a51326e8688c30688dd26c619320b49beb289f16f30ca568c14a6889f0688c5264c5922344638df294e7186bc84d84dae61724f9650b92de619da86830cc2afa1be344cd21a32a1aa6f814a64aea354c33746ac30a52aea1923745290a2b64c9da9082f2d5ab60b789999ac79836440cd983294e759cb78e6e386f8314a539c2d2f09ab3226a839c4f831c6b1666a94a0b33545b89f33443ae6d986ad8f30666c3b46686a8cd13ace8344792cc1b45998a3565a50d5ccb7936053b4eb99670a72ce56d8f0354c8b6e12ee1b06bf81e59b2d260d6f30d25)
(k 9 17 0x4c85b8df1bace8688df5342f23b4790791a2638df294618cd17d0beace7b85281ac39afe4db5633a192bc9812fa6547b9690cd13a0791b4e704e9367cb56ec8ca84d8a519acc8398a696926cf75c41ab186be95d13e4e84d95d3dcd54943341eec783344e9f230dd916913630c6d07cb2a5fd573441b4c58c337c1be4d8c33551b0769a20338793b52527e0571267c859d8337d1b33427c768bb89304c9ee1f24eafa01b4f75ccb7977354768cd0378a73065dc9d16a738f24d85f4264a332a4e98613a1e42743444c9aa2d46f9360da2746a8df16a618344a513e1a32f2689f266a3662b4a06aa4abe90d0d10d59265a99a2d25d4d585e5732ea675c35bcad8adb56cf83e4a73565bd8b0f9664bf8d58539ab76d6526c19d56c592de2b6c884e8dd18a539860d116a30cb11da0c33746690d2ba5e467c64cbe936334ed485770356be8da6a90d0d51f21da4e85a92527ccd0d59932b6cf8b997f62cbb9362fa1da2fe594dd29c67ccc97d56cc369c3162b64d83b46e94e322ad986e783b8c9973654354354499f25cb3e2b69f8594b515b2de6183546acf92d4618478c52542d4688d5132b2b4629c768d08628b5172539ab4958f0cd1a23545a8584cd2e45e5ab5dda50d1aee0b498ab997729cbf8ab82c50d5ccf70c284c8f91ac868c567cbf8ae97921abbb560b51be6a85f49e9f292853925434b907c96a2ce928df1da668b48cfaee29aab85e57318b55c495672ee0c55e4b397767c4946e8c521ac794e5fcc36ccd3))))
(br 140
(k 9 14 0xc904e89534455c204be8c956cdf35456c18cc90bcab66aa4a2ba56cbb8ba9832ee344b33741bec197d1830d55e59f039c6d0d5ac2574dd29c5a4205392ca68aee17d2f2cf9750df1a259aae1926842057d1932d22d2c797d1692ea0d51a63cb5a5f464cad97d2ca68b42368698b097d274f953cc50be9ad15b3063798a13a5a4ba98317530627461354314dd0c514f374a70bb94f0fe1cc498cfafa594c507bad2684a887b9650f72cacaace1692ea7b9652ccdd34431464831459ad20e621d672ee688314790bb93a25c2748959c5f4bcab66aa4a5281a24eb423c40a3166b39772740f22ea5e4a3684be89f2759b31ead85d5a11e22ce5fcba93ac19aa2a22965dcc18a5975306c58d60d895d274ba8d31ad6709d2ccdd1572ee17952cbb82757716635b7e0b2b66294c79bf59c5d5770c297566cbf868b1eab94e1be1be5489d146c1828cca99217530acd9836845dc3446a8d35e4ca88d63c6dc2a5b95f55b314c3)
(br 141
(k 9 15 0x31655dbf0b709d374a706face6cd8317d306ad98a18a31eb38c1ab6a88374be8c51aa5458b19f56c55db304b2b6c79a618b1eea78314f70dd1a2314a75cc34467c359913546e81a2698dd1aab4b2618a0f24e8b49793445b8df5948699f1511fac89921eebeae614e34462aae17967d5b6fc2f22e656d251866a8a79ab2ea3dcdd1572e66ac7b8bcab668b1e18a1be30cd509f9be30cdd04e4c521ab995b3458326c2e659c20c39b7e2dcc505a55115286823454ad24e4c53442e23455129e0793bc27d511fabc8df98f0932e659c12ec79ee2cec191a18a345ab5a49c9aa0a95a41863ca723f41836fcb398f5a461868854aea64aa26e94a0d65f45b853c6f8c36e41ad7129437c6194f2041251acef02a46b0b759cdf17330a5c525544c9031447b1e60cc30b70b3b6e60cc5aa26f8584be9020b38e6be9712c253c931671125b9a27c87c8a50b9b6627ca78c31e41de1a2a89022a5910a91a215123cf95f43bcc95e4cd)
(k 9 16 0x67d6705f58153d9314b16964cd5afe14b5a430d67046b02adb1e2f20f91cc1aab986894a3347c9ee1be09b126489aa9fad208111a668c19363e45a47c8da07b8f22449b355610c90b49021d25289b3dc1d26686856926d3f5c45a45c4b4a9e5fc3b430cc51d2b98bc8bc8b730d6734db3059d693342d2409d21935fc5a58f2b62d2ce8b48f959c17127ccd13a749a607924c1269faee17713eb48e9204768604731a65a4c307b8d31831a63065cc409ee3c8a95a428c0793dd612e24e8a93e49b315a50c19775e41694fd7713e30c152b494a62828d832ba0a929469ad2749de1830a918f3226689b5cc21cc7ace04d966315732b659cc971c2f231e73c2a5b75cc63cc1ace6483a5731c336ec1afe618568749695fc2a4d686a8c8b7e63d790c904699a31cd515237c14ab48c9344b303c8c926cc50a93a5730358f1354628a91691524687b82a5691924680d646893224698f7354cd1cf0c888d19132a675696fc37d7f6dcc359db354408d13a7e8a93441792e69f9751d439c9d3245a4dd0c19775a4bc85cc8d5a4bc8c9344768df2cc0d11be46ad22e660cbaa72368275771732e25a4bab266e98a1a23745cc5ccd123476aa21792ca27c589da1625dc810344a75dd6905382148134569234d302feb89925e4c50ed067d8b2ced0b7e18b2feb49652f2d9852ce78568be3f85a47f74c5c4bc96529d8f34c63d7504e8a963c1a22a5911d2df81ba344811dadbb060c51ba40825d7f3b567544c317913f5a40f727eb48b3a7262b4a37218f31432230c9115208d244811ad5c4d10812e26ead21523442e25fd8b39d791d2a884e94f14f266544dd0b4951374274c937cfd2950d)))))))
(br 172
(br 102
(br 119
(k 8 14 0x1571a216f574ab9da1862ae4f8c51752b660d4d04faaeaea660b296a504199294b53a53d29a8d85a4bba522ca284ed4842ea60cd598113eaf8322c795f41c1293558f2cab4ade112204146c88c92424e8ae9752d23caee15f2ea64cb78c0aee5286449114a14a26cc917713e3ca0ebc8a68a505bd6930c3f8a35cc186b4a6627c3f8a341c4ccc1a9a5dd910a51832ba5dcd5b0a1771b44cc6b4ae8875bd07151295917042d2bb9333026b56f3064a4c08b7a66838b99833025dd4d15f23666499abe5bc949ab2ee5a57504f8e624c4d8c3544a56744cc5d49088d9511a4a52ee16f21c518bb8fe20421c3f8732745bc9993683af25082d2baaee19530657cba9333025dd6914f2ea5dd932940a16049d2d22bea8a9a74829e499422d26049f09f41c19c1fc418bb8e62eea78f20b79860731e5772cace94f5a4a531525)
(br 168
(k 8 13 0xa0b2a4286894a31a30ca09aa9e8614324d51baaea421f20e66189f0a131631e6189f4cc0c5244c35942941cc3f98650430ca0a662664fa7a13e594a08998c75fcc19852fa59d65175166a08d613e55d7301e4b3985295330fe619da8883553f14a2caa082156528268829444aca18b112b2a82354df1652ea36a5d56908916ec29868681cd2f1aa27ca78b389f2be356bf94f6cc2942958509b01cc9160cc35346cc3549b16f14661a0ee18bca9aaf98f10e56c4f96708729e26cd503babe60cb38b3b1e61a6605c88956c59b4a30a2bead9072842ccb399290860cc794a34c29e3889b08f5fcb78b72be63ca518f2fe322654a5344c37d41e4449b55942deb3a823265bcc783158f2be59c26d6f6ad2f5a525)
(k 9 16 0x1335dc2853f17955c3b46193e0c132abeb0253c4cc6f94f18230d692ca073535292ba27e868b982854b17718627d336042cd5d0d58f23dd694942ae2ce9f8518b546d3d0488892ccb3a4a15b2ccb385bcc318b266b39651669e85d4b3494df13d2ca574a08b515d2d25d5253a42deab9330ba93f4cd0724a484ed0ca9da5943043044f8b53b42ee5a4d11be3b40454fd774cc182768c327c27e2757717560c60a9ea6a2222229a27c27cb320e4084cd753b525315a50abaca494495810ad96a55d7514120e6ac608dd57424cbf8c5b5656d2105aa22094aba604b52d25d50d05aaba39eb2a42bb86553d24a0b51869e94d06d20e92b025d41752d4a78c34343566a929495691254858f16519130c2ca9e84aa9a688595113b45a4356b49aa2de61a4a53c2ca53511242bb85055d060aea484ad9da2b65752569da50d52ee344a09790d15343469f9675949285a50d24aa7863cb997727421ca1076b1e14d67c59486a7e73d770ca95d4fc63cbb97967d6712553c9374c24a9086084f9baae87692552c0b71fd7f2821732eece892a9a5fd9f5a42ba484b49aa6fb5605fd3f3544f869d672e6a0a1a0bd0b392627cd55a4aea4a7bb666985bd3f01fd9f4fc3443b47318d6442d26894f14f31474b4a5d42944094299aee14f60429e4aad255cf90998254a15d4ed27d4d0b79853069f85a8df19b4cca0b1a9ea22182355210c1b0a1ab674354a08f22fe1675059d34d6909f0b49366a83365aade2f2615a716931acea829f9754342ee1a690852a36c086acb7aee0d56ad4d0d51a683aba1023245285289b35468cad9ab34d6915b10730aae8ce86757729467cbb9ab56d331335a5754955f)))
(br 92
(k 9 15 0xaf96f06b16724d390914a457c10a5946512a544544afb0ac596717a9086345e95d465350b496734474911023c9934c778688e9444b50698ef050b163a4b3aa28d9aa9e818d4d4a13049c862d3905a9be31d650c585a951614df5d5113b404b88f68cb997a6984e4a8a7a574d51da04b9aaae8574368cf97f2de399a61226a97a3b43064cd5f1da169294aea9e0d55a47682752103457d1b5692940da275213e57f0a526c699a65d4af96a2424eafa17d27426dab0d118e3997a133274639daad91ee080912ee4b9aaae85443e4b2a4269834c7b9226a97a3b57905ea42186518d98c34cc3443b4ae96937cb702444b8c32d2a883689d484bd0d58f74857d1772beaea320a8a7a574d51392a25749d19f15b30cbd34d6715b2d216a9a8b709d06d2d4d33a5250699414e49082d49b06a96aaf8688d55442d4ba96517a2520f22d4949366a9a6b48618698265511362d4f70489a626c5ab566a8ed035499544699352be2dcdf0282d5aba4e4908a734d770bb93657c2ca5e8950df28212524d5f0bb95f6ac49b82624d534c10a494bd0a08df6acd55456925c2d2428b48b49774e4789361ab4e4ab96f11b12eb484856f2dd5f0df24a34653c92ad21aa31d855441bea8a6a52816a6a81aa5a8529e2ca9a230655cb496f37c9b0bc9850d59832de5a9aa5d49b57c2ca2949b0971466a8136b290a1832de4d9aa6faa21aa1aa595411692ba5d4bc96a2ca5d4d117f09b69c2d4a7b1e7b8b48b55bcd34fd0d)
(br 97
(br 78
(k 9 14 0xaf9572ee6293d15f27a575736549eabe222aba9a18a494f90a694644577344444314314bb92aa683155731624a4d49eabe5dcf934c5dcba8629352eaa883155d26a434a317333e484a8b2a175544bba224f4dd15126a1222ee398544a51f23f98a17741c7c9a61a65449e9251511ce5dc7329e2a259d39534c50d319f146a6a1a688bf96723232a9083588c98a1676250d6344347518a4d4a307f16729e62975444434888c526abfaa24f4dd29c5d46f4ba8519e2a5868ca78bb94f494c50a79362dd890a6a366655f4e463caf8db8629be70ca31ff2ce37c4b85fd5f2cedbb1aa8b0615d434929211c115d494888928d5485770c5a7a2a286828c9b2a2909ba27a4d4f906e870c91495510cf99b14692aba485075bc12534431e3c97d3226aaa20699754946e8ed52c4f5392d429a7894b12504957726d890c53bc4955f4e59f1110b399f46cb7a7a3b49ab1a1422ee68dc11a60da354518d34946ea42ad86552115144432a6a85dd1918a6e83bc62b3683aba16e0dd1be3b45eaa288a9a1a29e8314df0ae96f6f4908bc9672baa89aa17759c0795dca3314d149533)
(k 9 14 0x1ba15f2425749a9ba48857c9aa1a7889e856cdf3b46e8f224a18a688dd1aac48ef28c0ae98a929be3546e8f21aa1366e8ab83750d5bc0b71363c9da3755b37d2103f98357c9a919086b124d4354314dd464a33c418312956ced37c594ad90d26a464d508cb525f4624afa726e96aba8167534c512e15b314315250a5434a33443c426cb5048abe14662ade29a18f5349e9462d55b35427a5a84346aa422d56f13d56cdf46c354355190a743414d4344f48697a0a50f2a68b4a1a629a21121e48685e93d21ae284b96f2b6c895d3542ba4d4b28c51e40fe22448a1a688aea724bcdd28c4cc3b4868529ba9084f486b22574434ae98a14a4e4dd244df5442541215949292e24424225977254b10dd03196e4a86e93223cb50484b13b40672446d15d41cc50c51512ba4885d4b38ca315390b12723023449143425521374a70dd1f241cae82f457d0d5a42f4f91ba5a85d4dd3c56f0dd0dd0bd1ba355512441955349a93d63463d693c424aa586ead21252f4768dd4e4b50bd0a116a0eeba9da3752156cd3))
(k 7 11 0x1a229c6f98a0a354431c3bc315390c7545753b45d46e85d4d2982274c55351126a0628c11baba8538c15a54d06e8d53c460a6a8c8358df1da464b52722eaaf8b4aa26889c9aa17a3246a8ed284544274c93a413a5a5511692fa9c98a9289c8f10c59834e4b4abe1693c45a44e84eabe9c98a14b2de78a6a17d2dec98628d51be60d851892fa614b28c1b1a6e9690e72d231c2d2629be10a27459491374a75450d))))
(br 167
(br 102
(k 8 12 0x24d651935a4af849aa231a2a25bd0d2ea1792ea498b297d2ea649fa2ea62d4d46d41064ad20c7987332b29715a4a506991a498815a452861d692844cc24c49aee9f8f709f8da40836a469ee52ad2628b295f2ba30e046b4a62a663066353f5c58f32661cbb95f18f126366b88af8f72058d15f595693a54d0cfad23b456cbb8544b4ab65dce921a4487689306d2e25d4a116f2ee868b79752ee60ce94fc5a4c195f5354149427e694b4aca27e5e45c4c085dcc7a7e595696954d0e90b2ad252a4a1652ea56c92ad20b49822ea68d775353357c13e594529521a2b484faf229a36a2dec29755dc306bc85298a17752c5d56962d655241835d4ca856aca9f8dd504fd16528213330ce94948695f18f306614b4aca528b29823e407f0a313e2ad8b1640c50fe61b0274aca1862943c8e9434dd54511)
(br 92
(k 8 11 0x294a92d45489c92a304c2aea0c70a5185594df544b09fa035b025a8e90fd37d354444d47c8a50fd0d52b42947c91ec589a95d28519192a89692fa2a2312aea6a5dc8887693f1352945a4f968c37c7685dcc71392d26f94a0a95053f1f22fa8c9510d318d35049a5e4d4a51650da5a48d504aea7e0b4afa5a8bd13a7c91ee08a883195d4d4548a082ba5aab69a9a674a4a0af8c137d510baaee9c8187594fd5a4af971189182312b497518b2ee60d5f4e52f0318c95a45bcb4a7ea086f9932de16a5446f96f326c085c4932de296544c996f18c37ec2993604c14d50d)
(br 97
(k 8 13 0x5d58b314538bcab6a694106eaca1792ae9c9691ba2ea31e5f4911f260c122788b4952274a53154d0f12fe306ba85d4c5316ab856cdd5753546456cb48912ea0694913153905198a3a45aaca6e8bb97906296a2a57509d544ed060cb55d43145e83162c93a6eaa29aa221be34c5a4ba95f2ba06734c51ab65dda31830994d4a684c9392d25289c9f21a6ae96915217ac0a9a2442d4a50a6ad27c942e085a54d06054d3c4b48b4aa24e4a50b513a4e4f931429a518b51520fe11a5a55b2de699d2928a08888d32a23162d4539772dea0ad24d412f2beb4a72169595511514d4a515f091544ae832ab4b1257c3065bc91545410b896a1461d248aa29a9ba15f3c4302b89754cc0afb024e9923a55d060d9f0df4cd5f4e467cc38314a318724539062b1663cc397508134cf10d31a22ea2eab29331b446ca52a5695350d)
(k 9 18 0x14edfb2663d6918f1c15a58906a97967c1ba49b16af86543458964caf9770d295f5f4c4ad237e2a9aad096535a654355bd5a40bbb26788be9932ca60ad21b55a5396942fa9c878ae2594304142608304a73c5a12ca1652666093636a1a23a5332ca54ad2c486097d0c11bf18e8d9336040c5b3e499a31d2609335a55f0d4b1613ac998703c9aa37d9f2be302b28608c3acab49faa69511650c698218278ae2199182b28c6ae2ab8312609aa3125bcdf3062dec983544c96528c26474aae1327e9baa8a6a86818a6e8d51792ca3c42f2c5aeaab83043dce73143041840d6c88c53049335429cdd5a40adb3e60cba9ce6284e831c5192a378499ad3062f25d451ab6309aa0a72ea184c537539534374608ba8304adaea628ba9aa0f13145a9baaba6a8c860c375893b43065a46e86b11e2d2374c5594af9fa0614fd5d486abe18337c748ed0b48c5304324df3f40fe5bcc798328cdd5955115f4e4372524c53266a4748464afaea6081b539cbc8afaea62982b485d4d298a0e0b0236abcb3e644baabe9c8142608ba93a6481cc498833044e8b4a7e6285a45958b28cdd1da16560c5d55f37cfd53452cb797907caca5c40c5b4e63d6552cc8aaec086f8dd0adaae73aea2ea1fa6f8518c5189132869ba3a5514d51114d0d51bed185a4a89393545f42be549da2726a9be27e5a457c5a4c09e2a69392a2688544ad98e16a6a8b4951272534df285c10bb95218d0e70518d2688c9152b4a9a4d4f11fa26a32697aa24e4c516506ab0a64d5127229a5dcaf813668b0e97ad2868a697d14d2ea5f49d1331512ca5a446946648b51392a22fa534b29222be4d4b515128cd53a525))))
(k 9 15 0x284ed2fa77aba30e34c5b86498330c19261cb49c10c916ee79de12a1da4f9656955d07485d473315a54cd4d0d119d6cc648ba8d30ae96a7ea961a626c2dcb48c93f418d74c5e5ab4fc9789985a4930d532424c5b96a2d22dd334fd9d57d414341333b5750d31fa5954b2b615f0b798a618d105298a1992ea5aa7e76aca03cb0e6e96912621c469752ccd105aaca2842354b3b4999faa485956915f2ea16a2c218566cd1abe59d753b4614b28d28a9142c69694353f0c92d215f2c259d7504fa1a2a5654fc344694594c6975306af9494fcb33f541054aca3625e4c50b298a6886285d5292f27e9da31a3f41665e58d14618a7e9a216563421c5089513e2be594933f4ed4fc2beb29750d3062b3e1fda530c10626c2f2c693f1cc6acc693f594c505e9656ac9fabe0528b22c2628e6595a53456909fad209f98ab4b4a14a314bc8a11d21d23459157c5e4b08bcabe7ea66a6a223163bc2ba594d30254ed16aae9653f5290182b79873b4fd069aba0c1574b29fa94a92908648778d59a32ddd703559d2ce4986057f3521023545bb3a59dab0b4afe605336cc2a47785a4c56cc2cc6ccc78ed315a558412915262979695110c6aca16620c4f8c19a33456957c1fa32461cef5940a531e358c53bc31418a528106d9b3a9f9753bd690ef04085e4b49025998a3bdb357529013ed98d14fd692ea88a960ee20c4d8b49612ba398dc8c75940e65bb4a2f23d2306d1ad24cd5f15d0b99a25e5690b095d2e262b4a0bc8e9171315b35a4ef61c0c91e43bd291a2ae81d2d5abe9993a3025c41d2aea666345c4408b89a2b48749671691d23b44f98ad283685a4a503c92660c73314ef15d03a5833565e5812bacf8356749b96046ad7963431a60cc8b666ac6ac6acc1b3ed1ad2afa7ea68b38b399d2eaaf857dab5341a559c1ab3b4fd2de59ac21ab3067e8c1aea2e660cd5b1a30659d6957d3f50525))))))))
(vacT 95))
(vacT 155))
(vacT 121)))),
(brp 145
(vacF 145)
(brp 133
(vacF 133)
(brp 121
(brp 155
(brp 95
(vacF 95)
(brp 99
(up (br 151
(br 117
(k 9 16 0x2b24c8bc94a5bc3160d995a64b565bd673f4192568bd014ab3b56a68bd31407f62d4f2de7ead207e96962d650bb98b3027eb0eb2862ab25a462d7524c6645a5751fc2b26257513a11c5a47f5bd4b1930b49936fc324769935fc7f30e0c9594b8864b0e5fcc99260b294d5a4bcb7e3125657f09361d4b0c5821cc961db31cf14a10e0a921cc917ad9b5617a169192c58f12942845a4509892945e96531432a408b899525c294c3993302c495249ace1da11e52814a2f4cd564a117104c89d20c3f44e90e2fe5a47f62c3344eab264adea8a4a1512a46282b26295f5bca8862cb78a12fea889c952315753d43241ad30a569922e4ed14a08f2d4e1051ce116224cb514a62a8a2de24c2f47f0bd54412a418316b4abe167326acade1935bcbfa8e5a9c29e82645e98a02dede95a2f4c96241ad2b44e94f3257105097a315595452501fc2f2d5893172cdabe64cc39475443025c5bf55c3265643023597d57cb505e48316621cad12a2e4c95bd354242c2768c3a4a1652ea76abe0325652b2c5862cc90bd24d67066ab233a35a3f992b7a4a14a7a8a395f0d10791a25499276aa21950c95dd65020c342649912e4c0b0eb2a9657c5f4b482646899212e1a25f466992c5acaa485f4c917d3b42e44b84389912e24cc95942e45e8a1655513f521)
(br 131
(k 9 14 0xe114a16a64470ade5a40a14d4baabea0a121752d25cdd30e118a3223855f5bc7bab20b114a3849a8c55cc4d56f5140a8acab78f7334779350ab5445a94a0fe66a8a0fe5bc322558b354419aac96914a498ab4f49aabe8480fa3f9a20de5183f9654946294a2b223c4b9aa3582d5652e20ab142a893957c933d42b213aa8ade0a157d3d151514e10ac94d6243d4b78ab544425351592e6d98359de0354ab12e848d61ea27a4d509028464aa284b5649abe1bb160345592827a96529a2d2068d097045cab2b7a4aaf8688a50acb3e61c9314b29ac185954b05957d24d456acef0b7ab22d217d4e4b4ab2948172b4ab252c534b88ab2de2d545494c50285695341dac9a8a70aee05aa6a3b4315774243bcaf8af9832de7699a29a264668315592ca5341a1285592ca9294a109494669926c85bd3529a5142d41422942d58b4256f4f4e11cc1694f42ac14247b86a8b1630e272a69455cc2d2514e126a544a70a49ea4f41c2b4a9a4d46055160c1c24d45094e1a33164d4a71bc3162843b4a9544708c1a6a2383855907305190215644b16a881da4f58b5446f73c27a2cc47b0606f2ac47b1668d5f5bcc3)
(br 187
(k 9 15 0x24aa7859d4d2927a85996f1060b78a549476a123d46b1210d599a1aa495095a42953924c32a2d292a1214a504a15d4a685bc6b166929b22425a4cd0ba96919ad596f0c32ccd11fc5944958129a0a53d4d90ed30229a5299a07a8cd0fed596f20cd12a55f053a9a3d4c183d81fca519a2d5a55144a4a48ba9ea17d2954542442407f07f29cab294d112914a66a1a0ba8588d517a2950956414ac3a9eb482954f0b496524c53476b4a66a962123b4294b48b56cd45494c507aa726acc18a78c9b061122944b84996ad5a8a19a17d29415925ca53b42d44e99aa28316285a3564316689ab19ab29ea908564525752727a80c527476ab25a5930a55f545424326b48d1993514564b29950a51a2b48b48c994f514c3926e98062981674c5ab266ad22ca3354b0528970cd13a5aab2585456ad253bc494494a49392943b4be82f26ca36494a5514165292909a253ca0868a4a7a8a094518114f5a45bd4549405aa92b2b0e908a29210b29475d4508b35051b334fd1650b914a28c5a85582e4b490e28cc960c0990d655883166c9967083335475143b539050a8e52c5a5410c905394a51cfd5345a4ac8a399a59c20c2cc264a71ab0a52e5cf1e414eac96f061b9eb393a64a8a8683142b25a8c96b414a2ccc94342ce598c93b545424e1)
(br 180
(k 9 14 0x2acc52954d53c0d1142628fd5342e65fcc1b3e30c2d58b4f4e100d6779671665286454d384d507096a62853ca51a221c2cce13f54546c30c62d992ea175335ab06f97262829cc517a0c1314d50c495257c3f58b50462c5383f59306898a5395f07eb263525098252a9aa785286f8d10d11bea69592e262a8a2b262c52945051992294594948a50b39062946cc59b16a2b323c821c35992042952a694564450468b568d82ca64a82052b167ea9ac39c28685a814229455b16a8862cc997f5447f0b797f67cc99730409662958b3145ccaf9de66829c19a2f452b16b7aa23bcc30545bf5fc0a774cdf912c582ca649fa1fa5447b2e41927158b2fe64c654c9ab21b554462cef18b1cc931513dccd1a10629ee18a538d51ac6849361db32be18a5d414e62b423125655164c3dcaf8655511513dd910d99b217a635510d93f4a762ca553c0a516653cbf9733ddb30a694f62c295733bc192be9413f431664cc88408a51aaca8d9ab25c567052ae219aacadea8a8a9282e22c4c52b43bc4b8e9052942708708ef17d2b2af99a14a0b351c326c4ab2708af9932e67796a9e814264a8217a5047f0aca522f46a98a2be51c61462942514514c93850d17105299aac8354528d635649abe3165bc33ed98528c902b4b117a295ab25d8b57cb98fe1ab33e5ccc5ab218b312528bd5442c42e2c6853b4252a9e62804994adfb12c985297d62c316d58528bd33e49abe0418bd6cd595ccef49509)
(br 166
(k 8 11 0xaf83c57955c3146f8a71da3454501fd5f4e45c4b9a8a61829cc3aae0a759c564a7861ace4ea8a708d58285ab59c61828464864952c58285b3142c492ed5b1630d5f3d418962d651515654b29e156294778295ab054b56498d98c329d51515251450830d118a294ab181284e10ad0d13d4508b395f1672bed592e11e284a50976fcc195f1267a85199a1bb16192504870c5b025d4c596760d510fe08f60c61d4738411ec1abe618a39932be3161c23f4a332664862cc9b8228ca153d1b)
(k 9 17 0x52cc1a8a28a708b79594241672de7e935514708514beaae524315594258b07ea8a26a3446aa1221a1da849c24382de55d094d45d4b7abe1da28a869c2618212bc9261ac4345bd3506b17f23cc55640325091ad6f2faa880dc6b12629c77ab255d8b084aae2de59c59d8b1676cd5106b3661c23f8ef564870628ef26a495750358a728a5650d55d4f15728e5bc324528e13223b45bd5716f59c21a238673b6acb16016ab8a6a5bc9ea12ab9672b243966c982e4ef18a4d40c0942b8957052b1257d394354f0a8a7a17162cac855d492b2be83bc688fd1da6bd8b5952126a7a89c8778c54a4a48604ab96f5241593bd491674e5753d42beaba1a2fa30255cba9de9e864d591bf1b25bc634b7878b4252aae9aa126087693518a1354354f076a427a82ae9a95927ac09291aa848b395f0c1ac255cafb3e1835146acc195f42415f1fa5157d2c42a4af9513b4f562c3d4c303b461a42356929ea15f2ae9aa126a92e1ea4947e857d0928a1fca78ee3140f6a78b796718b29e3f8b3b663994e26a14f284fd10913a514ab27215651a9e6285145450962c618c9a9e52c849454d429e509fa315b30c329e25d5f1ac594b38212a8ace595b315116f4255f23c0a1484929ea24aa78ac95729e645453bcd509a89a95f56429e62a8a868544baa9e2a256477a8a929ce1423144782a292942093494c93bccd0c59814f41725a94f51414e4e85a8a12ce15f2858b4f42ae17f366694a10f2325516746aa6a84832450b02424948285094f42ac29c4c992a2a1a7094a0e1564a28ab96f4241c24d4768b52ca57d6f1ee09aaae84b8ac58498f7070ac2cf82d45bc2d58b4f4e11fc2a2585450ed1fa434e12b2d990e0cd1da2b26aaa2212565352be16a3249a8cd0ab9592d53d23619a5150d384c32cd85))))))
(br 175
(br 102
(k 9 15 0x19f2c53d5a5090bea1229e3ad514345a4c28bf9d69085a45d55b0f11aa186354a1172c2a1a0b55740a16145aafe38a1ae284f8b50a1434d52c290876850aba1d65a45a415661aa2ce8c296955d0d058830c52ab6ce8e23a456d614253d1753022845988485e85094ac084e8ce9816ad5d16f0a51920f65ab565fcceb565bccbb36baaee07f294588589062744248d8688a517aba8d52d442430ca7aa214a2cc2c46196eba992ad8ba95113a2de1fc4f9560d520c3549d2850717719d2fe6a831653c833555119130a27ac582dcc3133356bb8589aace8d5afe84865d771772c5755a5255640ed65c332705ab46d75068aea6345d4fd49c1eabaa66125564ba8366c8a4a575270c6b565743f46ac9332e8daee598b388f3064f4ae82f4c59c54f4891770b2b8259d8b0b10c92b2d5aea0c91266758b5452505dd956acc5884a6686ad218516930ccfb3a2b267cbba1a15929ea8a4a0a130d1b56c2d4eb5041992ea5449f0d250862d512ea49cb3159282525771772ea175504a89fa2b2594152314478d114f294b2b46ba8b2aa292ad21572a276832e5bd75564a8a4a83a221ad5441913258b574604ac8b70d5102152648b75a45fc5a4c0aee9980fed5aba4e8bf8649c30a16ad8b30230a6cc6a98b15b30d595441ab3258b1860a516227ca16045e4ac8a7926aea36928748a096614f5d4604a7a362b2a895609993e2d258ab25dc3465dd7553ca14454d)
(br 117
(k 9 16 0x2de0b13b4544baa7aa08c58544e96fcba8cdade15d16a2a22f5413a5ab4d42d2a68ce9395042d24e54d1395d4950ae93953419d6655d272a096209d34a0f11fc5493325c498832f5752caa683c951504545353a40b9664baaba4e4282b484eaba4e44d55162d3d0789890a510a9c9570b52ae5bcb48f2cc819d5045a8a16140e25ab563155d2742740a15cc7f16e5a42f4628b756d391974d5750bd04e97aba85c85d4b92f5350d11662843c86b2942e662ca79793467399b04eb123598aa8ab2868498a50a531a4e4ba92a1c2294a7ab22ea304b104b8ac9692fa479622dc2d4284a6982544c93d42941ab5d44e9be344b10ca8f52c5413f4356ae82d462975575594d51909518a5d42b4254ba8a52f42dc0f62dc47ade2fe62cc4ad21615bcabb2a614e12d53d05a8a14f412a12a64aba274a493905f4712c45e8a116a2dd3d5642c49c8478795d417523cb14f5413d4574b49510b50b53446285285a8bd1c25d4c32ee08f4f4b12855908f047b125a45a59d2d5414340b55bce930215a6045b8748d58c35f45bade15a12e314e95459d0e9186ab89e8d58b509eb56cd8f632e08f65d9b2b66183a5730e96ad415d53542421aba8a51671427a96505d56513a7eb02165064969595750418b36bcb28e90a1435896ac2a2bfb66ca82cd7515d0bd13ac4975272284f50272ca94a5d4d117a2e50d56521)
(br 122
(br 158
(k 8 13 0xbd09f312508d15446244f9a65d42749c8b78b513a34666cbfaa2ac986050aa2634d50ae97a354d30ae96234c5e85eaa2295690d5aa2a6b16928588b91a6167564d91a20b125cc48a09a62b26c9420a12fad08b10d59c36242f5415a434d0762c60cb38a097d26a5088f32a1a32e623dc10952b6408b114a5088f67466d6756416225d6920ec59868480b52f46a9a6b49392ea07e94259d894844d427c559a634411e8396962c588285a10d341c5d55b05e92e08f25c508b52c56930d0967c0b797f1e4ba97d14a4a86a85c9a616e5a91e1aa2ea2ea47a8250a0e0a131660c930478d162cb75a527)
(br 144
(k 7 13 0xb38bebfaba1956246557530c356c4b3e17734c30cae8ae97d13a929aa1a6274c285e89d5f45fc30d0765cbf8bfaee6a985162ae8c28b498530c8f7043b4b48b49775f45a473c9332e0d517ab497f30413e24cd541d5d62c13a624bfafa16925cc28508d13055d59d59)
(k 9 15 0x2722d4558ae89caea6644e45aa3612e41d092841821c25a8ab3144d0ab16a62c17a4e8b53140e127519272494b913923249413a449861723049f285810b512536426a494a12122749c82749c956284c5354a50b50d516a4b8aead20c32844e4a55340c32858b3068391e0c8aee14ac58d89512ea1422b55d0ad1522acdf4645a437e6ac68b16a8a4aa682845c8ad1756149718556c04b992c295a575690ad1262ea5a4ab535410a5182052a4a2a218a84a6ace88cafa4e84e5752fa14a2e5253b42d4558354a11252e497182067cd5704e19422e5075741b25d46094215d604a89331834e4ba8bb9a331660c68ad25580d230d512ea5093918a52a9aac8f21072d2a082b68ca9a24a24a53c5e8b723c5747e8bd29a50a82d785a4c29770d09aa325275059d1353624e4a6b022822f57504e5195358d14126a508a087e853d4d5d44ea3229a8d91ed789c94d67433aa093901acc35a44e461a366054d62d8309ab224641868395b1b22d26aa4a0bb8fe1ada12ee624bf982ae860cd5a36a681422ddc3575070b49812ba60afa27233ecb8a69816ac5a4aeade92b1619f56cc195d0b49ab16eae8ba9774e4614ada6a8481125a45a97a16a649a60ab14a849aa2665bc27455942294d94959d5644645a4498d5a663025a55b4941b35fcc4abaa3861870aba35624c2f455893575250cf96946c30cd32ea9ca9a1775d42b449b3a2ea5a52529a2ba5a4fd1a21752d24b94d23d4159c9505dd595f4574097182b4aba5bc5d4b488497504a982b4abaac8ae99f31a0e6635ab19f18653cadaea09f1e45b982a69be0c153c08f5657d424d54640d11aa4baba2f45a4574df2d4424ae93a3563161e46aabaa6a4a16a0b39a2b49fa18525cbbaba0d525c23c5a4df5d509504b1)))
(br 132
(k 9 17 0x344478c515a59c1a2558ad41c608cf8ad0d64e44994725c3a41e49530a0c5565070c51aa608ac97708f05a96e5f4e9052aee41c2d452ab662a720f230659c2ce2e4795dc9702d4b72a274a0ea0aea76867d47027d411a6ba8ea070b3ec495905a55941c3649723c9505581ac975a5891c2284a51a515b1822e44a8a55d41d45d4ce96725452b0a7685a4b7a0e25c1852eab7a0e56ced15b32a0e15a59f51c59c9997d2de0e91a2c4ad21a25bd951692ae38585564b54f45a415d624bab3e9e95106b1970e1294a10d130a35424ccb9c14e5771850748952f45aaea31425cb38b5355691751422d29e8a78d50d130d510284c516ac6850b2a1d2344698c55d53956d5918519505ead25a98505a4ab1e459cad11e6ab3a2e62babba7216a65c6a89505a59f25ca785a4b7b3e53d5b23d895050d034c6c92e5085e90d06ad751ab5746ad9707b6accb9333365eb02748d50aeace0b16ac49997434d125c2de6a8be975344a55dc18627cd91aa11e162629a28385bd7718618a1d2508b54346accb96f2eabe823c629d25e8618b798567d3d56c03446d5f4c52c41a26293d0d1434a50c49a615627c2acc33a4bd0b115d162688bd17d122574c5355694943162d46b0bd16a4785a8a08839852b6618d65085bd5b18214216e2844e8f28398a050b3ab78618839852b6508c295d4955903f9866acad8ad9be09f614a795b3646aaea4a8d082fa544ae94270a0e2ea30c71ccfadead860cbf97527c316a08c373c0db9c3285832e662d5125c2a2508509b25d59b6153d08312609e9064f84b87715661b4209299d67d6f56c2e65d433adfade5f4abb3e0832ea5a85258d2b25e4b895d0ad16ad689a2fa5e4644c19a554466ccf973306ba85c84f95a2855d1e4322b784996f66c8f49c2dc5bcab11e27c2a2574ab17a11e6a8ae95727c6b15724d8b0cf84799b5bc5a85688f65c4304795a2f45a847b9e3595b30d073a535)
(br 147
(k 9 15 0xb996623c28459b8261424c599ab59d210b787d1c27484996259c5dcb498520eaca820ccb069c9512420839774e4c29215641a283985059d77344c2972a0aea18241cc286ad7703565a9c22e4e941d41574ed068cae9aa3b413a34c8f1a12ea183346ac8b49756848f354544cc8f12ea76a822d25d41e4ed2d5074f4306cc9492ce5d4068b5660d752baca816658aca15d3541fc499a2ca8e15dc2c5695049093d3f4544274274b78bd6542a25a5670d92d29e9221b204eb1a738fd5dc5d5071f413d17c830f627c478599d213a2f45dcc29da1ab2ccc29694f4931110bd24c768d65ca8209d6ccb784e95d15d645ab1810354b52cd5d18146c5bc356ce97d366c08e96046a8d10d574dab2de5989f5749d0b7b4624206b18a738c09d25ab56baaee175172998b361436613acd85d4a8926d1ba633668d6f41c6749995115105eaa29996f09734da35a559494354c1830292b5618a355751e42b26c8c50aeab26a8e12740d9172a89754f466d596145d4c10ac9ab574a885bc358a111ea08c334c67cc18a1151524324a492a3365fc336c8ade60d59354186c68bd16a16a16a69aba16a16aa08a088f35a3e87158330d750619aa09f25ced0912b5510c3304e941d35)
(br 112
(k 8 15 0x15909313a4e4b30505672b2b495d2a20bbb0659c56cbe98b306aca369c82cc5f4b1142ae85b8a15655d2726049d0d1177574142aca9e8d9513154d05dcc2966ae8ae95b052b3ea6a72159545113b460cae8a89770bbad24e4b392a889fa0315ab575591d29a83a59d0951d2a6828253c955a4b79573f43122b2ce9661621622841a1564a146c2c4d32442b21e4604c934a4a81e5593149d5355d0b48a5126c582845c85094a19d3124e966c28c4ab618a27450866cd6b6612627c6ab163ca9aac8b4862ca913aa69d2a8a1a1b25a45a8ae9392d2cf85749d30c2d22d2a6aa230a4e8b495d3f4166ab8a6aa28890762d3d)
(br 167
(k 8 13 0x7695b056d751822749514d4d51905a8ad23c5dc890b49d24cd4d0479cf68c3029c969346cfab6928648d516922415d2d2a6ab230460c2855b5d4950448c11845489115b1811ac9f0a92722d47f15b0ae9a6a691e748192c088f1a23f8c12c50d18d03ba9a9c819556d1909cb0688a9a4949aaea13331a2eab4a9a0a16542d450a229c962119056cc167cc5a36a685d4a89422720bab46adaa2628a8b16929351990ada728d8614c52d23455143559294272495752ba4d44e4ae9621353b45f45a59f30265d5b2eee08364b495129468cbb99756cc50a896924d8b2ba92809f1b55b0c6a72274a53142c424c4791269a1aac8868c50302e297535a5f52523c4d47b56c3b4c13a4b9)
(k 9 13 0x5744e45dc5b8c54449a9da1336153d06291e2d25a8ada720d64cc27c345190bd34d9f17c5749c9851392ba8396962c5745745e8ed5d42f4628ed1856cc5a58b5441392f541162698e62ba5a42d4d10bd1da274b715d13a2ba9c8b504ccb7b460d956c835d49f3157749428e5dc5dd5b1265b85a4a88cfab6928c28a8ab65a4df31416a5dc4f11e1691ac5889325c12e648cf8e6282bbab669a1a0b311e4e45a4b513e9086444fa32a68ba860ccfab61fd390c28952cc608bc92e2244e89516a59aea909da2ba9a93d03545ead2cb96f05ead23029cab60b33b45e8d90bd07914a2e4ed4e456cb48bd2d57519f09c8b567d5b2ba8d812e2ccd12441a236975294284598d12726a85097aa8825cc916611e2ccd114d18b346358648a148456d39654bf841d5d15b4e42b6688a15453d02f92e27c2dc6991e5c93a928ae8a115d6643c57507f46c27c574bf9751fd770b10d651c34cb90d516a274b361438668d510d1aba14a3555151d4d02d52567c7f16e346604cb9a69c96f0d194209d5d46a9a21a65ca42050b46e782ccd517a27468811e4e9a65cb6ea8ab616a16a284c91a213924a688c916a52825c448b534c7497a18346c23cd335569434c3))))))))
(br 163
(br 167
(k 9 13 0xba9691770629a15a43a466aeed187e8c517534c6bcddaeead9771aa699510e10bc9927e9620835e4628893341ecbb8893a593514a482a2c9a925bcb4b265fc35ec1b725f5691ded6b26ba8baa827a8768314c13555d0c98479622b6749da1a6294709aa1691ec758354ab294c551429c18164d5d30410624d753ac5f4ba865d895755b4d5090cd0c52a2ba82ea66ad25045d466aa27e8315811fa5d40e7142528cd314334ba9fab4a9a1935d474a6a888be8ae94556c15d564f51fab485f59307ab26bf9835342e464c3557d2b432a28cad1723585bd830a29833547e9462f89aaba514c1ab61ea3f56919330e60d4d23daf0f52ba2b261cc1a9a2ba9a94205f4a6b2260d453540adb3ea6a8a29aae9834d40b15159f3f579060bc629aae8295792faa28a294d60c2b6ae852a9a0bfad256d7d514f703057d2ba7a85fcc9abaa6ab262a3214a159574b483dd69294c50ba9d67e85fcc993aac8c91d2ae9693845a4b8816252b3e60c60d710e95a4e114d2ca5a4fd5145145a42d2c9a8a7085a4bb99a60cfd5041ee564c1b0a172354355852ca608bf85f4c28538a15d55964ceb06a9895fc61db31871890c5594738d55fda30c2b125f430a312baab2538d5182c9ad2a8820c53b263263ad511750c360cb78294a764d454d50d)
(br 119
(k 8 12 0xa6ad217716ab495d2c4594bba967a8186bb9462f25dcb7a962f2674a68a693a5458351430414d3045a9420ae94260b3a7a8ce8bc8b7977674d55155909d0c10cbab65dcc1aea619daac8294c30adaea1755a48f6bc2fa998ac95d5d4a1018658ad20833b5772245941f47689d564c1674f50c90c30749da3357722418330cbbaea52a8a908b49510a89da4f5594445a4ae87a95d28aad861d5b504575b315909a97561d5d09eaea61c1ea604cab0eae94556c4f40cd17aba95d2845ccb7b3a7aad26182256114a56cae8ac866ad212167465ca4ad2644adaea2ea2322c59d574f50564b0912768a50a5315455dd09)
(br 111
(k 9 13 0xa68cd0b8aa229aae8c1ad209a9563db027a82fea89da23277cbfaba1aaa68418cd02cd7f574264b48a117332641aa270a1aac8c29712a24843845ca32086aa2b4833483535730a6bbec181ed1919a5441aa7091946d7f5144d42ba7a8ae8a8a1aac945614162ac9873025154d0a69ea434628a28a6a1ac186047b6fc060abad5ab2424a2afeb48e615d3065bd0915b3d42745c9cea28c0969444354a0a364d54128a2946aa12708a286a9ea7e81665f49d514d538432660cb32d2a29aa848504ab0b395a6a9ea8c81415a4e15645d4142b495b2c4162c38c1464f528a398738b10c514b10d236b48558b110d2cd5d385591350b3a8226417d2cc35458a9a70a324e8708c546d450d526a4f4868ac88c93516f384564b7a1a59b2615d4642c4a156c1aa8c8508a5385694244b67c16eb3828d1908928a28c7d09aa8a8695a1b32dc9759c3d8a305b92e28c3da1a5c83894d0d9983534e113504e9c2a69461351543892e0960ba1e4731465b9421512eac1a9a50987067d5b17dcf15126a5342a24489d17cad0604e15349a942d995614d15b21a4495a3f8d60fe19ab494d10916a9a82549a8d51ea508b538415d2742b5693d4a6a324789a8db9970a59692ba70b3e1da2a286b66ac81c2aca1a4d465c26aae97530260d9f56c15625d0d5a5090db9755ccc18ad85d5792c2c1b3e2122e65fc9914d2fe59da16cd452ccc304a8b397f2ba544973b416e625670d6162508833d4628624ed19a5141f4b38594972cc5096e1ea0ad14a4b9daa885882c4b2aea325810284a726425c539bd0c92241923e967595750c920d953f5211750544ed5d45293525c1c22dd4112a5741752dc70aba9e84199a0ae932294fd169132294a9485951b32fe1692559307e9722946892e2d54504e9a23345a85449d14a09514a6244cb2a509c2041966738b531559434eb)
(br 183
(k 8 12 0x21a5142cd850a926a2dc424ac8be6083845f08f0ddb062f96e34c21a4f5890f55447f5a44f429c4646acc990e30cb3141186189186709194244f4d35a47f182cf814e20d093841567a84359335659464cac8a3574e11fae783f486b06768f51062cc518909fa435930a499d484749bb1bb14dab2dc334232a28252ceb5664d0d2cc594444ed0e13f41c2ce9752dcc99da3347ea8a3123f4c2a1a448d18c497519d6ac88ab235610d19acea12b494a3faee0649da3d5890599da285510648e60c95d48905cb2a5dd653f46545cdcf16e2962a2594acb9e2dc5f029559544282a88f20629754a47eaba544a09423fa1a0d61ab32aa8b9e2dc6dc29d9309e9453849ab9e0e621cb717c5d430cc489e8709895a5b75cc1322f452aa20c4b2a314baa1a3d4a11452ea4d4c96ac7f424eb)
(br 191
(br 71
(k 8 11 0xed2ba604b4ab21aaa285147aa323d8384a8ab20e7435452cc3b46695d266514564c39812660b146469a8aa68ac9110d5a8a868a2a12b48e61c2315452eaac83854527a4d4b32ba2ba58432ab395d514ca8ed2ba709191a6acb0a07aa323355d2ea1792ba8c9751a6a2a9a1ce31434446469abaac8d68e72c47b91b6cc6a8d35140f6c48b11aa7a83547aa3206a97d6ad4531469a12b4b3e28a52c514544baab21aa34c970c3b6659b0a10d2ba5d55910d0b514a9e9754241a6848e12a22ba5f5193d434c7091916ea2ad20d3564544ba84e9751513c470a8a86919534c3)
(k 9 15 0xa70e128a084b12aeb56e7816928a5d58367c4349eb86538ae9451515cc514a8b46e7829ae19333762f8b32dcc30b998662416e3d5890ed1eaa886896514e7ea42296564b28df82dcbaab2655c35cd0d3ac0569aa528e1514354b295d1c27a90d0b4a8a575091d5356212b482667a85289d51519094aba2d2a2a12b392a2a25942dc30e545953f4eb1891aa84835499ace284f548421a758b49ab236a281c26aaba0709aab4a8a0c32cd35424e916529a109314534e10c54655d0274d546416e2ccc310d39c6a9c2a28434a6b86604b48ae9096ad51565b306b19a4841acd306b3dc848242564a551413229c5aaca39ce11ea2f8668848599c2c48ba8708a50cd4242946b0a6258b32c42ba17ce139d9f0d91da232688528890d617c5999a15d0b30bea2a1a464064a1aa2ab20da2cc8caba4e8ae94534c1661562d45f5151b38434c575af12126650829477314f50ba9da19d33e664baa8a6055902954525286ad20ed1ea434971c235659aba84aee10d5142362f8574b49d2435bb16629a74878ab2a295d2d23359f059ab233421aacaa234c4d4a29514246b6cc3a42a28694e159294224668a5514ae9691ada30f13865d5731bf1352ea3d5c32ee1513a44d4a8a1adda96618574a89da1da3154527a3122a2688689ce2ba2125d559312099565513c42ea264a8aba29a545331692ba5d4a8a1250a1a21a5143247385f0649da574b32dc3246ccd5aca28473aa22ba3b4688a73f5213ac7f))
(k 8 12 0x535191196cd4513d11b1975d4a09ea29a688c32f23dd192ea46d455a428ad19691992eacbab226a57421a5d56926a8481fa3352919d534a0ad27ab0e28a1450d0a8abe981465ab0e164c1e3574a09a135af19415158514d5d45743db26e78619a610d29ab48709090a698a18a7aa32ae8528fd1c230c64d090c51aa0c55747e861a9a16a505ad614c0a32a2b66b388c87691927a1c286ab235a59c4d5750c8b2a684ce89a8ed1a6335b95e438581306a28c084d5790699aa30d75302d0834ccb9355d4c0b2a2ba43464c6299d4d57115d1754f438462a1a4d5894255b))))))
(br 187
(br 119
(br 136
(k 6 9 0xa78a0a4e53c5c8a55d416524ccbab29c9da17552414b524a553cfd05d56962c5083655949c2d41522844eb2e5bd7530d25)
(br 148
(k 7 12 0x4e8b914a618b485bcab1462755d354628574d514a5945757514d284cd028ccd1aa2944e49d53409d2ac628b9574ed384534274668ed34c648cd17529a769412542424e55929a3eb3a0a094b5d41bf5a5072eaa6986508c53d42747a814aa5ad257414aba99913aac82eaac94d5a415241a966499a928b0852ab218a2b45caba019ace8c574d75564f509d00bace9a537ab495d284cd49509)
(br 160
(k 8 16 0x1391463e8911c230cac8cd0aea36044ab25744aaea615093b41592845b97d19aba819aba97d1f40cd56575139574a1424f50d186cab2baa4a1122fa334508ba2d49c8e11863355d354049aba5097d19aba9391592b6ce9ea12a2c4668b5316baab256c56d4518b15a20e254558973a55d3b45d43642ea4499aac961494284568b4b0656d4d1e42b22f461a4a7385741626aa9a1452725895d2b276876af22c8cd17529a1453b51b19a3e9a217d514b795d24a1755a40d5aca44aea8d99a11b2ea4b81dabaaca5848949cfd)
(k 9 15 0x5e4508df862ab67a85a4294b11951465a46b0a519a49b7e18aad86486297934583514306a7813a689aa708c58c8858aba3e9833d406b52c2d2deb06c59752b661a320a13347a81e4cd0b29ea15d324cd46c4eb7e92818d1f4a11a216516ab7986335210628a55d42d4212cb85cab6ba8c58d132eb2a721120b55d4594bab826ad8b2f2909da2ba2728488486aaba3565bc5f5091da12e2d421c518970d660abac5830cb29aa2d4224ed675211a131a14f354aeaea17d53c8485e8e15758b0325092859d464f5068ab614f2b660a32a68618b51621f4424674a6aba14d1f4be9a2c586881c22c5930e114abe9562dd0916a628a695d0b515d18a5e4d164c30c6884996f5741e45a89d0d128d795f4d500d64388346cb53344e4ba87d0b52245c8584a69a2bc8588890971225c89d3a42c4558a5314ed514212d198b0cc99368c5754f684b2867ccc981424595751a15a44e8ba9813262f23159f49c64c19367527146e78e7aca67c574c0af249ba61aa3b4688498a32946141ac51b3a4482f45892e162448c90f225cc90f22d48967421ca118a5285883e92e2243246294a49bde17933a5285f59d2f2e9819ace8668ed1e4a517a3985085d4e91a24b8c52d414b2d25d46b0face86059d3a48967dab02e96a294768c50a11265a4cd1b20a548430cb51b216a2c4cd10c1923155d19a3b4574768c50a518a1eccd6ac3145f4768fa14a5f4a15d47907497a574668c30508a333474962848528930f519a294628ee28c1f4748a118a16230c3d8c567c1d2284b11752ac284c310c294302ef8508c567da324d27275970c506895628c162668d528507028dad62c6f4d69d2146424275272d21aa16e2c4cd1e59d22433476821c3d8c5334bea1206b18a284cd5d40c916ace9123149d2956f49559))))
(br 167
(k 8 12 0x18a7a862aba11b7047046aaba14231434d5d3d45745c97d2d22d269a1a9c85c8a3066ad23d83347f0e71336cc6b06c9565394a3ad250c6875aba1822e57d0d52ba2123057d31413abe95d284f50d51092bac58738d51d662a4a8c96228c668c514e28a3f45183599adf83857918a2b228ca156c1812d2668ad969564c5494186ba9690c39a60a1574b4987384e91390c99c2ae9695650d0c698b326a28d9ad260c1425f55b5d431aae969565195345342d2aca1a1da53428ac1959434e11452fa28a5d54d46428ac88c992656cc19ce29a5f41dac898319abc8a29752323e83855919a869a21da4e45d4beade15943492ad2cb82f24e8d35148d9832d20cd65c62d6f306ba9faa0886829597494a681251aca539c5098a0a594d2ea6ca4a8c846cb48bc933306c3a9a434e10cbad236428c61d4b3845c83154929a284cd3f511)
(br 79
(br 191
(k 7 11 0x334594ed5241a6bca96538698c16fcba8a5b060d3119574769c23d466b5613a304baa66a685a4e105089d2d2708b49eaa6865cba99a3d5494a43b6cb8c30a114c3b48488497930c4643d48692524ecb8862f83423052768c4646288696a3b418a5a91914284b563662d2514e12320ed5152760c6b0508f131418a6090d29a3d4d30ab10d1e4224d3145424e129d59)
(k 9 15 0x7a98a3842d266a9658419534c8ca8a05f25d973a45083f4a146425c7ea1a02d59749ce941d5d17d1ab3b43663f4668ed515791451da74ac2a08b0a223823563348893a46cba8708f52226981c23d466aba3091101065e90d3847a94e334928c35a5b35341c1284f505e94d3d4424e90a74356922203547ab2e83aba2f25a4aea9a0ed19a748a7172a28b495d1c1172a2a1a708508bc9753b429d4510919b326d0817a35893685d30ba94210920ce965c53a4a9387a9251aa0575696740d5184d35d4d09ea494a146419a10965d2556c24e4995b1ec0d28498216a3b4849250849255a4888fe0b551414ae9a4a938d61424941ea609a6384a7315590708ed52424a424c50c54645aa12418a73148c8bea12a28ed21a708f634c4345d45a5454241aa5091949489017d4ccd5464f511124276982172186508434e129c18a508708fe49c6b295590f50868ed3854b2b6574574574d324a1ea0cd21262a4ad28354768f534c574e104e8c12ba9987094e62b2e2ba8cab29481e4e91c210d2b23d58924aad83b57524a19a3c50d1651111dade888a1a3c886a522c27e912a0ade0c4ade4e55b2d22eaae84e97539c33428a748ed19a5b83a45c9da434e10be95d17d191e41c2359fa16e18a528b48419d20fa3b4c538417c56c1f4618d68c9252667a86282fa3666a9a24218a2dccd0d34243b4849c214b56c1ea335491a6b78a485b9190e121269ab6ed82d456cd3172768a52322dcc30be94d3853317c30cd5819aae9653848341c4947e88c87091930c470a50e11d2be84ccd5aba52ced1fc6b4a42661da3f56552c5a4b09410266a69c23f569284cd445af))
(br 183
(k 9 15 0x1c230ce92d45e4fd5243a4951424348316614228c439860c595614261a4a515331a60d521a58545222708ce8b319b0b5142d5a920e95d4ae9213b45d4bc85a93a34d450508508b34244e88a05e96a748f61561e4518a10a31664e9aa92a4e1791666a8574998d5674f502f50919d274d5495195641eabe9250f519a3f492aca1c23d5490ed0c365c186ae90d1ea698b290d212708aea32aca520438a33d4d50ac95d5d44ea4e19a3d45a874887424b70748cd5748696538410e868f508310e4a8ab14e6986c8224ed24acb8c5911193434d30d519a2f266d7d2ba14e7683555d1da4959749c354be95d4640f51da5755964cb09c23c8224cd1a6464324be8c29da70a5215d19ac597903352716e929661a638466a1a6884a8870a13d47085995b11216e28dab0a15d4cd3f54109299a21a594929d21da4349282dc50b8a3b4be99a24a5943b492b2e748b2876ababa8f21a62bacf8cd03e8b349c66aea688a28708d367c24acf99a0d149c66aea7e83ac5b906106464698508b508314a1d62946b68cc57042824843152565c18abeb12464484294509ea5143150d0c523292b82308212ce98a19d18a849193d465c212dab12868c484a8a117a33486b2e14a3348498a465255a45d4b28c50d593a19abaa8a166344628e919a2d4344334d91e419a2f4d91a2848768d10b31a23a4628ba0748bd6d59d0ed6f48916a4ea4a93ab20c52ba3f55b034d592baceb460eb57452b2619d59457466959212928c2175574b2833475aba3d5490beacaa583b5752ca5748692518a2ea494b3565ab069a9657467433525565690aeaea5f5954a42ca5d492a96175334334fd5243b4334618d9495594447f)
(k 8 14 0x709faa48d28fd1ea4943ac7aaea0669fa3857d1daae8ba8758e13f47aa92948708315253341da709d21faa58868868bd1fa708f534c19a19a464e1064a960a1384e94355d2745a4302758cd5745a461a66baa9a1bb28466469b462cc4243d4c30d322242421aa2b9e708284629ea1a292a3218d3267686c8d14952729c284628528ed19a315090f5574929423a4494c524c6985b85b9a61ec5f1271422d46b0c508684a9da648b538419a25c508b5495272cc3d4509250d324e3ac7908689d2d2424e12942cc3142650d1cc18a399d60f13147b344a76ac212628848c367438416abaa2217d575090b3484ed068aea376ae8849c216a424c510919a90a1a0cd2843ace921a1b2334c50b8866942cc8ce850b82435751e42ea9385a8a121aae86297552c9d0ab0e92c4434c34252565d59)))))
(br 223
(br 160
(k 9 14 0x1c229a41d5d0c98ae8d54243354515127219aa28f55345b8ab434a28f515131284ad22f8848cd0b72a29e9d66f85356928a2a2514ab19f19a0f55346690e3f9de0d99d63d56907aa321a684aba14d6cc29ad998b6843841eaa6a3234dab514212a288c9391ea18b3841462dd8b366a8a8aa68a88624892dc53b16708f50c916e84ad20e71ac538c916e759beb38424a29de2d2514424a29bee381332dc58ace4f466b2a7584649aaba4e419234d692ba59cf51690b997164c6559d0d08ed26a479296255d4240ed1a6b3b0a0ef1d22ccc919530a9aae633a29a6759119d6ad795159f56c65462c2dc3244cb8a1922dd8b3ac35acaaf2615a30de8ed19ac8b360b73ac68b1693aa234a1d65a5271a656c66cc8aa205baa27595b73d45084ab62cc166a8a8a0849d24f88756cd367c11926a424b35744d4c28f513d0893a595322a8b161e232431627aca8fe4248708490e5b99f3ac27a848be8ed17d334614c5a7a19a19a6458b07f13e74b5a19a4f4d15452764c11162d510a8a4e384848f632a28a3f5930514d36146859367d5b08c90962ccf83555149c20c335ad1ab076b1649d511eea2a4a598544ada125141c23a43853d5458b33e2a20be8ed644c5aa233e28d5d1e52741c195324fd05b91e3f49d03785990e67c7f1250198fe5996e04099a3d476aa2938f22b659ca8a1275b6221a3b426a10e3a525544274192438e9545953ac32ab495d03ad3d2cec5aa27a862d3518b23c26acf816a76a7a94ab6056cd31decf8eb23c1aacfa52aea121351ea2d50915d27a688fd49d895bc19f62d713260cfae2c59d65bc23c09d1a6c98c9a36bc846d93306bea8a33e60d3917919a17d2f2c99973a4c1aa2ad86987e8e114e8d8f521224a444a699a24a2c4a69d2326334f75a54f)
(br 148
(k 8 13 0x6f85955d23cb7b0e1332d2ad96f0b8b32594b4aae3c84d55d15d53414220d0d55c9d059aae56cb295d41cb50c38d3312b486689d5750d05389529da155cae85296556ca49fa0b30b541d572969a8538b49330955750d02d2c39864a95d0c9594cd0733154d16516e8693d56c9a89a8be96526a86aae0b73149aa9a29626a4f56f05ba1a6f9820a556c668ce16f1a12faada7a092a962c49e9be5fd5d1570c95754d274eb6040d3484b3aae2aea48c39692ae34cb3a9a0d35a44f49cab60c3ad23ac838d35f5570fd0c38f234d69272a6b3e0c9224335070fd19a1be3ad8719c294ad27a4d4a69be1695349e9c23347909e97155c4f55b27427c1b4a6847a0e619a6c09ea076af2c480d326ae38eb5bd7d1a12fab482de5b9351dac4aba9e8ae832ab495d4341c25a8d34f5890508b518a868624b51a69e8b48d33d57d01aa568b35c4bf9ee19b5bcae82ccb509f34d7d4f53555d09)
(br 136
(k 8 13 0x2ca5a44f42cc86a6aab83158520ea8860d9d1835a4322c38c55942cc528688a70df18629c955a462ae61663a462aaea68b2841d6526aa58c293d066b0a5a5650a716641d355444d4166314539be3bd6503f56532a315690538c537d515cc73c478358a737d675358b1850529515a5251911510cd1d2868dd866b16a58e9544c8a4ab48544fd21a60aca1ce2ca6f4ab951295351932e20c1982c0aca5a54d53c1d259d510cd16f524b39570cd2cea8aca0e9544182c18e953c3a5574d527)
(br 166
(br 140
(k 8 15 0x10230c688935a4d503586f966ae98a30e1911c2b483148114aa8ace0c91626f8a58fe18a52c9362ceb0aeaf25c429d690588a535e478c9af20a55a45a4ae8e112651b16c8864cbf98a2ae31606b62cc52feb494a7b98353c254274b31621622ccd10beaba166c58a717d53cc50789352b41463c5830950a32fe4e8d66a9860d159ca88a58b115d2ce2c57f29e4e9d608d9793c46298b3dd6730656c2e662c62ad256c9f67c0feb995b3bc18a9283156727428d5107893e1674958b3dd7f0c8af260c62cc1aca31664d6953ca551456c37ca789f0ab9731acad8a71f44781d6aeb165a447962c88628a72b653d831732fe3145ccc898930e60cb48c567c30414ab2a4a2ca574b498637c75b16a58c58758c30c314e34d9f23c13973da10ab16229db318b2dcdf59cf5)
(k 9 16 0x1be508b998b14a5958118b4e45a4ad85a59f5ccb3827ca71732d259cab09f0529c22dcdf2853d3d41a63d462ad256d4f0ce8835cc628bc96953cb3862c7ea9e54410662d9506b5a4ef3243160c35a4adb3ea596734d451870b48f22a42a2c59926f862989052cb398639dbd0c90b730c73b22595515fc5c4b283a4c319aae87b8ef1a63356953c2cac09712ce069b126caba0c596713e69b6619118b2fea59672a45cca796730e34cd96256906f93d1731895a43bd6552c37c75acec5aa27a85e4c09e2162b485c475981315a50a58a5afe5ccb395b30cd30698a55a42e25a58b53cb99de013e3fb22668d689f3a47bae63660c96cdb737666cd58629beb3aa2a2a4a2b65c41696249ab1664cf730615b2d25480fe74b1656cd330c192698b8a6a1da34551037cc539c2ac18a7b9e2324d12954504f8a7594354628ca94231468b66b48bc93a6255d02555d5e404fb663c9beb49fa0a54f45e54b0b714a29d671692ba1691422facebfaa22ba30c2f8ae9691692ba4fb3e0f22749e98303caf25f4508b28c55a464a966f813a4a93530c6298b5fd81017c83316295910c1a3654469ad226611e769d206045f1864e8d35fcc95145745e40daae9a67498353ce10498bd14abf8b129e064579514ae93a18a0a515a3cafea894f39c59c5a4c49671622d2494e95fc14a709be53ca13ad0d))
(k 9 15 0x7b9835143f441d8128aa58838eb08497941c75ade127060a4ec4818250b1284ade9e861ceb1810c0b0e65cc59d65fd190f541d4b57418962d0707f3260c93acc99be1071d261afeb981892cd0962c17f0f69ea12c28618749d260c519863841e22848f354b2b168382f4a91924f4eb034c7d16618536470828c598de27cd52853d0ad1d63040f630cad1aa3b5073a5275bd5116f1835fc15160ca31eec48424a89aa27d930d7aba60c35e6298b21a0c521a284d52947eade0c88c893e30c27d4b5bcb2b425757f09f0c0a12aeb26608cc8b91895bccb8c59d264ceb53c2120c127cf7296cb83a4c116641d91065d0924e60893a0ebf81aa464a51fabe84f4a51fac48938c30644b3424544ae8f2748c090d0538e92d42cc6194284a7a3dd9b296b78cb9870c0a9649c9e8e91eecd817221a6fb0253d4b0e13ddb35943846f8664e11becd8424c10931862124fa0e3ac1e43ad0d16f2fe65d0966c06b1824fa123ad933a429e52827daf17f41c5983149f2fecd84fb26849ee16f3ac2de75a1aa5ae21be30ca585bceb1715150d0df16f1070fe3ac7932e748cf8d09869ea12b9aae02e58955c5f4c99835454f03ad9b19f64d79514142c499515d2a2a7a4a28a13ac185e4aea9e5154b4640ad324708bc9892e25f4cb9aa3265458328c5f42e2e08c98768bd625915bc62413ec998930666d7d1915cc514a79955e5d915d2a2cb9d22fa0c898966d955bd3d4255b)))))
(br 217
(br 167
(k 8 12 0x64d3556424aac8a598d4d4a2ae20c91cea8aca0848d55742fa5fc8caba594f55645458329614a7b9aa3a43a4544ae92735487159119222a58cb9d24f855ca894b2ba498f739d35304494544588668e943452c7499149565014abe860aba8c9ea14a34cbf993614b28d505298a17a53b6aa8a1a1851976249f052a1a574e70479a25090d18a4f8f7342bf834d0d0cd2958b495590c6b0a12567c7b8e90a74358715962c2f23a4cb93e3dc2a2ac8f739c7b505690c599f2d25fd590e124a748b281ecc53446a8e13dc0ad312b4b6e24ac981e24794a3358714560c38461cef4cc8705a4a11ac5e4608be97934d930b49112c466b0e2d20d367cb129cc18564c51113853327d4d)
(br 179
(k 7 11 0x18529aa8814aa29ced58aea661510a29ced58f75643563dd694a432ac18f7535194647b1aa5043dc7aa9a3a63dd290ac9415a4758d321cd58708c339d9f23c0b13ac17cc929c60cc58a895928a999562826ac2d2db8534b49c2425ab1ac182ac9414cc6f03b8282868cd17c731412ac504834ccb70314eb5643f4869c20b4ab2868aca8ac18275451594953339cdf)
(k 9 18 0x594ca9ee53488820e64cb4b1a5e46540a13d56957486b2eac865cc98609d23dd712c29a8708cd5359f01d270a1aa6929015929c5f27d9f65c21214234c7094e26a23238453ab22f93e7bafe12633ecb83055d29a999de22229a668575092ca90839c1fc29c9f67d9715d29a99ab26f855caea6a30a28a41d6150429c6285387b8cd17d450c1b3a314f55343145f47b0378866188c8e128a574668ed614929690a741d2704d492a4e3850730c6b1690f11a65381aca75e43850d13915724a535a12845f09396919ace84655d53424ab48ae982cb85c8cd18a7b8768c129c835641ee738538ac8574a89dad58d630c654ae8cf8aeb5660c7bb3a0d660c7ba1a2f93e0314315ad13e53ab23d8342ce84f98aac8a895d28a5649496529a3ace91ac29a43484ad2212212186d1ab2a8833a43559614544d5a9aa2b0637afe092ab21d63f94539c4f8ac85587b13e20ca775c16918a5a8b35640588f2ac94e14d5a4a88deeb818a2ba434e156424a435592a275b567389f1ac29a358c09511ea11b19aa6a8a23209c9512cce11ea37830a5a4e1434e716eac8be06f0db8de25c5f30e1dc431452a21594356929a35986c19be15d5648380f556466aba2b29290eb482d24387611b6dcc389390929a51561145564594a295918b33ea6ad2558c096529a29aa29691ed83197092ad27394d1fcef5cc30ea68aea6a1832662854d62c133306b4a9aa28b084e91b5e4252445612e2c386ac528c55349a80668bed58c35ccc1a9aa2865d5d2f20b91860508bed58a71867091918a35ae6312172bcb06ac93ecf8514c58cba66558a70ab1870c5316c18d61fc62c535af4cc6f07595926acb8515831691d63fb3e738306359864f9be29a13529ab29692bac58ae8b4a5230e4cd4d3d411b60d4d5140b4986cb9330304ccad299bdec585a4e75cc3b410ecfaf229a998e760d593bd4b)))
(br 193
(br 167
(k 8 14 0x5d4b78ac834293ade5846bd651a13553530430eb096553418635449c3a8ba971285af4d4ac82ead7a6a1ad2ea585352cac3ab630e21a3bd3328aa6c0e0ef5d42b614ab79892ea6a86ab5a9a850a8226a5f4a68d11450c9afaac8224508ad28d350c9a8aa69aa8c85bc30260aea9a9590c49523f470a9a19f56460b2e868a68869828890e18a29cc49510bf98a7a8baa3259419756d514346d4ba8ba8a116a84927146b7b264645d4c48baa122968cab61d246464cc0a1249cc14d45449ca8207894ac49351fa3841ea315394654d27c0bab26a2a9a5642b6615510be89364d411452eaa6a1a0a5aca7e8326a89392950d444e7)
(br 147
(k 8 12 0x1896f4db8ed544ca9454d41ef615ab0528d16acb4b962d2e1ab20a2b4670c544ba9daac833a4e433575614b49075659f27c0e91d75e4870cf9563781352cadb98243986219de0b48deacace1955941aa6545b89d41cc30ab1d27682cce913e21cc2a12a8a6a0a285aa7a2c27e8de1fa2d48f2cc5940c96c47d544b083b5750ed0a317c7911e5ba0ea0829d930ab14e23d072ca0d519a504b32d2a28c48304b514e344598508b3295930a108497a182544d51bd074f414a2cd930314e90a13546f41d355656f)
(br 197
(k 8 13 0xb486acbaaf26355901cebcab2d5830c99a9ad793e0e11cd565ab0354c48de27cb2a9ad79be5cc26a4648489a9195fc4258968436a8693d38421a708c56248cab2159435115a438438462ab21da1aa9e83544ea129aaa283ade02d24e4e12324d49f5659f09f15952cdf65c0b4ab25357f59c186a8821283aa29a8c4975076a123d50750413d084b125450d17c608b35a44f4b29350baa123788f41d595bcb7062473a9ab4821d7959432e7699f2f24cd590a31562b25359f14d33e1692224386f0ba86f5659f2ac435cc444a084d4a30225695049a88396919aac8e623cb7159159304875bcef)
(k 9 15 0xde2dc2dc4fab66f85659b1ce778284b493e11c778304a093317c3d4285590be4d5072dd6f04f8384a8ad22f86a9660be5bade070ac25a46b2b2284159304a294d3a5731351335641aaac9821fa515695bcef21c27c7a87a94552c534a2935212b083d4384a68ed17c9a93e51447ab61092824d55b10d1ea5d48c93513d21a3148c93527c21a7393517527cdf56597070ac205f354a08a30f6ac87a84f4a6ad270a9611b3847a90956c5842ead094d14d514b4ab219333aacade3420bcab2768d661d4b066ab233a3445a8a12827a8ac94126aa284f4a2ab25049aa12ad90e159282a29ce77b3e27a0df1de4aa9a2a29a8ad95114d59cb786f8534e105bab6534df4a49ab027a825cc09852b6a89290a89be2b6778a89615bc2a2b78c287aad213ead9be2de56cef6554142459ccb93516e1a35a43c54b5fc56ca68ba9331665b87aa324d452cef13e21a1ea2dd0706445ba1ac4ad2b7b8eac859cdf2de1a35fc5bab23bc2dc0df2fedb89f3551905bb5e59d1b5342ead783788f1dedb96f4d54503d5191c2a683551926ab0828a7091e27d5b09e8b4a82ad93504e84fa12709355659715929a2d2564c3a962ea1595d521212ad84f5590f527ab481696c4bcb7a61d4b534354768b519aba93d564a093529aad90e39cef67cc3))))
(br 183
(k 9 15 0x624434e106f16e21d351812b26092121a3845d492aa2ac94115928a425350e12a216a5b87f23c3d413d0ec87424ef56c0e128c5b8de83826a849452cc282514a31412ca5142ba9494128a708c09454d46f41def16111928213530d0956c1591254255b70442470a6a13556c9f1fd9f15d2125043b4b290d1462e5590f511956488982084a7a514e1084a4a9a8ae8125284a3145212304669562fab25ba0ec58ba89e8a34d42662f88f0c50c93bc538f60be31453956ac83b49a8748c527a4d593564889822b2504b284d49d135304a3074a6a5040bea8a629562846ec8312528d597bc4f451851a8207911ea0aca1462ac508c511eac96e83a4e0de32a49c5c99211e07f2cc8714e75c5ca961729e84345e8873c412721c49c6f30c11e378f65a9d20f11923d87316616a2845448c8e111926a4945f65c1da494b31fc54470a7a0b523c748a149c8705d4848792d48f0fe142324b305a9421752d46687923c732dc51449490b12142314434f15445744ea3212562475492a6a21a49420c528b3324434f1544182ae8a513a8c8c22a24d405b96a61a1270a7a17916a688a105a8a1494e907b315271bd5907891e2121662753513d1865942eaca9095741865a8c913a13d424e11954645f65c186598fe4383a47eb2a1953f48c87497d1594953518455ca58495195657f0424b53853d1bd290b108f3c464819a4f4792cc2847302f85b2d48f2dc24a2985989d15a2842b4508fe1252b468a4e2dc5f0a11331cc2d819a27450aa292a4e4790e1420a93452702745eaf2285275642a2928c4a1a2f4e909a8fd1c25a8bd4f46f504eb)
(k 9 16 0x1ee6ad4d1191c26ac598eb504888a08a749c4641ab5154d26a738848ba9451bc61b9e12530c7f56c30d4b05e4e153438461aca050a129a9111c26193303a5091c29a94d3dc5f0212cba6a5358b13521c8355c1cc181515ab29630c5f56c0559c21ed5d29c29ca689355c0baaae9a9414242ea2f9eaad830c7094e2ea55c4b9063f841d411820629b253ab231609314e9aba6aba4ecf93e0b394e8c8f732e1ab3ac7b99724e30ce7061d4d3ac9396e2ca15765cd5ab22ae9a94d0c305659752ceb0314e15743ad25186a69ce3f80ab17ce11ea1c25145b9862ba434ba9d6a68535572ba24a1d2ab9d6948594ac99f0f675b563783f84cc7ba9a41d8b070a9630a41d9703f8b753488a666181466ed971266ad590a732e55d3549c9f5fc56c3f8cb8266c2ab22e6a0815670a66a68bec585645649ab0a535570564609452c49a85455928aa096e27c19a41b3ead8e604d4acaae6081fd576159729a0ac82857528dcf2ae5b99f067d5949413a4a99f434e713ead85157f2b22b25355707711eada6661856c142ad96703c8a156cb38ee3981fc4b8a156cb32dc0b2b025d5cf30e1816bd4b1752b25b99f56c5645d5572fe2525654b4cc6f016623c9d2952515b43416620d5b266a68ab841ab69482aecaab62b655d592969a9ce759be05d4a6ab2c5a6610724ccb861816aba97d30a76862cc2aea7a93d564a6a66ab815630ca539d7308c8a6b027a935043b6e0a32dcebb9eac8439d74241ea5641427aa422b25c4a09354248715939d9f56cef))))))))))
(vacT 99)))
(vacT 155))
(vacT 121)))),
(brp 145
(vacF 145)
(brp 133
(vacF 133)
(brp 121
(brp 155
(vacF 155)
(brp 115
(vacF 115)
(brp 160
(brp 175
(up (br 147
(br 102
(br 103
(br 71
(k 8 16 0x1520d62f22223558516cad03a869102568b73d45d4ae8f911b1f21f222b4a5e41aa9f97511646cb318535e2ce1a622d8b13f1f2c8820c5b1d622daf69446c9f88b2cc644b4af25c85d4b92ba2bac596f3d4b509f16a2546ad7919f08db4224ab59472343424088d6acb33c435447446c849990b53555d614564c5a4a11b2d46a8baa4a1092d47174412a664c2a36354ba99d2126643324a8d52e55d0b5172b69da2ea2e4574b51aa8e8ba9a12d69e8b48a88912e42a2409b292b4a11b5d416ad58c6951644b4a4a12a6451d5e4664ba85d4b92d2365250b6ad60c2ade664ed5d5093d4a1)
(k 9 15 0xa13b45696b0d51e215d2851b24c46cb09160c5892af24f88e584284b598e1da494ae85d4b593f4947d17524a59c494ba892ad6a794205a4bdbb2cc96b5d4b0a3e5c9060950832b56708b47c0d28e8768d5574a1024a458bd98b2e46abae5088d96119b5d51f022c499426a8f119b322ba95d2cad58d295d62cbd972b38c602d2575672dc9514241812ab092520c1aa508f6578578494a12c2674bcab20b52845c9da4fb860815bc192638d309f46cad0af13e6e8928634d7a4a5747d16147cb96b420c67cbd92611c15e2dc5e4b96847d0b385ecb920d851251aa46c6387a97911b316a7972d09420a163416ac597b5747aa3eb58be15a142418548549721252e48d8d51674fc2e42d4b692546c684d55aca122c08fa8e62c62cba9a76bc5d49fac218b306d696b17cb52e427e5c8d52362ce3166ac5f34cad1692ba5d45c82d55d2ea8d8c727e0d916a5a4d506858d2a25d4cfa4a8d8c75aca124c1b22a4b59112b45e48f93f2e415162d252c27883551d1ea1daba8d598b18c35492892ab224a7691170c72419c24922b587a8b94fca11ba4f8d60b5a4a40831a5ad2546cb509f8a8a369299216b3164989f8fa2b2b38499471695b40d92f6b5a365d49f8792ced085d47906c9855756b47ca1354046b5a3d88b2d68d9ba16730a62c12a2459d2c25d5594741ad205a10ca98b24c4a99211a544b49755ad253c4b3))
(br 99
(k 8 12 0x92b3a47420cd106b2ce7e893354588ab142126151494ab16ac88f50931862ac478b557433a9285d5672de8e8574baace06b2ac5f07913a3f9a24996f35e1dc8116e324ba8be2bc2bcbaace7eaee0c90af0fe14212a64ade635ab1ad1a2baa4a2ea1422acd50931423252511e8db425987e9252ea324324ba9ea23a5d492af2ce925125584baace24a4f4ba9d23c8ba9fa1092a2494ba9e23d48f1ec4943164996a664585752a259ad21fa32a30acca3a274a888e85749313e30c8f1fa1122a4b485e51d09f30ad382f2588b76bcc2ade3c96a32424cf15d4eb)
(br 91
(k 7 12 0xc696711e5a45dc3d5692247c81fc7d1360d924c5ac8f494d29611fa2743f8fa2f83a849a4a24a6c8951a704f116d78d7be660d6f1672ca0fe9290a598344f53e4ab04995a2544d8e90102499b29282151b1565bcfd2cc3643f4ba87f4fc3f4ba9330febb8494815a4891f23acc903652518335eb784789b46c5f11f11e0e2325612364485945d45b17535659cc1ac2479d63e4b5)
(br 87
(k 9 17 0x685af4fc7c8dd1f4274929d22b2444b591e2ba3f5470bcade23ab0a660c92ca6e91d1472d67aa3e066c5758b79c9318b34630a655af68c38ae1b16b0862cc3b8eb5ade51c2acb78f12c262d1f5a45dcbc9751921664994702b2c2aba598f916f13d585691e451c17c599795a47cad616124c575ab15d2d65d56f28e3225d4644ae9755bdaf4fcb50c28c2b5a30a66cbcad6b79614cc5e43166a9662842de8d9ba7ebe62ea584bc8e90a10b4a4a7491224a30a5a9691fa0f5b42bd8fd16a3e9663e40b51facebee165354789752ded7a7e26615d17c3b9563c430a3246d1fa2d51b375830b09753065e51d16b2ea2ccc58f54f45ad5d16f306192568c3494089284bc98b5a42de24cc58d54949e8f52cc7c88d8f53757b0a11ba18b1926a862d6b1af4956f125585690930499616149284d893354710b91ba354b36346d04188117c162324f11aa2044707889eac25695d0b313f6acc1a364982bac397b2e6b78c296927e5dc7a95d60c5713d51c0d52cd5d16b4751f2d41756456f11d5853313f2d227e225af3161922242b83e926598192baa366e9793f5d70ae975175284126929e2598f90ab1e26e8c191f5a4584324d50c191f585691b45a45758b0b3112374f102b5ab2d24985cb0647d612d43325a42ac8560cfd0568dd30a2e5614cd67)
(k 9 16 0x6a9651613162ea6ad1f06b1493f51b2d4322b598b1871875acc59265d45acacade9287e93d18d0408bd684acade31a694c1a7e5a52511b30614c494b0b66584b51ba5a48fb8a23624a7883c93f31acf83caee4fd1b2d4930b516161492ab216a16a46c4eb7e1612d4b2b568885ef4824c40ad25640ce2d62d8fd3546e8524ac9aa494f114cb10575590e99ab1dcba9fabb96b0b68f50b79b292b8e0d9494770b59265bc3658323d3f11b0d92ea2927e9aa24a4f4f106d1fa558ba9ba05acd52eac89a9292ae96d2ca8fb423e966142236494ba89297530a674792ccbc847c1753326ab423e966b5824a3c96627423e1f4b35ac5d0759420ad3ad7913a13a2925b47e9251242545a9251f4b32043aced30c3466ad6f08f4cc1772051d2ba5951f05bcb30b347cab09f8b35ac5dced175564f113c2747a81024297317b2f25cd255bc5a447cb327e6a94217b3565e4b9ade32a9988ea3e78bae0b089f9e23b94f1fc23d330dd16623d6f67ccb0bb83b97911b28447a7e498d19ab3161d25e467ca117c38668ccda7e3e48f5bc0f5204dd47cd3)))))
(br 116
(k 9 17 0xd29791922d418e8388d92e8482d4c727e09531c6a8c925cb902d49f15e192c593a015cbd2cc4e8c92bd1b0c30b934c1c95acb50b51726985c8b30b530c9741c1b51725a8d912e5985a98607d274619a64f84e8dd1665a4712721a64eb22564b59661ba2cd7b1925a46d0acaee8f8c60aca3e319ba5a49f8b79472ccb50dd4ccaf059b42166a38c912630a09d564285a141c8f06d5832de1c22d49341d6b31cd50b5018e708d51728396a34c1726392ed280e131d0727e5a8b932434c0ce9852d4e141cc7274ed5740b598e8489d2f404e98e32cbd42417a638d313a375751d417a638af16642804b91e2e48d695690574ba98e768c28479a65d56b17513a09d574b498e5ba0e5a86998d2ea1ab2ea788b52cc635a105ac3caba1f4ba98e4e9aa9e831c614a95443acd902de62da531c61a0e8482e49f16e31cba98708497525c59b0a2de3242725d4ae91e698c585caea2ba698ba93d424c741c7c96a05682e2d2a12172ba96a15d2d4c931d073b4196478c70cb16e31ceb1661753245e46490931d072f42a2848b90af3e459830d8d09717531a322584c2b0e6196a1912d4649a61662b45a8a134263a0e6a8ae8c91666ea6a13a1b22d42e4b313a6a83c56f32c0b51864785f5bcd305449d2d2c58c68b513a16a274d95bcb70599aa3b45e84b85ead22cd5904992e1751852753d2ccb90fa6389c86d1a90b90f91f58d0b911a5a53d2d42d42d4c92f42eace864af65446381aa5998e24cca9836349d2bd25)
(br 158
(br 89
(k 7 14 0x2d25747e9aa3845bc41d8d0f23422f660da51492b21b2478d1634f11fa0d52742dcd916aaeb561912d6634689853122c23d5692d45a4fd18d30a38ab49e2ba810a3d51d3643644295d2ea274d081b2c194725cc1a0e2cec298b13a684d79e2479aa374688fd6641ea5d4eb0b59b21b25c85bc6747aad66c8e127424a6c8e12b414225cd916b31cd541c0b72d67ab16b48654ad1c211e0f223c9d3545e8dd61551)
(br 78
(k 7 11 0x5e8a89753326a8a389533a494d91893ac7c8dd0c5ada61418e36465a12b582d58316a2dd8b332c486845bb1669d6d0614bd38469ad6ae8694ccb066ac316c185c8c319631da50c1bcec6ad6a88448699723e57505ac6c96ec58b58b70cb18e2dc7f2841b2185284a89c26198b2e45e8508b95645a8c58b55ac5b9a631c8f5bd07)
(br 122
(k 8 14 0xd796a284b715e03e58b244bd15e0b5b1660cd916b3125d4bd15e508b10d799e3ac8396a4788386c9426bc54457823d0734d8b0d31a2cc95617a122a88fd1b26a8cc85a5253123442dc678af5ad8b05a84b95113ec599e358244a88d934d071f22d45ad691d6c580f24b99e2dc57b5e4786c862c5a975322839a63ac0d916a1e58b27c2d56b2ea679425c8848ba8d905891e285096bc664c18b686d59d2dae39af1b559d8916b1a26841a2c4b5e342b38d08f39af12e5b8edad647b16b48eb0544849422ea5a824cb798b2dc5c8b534c8f1992de62c2c45a99d2eac18f215d2ea6982d455b16316644baade848624a15456b41cc7)
(k 9 16 0x16a1d6306838f92b42ea1a24b8eb31c2d6568cb16b3065ecb933c5bace212544545252ea1561b2424ba8f12f441c7596a25433e60d071f256b3a05d4cf66cd9b0a5ecc1ace33a30a5ed0905a99ebab5e4785d4364baa4a30ab5ade6647e9422923162d6698684d5664910c298b31a6aaa230a674bd99904c91e5658d3c47e82b4e1424574284658d166416ec687eb324583e4d09aa3845acdd2bc30a2b5691596342dec2868b165a9a633a634374688d562c1bad48354d3942acb0aa881852d5071da33ca105a8e11e2c29352b50979c710665752e43b47889a999264559b22e4688f1067b0a5a4d316cad1fa2c2614ba8d105b9b238468ad216f0d96148316918b5bcba96e8385bcd92ea7596a1672e4558b58b70cf3b42de60cb59750d33c5071f23e8638b490734c2dc638b64795a3f40d10d120daf33c75859d092ea1b2344708d323d690699754d423cc49da2de5d56b41cb513c3660b79756ac8f2f4d30a115a618364c327c1222d46c8fd28417a4b8a116a5c8b58b490734c688eb2b4c705e8c7284664b284f8c5aca5e8b296a5c84246bcd196116c8f08496d3b46c8d131c12e34d8b35e5c95a678d61992ea78820e8497a3c45a410250a0e5a9a62122bc0b0a125e8478b72d50734ce1031d095a47c87888f17267834cbd1860479a6b596a839b22d233cd1255a5))))
(br 88
(k 9 18 0xb0b8a6d43741a6b5a12c2a3a2ce424306b486d4e12926a4acb1a5a884b0aae85b86eb524241ba1da375a94e484aceb289c8fd4943742a4428d50cf12a1365acd53c51d026cd53c454a4a1961a25b8d51650d55d424d1b03e885344708fe07d186688d51c24798e7e9660e0ab259cb6aea31a284d51a231cc290727e3ac59aea16b3550947415e424c28b325c23d3f04d9aa344c286886ab0a5982845a9aa34469a7e2ea75a3a30a2ea7593f3b447c7088f8e12bcdd574654b59611395b4664ca854ada375753f44e44fc839a616a20e2cc5c98e6883425ea726aa4a4e815631d99306b2875907142ba87581f411e5a9d6175654b692e639a2384fd1612d618534c679e20d1654fd0d316a3f46bc3f53f3443c47e8b50ed1a233d6706896a3f4b77643f4a15d51d078a0e33c25c5d4b4ace41cd34957902d22846e95e31c599aaae85a8b2a120b525c758dd57420e59c7596e0d5a0eb398eba9da1835943ac3ac5683e8428fe598a131c0d559c5098b374af6540b35d4c715e2ea5946a95d684b493f5b4fd0b505aada3b5750b55a408b2ccd13f52532419f5bc6383c8a10792d2da8624d896e2846eadeba96a0dd2bc7681566e8cf2bd6b0579ba4fcba9892d41ba31d8527e0a116eccaea332c493aae85585786896eb7825cb313f2d2579aa0770ccb125d5675dc2bcccad21675d4eb31cfd16709f8972ea578cf1912ea2ba3c96b31cd5424f5)
(br 74
(br 186
(k 8 13 0xbd0fa179474b9059cb51e25c80f2204b50a90f2614c72e579059cb52e4c90b796a7a9da16a2f433ced0b74fc635071896ac9313f20eb78bc8c91e231a5c99e92833c2d53f5e441c9d4740a135a67af23e56f2d4cc9691671675ac3564996f12e33c8f31cf534c3b47a823a3d48f34d0716907d11e7e8474838fa3d4b50fd1da474449525b85b835b3a266b387a81adab11d4cd67224b485b82dd9123c23c3eb3a05c8f56ac8e926b3a0e63812e324b93b45a82e4b51528e82f2b79692d4f533cd10c8967574c68ed16718e2bd09031cad3b413659969474f113931a2bc0da57af6186998284b39a66393a0c192e5985ecc89672ccaf1670b3684b498e7e9aa0f91aa568db99f3662a4c181e2c2ab21912ce57a3ab58354af0fa7e9663242747e82cc5ea723f4d50d896a3f56f3d4dd)
(br 172
(k 8 12 0x20e13318eccaced283865a99ec28578c888f96ab79ba275a730612e33d1b166c199f2cc5e98e6ac67ace2bcd09995ccc29911912e6614a10c89856ccd598959d1f06c96618e23c6cb0631c9993e55831c911b2424bd0dd142644598e12bd9d354364678dd0d516a364f90b78caabab98638ae93ac18355916350705e8b336484b0a9a819d2f5a536434a5e9ad33a60cd5a72928ce82ccd51720d56158d0c2966b49e242434c6888f96718e23e59c9d354624b35751d)
(k 9 17 0x788d93546e86487a91d0fa2e4d509d0c898b494ae9b247a0e12526a26a5c9b20fd2ba3e8b909296b4fc12eae8fd1e4d907d1393847e93a6a93e0d55742e53523a1392744244e86c8f24ba0e0b0a6a3b4b51fa07e9664e9aa1fa6e85746e8fd2cc9286e8fd24a4e9b24f9861074d47a8fd0b50c591e7e9a25b87e82cd6b059ad65e9ba15d1c44e8fd09716b3747c97a27e25cb916b2d21b45a4fd2ccd52bc15a0f24255d3d45e87a9fa0ed1fabb87aad20f51da2d28e8f20cea72ae93a839c209d614695652725a42cc83aba0ceb3283ad62d25dcfd0a113a2bc8f35446c17d770ce87ab56ae91d0c5aba4ea0e6898e1ba3c4598b097918933a33a2bc2e48b2d55d0b9aba6c8575c306fcb95758b15d18d2ba4591e9cb562ba1aa3b46ea720b94d4f10569ea374d966405a972768dd192ae8b583c4ed23d2523a8d85e4ed1793221f45ca4a3d48ea7e6786640bd1b255b3a1566e85a819e2a4d1172cc98e768d54e42f476a12b28b086742e4ed694f118b33a3b5392d22d231c6c9fa9282f6598cf172c2831d773f4355090cf16e30c6e87a8b33556947441cbb860d073564e98515e2e65acd30d916e2bc2dc4b9a60839ea374d30dd2bcab02dd0734c578b31ba4e81b2344d593a42469a0e3565986991d15e6798ec580c9674c49392d6344f523a166384fd31c20e4fcd10ed41d8327e5a47e9333841a24b9ba3246c86c8d98d90d1192365c360d732ac1da384c4867a727a91d2e5990d59a62ac5985c82e4598f2618d325c2cc47c59899ad63785990224caf0b30e1272cc89d0932d66990915e6385c84b8b33645dd3933cd557567)))
(br 60
(k 9 15 0x8f81855cd512ea6ab3a185192345512ea92825c679070b915e2745a94919130a27418530c9d41ca17041a719f34ebaba6c2830683ae66447d2cc2cc365072ee34e13ad4869c9d2858547c03e8e12cd072eeb986ad7316a67d910cb16623e5a8a106394232c5a8cf9664eb0ace9aaae8494d917534419eba8d92d25a84e8365913321b2c29692cc364bb98547c26c688bb8b52ea59969674d547407d5d4929920c93546744e97919265867525344ab055aea5744d96a26a6149286451f6946482745aaea495792e415d32cb919e35409117267aba5a942768564649b25edb35dc5658525d1f0b915a16a598c31c50508b9365a1061ba25658325d0704e9661662bc5090263828459b420a1196ce97b564568508b518b33e4897b5accf05a8ad18e192bab3a12632432c648d92ac6784b8af13933d8b05c8b31964b85699e1265ec999692bcd506c8d11aad08499921831262d455a0e38667cb35acc7574f50544ba9a23646b06896a354788545591792ea7a93acea4a031d0762d510b93c41ad2e5b5054972ccaea19e32cc58c34e4548b52e419e5a9aa05cb329c82b5830b962c759855442a4ccaea63aca0b71ab19230624cab31d070cb12262c13a618b9354316c18cc98b5dcc298e4b8172564b53542d4424ad31ccf574ed1611692c2574c702e45498e768f133c20e05596e31d996156b0f516ace9b2075b16a88f116a16aae8b08f104e85b96ab08f16cd7501ac998cf2b44e8f55d5993442cc664d92ba5d4b49662b45c92e16a1252b25ada52e42d4b32bc2ba5a5830a14cc1562cd773444e98e09116a6899e6aa3a0b5b064ccd50c596160c2c2bba665b8332b29690bb9665a55d60c1422d2c1b325d45d5ab1acc73f567)
(k 8 12 0x6e97a3542ee8e9a25982ee5d5b32d25e9a61a21661b323cd32f40bd34cab0e1284c341c24a26a494bd0f137427446c1563745a9c24ead66a9660b535416a2ccd51baa486a8b50559662842745a9ba9a9c26193e06a8eb2f46e8d9284244b09754749292624a23c34c459aa0fa3b47c8d524a389792451b2846e96a12e2da4d4ba91d2d4634ba97a1a62ba4948e96a1e2d1977356698972f43c45a8973b5a508e96a3b5792e427e2ba4751b2d42f46e8b5093474f12cccf05a8972e413e6781aa8d96a1c22d49d2cc17a9285984ea0e1223423e99e6a942b585a86acb7979494b38e109d354bd09ab0a16a275252e48f0ed16a16a3551d0b316f2725d49d16a5a525344c7)))))))
(br 131
(br 132
(br 122
(k 8 12 0x1864b9b234c364698cf28434d430574c336425ccb19e12e23cd359c13ace93d0b915a4f44aaba2da2e45ea7263852c4a8b527a69833c47b5e13d34d4309534c5b8cf57434cc4a7ab39720b12b44e93d05b9b22b4768c9574c766431c4d82d415d1ac8f284c733c2dca88284254bd575670b497a9e8a885a4c952c5a85a45b59f2965ea7a5586b4ae96d52c5442dd694f4b934c16e9e84f4b916e2d456ad208f12e69a961362b42ce5689f16e638b396b16e5caba6cb161d631c23c4d867b5211e654c59b232d3d12a5b96a083186678ae8618cf1c52ea5ba7a6c9422ac1735655d27a0bd16a2dd3d30a19130a5d59f13d16a6191ee089ea8615d2daac84d4b59723125e8b54f58b34d6f09106192e6c82ce5d4ad1624b82bab48e25598e0a8ab252cab0b38c5a96ae96d2e4067d9123c49aba5b5670c592e15d62c8f52cad34cd5)
(br 142
(k 8 12 0x2d4b92c213d1a6708cf05b96a6cade16f67c9d85f95926cd5026ab796a30a699c21622d4d51c414276862cb382e942c28b536431c31627ab7b0a18631d3528452cb538432c4d86592e2fcd527434c0ed5bc8f2d65a8698c719f3065d430c2dcd96bca1ade16f6145ab1615a0c2b16699672e4d51e41560ad574b498e33d8b09ab225acb534c23cc305ead6638cf2b2b7852cad3546b0c702845b96b5bcd32f40b513ad484eaa2c596709d96a5444896712e2d26389d23cd52fda5)
(br 118
(k 8 12 0x6a56f2a2c282845a8ad634b8862d6f19ec2a6a15a2855d0c689530a0c35bd3d19e5aaca30a35431a5b46397e2b410a658e08c738431cd56155d023ca11566185bca132c5acbf306ae96d30a52cb79aa9a93a03a9e2ba8951512de62d352ca2ba5d432c7f67c5bc5c878961172ba8658b70c196f62cbf4d43165caca758c299d2ea5941265f8955741724aade63812eb3aca196a58595432da5d56f2d4c909a96510a234bf0971722dc3c45589d1f40f25c85a85c93d2fd6f284cb0274952dc08f2849d1d62c25b4594b6850a7ab796a618cb3842445f84082da9f97e4696a6a8b697505c8d567cc5847841942b78478b69729c96a0bf27c549e2678d38d9b861722a44e8ad30ac58bb89533205fadad596b69c2747599f70c12a3559d0e92f45c85cacac5aba16a1653a4b69721723b8cf4e409513a7497a1562a4cc89e92adc862cab5956f31da5)
(k 9 14 0x2eaae98d1852ca5d56f0509c22141592d6e1aba6345ad6f6149d04ab1632c1b26258b2ead5834c638c325465b861b25b4b58c7038495624b28e962c5d4f1574584c5a9608512ac5862c6192ab586986992a2dc67a8e18b255595bda51850d93123666258b189584306b594770c584c5b3ed28d89d113a664b282cac5b5e5b5a506c49d62c62c38ec58c59c236495694baad62ca1952dccf9b21a56acd19a633e67a8eb7862cba9a611e6c8cb03f88f34c67a8ea596a0b398e33cad15909b254bd0d32e426cbf09118e09530c5f8b598e558ad1c432c5f8568955a45644a92216f31a2d82b47912a2d65f9226984d8ad0a397232c6192e6c83a45f97a16d5acad31da5059cad19630c5c8bf25c2ce5698e648568cb0b588f17c6198e2b25ac2d64891a26c136244936346397e4e9aa33e31c0b6b78b90450ea63b4a0b897533a5b4c2a96698638b718b2fceb3241924e89e94b13d274ab3845b461462c9d09d11a1722359f32a33d8d0b7142614cf98b4f4b6ade1852b45d53d13a192b6a965a8ae97517217534c65ade0eb3225d4c29a631c70b3eb78c6867aea6146c4ba8eb2d6698e919e6c4bab3eb7ba22d82fc4aaba0c76fc2fcb75bcc90cb17e14b62cb79c24e97a19f62c2745f84a8bf1a534c2fc9d634564c89831d134acf86593a48817ec596d6fcd498eae8678c28aeb165b5bf5bc17ece85682fd8b574c70e92b209d615b318713a2e58b6355135535))))
(br 142
(br 168
(k 8 15 0x759961676ccc71660d52cc0d12cd9d29a63b160971aa33cb318b0d51a25586c8d12b45498e1422ac4e84889d5bcc31ac0c89993d4b915a6983169a9c2044986639aa4e8172c5ad25ac2745c87087094225cc760c644c49991992d2c5ade488b78634ba93a2e82d6c598e568638d512e5986acc72de5b8275ad2e217162c32e6198b59c9709d284b93653d0c31a234c1422b4c316e2cd6f0d12ac6c49a868a4a5c82e4d10ed15a9a8508ad166c88ab5bc535832d25e4b39ea63833d6f0eb0c89b2345b331d750618bc9912e49113a0499a65c8b309715d284c3364199644b494d13ac59790e11de558b3171179166ac96730cc73547912533262c0d1172d39993164e863952768dd04d468922c59b30205b3244d309118d4f49d354bf)
(k 9 15 0x1596641aacc8790284bf3bc699721992de3acd11ba548ac9b2ba819e4d5992245c8dc9990c4868b6a63833ced5bcccaee3aca90c71752cecc8b698d332c581a635b4a356166cb9835d435431647972316598698a10f263926d98c68b505993a2d45eaea8885d4d289d34c5bc6a9662f5593654b0950d31252c434cbf2ea5e8dd0d31ba1a61c4599aa30e32a1aa31d9d664ba96108f316d598d1675e4bab322f2b0b8a49823cc597e1a62acb79ea384b7059d8b2c25d4bd44438a5893d1ba17e34a9e9a65d42fcba9990ba8e6589aab596a29659c2e45e8b35641e415a2d450a9615a2d4508b74f4d330ec582dc4f95a2f216a9e97215a25c5989e96a6ab320508b32dd3d0b916e2f459ab2b79b2b483845dd4b05e9d65f9321a61b418624cc59a6079284e131cb905f97217a6982e5990f2688598bd18631c5f9aaac89f88f1a218b292cc969174352664991a21a635549042b325a4b92fc34c624e10cf1c234c2225d59964426433c856a4b916b5a460d492543445c4c196952c524c585cb225f86a8cc9725a5672ea3c96a0a1354598d11992d20619422e4d5564790b909a8e131c6786896ac18d30b48cf1726aab24a8624c298e1b530ab3b323545a58b06898e758664c28f233234d971a2bba96169172698cf1a21691a6b585ca6a6a97e4882ccd504b9a627c599721a66386a8c70b30972f5591ac5dcc298b02dcb566416ec599f6442dcccb0ab3861575059b4a6a85b8c31752e49d564793655d))
(k 9 15 0x1222d418b2d4ed4e4b484884d9b22ea1226aa6a2ba26acc9753b41aa34c5c93a09d5740d513aae9a6c692209b0b9192274d3354d92d261ab20c3aca7682755905e44eb0e61b169a84e8dd0c686495a9a8dd62d511b25a4e102fd5d2746645b4bbaea17516d61cd597eae9da0b50f22fc5e99637430e5faba0c593a2a4bf05fb1656aa29a9d61722ea5b4b505a8ba9a655816ab29753b41b2c3ada5ca7209d316e19a70364648b534d8b05c8b3365591e40d3364c31675dc2745b8244649a62dd6762c0619a65c8b3365592555d04e9861922e49719e0598b71726caba3755909d4bd513d409731ced0678dd57405a9b25caba9ea762ba0479b231d5d2d42ba5a8cb15d2a264a6a2ea2725945a9967684e862d6f175274bf374eb444344678d309d2fc4f4ba85b8c934d69031d754e42cc5bc9d04898e76aa206caea17a69a721da5a5512e5590b696a2e4788498911926a81366a85c8d562cb30d52fd870c685f9aa5a8689e21672da599b29f8634b316e0932cc5b9722d26184a9b233d394ec274c38568b934c2e4b78639b2ba82b45b9a661d8b1925d4c70ad0c195926c4f4d370c15a594d330ec59aa27a2dc56ade18e1a65d56d0d32ea9e96ab48768698d919e13a34cc769c13a6882dc9d3641722d431cb48b52f54b04eb3a356b6ace69b169c89a9b30d94f41da638d90b70c32de6393aac81722b56934c1aa2154d06892e2aced05c9953446a93a4f4c70a116e5342d65a4a14f4d962d513d525)))
(br 163
(br 132
(k 8 12 0x19531d0d02446757b2bc26a479866fa960d31992d5a51a932a5b4f50ad31270ace25da54f4089355a5192868b689511e5bcf531c5d42ce4b9aa0f62ce4b96f3d412e0f625d95254b285c89b1563124b9aa869beb48509611672e48682b47105aa7a16a8685b8ad3b47a8f2639d60ed1ea15621a5a99a364b70ed1ea19a2dc2b45089513664a1a6fa7e18e5bc1624794f3bc59cd38d52c2b38334f516a478bd9692ba86b2a2da5d43b47a8bd9753546550d59c434478a93359f17526a4354f2b42c4a7867d750b51ea30ca78b723daf047b4e59427eb69753b45ac69c6aaf65955d1892ea1eab495d4f56705499a3129e8b1434b913d0d7aea7685d4b92de7a811eb79ea434b109e90d2f446ced08311e7a8d616a16a2debaa7a15d31cb79ea434cd284cf)
(k 9 17 0xceb0aae833c16f2c4af6155d2a20bd8679b26aaba5a51f05b8668aeace639fa37433c63a7a1a531c3c42dccd4fc1be2bc5b96a0678b74fcc3b3a584cd1d2b4831c6796260c6685c8991625a8e95750d07aad2162ae88682755d2a2748792bc434cf47ceb65434c65cb49750baace5a46b0fd0b94348f30c21a599d62d21faad8c39ea2ea2eac2878ab619746d6930c7598e3bc30ccf15e2ea0618f51d6638ef56c9f9fa1aa3d416a5bc6ab62292488f11d6c293f5742d46a8fd1eab49624f40f1614759695741855d4ed0c73f433cc28b95751b05ad752bac896507c8a95d4b296f2b616659d852d26f8c296931d110af0694b74fcfd0d530a2e55d06a9a5584cead28699ab6816a3c42d47897233475b0a0b532ed999f1d69faea23e7a869cb91850ba95e6e9e215e2eabd8bd997614d506646f8c7166d3b666d4b961416a5c8c73ac32e6f9ba8891917b27e33c30a5a467b0630a33cc8af66aa36ae8665854f41963745cb0a192ca81429fb0a6686142dad585799204a95ee3857ace65cdf2d5890cb86acd195ec496acead20a16ccdb9a332e3ac674d1ad206690a275c51ad6257b0cf0c1b6e6ccd1ad234ebd9aaa88675690ceb2a058b8615ee2b1236ac1a7e5a86686fa7e1ab382c4ad26a82d2d99a366465c675b30d99a3664c70c196a334cf67c33e69d89236bdb0aaea1aac85d4f91750dd0cf435116145d41d62ca5d4cd31cfd161064b125aca198e3665ecac98703559f584b599a6f86255919a67a1a3d56902c486ad2638869be1752f6768bd969434cf46d4f))
(br 99
(br 151
(k 9 15 0x16d2ee2ee53c9314f2ee6499a0cd5943345c8b35d408f2e46199e2ccb5061ada544973b430c7085e4b6a9a2cccd3f43bc5441accf1eac282fced0a895a2e5350713d4eb0778bf2d56906353934218b54462d6f614cf09e8ad172275350b796a2a45c8ad13a7681c4b51722c4509ea7582de62ccd17a2b5a55a48f019eb799aba85449719e16725c5bceb08f33a59ccf5d4ed0568d796f28662ced0c5aa2ce9d61855441f45bcba91e7699e9a8c29750a198514275ade0bab8a594cd5a53d1e5091770f51722bcb329a25c930bb8af2cd6f61c1a562cc6aeed58cf030a5eccd6855929e33a17233cd11fa6ad775d429e5657530e0932debb838ebbade1a2a68c91fa23c59b1649b0e1ab192b0aea6682ee4099a2f4ac8d519e3f4af5a40c962d4d0c58d13345e8498cf615591c331631633d6953d5149461423d8d067aee23d090e13f411e67ade05bd772b2634b33342ee668e13f54b02e5a115e6787eaee18315ea7a9a9c86a8d106a95e334142d2a12498e102fd6f3345c85c8c319aa784a9c215a285093246146359d0af1865dcb30d516f384df185325595a50d)
(br 119
(br 166
(k 7 12 0x1fa56cc195ea78c5824d6961ca885097504986b14220cc95dc17ac88fa2849319e5d54f46ccd05acd50a111e66a3670862d510ae9fa4e4a8a327a86697518319a3655d187097142baa6617530eb5869ac246c15d634c1b3ec5ad219a2a430c645c7674bc98b5451d)
(k 9 16 0x1a33066ada51923d5750cd1ea1d55d52552c31a928698ab1267696d4e44949c86691d46cd107a9ab674928d2a3a3c85d4f523a7e89e8ed058aba5445e82b2cbaa2929ea0ba9873653318332e5d55d47432eae9510358e699a122ea12552cae9ea0c597e2ea7aaba8e833a5d4ed23a3ca12bb92e1ea1875b4fd2a21ea0b5a9ed396f4d4b285a9510d316ab78974f509019ac695e9995147412ebb84b97919ab685b4cd3f417b5645fb4a5e44ba3a8dab616f4744751b0ad17a1623f45e8af1724986a8f507923623a8492a5588f1ec16a2c25e8ba82f4cd2c4f54243a42f5591592da324c315916e24c5bcc58d56942dcdf0a11626499a0b115e24ca58b6ab2c587e93d15ada850cc5adab79ea928478b78aca36508acb161621591623358b1ac479be15162c508618ab16e5a9ea8e9120cf8ad1625ddb515962cf505e9ea2d50902d55962c0a16ccd55e42b26a8b937c2b260d8b0d5162cc9ea8e92eb482d4ed26a16d46ccd0ac91b19a5d5a50932d2bca3a0b55647684b8b54f45bc9ca6a848232508d61ec1021025096a296334ad20cf507a8ae969474071285594243349291d1092f4a11392d4668b13d4d391e3585451d0b517a142668b14245742c509342ae9392a2c88bd93956465c58a967a906050aba5a44947d334574928a8b0a1ea475695649362c0b919a768ba9393d55d05a8b73347a97947411d1ea2585c8f64b823a50aea23a334790ba99a2c50920c0f51e47724d970769722368e9a2bb85a49510919a5886dd4b0fa50cad18b19a23a3c87a8b49514956b2842846884e4b496a3c83b48e9723d4951750a11f4cd24d4f0929422d48484e42c41025b44b335092844e4b53d42a22c52519a4757930ccf))
(br 167
(br 180
(k 8 15 0x19f5acd18424ccb3edb98b0d99a662c84ace2120b923a3f54b46d770a90d11c2334890648d34948d90923a588f50ac9863d5b519f6d4a68c9434748f51b529a1ec424eb1eadb98b0688fd52d776fc7f0668f568447492b1a31a6d47a82ce67d992ea46db35e421a3d5ad1fa0a93845c9a2648f624a3351b19a62c584c5b3e1a14348eace0bd2e470b6ad287e96d21a648c59b53d43848e8f519aa691221a424eb24c2b28694b18959c4746d50d1641b54948e90d52d770e19b516b635251652ce172daa1aa183f52535a2d65651d3d446c50c7490d68c494475991d94343a51b6cc2ac578bc8e93424447a83a575564648fee18f6cb8618ac8fd4948e8ac9894341b75650d1cc1fa3a4c3a36665c51eaad818662ca133416712a2c4bd29a928aca3a17b59d0d1640b934cbaa4a19a59d0d50c4348e997125093434d15dc0a6b164a9a6544ba8c5a1216a5651d3d4cf)
(k 9 14 0x2f265ccf5ac0c69fa2f26697524d4d17733e678c389297e5640e291e84b0a6b4ca8fd67d5b5ec3b49d34a8e90d0932e48884451d1e409e2fcb90fe688fd06a8d92843c4668ed2b42b24d4d91353c4b906c4cd46c1a7694d918d31278a4ae0ab624a3b42851d0f51975dc20c68b5e5a8b397723611e6982ea5ca6a3d495056a3a3c9b21061e45791b038a36444cc94207f152ba999324cd03b4b95d45791d3c4cf07a8fd5d486886935049b0e7ea2275a9605cada9287a8b93b465cc48c34347e8c19791ea0f52f476aea1252f4868ed0bd3d5a10b690d65c3d4d15dccf0ed0ed17a9a96d1fa0a91729a8625092d50d3ac2da425351fa1722c446c6198934c1525c8e92b25a8a586aab250a1a2f663467cd2b1261c17ec69870b943458861c2e99752c5f8b12856d4955b0f52ea2ea2c40f23eb426a8384d546c65434cd543488a9a9c8ba90d1a74d438660cd191e21a3d47919a31215a3b45ea2275b0a19730e9281fa5faf660c60d6b2842f661d253a461d790d199734ec69892f26942f6a58e934c35a9a98930656460d6b2850d56d51))
(br 117
(k 9 13 0x9f25c64888942222688668669420a89da4f88119a324ad20c12e284c30972c466966142106132598a15d44e83b43b49719a5c88894219a324cd152384649722848317510d0b547569272598f21fa4744747511d2ea4f466906162204b3345af02b51d32a11d5e4bab56356ad8192568b91423c8cd33c83008e5699e324830ed16a04ea22688655113f4849620f63b4c925c6b59c21a474d10baa3a3b413d1424b84e8fe889fa5880a88aaca82aada4b84b8e62f262cb39067e825ced424c92fc07560c574bab3213a6ad6f6bc508cd272588849ea508b527c6249c986c585a45ab165d416a3a8b4975664c5b060d48cd6adaf1891eac5ade218ba9512e45a91d15a2c4f50b915a544549da088aea5a99a67852ccf2662fc2725450d2123355b16f2f6654d9b5e0b8965574bdb562a21ea8499ec5b4e27a565690b54e59913a4240b1204f52842d45f8ea1115a4cd6dc1025745099a2fc0cd2042fced222c5983135306ad8d6c3830652cad84255d6ac6b0cd1da3068ea665881692bad59832c46b1722127a8f61333d4668668f55644cced30c16a335110588cd3d45aab23b4cf59c8f)
(br 97
(k 8 12 0xb48b50b562c2a23248919e568544849121255a421ab599e5349f284232274f50b48f25ac224b5aea2751d014244ad233d6b425af044b062a261d4d59c3d46a8c917225c3d41741026c8d51627a90d07aab67e92e508ee0848fd2c4f515b0f561430e3c91b5a4b50cf29a19e534a895a19e56cb94642361392748dab24255b029a2a9ea3f44b25c3d421a6a8f53848909ca9a1592da6a8e215a434b6a6a679424788693d2d25342bac39690b119a8d81b29287e935465a129a5a5755b42d23c8b496f5d423d5103c9b24a8b513aae81e49513a2d5392a28c9ea16a0d919aba856abac29510b72d6a6859d6d0ab5ac5bad28e89291b23233224a142868cd5448dab60cf33265cbaa960f5274768d510d19a3aaa234e6cccf9c31c365d5d61421a355c732e1aa4b8929420f246c1bca12d569564b3)
(k 9 13 0x46d5b29a5a461cae96f2ea0f633d1b2d26682d51921a1562fc21a46d8524a3899a13956cb49c2ac8488cd0575992cd850cd1c25d54d0cd1723856947411e59c2b450b0a3a8508ad17e9aa1203d5970cd2ce2182e47ab2e4bad25348319e2a21561724bad20ab12e8e8d59eaa682d47a9091723345491e678d616e16e11e2accd5642dc59d251aa15a3354d03348566585474574b499916730a65d5111e7a96609d2ac3847a9060475851eacb9061092b2588b91093246b25c0f2544ad172172474d107692e3344e4a10d12725a91e0b91eaac8669694744742b4669eaa88508569ea84906678ae87e87aacea69a15744747a858a4ab48f210d6145a8e10b13d42bac28cd214708f516ab4a3acc8464f51c2c3833485565252ca3843f4568cd3d43d470b0a19a19a428508cd3d470a9aa896625b1615d3d416e6ca3a31643459cc483b46ab3ad9aba8484e43547690d545592da2de65cb5a1267d5b0bf15916e15a2d51d1721ea2ce6aa124b816e6683355916e7aa4a2b212a70a1a1622ac5447f1c215a5ba3a0bf2ac588ad1022dd092242e47b5a415112a558b13842a28c9ea2ea0972c42a2359562dd670b12fd1d53473))))))
(br 91
(br 143
(k 8 13 0x5f93a17e5a4d31b22ea434a686c8cf2d2ae8998ae85aaea8d9655a48d8b32ba2ba67a1a0d1584ba91b5357733429a669670c90b492a5a4669392446cacea689a9692ce7cb162d231a4e45a9da16931a2cccd4357738413a7c96d30a5746782725c96f1b2ad97a0bb8cf5d4cd0b90b925c598cf4e430a5d4cd0b925c67aba768ad96905ca729a8a88544b491233ccd61406495e748d125c6796a86ab209d15e5c8bd89d29ac58baad209734c6789d574588558cf29a1a61a62ad992deb4830ab7aea53551334f50c683349d06c8f2335a55dca69121a23649706caee1672decc8364bdaeabb96617715e5c99e2cea6aba19a06cacec5a9aa882e4cf0b53843344b88699e6985d5670b5334d95a51d)
(br 119
(k 8 13 0x31633417b324c699a3651b0d91592ac668335691fa5f8424ed1771694ed251ea5a8ac9a25a8e91b22fc1065789b3346cc74874a76cb83348d8e9092af23a56f09b60c5711b0b519a2fd7914249aee2fa7e32e62c4244258b60c4d41b27aa320df3b49a86c9ea8486f96913d3651d2e4272364b493d4ec2d299a3a16a1be7691d4256102ee534932b68e9a28d92e0bf42424c5fa3a0e1212748bf07aad2c1b161921b23348f2865c8bb8425834f4ba9831d2498474b556d6915b1d29f8a18e94cd611511d234a34a8e8f55dc3d48e96d1d21d23347eaee2b22fc74a769f850d3d2223f45b43a53b0e911e668559ea928478a1475695bc5642b2534d119a4780fd2ea49992668fa1c250a364484b8670be20c16a8e84799a458928f504b93f24cb909746d7705bd3f4944f4f505b12e22c8f0cd0cd22cb94eccf)
(br 111
(k 9 15 0x4745ca7eb39af0768b5564848f519ae38428b50971f233d3d1af19e6688491d1222d466ace2558b06695a0f93341025a99e4a8d782ba474952e466866a1a67866a66eb85c89516d3162665c99ab395e10d23a4f42247593d6549dade1d656cbab4e1d628486870a1a3d48eb5e3e4334869d6b7816a3244bab25b50d56c3b4a18448eb30686a66e384355905a51d2da9988d959316c192e15b2668683345aad22d299bae1423d46690d60c890b48d9494f965c9b0a11611720911925c8a1434891590913d4f90509721724348d83350d236bd87a9225799e3b85c91d03c9729d88e8e11ea1514f4589361029d9a223a564136558cb9672ba4ea7a6c84948e8fd1e41b24e91b21a0d965c3c9724b83f49d040ade2e5252362a25a44aa1a5098630e32ea8807916c2f60c9b2ce669660b326c5758b2361128682d44e92e19a5996b0973f4c309296a3b40f27690d2e42d2928b493f43410a5bcb3524cd56419ab493f4244cc1ab434cd5a46ac5bc9b4fc29a3f9332d24b86ac26cc5ade669668e816962c971663f8b0ab614216a334890cd07f274b35bd3b11d0568b557462c16d2ea768fd1bc3f9422cd6f274334768399fa46459cb4a3a4256105d4b28f22a4849da334b905484e9392123c9da09d1523f89b3350d3acbf)
(k 9 17 0x18d05a9962c2668668eb0eb19abaab24eced0b3979166b0859d610cd19216ab0b2a7593b3f42c21d6ae8cc96f167585653b5090912de5840c8b366acb31d2b78ba9672f2365615dc1b22bc5d4b48d919abbade7a8b38364cd0d964474ade0b31b2c88ca85a8cd1fa6ada559d614ed250d32b631a678669b24cc32e2f8c486caea4b8b49332fc564668345b31b324c12ad9a66b389997e55b321d61a217e364a174c2b22f8cf2ea05699a33c8f1420ad0ad5d4b999a5f9d6bc83346c9d6d7ade8e8306b69593341752d4d10cd3651d05f9830bf306d299a1a2059aea2d4d12c423ccd0c39266acbf47419ac898317e8485b58323aacb6611d65c1fa66959384af0c1bee2de33c6fcc18beef8d999b05f136c1859aeacbaee8d8c29652b2159334d10cd2d27085a85aab20c4b2e59d590b999a8e9a618732e5ccd31922e660ccb8b48fd2666256717ce10772ce6795e2d22d22e5a51920b934c688575853355902f9a616a68a3a424173306ca92a306b285a4b39261fd85385b30648cf2d418959cd12d28e8312c18e92ce5a55d16512a7e9c20b52ca16a7499638467a122ce1725a4ab09b2d42ba25456b4a4244e97e169494cc9695e44e8c92123a59d11b2e6b08be1612d44d89d17e3322cad2992448344bf2cc1dc5f99e66aee1a259c6442555901fc678ee32e2fda534ccd6340bf334d30ac8c957424539191634d11093a4b50c92ce166669fa9d81623a4cb61404e88568ccd97361415ad2909594cb19a5f82fc911592ceb09950ad2ba08169424daf0ad6559d0b4844b4a40973584cd0bf2ce0ad3359533cb53ad0d))))
(br 75
(br 143
(k 9 14 0x535392d22664e4b496206e96ad697e0ab62c16ab39973c4122b38625676146accb8795dcd50cf0f13744ccae9aa9a82cec28ce9895dd5d06aaee9c8c2aa207496a648b35a50d1750baaa23429ca6a5a4324598c69694e4a8a1a16a3446644eb56684c29513541aa9c989435970d516a16ae7865cb54e465d8959d5d30c65c62416ad5a365d577062577574ba9da1a633c26cb50136bb9669c9513550d26a5cab217e3a45c89aaa25a4a89612ea575352ca534574b4a1aca8ba95d2d2b682b2ae90d2ca6e9750cb0c93b47918b1653b45650d345770ca8b51893c55d2ca5d418b5942e5754e43c45caba768574618cf2a25a5852ca2ba4e4b496a86ace75819e9c9da2ee2ee5a4c4aceae8b3833a6255d2eacbab20d91e41daba95d345772ac2d45345352f2b2a88b6823cd916a374689561da4d45a56d2e5390bbb0632e2eed495156415e30d8506c91e55847972b3abac58bd834d6724433a5347905646495e30d8529a97aa22ba5d44d89516715d1e4af0aeaee18b574baacebd84a85b52f2bc914e4332618a6a7229aa8859c95185175312bbab2ae9b26a9ea0d11ba0631a232d771ba5a8ac9b2ba80e66a8d12fc664cb3c416a5f80d93c5ab2d417a6c895624baab2b48565891855d4624a68c2aeac3862433d7525419eba962cb8365b318732ec48d9aeab3aba0c35340d161cc59265f9350d532e5d5595451d)
(br 119
(k 9 14 0x6145b4b2899b0a56ced0b49852b667509097926c58a88fd0b69693649ca4a6a9ea09f956688d51a61b35e4508614a6926c581adb3068b1649a365f812656d1b1562e4d315b34416a24cad95e6a9628e860c3645aad26151d08f42434c648324ac9ea4245651d5a58b1592764743d4769420f55d49ca6a19e76a12475af2f227230a5a4f51da4758b2e433a4e47e9513d4ac8b486c8b6a727a93b49415123d3d0fd25419e5a4b514258a3a6a8648cf06fb0633c2d2bc9628ea36cb89f89fa3a15b2e4648df4245748d9510769971eaaeb0ac58544f521265c47484a661592e48482fdb34753f09c9724755b1cc65c9986c98d2f627aa882da9c97227e84b3ead84fdb32a2196ed98b15133ead8748df4cd8526c2f6c2869823ac6af25fa7e9db4e1a64244243451d6641928480d369c7694206b33c69b16849ea16a2fc5a4ae9ea5e51d2e424a3f457a762e48491d58452c9d9590d916d31a3b5394942f27e8d90b092662c332c5ab2b48284ed0c4942acaba8e9aa1da1aa5785a8c942419ec18679912ea588d29795651d46d77)
(br 151
(k 8 13 0x19e769590648d55a43f8cf0631362ee9c9691fc4e4cf30c634d0b2e5dd390679ab59c355391925b4b565d692bd590cf34a1aa7e832e59979354354c68dd2fc2e4cf4e53b434758f518b0cf32ea58618af0354af2d56905ead2a8ab20af17ed583c4d51be3641da7899e9fa761b25d42f65358b544f549426a6482d2cba1a7485954b31a5d40c965d0d4fc26acbb0a0e2325693541512ea76b0621a4d43563f9833b4cb021ab392660d3f2d26a97e3641da5f96700ee76992c28fe1421d64fcb4acec1826c5c96930c614625693259737c2a2c58d098d67c342a58c2aa27587690d05a4bf4353f5dc3542a45c9da4344d4648324cb15a8685c9ea20886962cb86490d17527e1753ad513b56733d09)
(br 111
(br 203
(k 8 13 0x1a6494b90b50b30c620cb9192c5870d695b4848f5284354869722d4b92d24345d5590b52ba2747e9ea175614b3969474b304eb1631646cb50a13543d49286a8b55645d5352e48f30c0b3474d51751a6364849692e45a42da62d4b2ea5a525212434c34f41026a98b09a9aa62c2725d4b93b52504ea4a3b42725a5253542726a84297286ab20409722b4f50d39722cac59da0ad1da47876ace6a82e4d519286a122ba0d55d4ae859d592226cb0a16626d3f159222b4a3a3c82e4c590227e5d4b4a4a2ba1728889c9692ea928ae98d2d286ab215630a1eab49862ea3249e93519f31a5d4ed2e5090dd15d212c284d8409112bd3f09297556488ad28e92a23609d2ea92ab22b2494b49ea19e4fcc285d5850b34fd5d1fa0b556488ad28e8204d51922ce23ced424b1)
(br 179
(k 8 15 0x1091ea17e7585a8eb1b2192b49722d25c8b4a3ac59090d13ac6486495e06b3ac544b4b164242d4848d51fa3997ec18212544ed27ad389d90915e6a90d56c2b2398af1d61753ac564648e65fa660ed1922d24a9722bc5899e3162e44e4baa4a3162e4769d616d4e4b495d0b91aa678768769aaada76139354588b90c5a72769193d417e165234b93b46842e4589da7aa12d887a8b31091923ac1fa4e8a68c95749c96960c67b160eb3f4ac90923ab082ca849252ea7688c8614bcab662d253d42c4678ed15227e5a48d474b903f4813d4ac89c8ed16956456d3b49419eae8489753b50909fa6619d5a4ae857a7eac85f8b93b51d3542a25a4b90d13ac3451d06a97e84a1a3c87a90905c9d60d298b30ab4a1a5d5093242a2758f50759332fc0f27599e8e807918ccf3ad093b4ad)
(k 9 14 0x1a11d60d63f86a8c356c998c58b12ea30ccf13d1730f51fabab424fc17230ca10a898d564b30a8936ac97230d0d56c62c6199e0b923a4d8c34cc2f11d21211d1d6ba9092c4316aea7a1d630d4b6bc3240d64d96612a12aa48564509aa3c9860ac8d630a99b8614b2b2adb5a4fc186a593b15d2ea4253d0ed0bdab6598a89755e44e4a8a1aac8f25c84747a8915745653921223a3d4fd2c4770c30bd9722d45e5330aeb56c58768544b91862d50d56d5917510d35662c84aba5453d11d2123425658b1a10f523a3545c8b5564c303c8b530c2b4cf3ad4b0574999ea2ba4cced30c4744749e96d4445749cab26885c89123a424d52c48f1852764748484ec8e9097645649d8ba9d6425a10b9aba5443acf90eb276d08d64fdab0274c32722d5591d64ec11e768d54255b2fc1624d88f1d623a2d2584c591b2c4a5b8e0e63ac9d8848eb3b442462ceb324bf08e8f523c8480e6888ed4748497e3523ac534b48b4a3a3ad790d9b864d46cc61a36b685a56d23a425617dc3ac2c27585a4d53d4b321216d46ca171d830cea1233e08f3ac578c35b54b27634e34e6a96110946cb10eb1a74ec8d8584ed424bf56d87)))
(k 8 12 0x1622e486a3a34e2a5090574d521aac846ca121a588ac8f525423a5644947a8848834345a86a996cfb86b395e1672d47890d0a146c5cab217946c868d94442d4ba8f13b51d0b38f22c5095dc10d1395e47a962cb8d5836ecd9062b8cf82a5796ac07b12acfba6cd91e34265c65cd91976241729291d1ea4357970d674ec1aa2d50d15e0549da2c2b48b68ad35a3b4f149467c69d8d0910cc96a634d11aad58cf4353b1670d50b085a9726785c9aad28ae965324ed0d385a99e768e902d48d136d28c93550d4241426a860d793c43a6c6933434634c186e8d5142999ab1cc1b163467d7919ee9867d6d19f1aabcb5610967d5b69c1836656933e1aa7e824c912d4d11ba2d26a8c1b125d53359c3c4689992363065242eab3926d982d47e9a23751106a97216a614ad8ad93a5e4733b587474bf)))))
(br 59
(br 179
(br 111
(k 8 12 0x599da1a6464f516919e8eaa2424668cf2ba342614cf2b6cf8da2725442cc618ed56c53ccf2441422b4cf1666c93369c4ecac8668b92cc648849a630e1ba9c9862d2c1892834cad23c4947691d2e4cf11d4cd610af1c21691ba14247847b06618c194d1f25f8204793864ecb31ac1391fa9d8595392a261b4ead85083595a2c44585749f9692e415d4e4b915a47a762cc2b45088b0cd2ccc30b5922212e195e679aa0429722b419a5685a59f2f65ca9e6783247329e5f81aa3345a4e128419ea7867a125691e139284548fd1ba33c1fa508a95a48b30c19a2e5690e11920955a59710c2d2b68b499f5655b26605b4cd212e1ad219f5743345488d192b49391b4cf2bd0d)
(k 9 14 0x2045a4c9037569435970dd19b6241aab48fd204b986586a8cb204534495693258315c2ea7a90d23a3862b25dcdd5742a27084e50d1ea698a695d1e22d656539354910669c2375330cd1ea21a19a7aab210a3d4c95a51f10d1a70d512686867c933064cd7719f266ac99a24a1ba21a574d5244b4a7619a1e2334ba9ba2ba5a47e9aa8e87682359f1615a4d52ca848355691fa0af356335694343b49fa129786a8dd0c286a8dd5755929ebd83b57707896b614ba9ba99834c64a1a474192869bab4a3e5f834c3c96b30c9d8a88f129615153c9db86574162a78c30619da474a90a78c323ccd5ec34c5485ed4f3564ec8f14f276424888354cd1622cd5970d690474b953c102508b31525acc33646702ee86b3635a1e49cb06db9ab564658f52122128693b16d21aa7b8608f9ea5c8668dd434434b58b297529a575c335430a6550d29a5748e9e2bd856464a1a08d3541a63ca1abd8da14f2d24242ba38ab22bab59aa0a6a9e5b44a95d354575593c4912bc2f65ad750a94245ec9c85b4a69aab595ecf8668f10cd15e4685d4cd34c424a91091591852ba6253b70c1a66a8ac91d3c59f24421a6691d2121723d4848a919abb87a86a9964e42b2cd8d5b3e2b2324d5aee8695e24a5748ea76b48d94fccf))
(br 195
(br 119
(k 8 14 0x2bc47446ccd34c364579562361722ac6a8a14748497e1923f4b59c3169266b0824c634c194247ccd1c28d85596d1095840cd24cd305099a3a4bf46c177192668558bf4759d1d26aa7e17e17e5c8478d523eb082c45c9a61aa5fa36ad8da0cd4943546fa3a183664f50ab19a3848e8c323e11f5a499ac205092647ccd1c28da9a2124745c81aa3e95a2e4cd34c5f8ab08d99a2fca11cc57a7e0b117e3348e9aa15e47d610d30d553d1b56c3646745848da9a4747918305099a364699262bd3f0cd2362bcfd5dc89)
(k 9 14 0x63486824cd5102325252663b45844cd0d0c696924cc1a4abb82b66a8bc96d3c52521a9d8748931852da594ed0c91aa86a121a73341b43c48dab6698e999d306284869793541aaa69ba8e89d8c198627e5a45690d18646ccd076a7e5a50904ecc94344242049a8c943583064a7e2cc6e864a1a177334a785a4649353552513f2d284b062b95e978574b499a3d43357716914d16914d46d4f1365dccd34c3b41eab686e902133284ed3342054d2da574bb9aa0b9284559ea4746e9b219a2ee5a46d1ba699860913742846e83754f3a4589a61661022da9a96b4e44bd513545b45a499902668ae8334b2a1a1567aad21ea999925786cd332ba5a44e4ae9332d26182ea7cb6656c534b4bb20b934c4e87699ad6a9e2720c95a476933335770cd29a14d544d52d23751d2fd1f06e88696905ca967a9660b96cc23a6a90d2bd3f1352d62862cc23a2cdb3664d508f1668d85987e8cfad266a1a21b2e0b6ad2468868d5116668bf192574458da578668868da1726c9860dd584bcad21b4af13e22c4747a88ea3a3b54d1ea448f910d374c379c464366b4ada598b689b03a68d9422cc86adad9a7ec180cd27c699723253f17e1b326c3553b2cc166e18a6b52236e0ada5e5b316915d5346eb3e1660cd1924d8bf4fdd306693e30c4d8b6966e394f60c23617e2cc474dd20464ad2169192668e11ea4754d0668c926c236584cd1922fdc74fdab1ac3b49a8cd0ed1ad4d46b4a5a4ad38848fd0fd33e52da73540c32cd6d212b08284bca9e0668b3244ed17e5ad6d46c0c953c186698af19284a9616b67c5a56d06e9023254f3350d56cdf))
(k 9 15 0x1ba46c3669fb0624a6345a47e8b335430a869255641fa9287e969434c965c19a354790b132e698d581e4ab1ba618669a63f8698f51aa1992c246ccd1861752ba68d7b355590594aeb323c4b0ad26495e8f8928cd2725d4435691fa21a848578c323a1995a49999a1a62f66a89999a3ca3e1724246699b0848d31ba32466a1a179634b499a8686a8f147484926e98664dab1a2dab48668cb1ba3559f08e92519a7886eb32d1b060cd3b424cd513b19a4943346e8d54743a46aa12d3b5621a196334ed11d375334fcbf05c8b12ba698ad0d52ea3c4ae95e16115d186cc99a34c5748e9b229a4745eccfa1a574af15c474aeb4e19a2cc8e8ed10d23a3b4b90d529a3b48e9428d8a5866aea5742ea57457a3e12f2bd0d5ec332bd99b35646d6908492630cd918c272ac9750634ed69c34c2b2cc95e6a8bc8b33c54b0b316230c3f8354928dd19ad095e8d88db3ecb87887d1420c195e2a56943423a35599076a3a166929e2092b36598494cd1dabcac22e660c2a469b1a0af66d69434571ab0cd1e24347f066ccd212868b96341a65c8d51a12b2789221420f5284889592e43c46a8b92ccd969c2b41b266909054af25c926050b1a364cd2cc0cd2cc69ab232e60d112bd1b4fccf05d51d4fc0f27a89c9da3f44753f0cd0913b44fd1d2e5990588af3f434cba93f1692964fc929566c82ac3349ca4a9fb4e15d47c7e81b23359d4fd1d664d50ed0cd1aa5d4928d59fab48169335251fabca7eb08081334af2845582c51d1fa27e2ea4fcbd92627c564af334d346cef)))
(br 51
(br 187
(k 9 12 0x169494a682d27e9426a827e3f45f1722ccd50cd17a6e92602cca13550d24a3755905d5590812ba7699634c564b30f50f13546685e8b91aa3349308e8cd2e45d5ab1751eab4ab25785bcd30d30dd1a6334930355396acb486aa66ac95ecb8d147c344c68fd0d11fa1a2565694943b4b2a120d55748691d099a3a2eaaeab2172334ed11d04e9722ba8e8cd3b41f233575564d147c1aa8685a4ba99a9283551d0cd495b310d078b1227466975475590cd05bd69334e909d15211a2a45999a688669ba8884f972172688dd1aa4249d0d12a42ac156c69023066acd38d1adeae99a76a7e5f82e4f521a3422ba5a5593542cc3d5a10d5169475592226685f86195d172509da24a57419a19a5f93e316574af56446d110bd15d1b22ba57906498c612f634ba8acad22b259d5d0ed316578cb1666a8bc8b33c54b07b0af08c8be5c92630c474b346c1257cd8b18d5642cc419dab7b2e1661666c88e8c32a4d109f111126578668d912246cb310d1792c419ad08ed1ab306ac966788598af1251525c8668d9354334848a91675a475a1a0cd122498b346ca115910d1da7588689513e20ccd0ed2a4bf4fccf)
(k 9 14 0x851e22b2868ae8aca1a474cb0acad256c24cac95d3747a9a615d2ea4e8aca722ba2b22e551244575333541baae8498815a4cd04999a05c9269f8f91666a82d2ac97a2cc619ba9785b4cd21216d33460c99a3a425b305a51d3744245ad1d2b26a95e2d29d8d582644ea1a688579ba13a2cccd3ac5742ba578cd564544bd9752d2a782bd334745d4132c2ab23b4eb47c60c9d96d2b20c319a56569434848668b91d656476a3e9797e172424618285512ba668849725d48e8cd186a793b2a421a5c8f51ba2ba159284cd21212a24cb58da6a95e0619426982f69d98b2cc5746186198b434a133421a4749319a30ca906f0d521a2555922224caf5a43349c90903352527a574d30929527697215d1264fca115d2725a45095e29670cbd8ae8ed2b28f9a66a89f89294d4e453d4b10911d565693c49108e8cd2a419a619420b69ea4949e849a3a509726c82f4668f52c457819a2348f15e7a93d21a509d66786e8eb0b107696b27e508b59a65c99e0f50fd1ccd106e8f96ccc594f3342ba5a492b066189f8669f25c95618b1cc23ad98c3b16cb8a783e47329e559720813540cf204a1334444668668d5204b92bc8307ca9e18b0fd4e4a8881494d521a509861331e46695e186284559622da5748e8334f92ac1f26188c88d1521868699e5084e4a899e56c1ea434cf5ec1ab435595a4d32e48f040ac235458423a4e8f52e4186654579fa6aa320c5a4a5c81862bcfd464d528461cbd84958330cab2cc09f9fa204732bc4785ed5916927e8e94f2ac4ec62ceb06691d31630ca7956366172434eb31630c8f60c1d6264830b29753ac4e4b495d4ec8f6ac6b030ced19ad38244b48fd30c668af2126aab62da1aaac8ae8355510eb575832d25d42bdab475332fcdf))
(k 9 17 0xba9ba23a4347917530a6686e9c31770e1ab262cbb9babd8564dd2d432c478b91d275aba0b96c42e4eb0eb6dcc387a90d10d2e57b4e41393557506eaea8e8a8a1a0e1b0a60cbb97b3755d4cc3344347ab423161eac482a2dbb3662d9d56405ab3a448a11726250d29a3d4c95a4564ba8b30dd05a9d64095932c32a21a62d25204cd05a92616a24ab4ab25cc534508fd059a7e3e4b5204d514d24a3f4224508b31729f82e50d24a1422cc5c9021854347e925625693252f06a9252cabb89d90961c2d436a92876a124758766c2125e49298524467cb55ac6446691d19119f16a424b4b0ad999f4346e8d523a11d2d4b918542466b3623a19a4259f61dd303996a0409aa39959166db8399d65dc1fa5a423ceb3443f4788b51265a4d89ba2d26c47e9aad9b0634e1954741cd253c447419a9291d1facf9aaad81aa1aa8e95d2eacfad674c5dd8315d1fa1a22da66a1a1991e25a59d2ea1726aa3a0869aace961425b34cc30e6d569169187334c1a7e0cd5a49fa1a1a55a4758c91834fd094bc33416ad39865ec5ed4f1b162c5d45ecc591e758b48b49a65d42cd516dc2d47583755d069aee86af62b20c94356911d545b70dd1d69995e32a2ba648ed0ed0eb1725a5ad0b95ad6d1692f63ad4f15d15b4ccb4a3ac3a3e5f83ac5a8ba94b2d2589161d65f8b31770a596b53c8b6dc1ea5c90d17b16a6e8bd82057b16a265591226a85758b0658d50a6b16a7ad22d4aeb8614d16a3ad3908895966c235835a5b72964582eab592a0cb1666a8f23795e10d6145ec2a56b5d41ead0a1205519a2d6469161ec584b587932caf67c152598334116669a62121da8e952cf89633e0588b565c5b0d285aaf2cb916e196b10d11a07691d2ba5a972354789660712d4588b91522cc3b4378b623a3348691621a334d323c5fb369d8548b90b91111da5a91e2fceb07b0791bcaf4fccf))))))))))
(vacT 175))
(vacT 160))))
(vacT 121)))),
(brp 145
(vacF 145)
(brp 133
(vacF 133)
(brp 121
(brp 155
(vacF 155)
(brp 115
(vacF 115)
(brp 160
(brp 175
(vacF 175)
(brp 167
(up (br 95
(br 99
(k 9 15 0x23a3f434e39a4a11d2121386f13ee787e9890de204439960b94940bd1aad38e656a322f634e5944fb9e1aa345196bc334a10ed15a4d48d86684789f10e5c977494e909c88ca8a3f4d50a2a4a748548e90c90fd09f2a59146ccd05dd195145ac6ccb398b2d629da15a51d16904a9a209d1e4489aaa2833ead9832d63f4d52bc1eeb48c5a36668bea68a291923628a8e83f4ad26a4d4549722bc39a4a21daf0cd0cc95919266a4a0c8aa26aa3a50828d250a32ca849d20ba965424ed23a15912669a1a21a2ea43492a7215210d704d31dea2ad60a947447469ace172444c4a1a688669111110ed126a2a3a7eaee2ea1d24746485491d23666a8a17a3a5395340de21db35acd091129a62c4387e98b325bf1874bc2b46a8fd0a898d142408c9334848668c584a96d3f4d5475c50d129c5348e83a4a91a6b5819286972688324b799a474fd5dd6922415a3349a8e24640c39755b4ed2c4066af2275a710c3593e4787697d1da324b89955bd2521a04f99a3b52509f43551042a1a2b47689d0ad1da64a6a46479023c994945a8cd04c9525450d3440ad13aa29920c928414e5e89959d2505e89f5f50d1510c498774cc99a35bc2d25d4a714b2eab7aee1355bcb69652a2df810a594ba9625388f132c1a227e9d617519a2ea59cfd4743f469a1a034d932d6bc8c94340b9214588bd34c6fa3a59569066a3a19a868fd46c0da2e4648ad13a76877a363f434c32456a6a3f50d51531)
(br 123
(br 187
(k 8 12 0x16a28a424262a2936bd8c49728690919347423e31286906b78a28d9ad2399a61452726ea32074a4a4c57b0a69692628e864db5434d31e429a0c92a58910d2de69ad224a37486a720d63a42ce6e8b79a334db55156b0dd23a1ba5348119215921a6a8dd05a9aad99a326c514a68b29951892d50d1891a32d6b7899474d30434b5212da8c91451ac5bc6496121ac4ada9f80b094d204cd1ba6d54547c2da5c8cd2f69289c9450a2ada5ec9c8b4b125c8cd434d1)
(br 103
(k 7 11 0x12523ac696928a5ec5aa1a5e4d30812a43222352505e4d35bc2d2be95926a545930a28d528c5149360d1d24447424c23d352ca5e88d0b516216a28c4697a2a464a1a1350e2234b516228cd54242f664cb596d11a498869750cc96f34ca8a4a5085ac6b2a4cd)
(k 9 16 0x6aa3a424684daad22f211ac8a8a0dd262ba9092a20af354bc8d1192152a6ad2c38235a131a544ca8a68bc94d16a869455a57b08e84da9a19f3124d9514fcd509c9753125453f3745e4235b3345830ba94516a6e84d4698e66a811a544b4b1a534d50788a8ade46d1f14559cdd2bc34c56cb393f355095ac3745ecd10d11ba16961db33064d8d50a897528a28a5d5bb29a6e85a5872d6136c19aa8e82f4d3192169306448c4a7e6aa1208d9852d262551334cd46c585452125a4b3b42bd89f8bdaa2312594434b3aa2b4b260b0af6789092ea312b48b4aca0c95a55161c6ec23c544dd946c98544a313610928c4d9315edc715926a2725d5b110d5ec5ecba96d1924d54573c26255a961423a46e8f929a4c58760c5bc5bcbdb2617b684374bd9315f5874ec2f68683446aa4a2d25ed0d2e41672445a9ba0a3544d54740469469f97b17b5a4d542417b2047f15666ad62bbde3760d7a4ab4af6544544b08c682625e51d21a399a624aa8ad221a3545a5090a693110c3f16109b11ab486eaa22b8c68cd2a231a4da36bdb6621a5346f8cf8929f2534d512521a17b514a89aa37c8f086951232a29a210223a4345d44759921a5bc9b0c92a5894fd8305c86595e3352523a16f28a67cd54d431a615450cd494514a8a3a24a4346251d5a48910d23a1aa0b9635250d519aa2aa205a91e5e51d34d3f1350bd8d32e5253e446418d5a4a297567cd35341512d28e8cd47c26a62424454aa28e8cd434dd5add70b68bd08d335250d51928691d06a8689523356905b4d52bd3901a6c6ad6cf8b6b061aa34c1aabc8e915e3345f0d5192d7af6a2a9a0a293a9282a45aad25e85ed1b3344d4a897b1390af136a2a4a026ce9514a6af68d9aa7c864cd34c415162466af664c2f65b4cd17d26a32466aa22da59d396b4152668a69692ca4d9a205f5452cab38c689cafa6645a97b2d23c48da3e5788696747424c5588d3356b375bf)))
(br 179
(br 83
(k 8 13 0x3b43b4d31921b3514b48a2af6366a889c8b52d2d696b374534b495123a17729a448eb1513265ecdd514d1013a534c319c21a2d5691fa3e58734428a5448d1522ca7e9ba978c397b17b28a3f4ba8c29452eaa8b1604347e9d635b06b781fa34ca88d60a8bced9906c587e96f28a398a8956438a282d454a3a6e9932120d3515310fd0fd264469d6d3854876aa20732bcfd4bcdf1bb1692125159302a4ed514544a2a1abd82e484aca545a70d15dd4b1a72a2c98d085450d28a535bf5ec172bd89116a2a25ec8ca8ab5b6e2f60a95ad7521234d9f05a9a62a4518306a89932f676864a1a3c8548c9aea5ec60cbd993544d15bccf)
(br 67
(k 8 14 0x1a25ac34a5d51f4fd9f0b7aea21a3b48ea7e424b510d24a4756919f16a30667d3916f5a46f447cb7856b069f86f8cf42545064d1f37c6786e9455ac60cb79692ea33cd115a3346e8b95156928a374648cd47c28a648ed5bc67a7e54ada12634e67861cc996ab2861dbb326b7865474cb4b0a6249331614562ccf4340d567cb28c9ade67a126989c9090688579aa34d4d0619a25acdd16f3e42d42fa6a8dd34ccf515190c298331686821a49b66b486ccad18369cb798b18b6dc60c67860d3f0ed3746795a0ad4948eb6ac9a8aa8864d111891929f8c396f08e857a22324730d10a915a668d69fb066fcfd)
(br 59
(k 8 12 0x2a29f9aa3741baa894614525ea899a0d5244928bc925334d31851193549287890d23aa882bc6f91a2a428d195146245682bd4515aa28eb15ea891a1111da324eb076b4a23aa8a8a54a7ec18c18274935edbf037466952ba8698d52ea7886157b5a435409d3758517b3550d0eb3b5390c92d24fc334324af13abd864d3f2f654869d9309fb4e1bcbbb66698326a69aa375195140ad64cbd99a3665ad0d0a29aa5a51d064d456ccb59baa8a3e1620ba99a354a11621da1dab5952478468a967c19aa88494b917734e5acc9945334d30cd15a54a7e678fd)
(k 9 13 0x3558b02a5450dd3f4730c30c34bc8f15128a4645f57b2ac544156e79874e43f42ad774fc6b60c60c0f923d451fa20c51b4e3763623f451b06379bf5bc4748684948494534cb119a27e10221246ada1aa5151916b316a8824a388a1204374668d52244a8c621a29a6a94515162cb7af65188e90d1da21219a54ada0bd28c54a3231664c146d3b06a88a282a5093b42a50d5ec21a212769421da28ab59526991e67828c28d0d0a921a5c8eb4e44348eaa22a26946557b326b486a864cd31ba5b45b46eaf604491a668224953546eb6640898afa2720812e4a91a676a8a8f8b48345835ec548fd0548fd36aa2860ceb545250ed1aa84832657a7215eb496b0cc99f262a2af61da3745ed6906691e37468a8a54829a6a824cd115e6ea8a8c8c98c928ad98c92d65ec2bd933747c8a290d3ad5147c28a5a51f1a530ec18c1ade10232a6e8d1192366cf8204dd6c460c6e8c90869bad8b12548688c910d17a4746e8d56d430ed98664c8a8a3ada714560c8110d064b06928b4a3ac4aa20d5192125624474ebad61a23751128d833f53f0489622f64c8bd83197b5bc9f854854af63388c8cd19f2f6548b6478212d8a7e5ec5d4a596f0811096c53f1091b14fd890cfaea0853b5092debd95206e986ba8a2a128c8bd8c59951222da514ca989186bdb6e3265ecc1ade34e60d3f544a333c57))))
(br 187
(br 83
(k 7 9 0x3c42b45a9a61e2b4b1246447d7b3741da6585eced21a6782debdb265bc67a8a769a63c87692521a5a433d455ac1926e8cb1a67e85a47ea22514475790fd3120b919c9d054ad23f45ab0e34d0d14d0bd8d34356916f1a65ed4547cd1)
(k 9 16 0x3350d1fc8f8a294d24a43451486a3ebd8a693128a3a4ef08f9aa8c88f90d19a5349288e9452f62d25eca2a3e0b494564ccf2f6869a611f35519139179514ef11d21a0acaf686a7211d21a3268f9a6b488f8ef23211f32add9b334e64cd35146376431a7692521a1de1ba434a91a6b49455ac334a283348689d24dd30af6fc354a2ab67e8584a299a13928a869a6179334fd05d4c928a668d30ef1fa34c19a4e4a29a619a7ea1a49ba60cd0dd19a549455b4179664d528a77b0634664cc18b68ae2da28a69b4e678678dd0514d519a499590a299a769a61e25a4ba9450548cd634759453b56d47d3f16f14524a7785098b21a18b1fcc19ded28514d5464434e086988e9253345d48e9252d4ef08f9aa8c83c54b2723168e8dd21aa59392d434c474ef5a40c919adb96f3bc3268fa32a28c6ec8b48af28a18d2ea0d3434929095a4a299edb8161434d3232678495690e9316a29deb7ad62f243430e86847d7513a34d8d4e42dac39751a6b484659317913a435b71a616d5d469adea29a203c46aaea34db730eb485e4ba95b6dd450d352c1a633450912b79fa0fd60c306928fd6643b4204ef334548ed1fa92ade1da34c5a48e9aa3f43f432476ada34d6f74c33464cd3864cb59113356f0fd28ac18c696928a67a3abc8634a2b0634cc482d454a4a62469ade7488e8fd2ca515310c1b1232a6d4c69895b432a634cd0c9222c19fa868634b49521aa1ba5a82e466b1a514ed5b51f4fc870688cd1facc868a4a42421a688fd60c1c1312b483346aaf6a2afa5645f4990a2af67686a8dd2d23356b17532a534435690ed0d3205453451f14d0dd17a5ec2cab4ab2514514869023b4d30699aa2f46ea3221a31a5ed3905650d34d690cd262a2ad623223a5485491f5d4d133c4445bc8686eb6224a37486ad2548334b7a4a4241daa58b4ab2868b595907f1452a4ed47d6d17926219ab584e90d444fd4fc67))
(br 83
(k 9 15 0xb09751a23f545272cf9510a29515c4b2b9e1312a2b89752ca1113f4eb15116167cba99ea58bc8928f92ca1a2b6a8a1f26141fa2b4993ad5116d1fa1fa1fa988f90d11fa375610cf5b54567c1d66f9310b896d67ccf52d8311d24a5147e8678679791f221a98a8a0a333c6f9a11f29cb3e1512ea30cdd0cf9832eaa2a62e7ad61fab696b2f2316ba8d321221a47cbcb3e10d33c6ea360424c94d5ad1ba5ac7ea62a28678fd07eada11f37cc5aca75aa21ba3acbc8d3038b3e67a72c987585e8ed23a678fd1450c9a8a3125f4c2aa24241a23591a758c986308734ccf434544a2993068aea13564d513ac7ca3e10d1da514b599e3f47caf2b786f8b52d22d2698275391e22ca5a9ba09c9513b4b49be29a434769923c8274eb1a60eb3b4b49be212648b49511392d28f931375ad18d2de5a4a89652f214d2ca6e91d47c2ca5a4dd16953475a1a688435651692242ca26a594a88c92bd0d3744348d8d99795a53104c57d264c58316a8b4e868b13acfd61c5d4a29510f92a2b281a2ba9beb48eb8584a8baef3af6362634a685a951212b288e92521ab48fd1691fa2d23e4d10fd2a26eb96c385e5510b5514b48544b91368fb2611f374988eb07c9515d45e5610dd2a252ca2acac58a88fd2722fa5e44c5655142c25b5392a21752f28c9511795b45d4848c6a299ec985d5d30cf1d63447eb46b7b4e2a26347e94d0c8a8ac98868d11fa10d14547dad1fac9ada1a23f462d4b10d0d364dad5a416a28c17a778d634c474928c667adedf8a68534fd1513743b4b90869ba5a51d03f50d5153137c2a44885e4a69460ed5d4a906e9e2699860a121a5e4b5076aea548d32e4cf5adb7)
(k 9 15 0x48a7e6a8dd0369aa374a30912122e49d87eb4e6982eac696534c7e8594929a63f5992c21fa5d492b4e24a3f48d93f0bca7ed39de2369799a17b2348c9510b91aa4346685ed0d585ef1510cd4343ac3345737c8f0eb1f237415a3b4868cd3ac6eaa24e5ad1251aa3bc3bc86aca34e34e43478b661d6234ed5b53f60c544789391792da9f8b68b296d14b5f4df0d509d4743ad7d284988789512923f43f5655e5a70b4a4a5b48e8b2969354788d6afa9dab60eb1f2a89392d22ea4e4b488691d545d917506ea3a32686aa25a4375396b41515c5b316d04755114d3358d6cc9f0ba83b575192b69652a43345c89134c3255169d3f47c0ef634b52123f53f1255457104c4cd2129f87498b5456511d1fa2d4698495b33bd6908d82c29299ab49092a21512745a8594b6a36584cd1fa9fb6619a1a23746692227e374b51fad3ba63966ec23aa8b160d09221da3bcb696a222152284888cb1da669fa9f81725aaea334f969d6f062492b966ed6f2ca5f4262c687697d1de5b40cb3b53f4249c96a19a5945451d26a374911652da5f4224be9425e446d313f5a756c4e4b48335ad1a22a29f99f16d26a5a835535245a7066a9a076aea3c56d4fc435516cd1f037464a7e27e374d12a45346ea320b51d21b53f29a4c4ef06e93a2a4668d107c9312e4688548ef4fc5849a96d67c6d1650669ded086ea221ba9a9221f23749f96a0da374989fafc83e46e89c9a25349883352529a9fb1a2725a89f9af2f24c4fd644135584b6a72334424a88594ed4fd8d0f929a4c46e8be9a24fc910f90ed2ca5b53f2d42b64fc8f1ba4c44c50d3f48d60c87))))))
(br 105
(br 103
(br 187
(k 9 16 0x52c62d7527219a06aafa669850af59c7ba1a5357b05f48eade5950918b2ca47d7510d4e4b5019abea1a5357b0acafa474b297564c21a4747a94e21d8b5a417b59cd3b1619ac9a8a1da614c590d0b51b21dabaa362ea53486a7210d32ad183dcba9592ced2b2610d6dcb7b16b4864ccd0c715eb3859d8b08d99a3dda3056acec990d70462cb3a32a28464f51751750ad69450a36768615a52868ea96035569296be9ea1a159c59d1f514a682c4cd2ce5650d5ec0ed21a12c870d1aea5344359317552c8331c0ee20c639020ee2b4639da4f83d4868ed56412a3b86b10d59cc708e90d5656f29def1e42ea7a8ed17562c29d0d05f58b2b25796f2e4639ea2ea0638d55f5932ea498c99755651d0cd17d59cc48ac8f72cec9a1ab488688692a18658831ced189435934e40cd17a50972354768b68bd2ca8c8355bb1ea2b2a18c29c11bb1eaeaaea8ea960bd99a4e591024da5474dd8c90cd3b575049a3a3126ecba9daa5a36cb86a8b918b5142d4618ac8f75a459d454341422b4ed0872b22de669ea0669724989f17b2850d42414d19a3e58b14d4c5750a716f3265a4bda1aaca36b58568b90a290d324af34e15a1791526689511d21a5c926376564a595e8d8789450b52ce3350d05651d21a5c8dd0b52721aa2d56919a50a364382e50d3dd3f)
(br 163
(k 8 12 0x11b05099a0a915aa88cd59418e2cecfad619a59d7b30a18e2d466856a12c9aea7685bd0917b5442f6848b69852f6a8ace0a895abe8d52de6685ec5aafa354334b383b4568bd70429c568cd17ab3b262fabda12ba9ea16d21c17a849ee9a8b781726f8f515eba847ade11e29c3348111e1dcad14ee18685c371d6764c05e51f335936440f547d932deba829c37c6395a37466b26b3b4e0eab8623cb5af24c4322c98b5af61795ad1959c0af334538b16b40f52bc7719329c790950bd96d2b4cd23d1f67d45)
(br 157
(k 7 10 0x3d46e8ed0c590e3250d5644344a8b11391da355092a216a5b4bea72ac89f84347d544cd21d971852fa05cb12788b51b29f821accb2e21a25458af69c808f62da14956959c16a868312364d549431a9f97b2a24e50d2844fcb78b588f326b48368b51265ec27e5a91e8685845f59324d1d2e4f7)
(br 181
(k 9 14 0x6a85aa4a262434a73825b4bcb4e2f293a8acf86c8af1e251423cf50ed18b494a698e18b28ae49312f217a374f949c514929622d21da8d86e8648b10f52365ab92938c70989ba5b4928638b53b59721d750509da3742c45aa1a1da3743245c8b5434a70359432f42f4bc98d4d42845385d51b1aa5a9da375270a11da3167a84e4ba9692861862e46b1625ea4a13916a5ca1a63ab22621aa23c5ca4a2de5a50d1512ea8d8bc997091192c5862c549791ad930548ad15ea28f51430c9152c5a4af487a8c69933165e5450d099950c6858b4943e448aca3e8a281225c8ad50c50a4a58a4e6681bac998b5141855b4f50c99852b476a8a848c29932ea19aa88638d933ecba4a2720dfb0a64da1316a28515995450d0a69b24fc3657510d1da3d57b1930434a92e45f47694ee1a8a17b1b29cb2e05eaea7a90d24a326a2aa2f884359331200a73e5455f5c367c386bab26d0b8e0d94fc18e70d8b5441a764cdfaf25f4c5a8ab2ace1250668da8694209311e12623d6706690ea1a4a07722c31c930b528a1b47896523d0d2e4f7)
(k 9 16 0xa290d0cfa4e1dc638a2902be85150d3240af5f4b2824a3d57d5a59f70c2d25450d0649a119f1eabead215a3b4bea8a545250b4b86624bea721c15a54d62c0ce1dcaf14e15e5e49c91f0d29955a4a284e5a529a3557d5a4685452bd0d25421abe94510d534795ed670b4b161d35bc474b6af65942ca495692dacb94e0c4ba6b797b3165945f4c59792da5ed9731c2fa62cf528a59465c5f4b2b1692acea585f4b2979316c990d24a46c056afab4a8618b24c64a4ab3859424c64a4ac586345956962cb7a861162de5b47d1692de5085c82b54520483062d652da498d6c9a4e668498831622a41094d43357d23c17a9a92531c6a86690910e3250d284434bd9451322d28e8868bd96724da106a8b517a4582a26a939434810435895ec3345a9651255a59324d7d1925c9ee1622e43f89f8588b93bc4188f244142b798b1064344796a3163d4b781ac47b2662c8708f023c6b74d5b0c2ac211d1ea41ae2c5a960ca9ea5a86c8b509c9752124797a5085e90d1ea2d4b9564179474d51925898e14219aa18cf887066b3e478b797508f0b915a2a4cd1628f8478acada5d4a10b2b2219a7aaf235b2628a5d463465d755c58b49c2ca2a2595756dc0f93c6d6aeacf8594a28f55f41bec29315d43b4a29351ea31a8eae2a585b5451095d41da37486a7221a37551565930509935d432eba88f31a43418e7a886a12c9ab216a50c6c850ba6a5ade53831ca296d21a18e16a31cb919a2ea4fc5e5456849305c8c73d48685c8f519a21d453242da7a8a88cd4941e2544b919a86ab22725145a8b28508b55d50919a16a439dac981da92b125f431cc48438c714e3424785388f4258504797211e29d095f5d352c342a286f4d0a4a3b4c704183591e21cc764c5945d4b2aa2db8a597567d8b59da7)))))
(br 147
(k 9 16 0x5e96d1b32dab3827c8f1aa669ea31664cc28ba8cd1852f5bd0cd0e919a46b1a32e62c43827c7b97a1aa66b7a062ccd3a48d635b318d18b24c334c918b1d2b5874b26dfa4a10e5a48f8b4874adeb58b7b7e1932d43d5691932d6a2a8e31650c2ea33543316b78e916d2ca0cd5a58b346b79592ca5d4c584e96564da70baacad9a3e4f84e82d49d5d4342595b32d6b385ad8b28656430d6721c514b48b50b3b26439625385959306f10ed99472d67b9ba08d9bab280ad5a57d3343344eaea7a8ba9932d69a833e665bf09f69d712d234eba86e8cd076baa0d3992be9756b56564cb381d2588c59852f2669261ba539755ad454c41792ea2747a96a334930b517a3356f0e919a2d613ecb85a4c68b53a4c98cd6fc9309f31623cdf88719ab78748a299aa395e05f545274136378872d45ea4a7b859cc5a8a0b519f5ad753d49a83656732619331659cb50c5afa4eb6617d32e64cb531a19f50cc99673164ead69294e7c8d0821c4fade19a3dd6d64cb385b43b4acade16267c67da11492da5d47499f3b4acb264fb4e08f99f1264f8f75d45c434e5a4b099a04fa36509315d4930b093e8fb0e0de066926929452bd676cc18531a5e49f0ef15e2625e4cd2cedf926087346578508e92f268c9f5bc23c3785a8a91422de7490e0a916a47979474f75ad3f)
(br 123
(k 9 16 0x1520932f69291d2e429cb109305ca622f48f0a68bd23d7b6cc28a0869ba588ba91d2e4931dc53808d2752509f91a8682753f474b90869722a4bd23d6b0384a71262f8434bca3a2d28485e8b575d9f09fa3ad18624cf98726c4948e90d2d464a762d25d43745386597a2d42ac10d244b529d6961c2a46a85a49531c23c32cab2f4122b48f92f25a88616a26c59d4505449b2f41f2a29692d57b17c59d3f6cc6f0a6a4a3741723346ead24c4a6a1a066aea5b4bea4a534494e92625e5930b48548e90a916a2c50d56c6d0cd24a312868494cd18d31286ad25348903c8931425c8624b93a4614c29b568ccf97918d2d22d5892e50d17916233e2d4a10c491e33e869792e51d4fc0ab3350d3756b0c48b4b3e2b61895bd3f4344fc98a3a5c89f86ea721314745bd255a4b113f0479892fa9291d5a4b54ec87065a3a14d385670c95bc0d111e1b44eaf64d8a70b494511d5ac5ac8eadecf87c88691d5a57b2d45f0b8a621722f45f0dd0be10d24c478ab3469fad617a4fd6f02f28e9251ba0da3750d1dcab2de09f96f274b497a2ac322b58b4a623e4b923c23e6e85ca1a53b261f85a4a6b3e3866ed6f0668634e92e48e8172c6b4631a6259f4356b4fc0cfad65c85bd6b334bea4a16b4fc6e9314759321dbf05f54d0dd99a6cd4514e8f90917d1931991fca289f94517d7913f1935a453a3e1596642eab492a98a3a169296cb8498ab14eb589fb262d2a682d414e31c5596a2a4b95a430a5c9954e484b120b497d6c45a58929a4a885195515314357705aa8a089354668bd42547)
(br 143
(k 8 15 0x4c4ab69cdf8668b117a19a0dd1eabe8d29a35656928a578b497516923659c5a5bb2bd971a2bb83a46f0b10c6a7e6693e19a0bab1a668b127da70991862c40dd27ed98de57ace2d251461cc316928a28a5a53f33429a9c8a699a4746e8f55f4acad22f6324c9a8a21a326b491b65c0cd515b31ea17219ab4ab228a5a4c94fcaf5dc771511a70cd2ea06d1126691ec999f5145a4375510c999a0ba9672b466b26988254d695a5b41936b58502ea544b4b26d6926bd99a5dc8919319370cdd514af51c098985515ad2b4be85dd4553411aa29da05dcc9a8a64a9a868a685aa1a1952d235a3754764ca6a8a0a2afa614dd29a9c83b85a8a29baca88ead2ba92a2ee2d2988b49baac8869312d21775149c96953428a6f94d14d344dd2c4a7)
(br 119
(k 8 14 0x8d99a5d5770cd2ea51430eba97719a3a5690d398e51c5aca294d3a55b1b43b45d49a9252ea3f5772d240ade2967aaee5a49294d31c5d4ad94d24a334d50ad90e16f5d47e94d5dd1b0468cd65c3f45694e10e6383f54b0ed1fa538cd0a294b165334fd1da43aee28a4e4669755358b0c3ad21773d49aa12a18212baaee0ba98b5dced19aa293529a0cd5a5253a4890bc8e969c32e8daee0cd2ead38102c696f46d770ba95947492b2e049a3618d2de5a8b1172d3b0e5ddd30af17732e668b916b30e65d1d5e432e929d243a7e1ea28a768cd056c49a8a66817d1dc46962335453b41452c4cd17a7ea362ea049aea668a92542e42ac874fc2ee65d751753356947531)
(k 9 15 0xbe8668589360b1634cf93ed3ab62b218d62cb796b2c41712ea5a58b6cd8708e91b21ab5b2e040ad26e83f5b30b4956cb9624f82d47aab21626e82c54517152d3169ca715128a1226e8a2a621723346e8a75bccbace0ddace64d6f15916930e62d6729c11b56431a8daea64c67cdbad249452d9f79cc9ace2d25a9692a2b394b07a96a3b47eaeac394e0ab1422f90d1ea5c8b511b64ca727e1673745a53109616919a9289ca1aac85a8fd0c4b6a354caa1a40886cbb6656c2d24e5592ea061466a1a3f569224286b49ba11d21a3f42acf55a53165c19f326a29752a25393f59d6b1bb38664c0c31ad4b162ad82e56d24a5f44353f1bab387f020cb909f91e5a8fd10c3fb2e2ce32a5a864c3b47e9622e5454c42eaa28dd236167515253e4a769c8709d28a28a6e95b0dd46c05b4b93d56922415a3b5454c50951c2d2ac8bba962a25a4172d3a960fd2c41fad3a9650b8217218d30a625512d2ac82c5a752d0d028456afa6250d24a24a434b912521ab49d20e951459d691670a2b22654b4aee5395b0b49773a42f662c928f55a414ecf97b515676fd4d1471350fd52c58b8202e5392a2ac94b69c2c5bf43419543492965184e90849ea1753d4fd21a2da63428a849da2ea514af21c499fa0c352d0d1dc1472bcfd1ea4359502f5093d45145b4c296552caca1a5caee15b0bd2bc7aa72074aee3ba8a5d54d0579fa3a42b45d4d68acada7aa122ce29a65c7e90e19762c7493e31a5d4ac98b1d2b58c583789359c74b7e9281cc8713e29a27ca70438c95656b0730c90c952ca76fc342b396b1655646d4ac8c952d77435692245dc2ee65cd95d4615711712fa2c4c4ab64343647e8ba8fd254b2a360b12ce5685896b3b40b11dced1728d8a580deca94e1265cace86a8a0b110e1720fd2c5792551d15905f57765cdface8685e91d3d5694c4c7))))))
(br 165
(br 123
(k 8 13 0x1ba4c5873061ba60c870c390697811ab49721452d2868dd324a70da9891c42e5991725a8baaf62ea495690869453a4274a291b374930b4a4a169494e928a4099a1452d26e93518316928a6e89a9453a50d32417b16a5ecbba1a475692847b05b48d494f90b48c920cdd354af0344b95dc5dc0cd69443a4a0d13350d23ab48f60708d121a5caee0cb9a12b266a4a1922f46aa1a0e11aad2a3ab49120e13128e90d4c4c702049d169081234d51590bd204b901992ded2ad2a18a9204cd4946e8102b39ba11e284b38509675d446847967624d91754c51d32c2323129a94311d65c42423d1d28abdb7e15e2f646545065cb532c17d2d48715e17a499720932b25099a9282855918d32e49a3abb83546e95e11d2848f03e96a2bc50824a508a92e47705a9192e48f24c2ca5b5bf35e14223a494b917c4782bcd51252ea5c8468be23d9722c23a4786e91d0af4d5af2f24c4cb60ccf)
(br 99
(br 103
(k 7 11 0x5c8ef5d42d5350549da3342e4549420f1152cb95e0548769a2d7aee5f4768c92a49ab4eba8df862cb39420d615266992d3aa29280d6548b921c2a29a87f15250820d4313566454865c6886896d1fc54aee0d12a5835d4b54741aa9c85691d66424a3d47d0c926a56888893344b51112a40f2568f53651d5d45e82b45eb4e474324569eaa8a3234e65c6fc464a88a769d8b08e9a21da5b5975dd1b)
(k 9 16 0x5849291b09291b2d42f46a8c38d94d4ac9514648f0c4a3a16d69cbb97d49430a8e92546ca10c49a72ee929d22ee1650e11925cb2e2c2688fa13931a689971fa58a1a0af65c2bc2bcba88765db306852521adf8a89796cd7b0192cc9895ed255bc4348e9bf3a65ec6fdb3086a361eaba9a231a7e85f4c49625d450db524a434c4afa1671d2beaea59cc6a4a4348eb321d28db665ec24a47486b32e9b2ebb86656131206657d5ecc4a4a46dbf04649d6f46259919746d7705444e91ec182d45689d23c658fe0595c123c7490d60d9769d5b1ec6245848c8e91424358311d21a3d42da5683f49a9423c4a37b45b48685456d475c10b6b2e5cb4e24a2ca2ca868f517534a6351d70416a3e90d2e447486a221921c23bcb92226883168da8a4e48697502a4b9494889196f43845c911474790b69923b4324668ee38a192769460a15d4b6a227eaee2f62f638a6243a4af236d091116d125624c96fc2ca2c419a3f52521a4747a98d65d8b04948eb1262dbf12521a43aced983383a5251ea474af0b29752da475b346c22263575236688708324cd222435bd23a3c83851b3f5775a4890d90cd2ce21a624ba8f55a5970f51b21eaba94510d10d65d691e41fa3d49a9be10d3f4cc88e8fd46ce1061cacb4e46d1d364a111b145434c9043a3a78a6226a2844e4a18b91775a4b50ad0bd07e854aeabe9590e94d4b5056b42624be9e209d2b4688274ba9513f4a1325c10790649775bd4303b49f1263c88f2a4b9059cc59262f424c50992df82a47917a3f5775a5250a10d126a13a324f5069cc1aea594c93f5c10c926a11e7a9728c87e81fc4999a0b6b4e5dccd17a929420bd19a928ba8ad1427e992066a4a4d59917d1832ca10624cfd335870b7a4a3b4668fd5d4b5444eb))
(br 119
(k 8 14 0xab4c45855b06c4b0ab6c196f13f19e62c5bc9f95b1f45d45f56d0f55a4b795b2843d47ea62cb90e09299a30c679420d528a579921aa28c548d92ac2deba8928f214516f28a9299a27e6a95e12533450cb532c11b204ad14519a3f8b51aa28c66aea46ca29095bc14251a7e67868868a4a14646c5a9093b4ab21d770285255ec2bd770f51fa0bd1926c8a19a23f5772241b22d4b92de0a33b4928ba9093d5770b69255bcbc9971452cac582d57d1da2ea46cbc9a2bbb6e6787a8fd4c4a7)
(br 111
(k 9 15 0x1190e19d34fc74ccf23c24a46d691752ca066a4a559652ea2d4669562f82bcf3a4a41ad2d98b2b4ec581fa478f6ad8bc8be975316508ada1a0b91aa30c4fcbe9751ba519421863250d1dc2cacc9512ea1a23353f1392a25d45d4b533c1fad397d21aad91ec182b45a97216a67816d3d476972678fd1ba5090d0eb0eb342688c915133d8b09297d3446786e8fd28486ade2d22a221a3747ead24c4c90b91ea374d108e96a1352b41627a942b785098b26216a978508ed2f24c47b1165c8d3a3667b2e538d086d0a14fc9886a8cd0d9b2e9f9312ac65cc198601f247b66b296f65cad9060c18ab366668c94fc988d622234e9a862c86b4e688649ba4c4a70468d51f24786a9423661423758309a8dd1da434beb06ad98632e60c60c494d3ab65099a14e56c2fa5090d14ec182fa51ab65b4ba89894e524b2b4e648eec38192c594e0be90d23cc31692ea2d4ab0a89755a428a989925390e19921c618514ab1ba27e374875bc146444444be9d6688c929c42461416a8e8ed6242e447b2e54823aba8dd44464a3211d6243258b544cf69d67)
(k 9 17 0x75992354668dd32e0dd2d2cb90e1c20e11721ba354774347a85a4e9495975dc2d25150d1ba1da3741a2c5a4a1fa5a432eb49a230e3242e29a93a5a4dd15e869862ee5a45a52532ca711b34e2d23326340af20d2523ab4b7e5d4d3b160b56ec51850cb532c334354669e20f610c5196a47ade1da474594b697d644ba8b68a319a5d45a9ea2ca5b48d60c5d4b696524a46c382be9652f6df9cb0ac9652ea2bcb916d3c5832de17b5a4b28bc98b0c6212bdadedb84246f56d2c2cf9971432ca33e50d7118d2a2bab1613565c0632d4518548f2768d918574ca106c8dd6644955150d6f69ca70b91420a13348d8b91e2cb81e2234c328cd105b53f1aa508d6024a6691a464b9284102444b128c19a375432321429f86ab2e579060d514520488962658508d11751e212523a2d418d665250816eccd16a0bea4ab4b96b7b2e4195ea186e8d513928a5785791b0579266a8d12d5190d12a48713f0d51e2514af0668dd0dd65caf27e2b8cb84fcb95b41aa50a3250da7076b2e142b686ea328d8ee2f64641e2514dd18c1752056f15e1da494f10548d916a498b48b51ed1b65c1ba1aca92f205a8c95bd7550cd129d770664c5a325b45d57b6dccb8c58354494f16ecc5b2e578dd82bcf15b53f06251d28a548c4a321993168caca5442da1e2cb9520c92e451aa29f89f9091892a48c86657d50d9f028d7565ccf87597d15150c2d451b2ec48cb8ba95127ec88cbb0ae185f48b17d23c614a774d6f69c16a36e2bcb797d3d56d0788d92a2a1816a789095f42d45a4cf93f15e6a884ba65eda56251d1195140f1624c88cb9912a53f2fa3125f40f165d7d70cc595e0c5b5ac4aa29286a97d177664424a8b222a24658b595bf59ccf)))))
(br 85
(br 195
(k 9 16 0x354af06a8cd102578ed47c2a226c8737c364bc87694d3a4ef1770479523bd750e10d51eab6a722ea3dc1de538cd10d1c27bb6621a4952f5a40d560caf1830498c9354af47c09b60c65c2ea768c947db321cdf1de9f8da11d5d45d5270d9a3a9f893ace21226abaaca0cd42419a65cbc8f56cd1d14316514e70a1ab4a621653b48691d1393443062bc86a3e0c921cdf05d4ed3a4ef4fc26a3b47a90d5c43b4c690d5953102a57536478878a7e06ab06b68f54e54d064aea3dc0d15d474874aee77837ca8ace1be344b129c37d751d2354868f527c2da9286fa1a43b2e16d29a928379771be8e864a1a7bb6605e95e9283446a8c968470a1a978ba864db50d53dc74a1aa3ad2448b79830939968f82d48709d09d16a43a4e2c41a24e89a9b22d52f29c24e4386f0872ee8e9ee05454739650d1f5a4938bd96d2861365a87b92f28ea89390bab06624a39392de62d276b424e5a48890e0b6a7249c8760c2eab492751c32a5f5512d21475a50d4bd971114fcaf012a468a92048899a15e54410e5499a648222cb90e19aa39a210d51c10e669ee4d8a737cdd1270b6a725d4b49435342eaa88685674e4b49ea0dd5d4186b6a725453506f8f75351b0dd13537d110d51a23642e4df494f9)
(br 215
(k 9 14 0xba8675bd7727e16b5a49c8619972d619a5ecb7b7660d9706ead228d6b19c514875dc21a5d47aad217560d4551c19a4748711d6fca38b3864a7e0c192a59dbf10e7c9aa3062de594b3b7e306a38df98328e59d971114fcdd49caf0bd99a2d4334c4a4a01bc9b474a6b124d4d528e24a0de2d6bba3a16b5ec93947334d90669524d45142eebd85ab12b4a3a4646fca3a4e6e84689894d5dd7b28e66935192087041a36bb9473349a9c228e5dc6487091b312a681e4cb96b46cf935424c64860c8737eb49832de5d5471752d24e5ad2ee1263249ab2e2681fc4391a28a5a4669391dd6b374af3dc4fc9c87a92525e1ea4bdb512523a58ad20b4a4a9796f09f85f5b35a5970d643ace1895a43244d8675ecc187093519224a384cd21cf737c2b4748cb08e90d2542ea425432b4152929963c84349299a3d42a5751c246cd116f11d2ca43451ad60b797b4248d9da2f68691d1e428c869a22ea50c1ea9297a6b4c6870a3a0d14bc1d257ace3dd0d5a48908db7e5d47b838454a8ac1860c8911b272709435ac3065d5452d20bdaeedfa3668a9a03350d2eaa1ad249c2149389a9275143d48e90d5a479065d1d21ab485d5355156b4c4c7)
(br 225
(k 9 18 0x30a62cb39750c9ada849ea2ce2ce62c4bd972f4c68a18f71a159d6d49459cc998b0f730a2dec58c2a3eb59971676fd1d19331615e6cc31dbf0a2af6a3ace0d131c29ca39be3ddb54345ec438378873dccf99717b27c1674948698e1433344956749c08119ad2a4a7bb7e05396764c19ad08649bf65d7b4941c2c997b4352f07496735436a5ed93197326b3a1a3d5471ec2362ea6fca76dcc184bcc198638418b33ed99bf47c2a470a5ea285391f5a5670c898d19ab5832470a8ac18b49191c24e5930929d246c3a4d95ecf753428a5781976d56928a60d4709d29d0d05bcc197b654b48b4ad65385d4c30872ea46d972d61690648d50e2de8bebd8b4ad660d472bd1f04393a13aa8830d6b30a634ccad660ca193a19131ab5993306a898b27c8d8a198b2ce0665475ecc1a3e62cb3ad657a4e12f086afac996b46c28ab38a10b4af6514a8a1aa381bd671452ea0de6c84d4b4ad6534ba9028f9967b832e61a725bc02bd4728cd38a7465670a926a344b6a3e2da32abda1aa2859c435475ec29ca38a38a3a1ad9ada1673345797550d6937cdd0655970baae27baf605490e29d971ee147424f516732e2cedf96b474614b28708f76d43dd674356903b4cd2121bab4aca2d65647b98d4d5270e12ea0e11528face0dd2bc2ce60c375752bd1f1932ea2ce43484af66f8ef51c26ac18234a69753346eaf67b864d1b49d454c41692bcb79752ce1ea2d4a747c24a21c9d05aab23349f06489504ab1a5a45a8f528a669ba30659cd52bd270cd26224a29a708988bd96b46cdd05e5932d68d9aa579ee2d25bc8d85a8c929c09d69d452d223e97ace2d660c60cb790e32660d2f3dcdf3e447c3bc272c1a3e7687791f474868d99970cb9520b95146c9c20cd1b33846b21cdf59c1b28f87f33e0a2af23fb261313746a95e16f5ac514928d560cef49c3064384c424e65cdd2048706cb061362a56d1bccb3dd3f)
(br 255
(br 99
(k 8 11 0x14321a2ce50ca382b567435970b38e92b42ce4a8a19966691d0ad434791252862ce29d0d3442122ce4754538454b0a5b4ba9651755bc43539068952384b3919515c11bd5d4b69ea2f41ea5e98d0b39a2b6a4a1ea0ef56458b16152385674743442a270ace1aa384354d16d50d5a4890c18ef167465452725a43dc28ac196921c60d2f0e159cb6a8a4e464cc6ad2dfb5a2ce13a0e1274a3514b491b34410d60cc898b1452d209d236708bedf8de28a4e42363dd452d27088d9833bc871452ea1eec6aeeb5a9a1c21c2b492717504a8f515a8e8708ad4356917546d971270ad19a4348ead21da3345690d24ea28f207aa3a59486ad21ea5d5270ad236435455ad31)
(k 9 16 0x12f28a6884c426a51487375270d14bc9d0b393a0f51e4514ba92a8f8b392533e979b217b59c6e9311254bc5a460d6717b10e938b7aee8f99623a1362d66691e08718923a3894d23cbb9aa02d4870de5dd1d26ab585cb068f89a8534d9312929093a430664d250a8b0664d1d24eb386ea627b83b8c4a8e4bc93824ca3936534cd1720cd284112a3936648669351ea6588682752532c2f45a49fa1a648515471253dc385311f21eea68cba7e669d224e2ee6fca3b2e23c6243844d9835dcb38312b3b0693a7e18b33e2eabba3e3dd4d08fb3e12747cc30a29d22851b3e4d50c1a8e16951d2f15116a4e45bcc48b55a4f718310e2fa2ca64b7e306a3a4e03b89b64cf70dc4e45dc5ddbf2ca5d47a8c95dca3a3eb491102fb7e2f6a3a4ecb83263bace09519a338b493532c51cbb97d2363ba3e0a321461846c853343c45a92a51cba97a32451ccd17c28aa399693ad632e0648eed196b366bb86fc43b0693a7e6e95e0a69b2b483a41da74a7e4c48765c62c21d6b37e4fcc184d4ba97a3b53149ca39de2d25d45d4a894e092ad22d2c5866a62cb8335313dd931670375974e59f08f90d65d3f60c64ccf9b711d21a272544b48a737419a32658ad298b2e27e434a68dd3dd6b01692e4d119253ace169262435931831e4f74bc23ea280cd26caf06ab0a5f5b564cbd8d08af59d0d03351154422451a8a14521abd832e578cd4359319711a29d675a4dd064cbd95e868c996b5153151cdf))
(br 193
(k 8 16 0x21a26c539be23a434f73741b24c46b4d499531ca3b8e0a698edf9a10988dd2bc494f91ba5348d14e7b8df6ed6700ad23c8714eb394737c63b261312e44c4c70b90a96844748c98e0c94c4a6a3e37d6710d17147c778c704694e5acba8af3754714d14723c5b5ad0dd1f22e56b3ddcf0b913131c32a3745c94e234f705ad0d3748ca8ecfa8a26a1ee929110578a759c2f4f72226e8c70638df73c7b97553539021c9d1b253851c71d7b47caf084a6a634ba9454c410e4e85d4b51b22749f19a1ba514af3e52712521a3421de37ced24a434b92220d928a19a544870be6face0a2a626e8d50d117a3245acba9aa77a4e09b06f2a40876fd6b234cb3dd3f)
(br 201
(k 8 12 0xd385d53129c2ce4787f2622d25346e8748dd5ac9890e51cf708f32e1baa396708d86d50d59d970335691aa86a8e9786e93106ea1aa386e9250dd1aa86a5e7b95e05a5791694c4baa7e545252fa3d56910c5e4988fe43b2e25e17559cbc90d34426cbc86eaa22d243484b2e6494e15116b2fa5d5453745142545a8624e116a9796719a86ad2a38494b508693623a234869726a85c89a94e6484356927e544b58be90d4bca399a7b9be28e142434748d11641673850d24a538b39473d43dd4d0939ad5145156711d16728ed687a94765d690f514e2d226a5d52765c24e2a50951d6b4c4c7)
(k 9 14 0x27e28a544a728e6f8c76dc6646d5692ea2d21753e49f96966431237c7b9755a57d6dc24ab495179d970c70dfa3a112578a737ccc8f7435690f530a1ba8687aa9a9c88f88f9c214e3dd270538f75346ea32a28c49754fd9f6cc31ca685f4f717d24a151624a29ba24e9895e0d6a8aa695131d670af14e31c7b8a2a9ab6829c32c538fe6391f16712521266a4e24a534a28cd18919a748d5694a6afa29a649ee0a1a4e534cd0a295e0e2384c759c5f07bafa23a4941eee2a8a588638f759c2f27ba9af3ad20af1ee868f510919a514868f61352ea65ca295e1432bd271692a2514df0b4a1a7b9ba057a1ab49454c54712521a5344c4b4b2e24a434624374df18edb81be538af65c5151f6ec13c204515312bc5447098edface33e65c151342d6b6e65c6dc435977bc192b4b7e3d8b49bf79cf70bab5a28aca873d9533e59cbaa621ba434cbad2a3a5ebd847d751d22f43a58d1850bab328fa3a1b737c63a1a18d67c33e3351b2ea63823ecfa72b3847466b3e7ba9a1692f6538b385956951caf14711f324234b49967b82745a94e3dcd896965c6658d5a4cc9a70a767d7d1bb5ed1f0a715ea1a4e0b3b2e438a899f2ea21ab4a8e29c7b9be6e832e54aea28e1093d45d47aa3a435975a426a63867ced3bd4516517d2ea7a8ba8d94d45d54549d3103d4b51725385ed6731a5a51f1ef17214572dbf3dc29c2ea5392a3340989ba3549f65caf49cf90cf8cface8f831ab698967cf74fd6b)))))))
(br 195
(br 99
(k 8 13 0x17503d58359d390a107a9923c4a71eeb48be9852ee16d60c714d08fd5dd392de3225f45f4e90c926a3d5835443d56956c2ea5949a97d1e4b388f0868f551d690869253a42ead38f119251ccd0499da2f47a88f0c94952f544eb0cb8c95d4ad9650c2a1a4747a88e9e221a64ad2988ba823c5b11926a4197226a51c888324b6b4eadaa207eab6d19b30fd51c142b6a5e0a3942344a932e2627e9195d51b04458359c5b57709a8ed21ac18d08fd5dd5b4e45dc24a668f521c930ded98bba220d54347aa8e21a4741026691d1fa9283352537c24ca39ea14ea69420a9684435473c419515ea19650af3f50d053a5e0f51725385e8fd24db3494c95a489)
(br 111
(k 9 16 0x9c86a9250f547c544eb1f25c8a88fd0a8912469861aa434768102a6969354152ba9da1354e4b49ea2a22549ca1a0d5434fd30c3d46a8a693f654c696d2ea3dd6914d2d235a2cecca4a435a11311d6be90211a28c27e21d252e40ee8d9867682d2544c311a2b65d49f1dc2a4a890e8885a4368c33d47e86aa1aa399a5089c82851115a1025a48d9626685789b1511b218c2444e50d236cb86455b3f47730cdd0334ed22226c87028e439362de4f99a0a73757546c2223b459cdd16d2ce7c8bcab64387c94e9c821c831ee29c6182ce928539bad98928fd21a97afa0fd11a3bc8714e8887a8d50c30af354354f719a86a8eb496a1311baa382e56927e1512b45c912374870435690b9545471ac3545c8868a91fa9f824a334eb2e5511dc3342a23f52f3ac6e8a3816c5899a2744fcb496a4482d466ad25d4f921c9b0b48d6112544368fd0fd08b1522d50d5a4870fd1aa0fd3555121a3b9860928fd5a49fac21fa5a4849aa1834fc11a624929654bd694342d243854443a3e978978a30c60c67b88751c832bc05d4fd2bcdd544848448b29ba16a59484a1a097a1a578e13f56929cc9)
(br 101
(k 8 13 0xb48a89972d28485d466aee4bca38122a89392d2439471bc4fc16c2bc3c4b96342ee668f15a48727c1ad4d48eaa22d43756929d1f1b2508e9334749bb3ac6e91f2625941d23d4bcad247db305888728e6e95e0fd1e25894e9386a858ab607eb0656c874fc5bd431835e42ea5a82d4874d4a68668a916a2bd253a4989de0f92622f53519a0b48b4b66409352245a4f929a92811ec494d2342d4509aa4c4bba3a1622bc458a70de4641dc5386f10e5dd1d374f7)
(k 9 15 0xf521a2f42ca68ad21ba1ba5885e49296716268b06938b49390c5a6a534f10a39ee2ca25e3a47b8e22caa6ad24fc615394347a8102439473bc4350d2ea5f47794d2048894221a444dd125087374a69e210d51c087434b7a8e6e8ef16f28e4091120ccd0f10f909b374bd06d26a51c11e439f2374b5021cb51b4a3843569272464dd09ca3e2d2544f73e4830831fa0dd3dca38fd27e4d81427c8439473749f9061f25a49f9365a8de6a8668eb0cd1fa4256117526cb52a25a422c6d1fa0ba90aa89ba6a8224538bba3e1aa2245a9252ca97ad24fd0d12521a4d4758a73c429c7b94927e13f2d47e87bad24393b0eb0f723e5d5690ef4fd770eb1ba2ea7a8fd0374d55a50d1755242d26a8fd21ab2a8e0bea6a758dd24a3f41aa6b47e87eaca2d50d24ab4a5e4184356907c9aa1466e8e949c29c5a4a89ba7b875875b963f46844346a96d24a21a7eb963ad694bc6f324af0dd09a89d374a70d9a8e1852ca6e94e2d5691751753441e23644e93659428c5946f3f4dd46c60c3746aa8e1c23548f09a84d4b290e6eb6660c262c1b961752cac19d65385d4a11d265c5383a4dd1f24c58327d2705441b539354868ee2720b53e4d51473348f0759691e4319270a91dc6f09aa7216a28cd52d22da5a4a899a374354364668a90d91cc579422a2364669ba3b8768989751353ad833669393e0911d6708534f514d474d905189d4e4b49ba19227229a6c8ba93a6e9a253a3e021cb5169334489aa2a23358b1d2449313bcc3))))
(br 65
(br 215
(k 9 16 0xcd5bc9f88e826d3512711a409472d44c42861ba9390e23c8128e588474b519a374a93dc1bab489c866a8a087375755dc1eab48644d6b265dcbaa8aa3851ccd1971672cadf8584b296f64d47375270b79272d25d45149314528e6586697517b2eea29926e87c9472f61932de4386f312b49452f62865148117b1c28daee2d2514baa8eec8438c89932cedf8b48dd51dc30b496f21c286928bda3abbb2e6a9ee5780b94bc2bc5a51f334325b52ce43b2e04dad25ed2f3dcdf0b119125e0af47484ace338a696f12f514f70b91e24440af5bce1ace10ebb8172be96a1a1204cd3dd250b905c9ee0b95f4caace5a8be8c6aee62c655673350d1752ee19f15e9290d59c5dcf74e54316f05796f084b26baa8aa386e8b53dd350c8b2632624ab79022ce2ce22ccd1ee2bcb90bdace23a4d4f73c442415acc856a126683d5ad1a228ccb8f11977cc28a4256564c3aaf99c70c910ed19bb5bd7569c0f55f426a84ade0d15bc47aea3325d54564d4749ccf09a96914519a5a5271c25c8fd11b16f424b489a965292b581524256950ca28645094d41fc678c9a8e938f228a1b2b48eb3f4ad0ba90d2a42c43847a9755a48d9fa0e124e8d90d514d1042464a866a8588a90f51267e9a21ea708cf9690fd1c2668f70f71c24d46d56c21a688df06a8b49a2a1aee162ad91228e6fcbb97b0ed1fa4347a9621775a45bd75334147514b4a12979d61670da98d4345dcb3a4ab4a860254d10f2d3aea2ea59d0949ccf2d426a5c8cf0548ba9729a8d11672ea56cfd5143445ca7221a1922c5250eb1a25482bd25175474fd5a442457819ec5875aded38c9a8ebaa4e7885494d1972d656d7b10d1724d467ade2f65d41b267ade59d2708699e534534868d959cada720bea865dc1c2a398d4bc7b8a1ace5350d2ea3d429a3d4e1474664ba8f7056cb7902668bd192549274940d5434928f56641be51d975d43851b3f569284c7)
(br 235
(br 103
(k 9 16 0x1eabe90d0ba90e3dc8698b4d45f462d35167475191753167783dc16a5790959d0d29a12665d1d17d29a44416a16f33e5ab2acc8f74341becb99f1ee2ce3dd6f495430cd1aa77ad218b32e32e5c9be3dc2ee5ad8d18b5d49a8ef6dc15eb58cb8ef26a494b91ea2bc86ad65395b1eecf8868f51772cecc8768f55d41da4347905396a2f4a316284af69c8a68324af1ee86828e584b396a3252f0a35ad0902de53b165a9de2f65bc07d28d7b29c2d4f72d69a88f9792ce16f59c77b1616b5e4c5815a579aa15a5a8dd59d7b46545028c875dd3f028d6f3d408111d21ac4886a8e6a94219216723a489aa3c428e50a1a6e95e19a31632abd9462bc1e23648b15e1e22ea4d4c290d5eca329c28c334335753d42de51a6a19a86a8e5e8086aceb78f750c4657b1541be53819ceb2842ce4357b0f510d59c53b16578c615e3dc62cbda5e167494cd234b91751792441f4cd03c95e09128ac590eb38b586f8a290d2bd7b1a75bd470af16b18b21abd9be31621a5156718b5d56f29cad544474a28cc9091113358b1452f6b884d49294562c1469a9455ed6f0d29852e4332c5a4a316a2ace0f526a5157b51c1256eccd0cd0a31923c4669855d484828c668c91c93d5755c58b69c67c5a8c2af617228c42466afa7a82e447cc585ea6278aea1972f43c45c9da375594d431a9f8af19f5d41b25c8f16e5251672ea335455ad27)
(k 9 16 0x9a8bd3642ce929753440aca6a5c9b28f8534a70a3a1a978baa4e14521c4d47ea4e14551c2eea295129d2f1770e1af6a39d63bc7b82755117b2de429ee2c49f96b5142ce939fa0b390e2c545047ca35148510d3f569374c90499471f25a94d08fa8a3f423e56d452de8699205dc8128464ade24ca39de0ca985435472a265c5eca89973dc28a5a4e111b15a51d5147c444514c928e939ba6680b4af6869baa38439473bc2724fd7706e96f27ecb870aee43856d4551d1f19f2f60e15dc2d25446e8b129a869795edd905e486ad2374a68614b4a1a8daf6e182a25a47b1ba8e850a4acb9ee6a95e16910d2ce3ac9f91a11f0f92d259c9fb2e4383e45a4dd2bc0f65a57b26d4706e9695ecf7354b513f1a2146b387c90d1d611a6c94e0af3d49a8ed1694354701aa929f24c57b3dcb9035446af6a3865c871311ba2ea5157b51ca313e1fa2f65ad45044ad24fca68b493f2d481147444af3342625a59713151c16921d9762c7b83f41f90d0f628a4346e91915d475ec21c65ca89791427b96f0514cd14621d6b0eb0c63220fd59c8691a21a514f71ed7b51caf028a2f90d0318be1ec475ed4726c2d4368dd169092b2eba8baad61bab7b960be9857c5452d214d59c6e97926228e86af63d94e649be27e0dd5a45ec4316b1252eaa1ade0b48d94749aad68fa4e16965c5a432eb39ba9384d44e4e121c2de6ea4e8f95e2d24fc32eb49775bc5a4a2a8e7785a48c8a9286bb86e86f0bc88d354af0d919a286234d523d7b3dccb))
(br 99
(k 9 15 0xa8b260bd193322614cd544b38b38f515a2c5095bda7093ade4e4bd8a899a4bc5ecb2acedf85d56f1672eabd85d5672f22ce86b26a38c89595f43bd753d46453516b62c8696717b31669ca3b4634e59d6b2eaa392f0a35ad7b0595bf2d6b3b16de8bd8f54bcb39972eac59a761429c5c967354568d90d51b23e96728462cb391118b2ce929921593542b5251912b27aa32c9aa219a59c929352b4769670bd5642b23247d2ce66aa22bc19ab79592ca59c5b46453513562cb29675acb0a1293862ccbaea3265ed6108687b9a2c9ada24a1422d50d59c424ba85d4bd21a354a1058a125aad69c99e19a5d42ce708f51ee9ca9a2d632eba84d56b2b259cb2a4e9887a8938e121a1ea1ea539fa51802aa863bc3f8f25699a1ea8492a2ca5343f43344aa1a4947b1d65484a84aa36354a896f61419a679aa6547b8be98559d0d0d50e117a355a52f233d1d17d0b15d45651d3d46146fcb7b1637ecb8b599e3ad25175236a694218512a8684f8cf12a3551d19709519a678d51621eea68668af325253c40a3afa6b5c121ac996b3161ee658978f52b23dc17aac8f7494316a18a91fa86b6a2363ac2ea5e96d3d41025791b1ee9287a8cf474b1065d7d6fc9785f50d51d672d569)
(br 103
(k 9 14 0xba8a88b919a16a464d51e2bc8d397d2ca5a51f03d49a95ea89392eac58245511e24242445a8a369d6f10921a4e44251916554433e364b9175514a8ad62f218c779435bc1da518df1091753d5092056f15e12f37c578d92e4474f165c2c29c8d3a8a5bc464779092f65884659307a97946498ad6ba83c43b46e94636551565b729c2facf9692de13f212b7b2610d29a514b595e1aa515095ec2ca56476a5e0c9784568d969c2e4c88af1751452eabdb260af15aa2b16b5aa22725d4544bab2233e69d99048ad2be95119a5d52523acba861255442ea92a722fa5ecd385f4b91bab5a8a8cace056922335512122bc334579721655e48fb2267d932722bd450c598518b495673c41912f2614cd146a890904d476b22564beade19f5b51f19133ebcb26d385a8af11e2122bcb10ed0dd17a9a8c2a4aac83c4ed28a0f128c488b515e92ace0b52ca768409ea514322614c6a7e54457a4a66ad693819a244d5284434989ba2b20c99435bdbf4d41aa5086b13528649c815f4b50d5092a86464939024c4b117528a16a46440afa564514c92e4f70354b55a41692a2be99150d6f32e5d421a335450669755945a493b3ebe8146d3aa2c8ad628a5445448897571cb784245a8cd5f4ba815e7aaa26a8baa8ac88bab321751512125d57d3d49ab2ebd85bd090ed5d45bd3516f2d25d54505ed9151437466aeab385a4a283559119aa8afa0bd19a5782f59132e9aaea8f82a2be9753d40ba902569ea33476a8a3223dd355e42fa5e4b2aa24d50d64d47)
(k 9 15 0x2ca58b7e0bd3651f16728e49c4348da5e0f75144347aad210d515310bd87a8fd64cb7a8e7584e94518b6fc6f28e28e588a89592ce43a4e2d2544215453dc5145ecb4a36979ba648434a2a8e2d2534c9087191524549692c47a88d51c1475151f0f72de51d0d324889ba040a4eb79473bccd0a893f0325454bc43ace8f82d2868a894547cdd05ec5657d2eaa8a3e7ca8e28e17d32aa394224a7c94d0e1286564a39351926e9ee6a95e0b48f613a4fc7b91a0b796965c8704d8dd5142bc1ec43a1ab4a8e10e102374af14726cf7354b50a39360f91123acb529c28ea28a38578a13dd690f74fcd5053b4e15a5b54713e6c97210e1452d25a8438a12e547027e8fb2e43884a8e518888438868f6a395e27ccd0b483359747c8719728a7b80f621d0d5a42623f87b11f15c43a8aa3843832ebda5e7b96f05a4dd3dc2ea6e8508b390d234371ec172b4837444b26a296f21d472bc10d26211c7b0645451b55d59321d4726c424b786e8978b299551d0d0af495690c9ace13151ca31ee0d0ace4c48faf662d2f514a7324df0b48af47c77821d1f59c28a102669de09d2e45e84e83f8dd65c5786eade47cb111f14223e6e99a4fa4e23e4c4684a8af62f6379970a89693546e8b521c364364b508133430a4d4f12de6e8494a6af664ccf8b48b911ab39aadf86a8dd29a4c52f3dccb)))))
(br 215
(br 45
(k 9 16 0x14532e4389291d0424a2afa23a6c821d271366e93209d4946691d234b511d04d8fe27e5bca292721cdd2c4474474788fe23cbd3dc14659c670b5189474a682d48f1262e5453dc2eaa3823ccfa725bd6703bacebd82ce284670b508d5a4b790921c8f0669164e48d8eecb9520f54e44951b051b221ba2d46496b5d410e568dd16b2d5670dd51c2d4f7515190b5a72056b3e64c2b4a30ed1babaa8aa38f74d41650d666b2659c3dc0b54751b28c65af62fa28a11b51484b222ca514cd08b12628c16a284519da47aeac9a8e06e8d12d43dc3c8cd2e48b15a28c2de849751ac16a16ab794519a0ed2d4669ea3c5750b93dc8f60d2733c19eb490d27e0b5192b48ada725c96f02d460d454640ee458508b523ca933d670b90a35ec1baa28b51a221a16a2c4cd26c8705a847af64693533cf737c5d42ee519c226a1d65c8cf5bc19e5d5670cc97533d6f49c1c2868424e12ea8e8f50ba99a2ea938ba8eb2a5255a417292859cad9693a50d1ea9c85bd750e11473ad992367e8ad83a49915b27c7b0cf0938ba9fa4489e1d6378548ed2a53913a38419eba9a22ea7e90e23a19ebb93e3582847f09d3f4cb08737e27ca381752e4849da548434b91ea9c8d133c0871eed9870a5e51c7b049b6610e2f48ead6444a39121a267ad225e7591e5a8938424ad12a2e45f1452d21fa3d84354524e44843545076a36424e11691a215a67a4e15a7e8be5189317510911b3f42b451a6aa2824d431c21754948d9fab48d66483f4d907e8a391ea2860d354e55b05d4306baa8a8e9092b42125d4ad3d45e99e04e9a23847aa8a4e54d060c8f1fa589d68c85893924e17719ecb96f1972de2ee67a3aba85a44c96a2c4519ee1461da33449ca195a3c82a4b91465a467ad60634c49d29aab65a4758cf23d093c4c7)
(k 9 14 0x60c7723a2d4848a316b079146bd9520b5354b78c1a8a8c8cf85ecaf5a44947aadea199e18351416b212c18c19792fa8ca8a46c5f56902b5094d4a1aea67a8e24a28a5a47e8c317a708b28f52ea1fa1d259cc1a8a648c19866e85bca39f260c28a749752ce60c5bcc19fa6e859d830514bab0664ade9f9aa16f2f65d4a30a2af6b385148494621c4582b5753440d128c459aa3cb0631616a344284568d15bd752ce0f55d42b50960c6b01465aaeab797b2ce0f52f417d2d4f55d58323ccf49c0fa3545acdd127344b50519792ca23d27050a4a4d4a691d2448497a189212488514b489b47433cb489b424b511d2a4cb09c98d2d2389750f12725ad4d09c9ba0389ba56cb49365a9aa16b4e44e4dd8a1a9a0c65ec77374cf0868429ba448a10b49ba3b9921452d20fa2357d29a474d511d1195145ad39374cb2bcf707495e49cad1c227428a9aad63f468946051ab633cad1dc28c494a911b212568d60893a4274ad1a21ee1ea1ea68ad22ce2547b99e306126979d64783f48e8f52ceb4849cad27223a6899e3ac6b15b2d26596a16950c5d4d910d06b5ac0bd42486a6a49ca691e7488691d051aea939a21522b44394d23a0ed15a388874243f56932cf10b797b28cc18254a316a2f428c358d91091833d48f2b416a3e8ad24a2ea60d1d344cf0c1a8a4e54d1d68c8848b7aea4e4474bc94d1eab485d5272de21a2de7aa1229a434ada720e1434ba870a3a5e459cf529ab491e0f75ecb78a69431c2b487a90d29a9cad63062242d28d9c2262236a69b23acfd284c7))
(br 99
(k 8 14 0x928fd14d1fa8d96f0928fd46cb3aea1251ea518c59671eac28eb5442122b47e87e9a2518689520fd21a4483d52521a4a94eb48d54743550d1fa32c51d6710d324564b39ea074ad662cb3a725d4c1a9a17b3067e85a51d365310d515a1ea5ac4e4a69aa2a4648152d0935474d928c1226a8a90f512a534d930ccf10d1923d45e8fd3aca10a89752a4212768428954345e44aa3a5387e8bd3ac5693129a0ad49411e5e8ac9923450d16b4745d415ebeace7ead27888496f1092ceba8938ba97b5b49cb0a1094e42a5751095bceb18d2de1eab5833d6b316da8cb0d9b3e62d675a4b5)
(k 9 16 0x2a2518544bd49cd111b1e22d41e22f8a76ecba87b9671e2a68f50a6ad212a9f83894d28e1592d2388f5544dd07117530a3e46ecbcad25083751f2b40e9275270dd1f209d3e4a39695ecc19ee4d96a6a85ecc1a8e0a32f6b38a89830bda623ac6ea8aa3a3e1461f260c9f9aa0b290a3f4a29466e85acb7983514102b7983494e949c434508a716928a6e9ee6495e0dd28a8f829caf0534d50a291a2a4a89ba57a3eb383e4a6902125204b509895e6e8bd02d4549855ac989672c2514dd09b15e2d4d5474f732c10d5ecc1a8e04e8af375452d24941babda365385ac384549512de5a5672bc2bc514b4975236b68648b396f0a35acdd544a747c29cef0af0c29915ac3758372c1833646e94e3d84e83758329ceb49cc30ba9462d6779430a30c650d6f0b0af65bc192374a31b20c657ab20a35ad756dc37a5c4b2b1669c3d43546ea6a31692ad62125e8ad092902648af04094e6e85e8dd12a7882bc568c96649f9096d40af2d46e902272364849aa23c5443c90915e788fa51b0613524ab58374a315e2844749294e0af2125a8c91ba10e6ab22c1ab29385446444d4a1b3ebaad606dd795d44d4a2b225182f261aea4aaf6332424ba851847ca91debaa8a06e8ad4d4a28d521a519755458351c2bc5bcb49460d094d2d6a295e14684af660d3f15e4e4cf96f2d25d44fc8499f2ea5182bc7910911e5bca35eca901222bcba8f55f59f5a5430538ad0d52bc790c195e1da374a921c15e15ec293f60c6fcb58c962c644cc9855eca354416528d8b1912fa514c597b5ac2f43d8a715e30c1da2b5a53321aa374789223324246aaf63324256128d8349d67086992048942254d5167236085152bd96f30686943374af08e9460a14749121221a5797a28617d31a5e5275ac24eb58af68c0fa234a3167146478cb5ec5b45d4c2af614623d2760cb53dccf))))))))))
(vacT 167)))
(vacT 160))))
(vacT 121)))),
(brp 145
(vacF 145)
(brp 133
(vacF 133)
(brp 121
(brp 155
(vacF 155)
(brp 115
(vacF 115)
(brp 160
(brp 175
(vacF 175)
(brp 167
(vacF 167)
(brp 159
(up (br 147
(br 179
(br 176
(k 7 11 0x5b81fa6496e3787e97967c4947e8e186555d24aebade0bd19ade8de95acaa4abc84b8dd0971baebb0ad5837aca8355a15759f16e3aedd8674cd24a3747eb266ad771b51c319ed08dd05e85b99a7b833ecc99a67a4a2f2614c9a8a3f56b05b8af49416ec3aca0bd0d3335250dd594f705c8b325c2d4af0d0b3a5742e65d4c296e2bccd5151f0ae9aa5147e8dd1251fa5b85b94515e594d524a3f46e8de5dcb36adb3)
(br 162
(k 9 16 0xcd9265abae055973354b30bc96f2d433664c932e4d321c2b45c89d16a2accb06eb7e1563788f2ee0c92acb99772cc659ee15960cb985cc645ab6cc3926a8d91c33d5831bc6cc3558321c2ac64aee0bb8ad1da1ab2d44e8b915643b368f9960b93dcbb82e59b0de326bba3e6992e0dd47c3320c19b3356ae90a2a59d3749299208122c4996b2e61ba24c5c956064881674baa3e5ac499066684096b12632415cb791f5cc126ce96b2e655833ac198535e1b75ad732cc214598ad2de648de1910b94943a59d60c336ba977306159264748c9674c9a3e4b9aa1bf66cc9837e5cd9d2ead986e82d4568de6fd9d66cc9a3e175326cdade6995e0fd2da688e919a112334c88b5364106d58768365910fd5e5250325d95cc2d469b6aba84585f64c1a6325750e29b1644caa4a11e1da3348b64c5766c1924186452566dbf0d915a3b46686c96a34217cc960d6f03a45c93a344204cd49409d33a558d596a6ca3a7b876b4a6d45691d2da1853b4438cd66c5c5b31730c29716cc837dc0668ad5e4b9bbe6dc1a63348f19620c20d7375d9b22d930334549da156688668ed34d9b0cd6cd7504492a2b46c84684e9a6364f50749060d115a2895619b2ee4095d2e66999acea3e04793a2d4569b21b20cc9b29299d2ea64cab3340bab365acc199316cb508319333ad999b35e4b8c19af03359d0ceaf2b58be20cbab3664cab34417549424a3b5e720d9b1d739ec99a64996e1bf2eed59731ab0ac9662d45b8ad192e1b0615a20c2a45699623a2b4c198523d9b0b336208f23a3346e88e8dd19a41b36458ad64c6ac19a2e476af25c59b09719266d83041b5664c23c5cb36498648c2993306b685c8a93b5b119b32616a5b8ed19256a4a05b9a11ba3b4870688b947476af208f34c6e8b53d4334c966d7518319b1a6498325793062d4ad5accf)
(br 174
(k 8 13 0x1b212e106519da19e0a33245b0b5a0e33cba9a627233c6c97525cf50c29b2085324a3122578f719b30683975374334698a33b43745b9fa558698c91ba3b43a2cd8695b560cd08365d16141baca86eba2d8a221af2d4d285b8af1ba33c69b761ba2541bad49c12d59b0324dd65433d8560d8906c59537ac8aeab787b828c6cb060fa2e4438b56cc6541b22d58325c3244990e8396608f058922364ba92ed98499722ac5a9bf0ab15a3785a90ecd96b41cd30cb0cb6240cb2ad1f5ac4e4c489cb420b947d6b6c4564498c936215911f1bd890ad2da05e0def796d11c5760d6b70ca31591262ee5ade70649565642d662559245c302e5d93245bd89126d88c898732e6ad392d4386c49391c336a2b8ce9b524c1a532a6bcd0b0666d895bd691892d27e95e08f332c19ab0c1b42b996b0b512e23d9b02bc6f0cb25da12b21422445aad6e18d333cd5)
(k 9 15 0x7896a3541a62ac519aa21233599594ed06f4b48688cf156d29e25a85583324b9962bc2444a99e78b0a0b52bc6782843795e18933a4899ecd86ad852da2ee1b2c1b3a19766cd98b49c360d8925c33664ccb96f306788cd1b219f332788d92d2bb9566aa3a0973b42b42d2698205bd20c5799a16e33c4b8a33b5250d9474334196428cd1466e8d923a0cd344059b7e668ad2dcd91da9295616d2d6624d308732c32ccf16b1dad88b58598af1251dad8b320644c9ad68f8205252da2b86f5acacb065785696b0b6ad65999ee194606499a928cd8d2b6631267599474baad20cd17a33d251835b4183564d992e8e9b26a8d8848b4a30ac48d49ab5cc0c970cd59bb2bc35a928ed2dd8709298534a61dbb16524ae19560d964cba83643246cb2ad684e9e30c91dabab7a928578ca8d4b7a644cf1ba0d919a5b8d52ad1d66c35ac89a90b68ed41c57b0e0dd444769560dd19a2b457aca0af2ac679954759b0eb0b7365ab6fd6f0ba82cc568ab364579aa8e867815ed992604395ade96d325690cf3ad253c551))))
(br 181
(br 176
(k 7 10 0x18536a0992d4e908b19a334f728e33d9d0558b53351f35415e2acc399ab2828e354cd674665793f41e728e6682dc59b1a7bb3a19abc813a698b3354669d2a28c885bcab30e668f71a72ee67cb98ef33cb799a0ab36435a334b934cf75e525)
(br 188
(k 7 11 0x60cdd8f70fd06b5992ea768c99fab28f551c5b4635750678c9156518558d36343325bccd1992b45ead219ae29d12e6cc8bd0cd324d949434460c679463dc1a6769d215a106648b98cb336674ab0cdb7e0f9675a734ccd515510d312660c59467d750cf1a2a29da0cd5bccf82bcf10d15159d47559)
(br 182
(k 8 13 0x3f5870f7306a28324d3a8a30e32430e6fcaf355c30c91ba33da764446c284649aa1c3354a29666758328c146196559aa7b86a80f934ccf306c6a363c43829291f12546c7885985199264428caf355c30c99732ccc183e58d306cea8a66aa21a60af60c6782c4b36d4d382ac599b21465d458a7262428c6c99f3251f0d931219284975674d51a31c361c2d4ceb4e8d9455745741da3646eb4e0f58f969d1f3558d18d306cf823e558cf3b46e859869ccfa3e34e7b9566ab8605591e6a867cd5674c68b502d4a13b4cf34d59)
(k 9 15 0x169374768f551c2ee66833469b1a0d9664dd5943b4668dd5140cb166d09ee1a72ad8306c9e23551f475591c3196196c391b0748cb20cb904e8af2cc6799b0e92eac39aa0e92d26688f8f732c61c3549f1ee598cf3740af564669221d261d472d433cb78f70911eeac9750a29a35bc7b84ea8e749a6077b4e6fcceb063dc0d547da70dab4e1ba8f9071de6a85799adf841c77b7e2dc0b12cc9f16e66b86c18598ceb4e73c3546eb667bbee37e51c365a72de0d511ee093159428e659836743746c8cd1aa8fb765d4ab5746dc055b5accaca515471652ea066b0eb28f547c3c40a2bbe67aea16e2acf76dcc1b3a0bd0b360d253a5510f7050841c679666a9451b528a55b061b523e6a87ba8a33d8d67c67c598af0156d99aa57836ae19b3354b316ec1b0eaeae616a364664dd0568152d8b5215e8d8489aa6eaca1090b33642cc51b32344d50a33d51d0678d11925182cdad1d23323559d364199284749aa1a2334335990d1354ab6352554436419a375850dab1a694b51bd0b56941562d51f6342d454460cc6b4a558668d92cd9d3551d5647e82ea8f864a0e6e83651f474614ba87b98323ed382caccb8247cf52e434c28c598af374324fd46c2cae08e91c30dd0b315ec386c84c9893625d4dd2adbb0cb68d1f5bc2b28397319e2842d49d91e05aa0e5088f1072cd9d08f08f2cc6585194716a579d215e2cc16a4389f17213e598a30b531a57b0e1c333e59ae620e19a3a2324af0e42bc588b51467782cc2446c9dedf866b3e272324668d919f1b25cb0e19a19a5a89d146365a77ac2d46c8cd1872bddf19f5ccab47cd557591))))
(br 183
(br 172
(k 8 11 0x8eb12d5816a654b769da302cc5bb76c886ed895b5830c691d28ac985a995161515ab0ed1ba51c1baae8d2a3a59432cc9961515a770c830c8b760fbb4ebc88f82ba6a8b75b5f760dc32ac2ea76838a6e8d52842dc5a9d2ae8354d29428e8382ea9423a4d5574a286251f4759101e2688cd19eba9da1561de678d90ab3451d5e59b0a39164ec0ba99ac68c69752d46cb2e0d55741ba83a8a1aa47d1d6443b45d4a2a3abcb360355a7634ca86ab225d55d0c8b4e584c9a8a0c690e6a9a52ea17569d1f14517528acd8634b528a255a75e51d68cd3)
(k 9 17 0x28a15e324598d506eb5e47d455840b51a65b9112643d4b907d16a47c599924255d06e8c95144943546ea8a35e7eac214519b16692992a88cb8588b33446a9890d52e420e47cb728e444d90dd1ea3545991f3255d28c6d4166648ed59408f9925b96a3644f8354bd2bc678839892cd5d1070f52da0d25b4ef33c1da5a8d50c919e645255440ed23ccf1aaae942e083250711e598364688579923b43b4b7574a2a3e11159406e8b33246ab62579bf0b30769a28f96eaeb5e518a28648ed222b2810e35422cc93bcab16633c3446796eae962c185b85a9450ab1a6d39160dd1dab28d78bcac27eb0e0ef61c8f821cd114232c10e65b0e28a69b4ed187e8dd5cc2dc2cc35e7e9512ca579aa16616d2e6558b696a5b9a205997a324af13e6e8cf60c6bc64464a8a322524344ea8324d08b7644a4942d7aba5e428a28d7923ea8b36ba84951108895e0d9644a496e22222228e5b8ab6bc8f0c92e651cb314505cd93514b71753b51f5942d2699750c895628a5a4d30645252ea648ed285c10a295e1a62acba85d59166cb747c2bc24a5d4af3242e65596e59866cbaa3a6145d5451753d4056b4e678b715ed59731d132acda4abcaa206eced52464aea192524192578649c928c1aaa4922ea8524d538ac68578b70af13e2dd493f51b0a49a611e678c28b511ee08524b495ed7a22ae8614c38b76acc98ab2e60574dd1753f4a2a8e5782f8418419923e8ab11e5bb5e1ab1a735a34d3b2ee929455e464c0b764d4569d1f584cd0b31560cd574d50cd1aa8e92505e49b34c6f0574509a610a5145a9b28e8698b335e19aa8965494b70cb1ba514c928e7b82d45e84f99a1af2bd4719216a27c5ccc296e34ced0ba99628c1726c8a38c913e5a9a60cd0de518b09472d4af0b31a666d773555d06a85b99a3b5512ba0d32e65bac2a281732f4c933428ced494e9))
(br 185
(k 9 15 0x11d2ead89aa3c43067ea360cd2eaa28fd1aaa38ba851ccd1475d436591306558ba8bab066a8324599ba8d828ec999a32631a64d7711f16a19d3268f9920af19e3559351db7644192db8d7b3ac182dc6a832d793b5af19219a35476847cc19a21da6695615e2ccdd192dbaeaa2aca2ea47460cba851a727a83b53919a3066cd9d0d998367c7eaea5582cd830af47c7b90732476825c67b060ab60cc88e96d5a16742f46cc509023b5390b91d20cd28d99192ba9aa0c183c99a3a4b70b71562ee57992cea8a0baa3ec3825c59baecb81a6eb8cf65d9b11f10e2843ae64837b5e5789f16e3ce324cf60c0cd355c905b84e585192508e96c416ee6868b42ceb06bba36ae8cb91f0b333a16ec897533415e9294516e748c48a29922dcf70cf0ba99e77815e2dd45334474a29ee8f83dce919ee3815eeb8ba97932228ccf46c5d4f165d9b1912ea3b47a8645ad1b735a3a5932eaa2a8e05bbee16e838cf0678cd2ea508e93bdb70ceada166d98675d119acc8f12eac382ea1d76c4a3312674c928e5785099e2ca5d4b365d8354413e2dcb303f84449f334749662ddab0b70dd2ccf707519a1953354547c192a28929c90156325993354547cf70fd24a5e488819a6a8b557419932a66a3ea29253259f0f706c593332b2b3a3a433267ccd47d915dc32217564cca83bc558d56dd913354551d61)
(br 187
(k 9 17 0x3351b6155d2920b92ea768694c29e246d1d0b70674cd68d913263263b5795155903263566cdf747ccd51419abc9ab495610788d56648d9450b51e21853b46ea8a2ea3c42e464cd566464c64c5bb3aa28c88d146d1d56408493b675b5354a291b028599354a28a28e60b5172768dd60cd199e3a4284749aa8db0aae8574a2979179495df1791d2778366ae8f93551f5849705b89f1ee5987e95e0af574768598d2819a3b95edf9a73968fbeec19562da2eab283065d56535478a9205d4c90e92eac2b4e5c81dec18e9674ba8325a75b469cccb0a6a86ccb316e8daba0fd1baa3874b5677c7786cccd47d6161c0c99aa3346eb228f8355655240a11d25c874a36c28ab3be1aa0cd1aa324af19e8db2eae85588d9990ab0ab61467aea7686a91b5741853b46e85882557930a418ab3351f5141aa30a8d9421aa15e2d455a8a16e2ad7547c236c68cea8abca3aacb362920cc99d19964d4505e51f515bb334524332324dda8ac8aea28a7baca2ea0678fa5e4cd1d20b115ec98c89850950da2a4578b51a2c999a8fa8ab080d5156c6aca16aba9da30a1da37427c5799add81bac28664cd6451f6cc1da37427c2bd9d2ea66a3ed1867b26a286c9450bd1ac2ea365a7284364d29690c69696ecd2b3a34a142ddaea8f878834a66b4664d455e51d56405cb0ae982b25cb4e2ea8db2e3dd9b2c211f1422f45b8749453b428446ca2a3e5ab0a11f33a6aa9228e3dc19a2e4d547d616cc6fcba8e91ee0ceab267c771dea386a8748cd19e8db2e09312e15e508cd3545a51b0749b16154547da3574d3)
(k 9 17 0x15116d2ea508ba965374768f50345752ca7e8419da0eb3b419a558a13f4770345753f48f2dc3a4669750ae9652da6a96134c5183547eaea559de1465a42ac6a828d991aab29ba3d41566e9fa578334c9a8a1da2f464a4a24a51433ced6140dd46c324d528c15e6a8f161c6e8c91aa3ddb739e7fc7a5870c928ef58648ed65cab01dafb8a395ad39970c93ddc30355a728d8725d6d0d10ab3340b916a344f16943345c8d9099345454743b4614d51ba0ab3b430ad3a8afcaea0b51a23742cc578578cf25cd570c3743bc598599511b2c89aa55833dc30d519a559dab6ab206f4c93666a819a7a82ccc9355d10b316ed9b4e34ac4b221fa33c0d11ba7ea3616a3f4d55243346784e8cd09d28c5a9aac2aea0af0dd1392845a99e2bcd5192514a30564648cf16efbb4e0a133d9f11b0b119e28cd565c9770c166688d91ba51432e6fdf71bf1a736acb864b76ce865caf7ac28c588cd0a319ace8325bf0b17dd1f70cd52ac324624d3833ae195ea38a48b93b4d50b71aa3751b61d6d574624684564a11922ba564a3966b685b4b3192a48ae8fd24ada89298536a7885b86aaea2b28e864a4a1aa0dd65ccf0cf16d1d2324d52bc5baba8d87a866d95352a49251252ea3d57905d4c4ab28e9251eac2b3230a35edd8568cd4940cd5e5af5d5455a40b33646e9920753f46c9251ba6886c85691f2dc4f81928f9ba5799a0bc9da558c392e24a3b40a9344669da55b4e5c82cc970b330e292d795616a3648f8578d392e5999229216a679da0b515ecd8e192e1c32d23659703645aaba59b4e55ab26a86c8ac8574b547cd506f04d956df832488b7ecb95e0ab3346c96e11e32e4b83b48f02d48b12edd9973bc6eb3667a3619a3f45d4ed0ed19ad780d51ba3f4ab2bc6edb70af6bcc90ab12e6bdb30d533a375596443242aced5b54559583))))))
(br 187
(br 119
(br 75
(k 8 13 0x6897e34c2f223a6a8c92fc3322d294945474d324c2d4196769253a45145651d11d5e4d10b9a8a6c85cd451420d3b0e564a12f28e85aa4a6ab0630e4a4408b932c688d52fc5b8a28b92c224a7488e9793440bc97e49a3a6a8e60a13ee24cd516e8db561aa2ea236b687aacaa583d4b91aaac81a6d39720d31a28ea520b134c659aa1a63446aa36aeb2e23a3d4494d1a8a23a6a9611452c25c80a1574b2972cc9610a94a433a495a312516eb9a8a2b85155934634c1112e46aaba1aa635592c2cdb4e21215d354ce9794745153146ccf0d51694a48d8678d10b116a6a82c54516a64836aae96d354a28ba9893325151d56417233a488f55749c9453b5d511d1ead48768688d93d45651d2dd1f)
(br 91
(k 8 13 0xcb0791fa1ea47cb534446c24c51ac22f23a5870af0aeb98499312fccd04989b2d4494ab36416a8e85aac21929486ac8f96aa282626accd24c5ad6f3065f8ab0b91795bc16a688d90ac96a66a361da4956166c29ac69835cc5f02d5611cc518668c90d924c51a3616124c7485d4ed1faa3b0e3063a5730579ab3462c2cd973334b547c1466c9421da5342e65aa8a749060a29d26588f9a214d3a4519b2558335310585693345a8a33a4bf22428a5a8a30a30a360d731610cd1268d8b966c3345c91d0b9284515312fccf)
(k 9 17 0x535692ea5ad2906aab2534b5a36668cf047d5d28a214142ac893364d50a932cab07e95633c2b46a8fd0b4a96514b090923e6695e648658d519e2ba564ba9450b28b4a9a949a719131aa296149458509334bf03359719e8d8f5024cd519a2d694945534334156365a70669da94942ae86a84a833ca1354cd1b2515594742bc2b25789b514172ac9ea1722c51d0a91567682362923e95a28a1f4b11612e49308111a28a6495e66a3e6985bcb11721421025147f0418ed334a291d47cb508fad6564398cb04996b2b2668ac9aa5a8b7844b365ccc903996f146669452b224c8d96133424cd52d43542365a8b7ad22dea299a64906040a4a1462d51b3345e4ac9aaa595e1062d216ca90ed0768d52b4a317214b0a695d66ca595a2a4a32e66694209299a2b28e9aa346a28508a35cc57424c3548308eab25745b2445756166c2454b2d4cf028a5d4b92125a9da3f42d4cb0ba8ac96a8e92534428a2b28f97209128aac92519224caf1590be11d5cca5b7e494b5354ab0515251266a85e4d1109172514cf2a45845145651d5e416f474d528432ce92d429a548578a90d6bc85a54d284748748a1424988564b5af216b4a4b79424c51d334bf161172049a8a6a8594b13b465c5142621f489142654b117219767420d792d4931971265799a8d865c8d92912974c2ea668b94c55d28a1aa2a45accd53416f284bc96a5141426a97533a66ab28e9a6438ba8f5036668cc390634ccd3547aaba356196ce82ad9d5ccba8ce9751753342bda334d450ed444334558cf42547)))
(br 91
(br 95
(k 8 14 0x398a28bab4a515332e459caca3a16751509274424b50514a34245a8b933c34a0b96942e4b699e8f8b3574172c29651a55153133416a2f4a321a0b626c2de5e8fe2d43b45e99e2ce16f284574b0a1ad1a66658b08514ed4245147e82a43c8ae598a12ce929922662c25cc51451ace2385bc7f092b062b966081584b99330731362244cc872d50d334eb0eb0ed5148493101147693aa299228a494534b295a4c41daa28b5574cd0a92122d5893a40b495925c5aa1a125434b9514434a682d50d5b53b0a297547c9290d10d5b45b4a4ae62ce10e868498b347d5d33416721aae96a2a42b25aa8a05ca8ab394d2ba6685bcb32ce04ba66b395d514fd474d1015ad299ab08b90514b797513ae096d064d5d2622b5452ead299a2e51f1310bc8872d4cd1452e50d1591721ee5bc5cad609d172ae9451fa5a49712921a2e4cf474d3)
(br 105
(k 9 13 0x7e814719eb38e9694cd5845c8cb870833ca38fa65ccd1da3b83766fccb9265bccd2b22fa360d90f732d970cd17251414225466a362e47733c24c5345d450abaef83dc50aba2deacb2e2fa3a0f725c334748678b53dc15a2e4b499eb39061450fe748ae94516a584f716b3a614516a5a5b36fc334514b93dd670498b559c7b82d25a98d6ccc9ab2cb8be2b23a46ecb99911912b25a5d332e3f85147d24c2e428a5a4ad334cf1dd0d069529634b08254b29751751965a99a7680b55a4af172ac8ca8aeb1a2c2b499a8683dc3645aaeaae833468a52a682da5c96f5d5594745745c8b7ad22522745c99a7a8d39a307d1da664c988359cc69911ee46831ab2959644b996d2c25cb6619a534c9844b4617517514ccd2b42bc634ba99a264152669da2d4e91720e614c4485d4791672e6668be68b820af1dab38ac92a15e2e4768b53a4644b38579a12b498acecd81ddd71912e5b319108eb3aacb460b095d30a2f853735bb3343348e8b93dda55151f)
(br 85
(k 9 13 0x13a2d4424791720f22ea0fa92847d7524a2f9721252445b4b9a8a152324fd2cccd0848b9434928768b95142661fc772cea295d0ce5d451a3e2665145196910d59c5f17521a5a492b2e668ae8574cd4349288fa8a649d20ee12a28a5a8be2cc09517cad0a287d1dc17c3e90d6542e68f96132eb4936056a3a30833969254b333419a4282743fa1a3348e91f514cb3844743b424a768a2a3a488b39fa5183a84cc7e90eb38a312a548a28b39591462925645f474b519724a43426c3f8a347c23ea69f20ce3f43f819d1f51459c3fa4a5984949112a1e460c564b4b2e12560cc9ace498c19672d20ce1cd971d447cb48a296959c5188db2ecd8cc98d28a23e15d67306b98be669a2059a9a65ccd09883a8852cccd3f40c898d3462d56d146a299a8f8584a69973352521208f99726c5c9ee564b384187713a28aa69122ce12647ccb96f334197664b790a494a29ee598b3859c5989d66465d6f33466cdd8b528c5f474d9)
(k 9 18 0xcb1d21612ba2666ad6717cd10bc967475890aea5246d9711f08e90d574b09ee1973126588691b28a594514668f55749b60c5144347491f5859108494519a2bc8305f28d675cc21a474ae8d926c334af041af2678334748434cd3456111b1d2708be19e1a23a4474e11b232c5f07b8cf51419ed5a1a41ace0b98ad335451da474344668cf2d2655672b23a5450ed21ab0867906d2a3e175564ae827268aba33d0d236cbb3610d23a4d8af61c3b4172768fd1314359b30e21ab992502ea5495d16a28d9b2e67699e1ea19b30eb791b474929b25086694d2d24cc1da425612d416a2b59d21a59c0ea669d215276a8a0cd16aae8f524acb8848d962424ab083851f51417d0d1451fa21a5144a4868b9595991451d61fc4d883575df0332c88fe59868d611252123f5291a3514a30cbb3260c749361722125a5290cd434a29062b88f9973068dae61122c27582364348926c599fa3649983a5611251fa9490d1dd870a296947c60c8fa3609d152335452668688d92505aaba86b2e21a1955142de5e4b5076af2434ce8e951475933585df14d179067bbeb0a8a8f84cd5d2d2cb8a6945049a8a868678f723eb5aced285847590d26c3b9972ce1261dc3f9972ce599facd9920b528a2e4831592ce6584e94505a9da2125150d24a659d21da21a5b41832667e8f707ba1a2fbbe47c9b5143dc21a5a8b6ad25147eace9d828a5aa3e3f4f50948910f2ae8a9091056af2336cc9b359c2d5915142cea29973f51d3440b38b32b269c851ea8e9652c2494b90b39fa47d4536497))))
(br 95
(br 126
(k 8 12 0x14b2ca33e5d4b3ac27699a2bc2b42ccb39a20872ce5489f142668b082a54b0bc952b090e59cc93ac3224cccd02ccbc9aab0ac2cf894aba2b487334989263ac25c57810e3a89d1244c9a20a1354cd3250d0b29755842ca2d4dd04cb5259cd14345d459cbcb4a0bc9263c8b29523250d33498a220b11422d4292ae99a768b58bcba6142b79a61674cca48a48b30b5284930aeada1ab21d672f216f284bca92769aa1562da5acae85aa92599790439da5ad673451d)
(k 9 18 0x23a3b4a4875819e7685ead275a4ab083242eab39da7591d5345345a56104450d3ac61468a3aae8614d50b5434244788bc96a8eab24d8b2876ade2e40a698d575b33340cd584b3b66a281aaae82b5292d2a699a346534c99670cd6942c2c98665612ba534cd2ced9a8a4985bc2e4d19aaae833ae08b934a6a82049319e354cd515590930a92c21fc27d451dced47c044487634bc99ab28634b4ab210e5e4cd35419a2a5650b089216924c85514d11da1456d415ed2af2126122585592d67b8bc8b5b1a0cd32adbba615d2c26695933c564ae8a5b4a6256f21cb54343b40c49a7614f12eaac8312664ed6155d67c2e6ae85bc6a8a93b4cd6340cd614326e0af2ac8bca9aa29690aead63225e5591790bc9262b267b821b52de67979624872d51d34c5145bcdd0b93542d20b4b3a64893514cd0575291f2669390cd172699aa1aa167192548932d2a29ba308949590f12de6e819a549296cd452d411a5c8d280a96948d5143f8ce2ea584b29452eaae94d2c2614788a96946a8ee14531a4cca91751fc873346249c8ba9731fc4e42ea51487334508a2ace549d6768366b485e58d1e25a54b33416659cf11694a4b79d61ab3ac668344eb2ea335d358460c5a4b32f232260c60ca959d4549435434cb50ae8c96c4c6a762d29885a45a49c9a6ac9720b556423410a594dd19e549da7585a48505c95910e2b2bcb1a5a40c96755d26cd5169494574548caad2b099a05a8cd2a5b92d232236218d3b4668b52a5b916b192bc96921c1a23348119217276b4aa2a1a14b2a4ac9690ba9a26c4488624913625a4b55745d45c9691751aa13169593564b385d4d59692ced996b534152929672d2a59e28e8869451452b2324eb19a2ca5141fc6a4a29931425499e0c9274588ad16a284cb16f33a16ab099a768644b7b26102668694b4aba306644b5a8ab38c9967434d54256d))
(br 123
(k 9 12 0x3244740b543559055ab25a4b9a3a4d9096241a547486ab23241695649b19737487326514c6a1a4c4ef9975cc2aca38c952d6d06ca3a2ca86832d1d0b9959474564dd1a24db12064a6211a6691d37451431ac899f5acb4945334848b93257311d24a1924e4b48d14354b5b40ab534cd0a69452ac4e9ba14517249a3a709661612ce8694d23a52ccb864816a5150d325df08e9253c46aa96b699e2ba5342e4498be19d2daa596b0a115669cb7ab2e397905aaba5bc52c2845aaba4989897916f2855965c1452e4d51ba0b91b25155d2d25651d0b116a0be16a4d9261752d4b4ab24f86e84d8a10fa668c909114d053514cd1592d28e9621755145651d2d45a4bd1fd1f09b23a3243a8952a49c9222e4564614f104d9621aa5cabacf8ac833d593342e455abac68cb8d996b1924a825c4d9722acd55a432412e8f96719e588b951424c564b08654cd5a5b706ccac8be438584cd33c584564cd27c830930a2af2ac96b474b5434d3)
(br 143
(k 9 13 0x3645ac60d7304699a3746cb0eb6815666ad6161334ed0ab564e12cc1362ad870c3ada2b228a334ed3848732c204102a29592d25588e866a8a284b489b2c4d308e85651d26d890519b20c91625649b3556d04749b6242ad6d32c167574d51930ad1626a859c74b262ba634b69aa5ca8a0b13b46ea620cfaba5a4b119928aaca3a1592e45e9ea6992e14737429a324dd06155d15628d59355890a29920c95a451cb591a21a324b7b0e0a92d2668674c8a8a64ae66e93a64a8a4e4788b51462e620c2e4ab1e26685183e4611493c4cd234d55b43345a95912612626cc909b5cc29a584b499ac3864959159634b499a14d355390c928e565451845149914523a5a9567086fc930a628a3d44982c5452d2648e08a28f52e43246e8f55a55925c3a45883a45c8a91123e99a32e1456749cb8233e635b316928a28a5a46657514546ccd68d5907a8fe1722b44d89951458569324770668dd5742b25d47502bb262ba2b5b32dab38b389d37419333a5847d6942ea5c84e8c91ddb3335450a299a64cba9eaa39a65785159319d29ac1864b3e197474a2815ac199f5b4cbae666ca90a2b460cd1626494708db46ac8ee1a311c06d1220da5151b334ad0ac9222a4b91dc930ac95e2c49f02e46b56468c5151b2541ba578b92c49734ccf)
(k 9 13 0x5ab6ab4b2e5650d032e3f96f435590a29ba3854732c434928a28a921a564b4ada21a7e8a28ab10d1fa514434ab51ce1334564a38c18cd169296d085c8cd2ce4996f0b3a12a391a2960ee55886a8e708b485a4bc96551d0d3f4d50b4aca0c196f3ad256245a451461ceb4940b3434b39aa84ada0775cc4346a92e0dd514ab3f416d514156a29852650d0c296928a86a12709922c230659d7309291d252b3a96066aca142928b4a3aa5b2e10e1594747a92e172435670b905890e0d9354788b90a12d4d51e22b25c90ecba3a0875640b92d4b49a521c1727894525d67434831610509aa145564508ae69c5ca3a15d2c2cf8a2ace14228a5cab22b4c68b9574b08cd96b2c2b4819256b4aa299a86819a889472bc3343546695e508a59753261225e45acd2893514cd2b451428aaca1a2b28e9728d8ee6984359325e25e084992c9bbe238578548af2c42bccd16b1da8d8ee1df19a192c1aba51d971970ed0ed4741393b4495a169c8d2e416a8e97519a0cd3b5253c41726682e567166849aa32e19a3544b8668ed1aa5088e8cd15e6e8ee8da961422e45a8439263b421c10e19a5894218d28a668b12b45148e9723ba3659c2c4668588cd0b5564a10b5ace31a334b49451dcb9434d35b4cf))))))
(br 179
(br 117
(br 91
(k 8 14 0x33c6c8669d20ba9264ccb999a3126795a19b65415a5748733d9b08f61ca3b4a5cc5648eb125b4cb0ca96d4940873b4cb24a2f40c64799eb7866ccf19b11e2bc4cc8732d0d28416c31284861c3f46695166d952765cd255bc4246cc336498cf1729da4ab082b82b44e8d966c5b0cdaa26cd73015ac2b365cd9d425453245142d43f4c919ab784e84948493a3985b52528a518cd95b36636ec197316f21a5858733457028a3995a5758508699ac388694506555d434a28e6c1a6633cbf)
(k 9 15 0x86a8e5a837cc9614212648598cf51d9108f1be21c97b0e2de2de6f8494c299169ccf52c6c45152f19e272514849da21224a64484a8a6497e1a7324324435476442bc4392f61c678d38b79be34e67a960a2b4e1ba43b6633c24a19e36669c872b5453241451e2425a72b4cf86cc8761c356438cf60ced2fc078b0a5d56d3b41dac288896a5d42fcf14740c197e33cc90cf3b4f12c2056b2a37660d6d32476ade928534bf028487146cd8bf33c33c5f9be86b12548b694532a0caa4a688568c9196439661960dd5bc78841a8a6495e175132648b90b92cc5bc5c8dd2bcdf043a4a19a5c82bdab1bf306b982a575172264518af66d450928ed23a4383c8cd2e423a92a1a50811a5c95e1da21ca93c4cf099362548a315e125204655b161d9b08d15213a132a29ba11a2cccd04c9e215ea2992d988691d28a549060c647ca31bb36611e28d83356fb837456932324df69c1852b545030656a8a6486acc195a306b69893b5254bc15a6491d1ba3342a45d49d3b4336ba96508d13a47460d6d4956f04e8cd983475252ca549da5650d10d2b20df2b46e8cd32408d3564cca913a569daa290e33cbf54411a16f1a718321cf16542b4b9a8a6482a46256f28a43a3a4346548685aac221a05ab0e625952c25d5b321c2f2625952ca5d5a7444bf051c890872a4cd125324334b304395a284af0ed1921891525b4c1ade514306ca9311956cd1106549d0ad5152532487021d835152f2fcdf3f41ba284cb11e2b23245a8bd296578648af37ce1))
(br 157
(k 9 16 0x34a23acc8cf8b70a696e0fd494c96ad4505683825b5452dc679b207ab4e5b8cf575c317e1923842dc578b33f467892ada19e16134ee18cb9a575cb720c14523ad296e5fb5624a1115759766d6f06659d49471416e7e8d95ad6d0ed1aa2dc7e87ea521fa86aca0d53841c23f45aa523546996f37c5b4b797e27232a9486eccb8ae8696f2dd5d05fada34c6a8b721aa6b0e33e3645982d55d0911615145a8a28b56accf0a28b5334e90aeade3dc679be0b533c12e5c9b2cb96e0c915e3346c8ad684e28ed32e67b8615e37c668d961c4e469d452d25f89c9690cf064b4e5acd997ea295219e28a474d914523a6f96eb6816ab08b957433e2d4cd1612deb485e96d4e467c2dc57b6613267c57ab63323642c4578bf67da10c95bd4549467c5a8d885c8b095e5a85c8bf2455d0af0d292e574914e40c919ad0b4a1eed9a8a869a611d37c4bc2b86f2bc3344a4868d932415d4a4a290d3246f2dc699c2c281b2c8b5661c61c21a6788e99a23ab4866ccf0c93a46fa8ad296e65c1b20af17233599514335692da066b36b48b50ad09769c3b59f515a532e9287b8af17e2d432a1925c8cf69545434d302bd0d3242dc5785b96b15e8e96a34ce15e42e435467a1216a7885a4788b56f437ec3ada16b16ede8d3ada48869d6d0b7434b90679e22de68569585250f116e0cf16e3856f1aab4a3a0699e2d0a9a0af5bc34c374688e128c34c5f856ccb9bf34caf2d50d0d919e1b25b8e14743846785a9a66aaba06955d0c970c5759b5bc344648d956cb70ae85bb8666d6f2b6354df3f589)
(br 87
(br 217
(k 9 15 0x16ea2854545212668cb8cfa3e51c0b765c37b0aac85d51f0911fa2d45d47ea8e949ea37e19132621cb551c15a3a58517214d5cc28ec29752d4cd05cb2264cba9ea8fa8a69805b92a8f9ea5c8b117e0b98d32b40e6c197e49421d1f514849921755a47e87ea524345b4a68b996d5145a821cbf3f58316e0674ab60cba8c195a5cd4547c23c574b68a115a418bf4cc2e6a28fd0a2ae652c55a1aa399a6f83250d0668991922f5852ca2ba32e32eae96528ec29a6ac82a24997e1733f4c91a60bf2a42645cc6f4c8b0a64aa20932fc24cb111a69a3ea28648991627a809351499152054a8aa88de2d4bf1513351d3742ba0de4bd452fc23e4cd6b0849692e47ca8e18330e624ae8a2b22849924387890933416521a5cb862124745083d52523ade85fa1ab48b698923a2b23d48485c879475bd18943533064b0a0ad61447d730c921246b22122848e92b4b98b30c1b3a2147113a23585324234b917311ac8b7a2126647cacaa2aa228e09116aae8cb98943559048a3e7a85b54724a14764c1bd751a137e326a3b0a16a59417e2546f6457347d4534c1332fd1d28e7e9aa10d28a5849988e96a52c25451c5b8ee28e47956668b90a115d23a5a84a8b314216d1baa28fd2ba474b51bca58838b685ca8a8f82e493474ab35419a06ea9a378ab5151f21230a1d21162dcad172a298905948b1d40de10eb995a2ac6f4dd172a28ee86992185514a690d1390ad14d08f64c1bd9f614234ca8a699f1dd735151f34ce1)
(br 207
(k 7 14 0x342444cf4742b23246f3847e829a5146f47c2b24182b46f2222999e698668cf19b3c6514d30a903d5c12daa6925312698fd684354789451523845cc70b2e3f41aa5c8ad514678f51fa3b88720e6999221a3f48ea22df8644c48ad95d61cd519e175374679522ba514e11fa049a8a9291134d6b0dd1913126a8a29520b6b863795d2967081c36455d1754a4f516b326a29a63f547)
(br 257
(k 8 15 0x10d354574669c208fa8a3d46f34c67820c5599a33c2d26680ad20c559be66a8a2ca2a22f2d2a8a869a65b87a8c999d614d49791162ad852de19d335796954547c2de1be6ac3a57917ed2a8a6250d10d0674d554470a8a8499232a614ba96523a88841d9b055855b3a534cd19e0988fd56d8701d2cea1aa28f566cd32dc2b4b995d1fa29619d2b587312b68838b74249880c6378ab0ab34c770d30ad0e9694b68fd20c2b45f2dd45324614b285c8dd475116fc2a2cd9ab13104bb565cc2de86b36a29929783f45447ea8a3123f5af5cc21a595311654241d22c4d30ceaca5c42b50935a435511faa2b265b457433a61545544ca8655733f4362c8adad5a8e0678b7156e18bf11f0e10fd675291e2c3ada13337c788dd0c9b7a6444cce115b3327e9aa8e8c287eaba595310fd1c266c384b6b0a2a22dc33c5b8ef9062fd5b1d716e3853310951d935156b)
(k 9 17 0xb49926c5eb61dbf25e51c4c421c5fa3a06e8b499ac3b7e28a979475b4a90e1a4a434a385ad8730a644b78c399b654f5212070c67b3664d854355906599135421a51886ad2cd85ac65b0e66c559736fd1d0c88ca95928ec2b560c919d42486b0acd8eb8cf0891962ad6b1b54bc3226a8dd1963345590d51d93515510c38ab5b40c96159b156a2909055ab231215a5cd453242e62ad8951d0d16b474e1043841a8e6682b54532451d2f0c9ad60ae11d62499ad6eb92f2fcfd00dd25c56b0a5d5451fa061569625590325a5615454359b0a2a4ab594734c5ac28a15d23e439aa31267ad6c99470424b48de33aaeb86514d8ad61091f22e5c3376a38424789691f2335c3324d50c9375830655694c433d1d0c18a2a1a1e2b58a2a8e6eada548ac8274990b98ad334c951428a5c99e086b0a21ab2ab20cab2660d472d619d10ecd8b9b7e64a8a0c9514f514514556488a3a6e8849331091835a499ada0cea3ecd8e19b760d451331870a370c61cc1a66b68cca8ab58c18434c8b866dd6d32aa3833c9128e5149988e95d08699e1228fb0a1456456f66c5748e90d60d59355510306654c951498a1a060d6b1bd1d354fd15d0869892bacd8de086b12c19932ac2d4a28aea660b5362cd99347d6b10d28a3f41af60cb99aa32c6f2960d2b86c19af326654ab51c514c48c4a1a0de3185cd452ca0a115a86a1241c1eab482b59b2e62ad4516a8f88e649c221a1452625595133424a0569692244bb065bda5514989921fa2ac2aca699a03790a2f8668fd04ea8a3f466a1a44992708cf2dc16d5ace1b0e6ec56c2b25a8654d6aa2a28fd51d930c493128a86832ac4a1a10d2d4b2a22b78514aca1a6782a27ab2a32630a5d4614b79751bdd7342a28614c4a1a5155947d9b34def))))
(br 207
(k 9 15 0x5148eb6632ca90f51720ad3d45cb661222e54734c56c4748483551d212d983f55b0b697233439823ac48e661d336cdef4e45a90928a3344746690928a548d308e8cd1cc2528e8cd28aad9fab58ae10919a548ad9fa1b347cd30a296d64cb586c4a95b4514fd7ad5b1262b8d992e0b6a3e1a62f2624c2bd623ae9ab62b8971cda7066ad63244ccd5b6608f9ba4cd1d2121ba19a3256b1ab6cd6d2a42d64348899a191312ad83b4a2ab6cd86a89494556d6b474fd16b3a605ad6d3352556cd321cbf14508735415652c4b89d21ccb14516b21c6ada72fc0ae5f8514d11ba4395216a28a3d4648ae9aa1566590e7085e443824cad494b6a8a0ad2daa294d17a29a439c24c42f469ca38d696d2ba5c8bd23c4a428ab695d2e4873d4d341c2fc5ac1bad996665dc302fd6d3348485d4dd474a9055a8a23ce10c29a74345ac9289d16b434a3a8a1b319251d6d0bc88b28e5acba95623c5fa8a668514cd1454353103347711e2d4374b1172a295d384d33dc2966fd1d11d4242ea5156b0ee70c69478a96b686254b28ecb82ba435452e408315c142244b11dc8b052da71dc93334d30848f11696143c484b12f58dfb2e1754748496d07897516a8e8c2a1217eb6bd665ca902d42d56d32e668f5494125514b90b5ada65ccd434d321ccf)
(br 217
(br 67
(k 9 13 0x688d505b4b538428a768b51ea688468514d5ada5a9aa1ba28a16d24c479727a9a68383a48326622c51c5a8a391f16a769750730be9995611e1560b516c8f24cd32ea948ed1fa5142242fa1a14519a2d4e114516a699260ee20d331510975151f32428e4cc86ada19aac88686bd832ea49886a663065ccbaa3ea29a25b82d99728e21a2d416a4cd1f0b4a8e32a5a55d434cd0434b934c70ab21a160c1522b5916dd830b951c17269cceb0699a1a1723851f514145434c91fa28e47c614c9a6666a62558689750ed28a0b56250d20c4c430a41a1a9986882b48305d4b920cab3351f2dcdf16916a06fa4a3066150d544092b42c191f37c234d55b43544e90d34d4505aaba4cc13361cc18c399d3566550d7843f4ba9332d2aeada15a5ccd584cd850549fac1a1a26615a5cd5115d5b51f514cd0dd03268f933306a296e34ced1fa08519ab68fd1a66250d4c42665b4cd03b4668d6c19be02754512249815a4ea8a43533544d5424bf)
(k 9 15 0x204a88fd334670708cd51c4745c87e99a25da735e61c6b06691d5742ba6aa1230a60d4503356d3745b4d12a40548ad475990548de86ad223a0d54746f4cc1922a575024cad1726a8dd19ac2823a4b8ad75d8351551060d6d26266860c570571bd1d3f4bf0709451ea5a8cd15aa385c92e2acdf0988cd61461492ad219a0ee588c29752e5453dc28a4b86f16a08d514b68d696d2e48f41c3dc8f8355451452b26693115c2f46f2fcd3145086b0a594929751852ea2b5453345142d47e9750ad2bad0b0a5d5452b26682150d28a9883e48f3d4d314526616a13323e5699a41866815aa299a8f88e9454ccbf37c324508d30db9a6479073843d421a4747e8f525c66824d1d19a12e16c8e9625a91e0144cd645452b217530e625334748314519a0c8a8a8f8c39894cc2d493474bf344b70f51720f51bc3d4514b696a2da5c91e838708b510d37e5c9ee023ccd23aa88e13dcb305149485145151d234b96fc2da468434cd3f43b4312b4995172869c2a395619a17235419a46a8aa882accd1aa7e85591d384b337c09d434dd0a2aa234c5452f2e4306b58932664bccd060d451830711aaeba66a88c19fa2a23f42347e8e637a3a5f89285f8cd4742ca5d45a9da49437c5a8e118919a5d4b89a237e5c4d9474ab0d319a4c43356d0d10cd1c216a244d15751d4a4b082e4b499a2d22ba5aab2133574b48fd4c4384189574b53451d4340e62d4cd0ab16a6c84a9a61922d469aea156c18928b923a24a41c8eb2a1562fc5a91f0cc9693352560c23e668fd1331ee8e8b55d43346f8669a60ab334648d3385857645a4669ab08316619a34c5c956c885a89305c9324ccab33ac180ce1ccab33424c41873324684b99a6c2b7e0f53241da4193323a6683dda108d47cd30cd0ab1922fd0d24ac1b4a1c23f47a8cd07b972335250599b23dc2e45a97e0999566c9733351d5c5452dc5f))
(k 9 15 0x514d366c2e46695106f2a425cba86f12569cd31467b8b69310d32124c4545451facd82da6aa123782da669fa2ea19a92a8a425a7109092aa2d5a5e5f8d39470c39455accd95619a19a2e5511313f4434e128c3f416d355091bc9797e6f82dec99ab0499a6564768548de1525d4c9156a2aa2076a3aad9facd8474b51930a954469a8a23a7e809d3446aa3a7e82a5511fa34d451bda7266064cad5155b23e3122da4c42ac6aa3ac38b09450468fd1528e956c9a66b597e16b31251dc311d069dab2d6e1ada5482ded58668a966d690d521a5185c8234b317e668324b328c6f4d390d32254a8aa883365cd45494564b6866cb5b0a5cd45434d333c15a2e5472de0cd2126486882b56d334b5172418770e1ade4cccd81933354723e41bd655834ed599370c47430a64cb5b86b69521a72de5684b972a899e14569c424156b59a75b4a90cdad22de56cb5a8a4cd510325452b498836ab7b4e5ad1d3f4bf0514b917e2d455a1a0cdb425cd45494d337c87))))))
(br 195
(br 91
(k 9 15 0xd91c24359506caba988868cd24a6c8ee192838bf5b48699ac497560c8e859ada6691d2fc7487a91d41d6f12519a3bc5fb6e41d6d0b2a1a9881fa448976451d56c434a697523a9987a837d092621c23ba1aa38ad96b28e1925197510923a19234d0d10d2ea9899a3a428e6998313121a2da4c486b06708614b69652ea988594b4ab6544b6961434cd05aa1274bde57820c8e87e8cd6447486c84b8b68bca3a5f9d73f5a756c1fa6697551c1ea424708ae96121a668e92d451c0b52248f262434cd1d2b48324b1086912669fa578b6869c6dc57ad6b68b48974755b05a8ce90d15eb699a5d47aa8e43bb62624343a4af15d0cd1667a83655d4c41626f8e11b211e2cc558bf29a66adac18524cd2361613344c59179c4a419a8dada1b28485d4cd1b219a3655d4c58324c534534a4ad61091c286ac29981fa2e4b499a8697510d2ea988335652ba09516a6485a99a86a121b27aa8ed9811c75cd998323ccd1470b119ab7866a1a658e916d32a32a5b48eab62ea99821aae8e633629ac18ae24a1795bd1d2625b55b0d996d2b498a666683b46f0bcb3621ac18ae56cdf2fc24a5d4b687686555b4956f09997e3a50d32c1bc4955b37c6c9420aeada769110c89852e6b789304e97e3355b0a30773343125d5a73665fada9287aa12649d61512ba2ba6f85457930a326cb9af15d2fc1665b4830b6aba2b4bf6eccd10d1af1d62cc34c688c94355d64430a5950d24a74ade1da0bc91e67498a3a15a365250d343447423a478b35bc9481dc479a686b76668254b792947416a324b10c93350d6442d292864965434e956d3b)
(br 119
(k 8 13 0x8e9b255824ccd2fc474d3056da74748492e0768d5574b0b4e838b89752de1462ac34e8e92e334334698bf1dd9f10926247416d334a123a4c4bf0f5262474d36cc7311d2da5c8cb204498498da3240ab19637b422126492e24a0d9684d9a3a8385d4f52123f54726c12a1a6354b11d21f84a4b79ea3f5472bc5a45184a4b799a354af0a899f3545a96f49469cb096f0698524a12f25f99a8d86a8c909b0c91291aa509473669496f20caf0b51726599a8fada16f33428c2fc648cb5b4b29da84860cae96f0cb0bf25457ab6d08c185b4bcb3ead9da1962e45bcd144476ccf85f8d31c232c524524af354a114d2e619a60d490af1966955b6bc24c67d8302bca13545fa660d119a9491b56d9d05d4c28d53345c95e17232cab0558d5574a496a8fad68e81b15b5852ca768ad9750c299aaea3a0d32bcf54c487)
(br 131
(k 8 12 0x34c52c6ccd31cc3243d4d51961a6ad9364ec17a1364ecd50eb276689662d66cc296cf97226cd323c09b354b305c8544ed3c4eb32c9f068a3a2c256c9d91d49409d3252505a9694749d9aa3749b1ba3246aaba4e48486e93b02752532417569cc93b4eb2a41926a8dd26d6d027434469cc95b5253ac2ca13a6a9da8485d4d10ab374244509793551d54434e3663996f1368e9a65f80b7a5eb699275865a3a16d324324e109534cf508e96d5bcb08f137416d56ca8a762ba7a8b685f8e95750908f8b4926d9834c9168434c5a5515ad1d354af)
(br 111
(br 163
(k 6 11 0x364b485451f3ac1b26686486a95e3ac10e4d8ab09b65c2ac8f3350d0b496228c5446cb5a60d9d2c21692c5753351f5b43b47e90d4c433435428c6ccab3348f026d694345a419ab4a1a575b365d09)
(k 9 16 0xb59af2bce388e23a2da3aca10b4a1247466ceb2d68697e11d5ac74c584bcb36758d32da19a9d91e066adad983f5b31511ccbf60c6ccda99b019a558d3205b323d970bc86cccd19298b2e2ba5b43ad6f306478ca96d276276424a113b5e42a2e38cd96d3ad0d1511b32ad832625f8ae0cb90634cd3a9660c4d820c471a626ccd0ed195276508768fd5e43f5312fc4ec1da50a124c41a533531434cbb360a128c34c6e9251fa5f89b2c55b0668d30eb3249b1b310d2125d4c90ad16a4f8d3156e3816a4f99a32455b5e14b34c6bc2da368c634c4d99a478a69751612b64ed250eb2624248e8b526c698b58928275253acc90b50ba952759dab6821a48b1a2ea3356912523a1da3350d3ad510c921a21a888758d59da4356d2623065bd1d3f4bf1ac3845753116929a574a8a3a02345aad66e8d51da5f815e5d58d5ac5d4ed334724a89693256d47c3b434d1f02bad99666a8d9826ca33245fa1a10e31a5b5b33b509032e698fd6cd5d02da364c926da756d3114b08fb66c1a3a1aa9d92e1fa5b426d091c24ec1366e8cb91f4747093b34c26c5b49d823a435516cc7692e6a8ba84749152cd32e41b420cfd02e55115238487162518c188893b15cb305ad6d56c3f4572bc759661c23986b0b69665d4398836cc2bc398ed222cb93e06b1622388326c444a69610ed1621728e96d2765a46d09b2442844d84f95a7e9a62c221ab5858a226e99a0fd3b4544b685b48d2ea75821ab9aa20cd1da354a11292cc15e46a1ab6b66c185a4872620a88d55acaf3668e83b56d2a275a3e0ed5b4a881662b95e7e85ad6d0ed4249893b21c5b43553b1fad383f53127669ab65f8534988949611aab6a3e0a1094af2b69d64ed2503aca33b50916d0974244c425c4da12b4826ccd3f50d32477))
(br 143
(k 8 12 0x6aada669561a6408868d50cd3d4c915c15128cc91bc11d1ea699360d52042da384cd5acaf0cd3ac9f524ba93329a67c3b53115e1a6334a88548d31aa3359f06e8de57a3a0ed5b4a885b4a8b4e649d65f80ed5b43b4e11366696611d2623856b1d61c2769960cd3543acb48f1324548ba8cb1d216b0c93556d23a66aa205a8b695666ad616516a669927095e11d2745488eaa2366192c699f5acf11d6335b316a6e82d49999a6a949266584cd13a4e42ea66965192549dab697e438a48cea522e42da788d537416233a66ada868ba8ae975354f551c0f15b4ed028cd55b4699ea0cfaf25f829a364d3574a8b6616d6cd8347497)
(k 9 14 0xc92cd6d3540773acc919a0334b36cd6d3552506a90216960cb799732432a2ca70ad24245a4594e103a8cd424d55b5474341613252523a3b46e869d250810c6a4a7699a32c14d2ca42a1a6e86691d21a5489d272334dd0669d6768848b4891334d52356d16d11d0d530a325096cc0c6aba6aa12474af125064a4a788b68769963350d3ac23aada76a88079284558a92da7699a0d515c9995e0c92ca2dad3ab64cceb3f4262474732762da2da2f25a4b5a3acf88e96b2bc2d6634bc96947467d254ed5b34c0d99228d9ba434768574435513550915b12636613624cd51b334583069b664f81512ea39b06d98c1936d3a3a1aa37434c6a93e2f25b5a74ec970b7961494654ba9ba1952ea758b916b2b68e9a208e9a223a6ab422722d4931310d5424c926c374868376aeade2de33e25d2556d3b16b15d2d2b78b796b19f16aae8c491b2deb4ab68e9a621a19224ce9a1229a9285a4c943583266d9843484992069b4ead9264cdc50b91b115d67c8d066a4a3742d51d56c99ad642466b064ccad860ceb0cd4cdab172212212474b506aa129991a23a334d33b56d0b4a4a2de0c90a93b5255b4eb1850c2ade86a761653b45942bcd54350901accd1a23ac19a759da928b7aea0ce8a12bcccad65e4769aa8eaa216b4a4bc8a9063196928998c94342c26490d16f21a8880c632dab3b486ada758306ba95b37476a6216956c0a13546f16f345a116d2f22f2054b4ebca521425e56f56c67d833b45bc32d834443c46882d2ad96f292699424c56b474fd21cbf))))))
(br 193
(br 117
(k 8 12 0xbaab27694d0ada525bc5b4694b996d56d4549484833cb515929a29a6797e868a285aa1a11e0cf23d9b1452b65d5af1bc4c44345a9252eab68614b2a1aac88687313a648b515d334572b62b467a8a5fb4e0d79963246f2961da16a325090d79968696e23e2dc514868ee67828a435592ea52c16ac49755cddf1751755cd1f37d470b52ea5b42dc5497e2da7a856cb9b2a69d25037e598bf5b4a89da2a237e69c6c96632d4b0c913e5fada929e205a96e768b294d2ba1753b492ada648598bf092ada474a93443b4e14a41ea495951514746242dd9156447c5b8408648b77dc4bddf0e1837b6269df737ea59732cd6d5bd07)
(br 217
(br 91
(k 8 16 0xa2972424df02250d0be644b993a0be5a8973a459a8a1da989091ea21a5342d4f510d0be2cd451fa7099225209b2242f8b3514145252ba9365a87e8baa8a1453a40b951575292768fa1696dc1693a48fb6ea2a9a34e51432e6555d2d286a665581456855d0d09751cdcf292d394d2661752d2c2991094b1a4ccb488f21ab68438ba936b9b6e5f99a1654a44a419d2ac5f99a8d85a4cd4356d16916a3d5590668d39b74356514711f6dd7301f2d5b425d59d1ab1b75a45ca1ab6a8a688498514cd1d2558324a68a294d24a5599a0a6adaa29253dc514e926cd9)
(k 9 14 0x3b49296a3f428a28a7e9692a45148e96a68825c839472d4d5026c97324a69b215d12621a3f4c919a374ab0494cd3bc2da779aa3754b0dd1091de3f55d2d25444fa3a6a92e162a295910e23e708a29753a4c916d21a5d4a58b69752accd08688f5b40ab33458ada3851f1de6aa8e0f51ba648789091092d4d541caf0b6bee5cc2965950d65c2b25147089751d1f05a9724a47885b47a90e6885c9b2097a1212e4d8d95b41c32bd6906f365510b5384d541c4746e8d10cd23a26c5cc4b9a22b251cd95b44241926cada5486c9451920fa534cd0ca945474dd54419aa68559ba2d68e9c27b9662b22b2109574ac962508849590b916adaa1a2b28f855a661095941deba965614162565c3296b68ac9090571752dad389f4759725c073284b916a172558235511c259828ab990223a0b9354970ce975334172d388e96921acb9aa55ab24d9ee28a5ac21a47d455cc43416a77aea23ea28f56140ab33457b3a09b15e2c4d519a5081626a8cd2cc3d4a14245d42e4588c919a3655d47c2bc5a5732961cf684db9332ad0d5b54737c1752ca5b49b5145953106f9da0b6aba4d859aa26aa122a209b3546eada2b25b4399be8e84756905aaba5649b03246f81c3549f2e607313637b6e06695d28a468e6084aba4985c99f1a51f237cb55649b69d6d0378e65cc5cca296d26c2da8e84894526da7544f702d51d344474dd0a8a3a424d541cbf))
(k 9 14 0x2621de475592a22b24c5650d095970d6d0b2ab25d43f4b2a620a312ee181dc8f99a5585a9492fd6d16d08f9725d4f50509ea9294d0bf5446696916aac90926286b6e5b85a51d26224ab68849312dc017255b4e8faba6a8a896d16d70c6dd694345d41962fd7517534a2fd9d5b437c11f694bf16923e6f9aac4a3aac9ee05b86c9927a8dd6542442b6c49b24451d26234e0d91aaae99d3d46e86a8599b28eab2342172375590574a33246e8d534223a6746eab2fb8518ab0d52fcdfbd6b6a0e15625c23e6f8b35641be59a123745a4ae9510d3a3eb69ea3f4173654385850cd2d4b70559730cd68499ada424df4354701755151f2accd05151f0ac8be5350d37c28c28c5f38413a3345690d514e9324678296b6bee56cb9a1a3b8a2a3e050ada2eaa2ae62ac7e9de169654ba95d1a51692ea7ea8ad796f51c192474e115d1110e1564b69563c4dd0708ef5ac2a27a9091c2ca85a49993638477ab204690e2fc5aca396a598b10f147d6d355072bc236434b69df33c19e3bc57ae60c93bcab5743bd590b699216d2a4cf15d169494ef52c2ba5f85b55d0bca3a5b4a2ab67788e88eada56c19eb68fd0d51921aa7a9deae82eacc9deacb2e4b8689c32e61457356b0598cb5cc5f9920bd05fa8a6aada3341bab6ab24d83c51d06f43423ab6a9a5486d4a2a3a709ee2ba3c4688d91ba0b34245f9aa1aa1591592ac5f9aab68dd26c56ca6952055ada5ccb590e23a15d2d4ab29a16a6a9661592acaf38447405a90e76aba2b28e856d1d1ea5b5a72e423a5d4929521a23255d4a40284875751d2d46c9aa77a0e0af69425c558af70c15e8486a9ea1aa86a962ba1ee2bc47c838af70d6d26c16684852d6d434ba9452a42cc2ba2bacb95616d434aea96579c20ab65cfd51d9f)))
(br 183
(br 157
(k 8 12 0x18d4348eb124959b10667819257906111574668fd34cef1910a89896459b1850d2ac2c88458c896120cb599ad78928ac96a23ac492566c5b0fd24a3a4494c90d91a23346796a4198d2ba6159324a1d223c3a45f6ec574928fd19a22c8734d9717e6f8a1494869921bc19a364e920c11e3a59734c24a508e91892da8697e1496bc378a1022c8f65cd305aa1a4943222daaea1a2b5452fc5115d15a335a52da62419a2b57937cbf3ac06f0fed79920df3b45e8e91a2334bf2cda72dc0c9574d509d19a1a6b585b4b528a17a6c85f8d9334b74940d91be334b76bc62465cc496e0d3172d29895ac2dd515e51d0624b534433463431a4d8a95858915916eb68c999b312615512fc234544cb9522dccf0588b9334548d898d24415923cca961574b516105a91e3765acbc97e325a7514d3434f7)
(br 117
(k 8 11 0x2c2625951792c25d54505d5b56944348eb12acb3611d1751453a46f6bc5b486b2a1faa29322daa296d544aca3a145545b5312545790e9b4ab0b3624a5b4334c4a3aad8c89790a1212b68ba8cd1927eb465fb4e04356d644c297516d6257319105990d37c434cf20c161435911d2b9b563225d5af51c5d415d284ed2fc24a594aeb2a564c905aaba0b736468a3a0bd2b6caa4ac48514ed1ba474e10a3b225cc5f8ca8bf2e6d182b5950f523a375910cb16ec28ca8ed23a374bf08eb226154b69d5105fb561b224a6ac6fd732cdc10cb1ab3465fa3e32256434e6497e52d795b507)
(k 9 14 0x2a2c8823ea8b22585951895659b0b31092b2868e90c8ab21065d4f50bf1562ea44a3a8fb4e0d4b128e96d06f84e8b33651d2dc0d5624baa3a2a20df2c25ab1286ab27b8312e19736ac645a3021ac4b862dab9b562fa8e10e2fc66c5d4d33d46e9250d316e16e5645d59b47c2fcb34750718917507eb2256cb0b2a0cd5854566c0cd6550915121aa28644a5b561ded1adaa3832251c97b2a7a8322ae9aa8486e8c89aa8e83a4d32d64bc2da6a8d351d4541c0654a2a1a3a59b11c6251f28e5b82fd6d0c4b367087a925097ae6b6959354b37046e83551d18966d1f0aeab219134a544d5514e941def32e5782b25d4df52c33c4245b4ed222a88e187795607799ac69a6ac94b69c0cd324b58acb2219a375950b311f34cb6b1aa281365a81e2264b526d955642fc1925495121c5649b4242d669cd32a2a2a1a1665642cc69ad60c6975193356c4ab2d39368e9ee0af5b47a9450f5166322655454242da5148709b2cc3225cd9530a2e6b695e0d5b12ca8c8b86614066b0a57adaa58654c4ada5157337c33420c625732bccf4354703bd4524a5b4ab14612f2e4b697e0445a728e3a4d31fc23ea28f51a62cc6f03751d0e91baa2b4e5f93606aa1247d6d0b31a67a9250d0ada3bcbf3542fcd11ba16647ccb1a6a282ac6a9661aa374b597e34d1d21c166b685d4c898d2da564d51baa2869a4a16b354708d3474af41dc7)))
(br 173
(br 185
(k 7 12 0x8ea1a585bd07495e1fa75a8a65ccf8578eb0af67d070c698571c28a439922dcf71db2d267c1253247699e9482cddb46c64ca28a29d219351443551644574574a896933474b2e5b83a52903a5912dd4541dbf0664876b42da5f8474d32dacf97e32c8716e2da3a4af41c21ae39af0a2ada3859f3dd6b01093dd891fa65d0d6544346aaca35a21aa5ada3263dccc9951b735664ccab220ce99a7796d3263f5ad51547)
(br 188
(k 8 13 0x1452da5f8514b9332698a2b5e2bddb0cc9896bc2cc332a286a8ef634bf1a6d3a760cd654334cea8a0d55147aa0e03a5454948e8ca959434b73ac7b82fcd28ef1450d51dec69a573c2fc4948691d2dc7bb56d383bc364d29452dda741d3b66c66ceb82dc7ebae3223a42c50734dbf074b7e16e0d9474b69ee2da2fceb96e41d4564412eeb8d317eac816d1fa5f92ea290ed386c8df9af15926d451faa3bb621a0bf3dc644a28d92dda71a71b283a76c981a632d1d3bc69434a3551d3f4474b6a8a5f88686996d5145b49716d14534ccf51c3341e2c48b58654951aa2d53b0b59622d54534d0d05f9a65b42766996d5ad250a90d92d2514d30d3564708929a528ab5a3a7b815a7799b03e4af3326a9a6a283ad8914534d2501aa5f9de1592bcd35151d41d9f)
(k 9 15 0x69b2e2fc262ac84c4d3092972a5b2e1a62fd3b1d617e52d9f69c66c2c4749a61512dae393b0aeb821aa7788fadacf97e0688e11be36469b4e9d96e0658b969cd3069a1a4947319d1a69d821a6751d34cb6b3e7bad633e43465d1b2c215969cdf8434d319d52d971a70d351d9f35464c5fb2a33e9284ed5d1fa0cf4348e88e959694b50634d32da4250d23a069b3eae91d41ca39aa20e475255ac47405b9ee86b2a4a8ae85659543441ccba3a5a84ec2fc5989d9d284aba0cf8b5192849ee8688395921a3dcd28b3474d507b8b74743dc74a7692ad2c4834dbf1d71ee18941dbf1591ea1ad19a69a8aa3b3e11d1c2a28668a8ab286867d2523a16ea2a0e276434312a889b434a2ab2e399f3dccbb3613b0b720e7085793b3bd9b1590d31e366d3b65d6505f8649c138ac8886ab2d382dd916fc1ad3128f9a652c3b46488f8d910d23e649a60bf25d4b69c28e58b7ecf8a584ecd329686b2eb68334514e9312364b70af16d71c074a8a5b90e2da3bd3b69cbf03bd45694e398d0d28e921ae3b464ec6fce387488f2bc3dc47a76c99a638ecdad6c28b08c498524a64817e8e9251d6d388493b41ced1090bf4742fc322ae8cea4a648ed41c7b87a8af0424d516ac4aba3f54767c32271c870475072fc3dcc6883b2269b3e23a4c417e8e88e9ee3d59f66c4943f5916bd6b023a5f90e26c2fc16a8e8f521cb769c212588d3067cd54248e97e21274a0e10924a4756b16e7b8d28385095747ea8ec98668e905a8475092665c8fd21c33c748f771da7019e41cc928ecf96219f28e2dd9333474a522ca35e34d3b33e4c59902d4b71a6668e90cf67d1b65d71)))
(br 181
(br 131
(k 8 14 0x16a1066c96e3dc4f8df82845ca3a7b9a623a2625c97e0b1172a28f516d1ee6589f1092625f87487b9a218d2da474d11513542d4dd2fc51c34e8e9ee1853dcc8b7e69b663988e94507bada515931ee4cd852f25d4474f71eaba8bf5cdb70b69455e42b23a59d515a52da1d25659d1d2d296d7ad8569c2ba5a4baa3a1de0cb615a5515af0d50b50f53442d4d52cc2b26896e0a8a126a8d11ba5f83a4cea8a3d4ac93134db30b505a91d1ea6885a9aa5985b53311d16a8f97e3224247a9453dc9994723e4c56d1c23bccb0f515116a5151d34dc721c1d2df80d16bcb51927b96e0a29a23546e9ee5fa760439a23540b33dc4f91a1092acb98fe6585991f2625ccbf5b41fc438b982d48f0d521cab2cce10bf37e778c8828ac69912c5bf0e10b11522f2ac95d474f70f551cd367c33e64429a58b7e51cd30bd3841514745fb323c4a29ba1a63844f9bf14551c31a5655147c1d2564e11de54533354af)
(br 163
(k 7 15 0x868b68a296d34ccf0334df0cd1ee5987b8f52ddb317c185322558d311e6f8614cd10928a748f72dccf8e62da35e32c6997319e64c35e868ef615451891451eac2b8e1be3bc5b4ba8c2a8ae385f11e47cdf0ba9da3f4a29de5585150d2cc08920c3f4a287d2665599a2da5147a8156c2a8a2f8514cd1ea599753246996ed98384b31a616d34ccf67c870644cd5b47a9091931d267cd7909514af)
(k 9 15 0x514d792610d5645d57333c565330d79260ee564a299e57843830a2fda35649306756163423a515591b2c2a665d5b3066b0a21a64c58486ab2679894ec6144947ab224cc0cd2fd6d0e16146151d1ea8f8f38474ef4cc3f84cc5aab22ba2d51d47c2a25756d2b2514ba99e0c2834d8556423c5fb22f3926185564b690d1ea8fb6643834c92af21a6365854eda702e65e58d5145ccce979474d308d0fe0d919a3b9662123345c88d2fc156658b370cb983345c97e71cd35b411e599c20e39a62dd0d10d51443421ac69a6e385d5c331ab9ada342635453347085e8cd1c2b99af2cc5b82f49f11e2dcd306aaa213a2845c9a606b5cdb72fd1d0bf11a28a179514cd0b50772e427cbc97e8e9a616670b3e2f8d78b71850b9634479a610d1aaa282dc69d6d634b494533463431ad3b222bac294947437c5b4d5424bf1450c697e16d2f2a29a666818d5359d34d1d1c2cf8699450a28698df17e0d64fadac69853347081aac4a1a84b8e39836e67ce39a62d50d067d7930a86a8a0cf9c734d0d16e10d70ccf8478cf9a747c5cdc72ac1c733ec695d434d35b45cc0ee8686997367c34ca897371d8d1a733e5ccd7af2a299a38431a35eae9aa19f38ec685b8a961419e355c735ec4a1a848ae9852f25cccc99317311edb869855a3ed3865b5e0dd32c5b4ce9792e669b3e1513341aa2e55132c5441963225caa2868658b116ace9a6e3a3a4380a1614c48be5b86784796e05f2ddaf1bc10d6356d06ab1aa885858d64c37c634bcada10d2f2c6aa2d388e86f8d12ddaf33e5f85f8a10b0b3e66867d612e41aa614d3942142634c29896742a2365a733ebca3a0c8b1a614e1b8e23c2e40eec69792fc47b4e054b1ac88d29455e59f434d34ecf7)))
(br 163
(k 8 12 0x21a2527a83f4097952c4b0a5950d5a5310c48708cd5a4366c899319354438426c5c9be2dc67b2eb2a1a3d5091ad0cd1fa1ba598af4bc669756cd9502ead7b2ad98fd5841fac983bc7eb2ad68435b336e6acc9b2215e2acd98d3326baaca035464b6e5786a8f76cc334c8b5ace8868d51ad0d509b1722b5ad47ccd0df8668d528ceb95e21ce964cbaaa2a28b480ce9666ab56a29610b5624caa1215164430a625b732ebaa3e0b31722d4a28548d55459132e0b096ad692f6544bd894356d)
(k 9 16 0x86a4ac8aa25d43ac2bd1f0bf15e67a8a4c428ab68a2b0a634674b69c51fa064a8ab68eb31aa6833c870668cf2bca35459107f057a8a8f9d2df835a51428a6691d2123ad912fcba8fe2c22fd1f6cc0ef15c2ba5d4c923a57bae28c21a6f8f50649de37d5d1751eaa881513551d2bc9f6cc3d426264aca97832a5d45d4af1eaae86541b28eaea3d43d51f574335516cdd71465b8ae8b299542419e6a8769e2ce9250cd47c6250d6fd6d1690674cf6254b0baaba5459b4742daa589296d2eaa8b8e019d5b4d532a6489c9b53d55d6fd9f10d1aa236654654b4aea1696559d334574b29754c42d42dccd1da1be6aa1206aaba8f9ead990ecb8788252baabacb9ab14d2c28f821cb30688d351478810e67cb316ee1b563f80d95b469a8aa68a2ac217ea8a3e06aacaa5821243a963a55165db3032dc36acb68b2b2e97852d1d21216d424f1078a9a5752915106c8e9644b71daa2b7e8388e847498b8ec499706a8bd6fccfada16a51429a5150d71c38421ab69451c2df8d0ac20b33854d67cc911d1515142a22d50d15d2a2a2b7e0a2aa2585b732e16d2a2a2b7e4d96e06aa3a1aa8497e0cd4a48694517228a33412a66a3a418688cd1c25980bedb8832c25d54516d49419a6f8559453651d0cd1a28693602d48313268a1a21a21a5a8599566690e5b837e8f8b09694342fc5c9ad2ea1ba3346a8b9645515141aa86945424534364284d3069aeaae8668a117a2ea5c85c8bf3555117c1b23346a8b75342ac5e99757428a4958d35a1be5359119132e2dcc4aeaa89368e9020775145c8971662fc312868d50bf334708be0b6a1a598574b4a1a5b83556d28a4244c484945434ab21cc96ccf7)))))))))))
(vacT 159))))
(vacT 160))))
(vacT 121)))),
(brp 145
(vacF 145)
(brp 133
(vacF 133)
(brp 121
(brp 155
(vacF 155)
(brp 115
(vacF 115)
(brp 160
(brp 175
(vacF 175)
(brp 167
(vacF 167)
(brp 159
(vacF 159)
(brp 151
(up (br 141
(br 163
(k 8 15 0xd9b0e65c7eaca2d20cbb32669691fab29c22a21772bcfd0850af2ee2cc639aa15e2cc6396ab48374bb96a768d51b2ba8fd0615753b47eaa20cb9665a85aa1a1a22d46e8d53f56930c3f4ba8374ab54435ac298732e1ba33d831971fabba9666ada16531c5385eccd16d3545945d5b32f6bb82bcd9977595932cc36431cbd0cb8b3354648c70df15e284649c286ad20a5b065bd6d2a25eccf4241c2a58ed0cf2ee1852cc679694f432233d091e286af615e0e12bcb30b6a1aa58ab5bd5906eb3a5e45c9851f21fa33e6ed6d5a43e46dc3759f5b5610e1b3a5e5510684b4adad98b68c2b3e41830cd09695b40d5615592d2eb92e1ba64cc296902c4a75a59f2ad7b0b4bae06a97552cd15b435e638648dd1561852dae3a96579c20a719d33e68cab5b4fd5dd45)
(k 9 16 0x1ab2ea98b662f617ed586497d6f414ebd8b89ad324beb26c587e82bcfd3241fac59dabb8212262baafa1694c4c959549023ed9b0e3dd750d0aea30eb2a621927081c27bb3e07ead26497d0cf19a76aeea2a9a2ea21a5dc5dced424708bb86387baf618e779920d131ced5156105a5ab384192678a13bc1be1b23344f4d51a2bd9360cd514e13dc16d33ced1c218e62c29c7b936bd833cef5d429c2cce119e3bd4569c434334868c716634417262ced19a77a8a5b5775641fabe8cd1c24242123350d0b2a1a6485d5773b56103b4a742433630d7d17eb6aa21da4345b455aee1361892d46aad233c5a459a1a7bab2b782bc2a56d334708b68579c21866a85dd652a208f1a2c18bab0e67cbbada66a9a077ab234e61ccb9774257501d2cbaee0cf14ecbb1684862da72eeac8639c2b280c319e53b4e1bac3836e7792e63b5a0a72e41851465084396a84851a124e4c68d52445a9861122d4cd33d9709719a68ada768b4817d4e4c3374638d10cba7232e849aa3356d05dcaf21c23cc73850d0c188f31c334374c93dc07c9a2c58345b32fa6858369c33c6b46e8bf0bf34447b06db87b8cf5dd6d036ec190e37e5f4668335ab20d8b31c31c6a8ad16a335773bd450c1b220c75a58b0c397e2ea102274dd17a3647694eb68306a68dd5b416663aee6686c86c8bd5d4b4a62165324e13f54b))
(br 132
(br 168
(k 9 15 0x598a3878af6ce8768f515a0a332597064906638d89b725d8b0b917a2a45d4106c5b2e6485d49eb1615ecd9c325c59415276a8a5face07a9352ea50863b162fd6f28e17e12e2ea515d762c25c4195eb3828a4ec76b824d5c76447056d0c398ec5ade2de59547065c9717e61d8b0c721c15a5b5450d53d4af59cb364c16d62cb8ace1915b4c5ade18b059b2a30c649c2b782b56f316634d54d4171322b38ab0b295e488be88f31cd516d16d20432571364f51650c58d520454ada17e0a92fd4512217e63ade18915a2a58b0e18bf5b4c49872ca5d4514a930d673b507057ace5bc18b3256f17a9a8a398706f8c962d670d6992b680bf16663b16b7a6a2da08f13a63b162da2b42a464aeab3a8a0c711e548bd0b392e0ba92eb397e5caca7682e430c5eb16a598728e0812e25c8bd59c2de2e4d914731659ccf18e2f4a10ad17d2da51419e4b8af2e463b86649ea7585e8f519a354b2823c599aa334284f50f53241d2192d695a27419e5e8f56541aa838568d517a6398762d350c720e0c720e29cad18975c8316561c6246f97b2fced5bc17e28a31c971666a8cd1ab0f118e5e86a9ea335590568a13d4c90d990e0871ad325451e27598b0b93162fc638c91e2c48514478d52fcc39860f128a5689d1aa28a594a9066d451e262ccf0bf19e30cd518c973b5670c5afa5ec20e29d8b2b430e4b8eb2f42eac585caca1723556d18b5bced0a71560bd1463ad8719717d2e2d88eb62c97065d8b5b40768c65c99e32466ade509eaa5b0a1020ad1563ab0a18e3c44b8ab10a5d4bd185167234192c286cd6728ece95a0c970d6d51569)
(br 162
(k 9 15 0xc299236401f4cf3257d0cf1b246b3a1933256d5942de4eab2131324ad18b1663242cdad06cade4785a83246fa6a19e5cda728e5dc2bd7b3259d23462c2d458b3ab6aca13a3255903643259325c29c578df66d6d59cf50599961669a82b2584b396a2c46488d5eccf2da13612e33c8d37c31c658b38c709502e6585472bc8d2cc79324e1434166678cb14e306316678cb25c64851cb90ad2fc7082cccf1c25a8989a1325ad030d355bcbb8539072ee31d8b1a7107362b79472eeb68c997502a58b16a6785b4bd9922c53169c16d6b4b5162839775cd650a39b75b470b5ac198518b20eb98d696d30ab7830ccf18ebd9775841c2588658c718b18b2de9a99e5a829cbbb162ccc956437c16ab099e0c915a6f85a8811922b4cf5b43864b821cad056b864b8cd9932fccf0cf32437c276cd8c32e60ce5f99ebd95211e31c538568b314e649c2b39da33a17ebb82bc8109d1dc1c359c4795ea39660935c4332b390267816f34264c8159dc1193059d9151d072eeb8ada28e5b49b0b395a26c2e2b696633a5b4ab2b2708c58838d392e5985eda12de4780af5cd9351c2dab78be8578b57657341c3065bcc30b32bc31d8b33d651731935bd594d4d5)
(br 165
(k 9 14 0x614bd19abe9de2ee33c5f45c82d4cf1b23358b3bc3245e8cd50d65075a8e306838c582e4df19e758648cf1b2839856b40518970da6a91a614b31852859702d59728e6786a8c599e838668d52dec291eb682d4bd8eb0ef2f6c5835543565750b7b4e06796ab7867b068385a8b7aea3554705397a35462c468a92e45d42d4b91aa67b2e0a396a3342346685099eb790227412e10262cb53bc1665a91a5cb5ab6832d7d19a0e93bc3165b45a99e334a90a750cb90598cf5eca19aab29da0bd0df5f4b9041d7322c2e683afa6a867883b7e1d63257d62c2f66a86f408d2cdbd1b4d55f434ec2825cd533c33d971d65eb5234e67cbd820ed397214720e599aac18684b31ee08d2cc658cf41d6f0578cf35464b161d641c284cf0d92ac5f4b793a0c93acf52ea2b45bcb533c5d4d39be364b96b41aaa3829da736ec58708d561c5f4708d91d6b791e0d91663558b2fa175342364b30599aa8386c8c94c4b90598ba90e5c862c5bcb32d4d533d975b42840cf1aa4398b69c316284cf0a30d567d0765d730a75ec33c41ca11d6b7ab29a8b296d0bea6a0b29922e4df2a45b57725c192334df4c46143845a81aad0a8e3dcc2b861aa37c5386a972cb86a91eb68be85ed97615591873161b33165cb2e1465bccb98b2f62e5850b95dd652cc17a0d4aee4b9aa33464a860c197b51cbb85cb2e6aada32e28429cc916551ce15a50d)
(k 9 14 0x41c5d4322b69932eae19062f65d573023cc73ac5b4cf0b319e5b433d8b5cc17d3548d28ec385eca396633cbd98b172598cf5ccc39920f718609ab2e53b165dcb309a9c216d2d4639aa839560ed26ac58e92fd650c31d633c66841c6796a18e7597350c5f8b99775ed651775d42d4c58b2b521873425dcb33356d3b42d4618a717e2ca654d09852cc2d430a54af61922d466ada67a1ab086497d1772840a133da117e5dccd02f6b9a8e3dc648bf2cc3b46aa0e4d817a31cb520e0c996731cb53ad3d0b3434e10b51920d52ad07076a0e508eb0bf11e1ee37c3846c94e2fcb30c90af18e6aa0e38e434c588698b75c3247a85a9662857317e67b269aab20c598e59d5930634260d4716761459c1be5896751d75051d7b28662cab5946140956cd611672deac8384ab12ea3b4a10228ecb87091e5997a1b20b39b2335612041ee29c63af65b477afa32e33262c78ae61a562431ce95bc0a7166639c2b3ab20d2b0615e2ad890b331ce10ef3340ab6956f2c26c8468ef33d472d468462cbb8d5324384648b51676143065989704ba865eda10469a15b4c92fa6aac232a31c2d4cf192165324df0b31b330665c9b2f618e187081654af1be598bb87559561c9750cd50579560cb992b28639aa599c2a38316b7837c6aa8e0c937d975cc9b0ca99a31c6f8c91772da17325d9531a6aa8632e36aa38a70b330a508c93855943569061d730684c35ed67594bb8ba8bd5b42cc6796d43410d0c71aab2867b56d39770f519e1e2768598cf2fa6a837cb319e86b2eb996756539))))
(br 134
(br 156
(k 8 15 0x17d1fab39aa5841aa4d5830d39ba2e4bb857ad2cba9609d15ec285a45cb2eb6819934212ede98664c674678dd6f4c9b3e5ecaf65c63a6a1ab34437a64d352f66546556965c9b5ccb3ab22da0af5b4b0b060c329c63af62da565770c715e5dc7bae60df19e06e94e4e8cf30c374af5ec19e618af09d15eb69520af374689fab3a8a2c20dd29c67ab2013a5f86a95e15e67b56bdac2bb8514dd0a6af61a25497e024d7b6accb9ba5782e57b0af2a4cf59d3b)
(br 162
(k 9 16 0x324af6f4324578b4a8e24dab01da6192eb08498cf18609d30ced59cbb85dc61b0a15e375652d2a38c60c92bc535cf0af19e19a3c86691ed590219614e3dc29c7bade12e2ad4776451c7b8ed064a8e3dcdf6b414e5a577199199594b4a8e0b329a589693dcd126c29a59da92d25c453992578b90b495e6f85c9650cf584ed0b395e3dcb484c969152318c93742a4bb8d482fc9b5a42e44db323c86acd0977584a693a16529ab99ee6891a0a96a4bc8689721922ce68854979054a4a5c93ade8648234d11ba325b70c90b919268b427b8a385a9921526e95eb682e4cf0594b91e45798e326356374c986e864b7e57ae60c967c6e8cb19e19eb9ac2a38186bd9736145ecdd0579bab283245c9da3756d52c2fc648578578b95cc5f99e0c66eade9a859c4e84c82155959ccb14716708551c63334af02964493a264c329c15927442b3268847c22c4e94eac819531c791a24e86f8538b31a263b320cd13a214cb1722246e95ea3956011a28cdd29c6394d274d105bca32cc11217359d4d27413129c5cace2e6bb86454b06ccb36657351c8d2bc2a42c23a853ace4a8cd029d675349893a638f2649c22da2f218e14e25cc3325670708dd5b41c2bc8538b697109762cc311664ace2ce147324a75a5bd097059cdd3246697e1865a4274274a7384c76ac2e6638c30992f20cd6842fc53992b4ace0b4992708325772d26885f9bab2b320448a329c0e628c3d83690625ca717b0a760cc9a8e2ceb7ad2648165225770b393aa6851d731471ab33a53ace1ad59d6f5a4c938459cbb8c32d23341735957705a59333ab9a8e18b2f6594d594e60c0a3235692caa38519695bd67324dd2bcfd)
(k 9 18 0x7baf65bcdd4d559032ebeaee2f2b693106a96550c31cbb9c2acb1a05c85ca8619270aeeb28598dd0bbb0a70ab214298b326680752a4d11aa37422cc91873356d031d77594a69c24c4fd0b50b51aa62d870bf0b53745e8648a39fa244d52bc0bf34415ea3b2e548a58ab2e616a2ac8128e2ca33667833c830932de51c6795e6a8d166439667c533dc0b3376caa8ec3a861660dd51caf17e7e865cbb95e2e67b85f587074ce3b3661c5597367cf75841870e3ac2b78b9654b50c3b5a65d8517330e2ac7e8338af1ee4d9aaa3ada6684483f4dd156578c394e15e31d651870d52bd6d1ab066b16c28c3866aeeb299270832470b0a2f66dcbbaca0df1c219e19a7090ac28708f10708dd3f478b2a4a86e8e119d1722b442952b2a8e9882bc37c2cc678aa1c45999e31c658c91be3a49286e8cf1beca8bb8cd99932a2fa655ab59cc68bd91e0b31c597354af50c1aa6f83c99230c17751cd50971aa6483dca39aa09765cc937caf26cb51c207baf64d8b99670d566431dab0d50b3b2e19f32e6657b2e6a38508c96ad852bce11773426342e6cb8ccaeeb28b299d49432e62d730c719e2bc5597359d9550ccd56569)))
(br 143
(br 162
(br 179
(k 9 14 0x3b46c84e4b51723242d240985326668dd16f3266a95e1936a4b893a1a22e4668ab0d519a5f86f81bc571c5292cc6492e166679aa15a3246f81044a92e2acd53d4272318c9374af06697e33c15a2e49717e75819a3397e17d3d4324588ad1727692ecc80de2b8126c2b3a172be92e166679aa578f217e324dd1da5f4a38c92bcd519ac283446cb7a33ad5b2258433abe82ccd51ba3b5856649d5ec30c5f8c91ba09713a2bdc373c33c2fc5599a375750cb3163246882fdab0be97e2acb92de6685dccd06789d25c6f85d44e98b25c5697e759dabd95232a664bc864b0a31661464c838d58c911ac295ece96d0af1711a264a9a15e0af19e568b91522ccc9156192036992c28a930c68862cbdad22f2a6993204bf3342bc3459b1561713640cdb22b69722f6599aa3666485e54d344973d4204c88a930a19e32c09913a4bb8661840835585564bf18c648bd82cc5f8a75edb30538ab62cbdab219127462ca9324d1375510354af20c2bc6fae629c0ce99970caf5cc2bc539066e832ae79b760c332694ce9772bd7b2ac2d46686f4cc9ab5ccd519a30a654c32bc538539a26eab214e1865a8cb3b4264c58b514d19a10a15a2cc4499a948a68cd13a3c95e15e2acdf324e1)
(k 8 14 0x1867699e3746646e8c98d119e30d7559411676ac22b26ac2bccd3263567796d5dc1564e85a9da2fa2ea274ed5b46ac37430cb5594d386a8cf0d519e3755967d3541c6cc1665a4cd26c35a64ada0cd2ac6e82bc5999a649c27b86185f8d137431a3b5a50b094ebd96d5dc64c3b56d2fa0dd2fa618be9963265f4d54d462c18662cab0c5ab2186be9bae181a32bd7d2da6a86898b374bf545070b698519f2ee26cb33341352a257a0e6a8c28b30af2e6318d1374f75bc15666825daf0d08cf2d2b682b4eb19e9a8ef70d6106fcd18dd2bc19ab4b3e558544b4adae1af619a6acc985d5b73bcbd96d5dc2bc30c7796d15e679770325350cd38454b26e79772bc19e3749915e5dc1cf2bcd519e37468a0ecc8778a91ba39e345791930976bd995d5650d58dd3842ea679deac8708bd99a5b5695cd47))
(k 8 13 0x28e2a451ce10ac9772bc2e6c59773354305586357d3422fabab0e18b3257316d59ccd5345b433a48862caf19a42ab2051ab25782de618cb96f2bd59244d518b1aa06cb86d986a87083acbf334364d56cd8b59d4d0618bd0c29ba0bf0af17ec59ba839d60a709d644dd5656f4d40578c970d6d61c0d52bc7582bcd525c55b860eb5b58751c70c5f5870b31ba324a7030d59192192b686aafae18beb0e83ade0cdaea614a6b2a0d9b2e5ecac8b92bc2cdb3186e19aa0af14e64adeb682f46695e30c3545c8ab14e64870ccdadaacb16b39eaa882f461ada3845b420e70a6ab0870819e6a8bd0bd67cbd95e09d354c33759734e9a820e5dc9d30c16a679072ee5c9da1721c3664cf85b4f925d9706796d67cbaa0e5dcf556417b545590c31c2a680d123ceb172548594b5384ed1931b22f42f6ac9c20598c33545b4b96cc5581aac28b95b559544f559d39))
(br 146
(br 162
(k 9 16 0x1eeb48665a71995dd610689861d6334bf09714e17e33b3230da112e324684f917d33acc84ec534c3344a71910a7664df27417e1e4c906494e6f8cd0b78ae0b925c569266a95eb38c5973029c972ded386889d19a7b8c8aeeac8d3868aee0cfa9abc9eeb093605e4b9a526acb798e5dd690d58a769c5bc768d131c34476aeeb08538639261d237c274ba9993457d0bf2521866899214e3223225f5c92f24e8c58c366433461aea76ace548db8684d15dc0bbb7a3dd9f39ec19bf31ab98d98ed2ee14e3dcc58334b3316bb8d39771ee46b421ee0c5b7ad39772a5832f2a581b2d0868992c582a4768c92ea3dcd111e599791a11920d96845dcc962d615bc6447c833c658d53e4685291923425bde12bc3226949d02bcc90cf2d476916275bd0bcb6617e76aea54aceb68bb81922ac5649731c83b1660c30c66866866ad23c96d5dd4b0790c333e71d750615ab565a705a98683862c63b5673d775ccef1771d604b986d58db983064b16bbaeab481d65497e2c40812cc09d204a725cc33641b2558ed15e6682cd75076aea132beb321862f63781ab2ea539863ad7b11240ad2688ba8538bf25c5d4b315e33209715e51b060af73cbaade0972b4171274ba8d65fb5675815e2fceb6acba82a4bf15a29c6cb320bf6acccae217e31c2eabd98668ad264ace7e81665599a1d70668ad3acbf336639920c333c3accd8b330a2fcc70599792fd073b429c618a90cd183354bf057b2666c31d7b0ad14e0af1726a8d12fdb324c61466ab230a0679d65682b44e8b9152c299909d15a2a59130cbf0c28cf2e41a25486797219e569d60a9316678e1b066192e76828c568a71c41022a4bf1832bc5382b8a770c15a38b5a3c82b47910a19d5a48d13a09715a75952688538b88d15a42bc344b88992fceb3f4c959d51)
(br 165
(k 9 14 0x57865cc362c7b9990bd95e6647b97568450ccb868468a86cc86786718ec59262ea15e31d8b2de33acc992b486c8bf0af4a46a8b319e2e4771870f23f46798e648678b31792fced5945bc2ea544b30d933da7023d6f31db70c58c196f5d4d15dc5dc29cb902e58b2de64857afab486c8548d92845d4be96a67b2e30665c65d771771b219e63b421a13441aa508ab3649305c942067b1650af27686a9611971fa4387e98e6499ab6817533da725c5447e8bd5a4b0b8e6bc5a45c8cf0a8ad25bccd23cc70a90b79653255141c0cf2dea185790762d690192ba99e2bd430d798b31cfd595770c72ee61c15162cc70d907e98e2bc9361dbf023cc72eec599e08f1728386cb5a0ed192ba9513447eb060e08f92f25fb0e0a913a689691693f42ea2bc8130e4798e1752d2688d9051b5a274152599a264a0eb7ada7581de66833a5a8d950d750ba9a27e850c324ef3345dc364ef5d43565d5773f58b594172365351da20e614c90c49da20e64adea886cc76aea1a930a5c8d99b21462bc668d9325510c905e4c1b82c596f2fabb9fab69ea1772de7b8bbb56083ae6cb8bb815ecbaeea199acc85c82e4f930a6f8eb1de0c22e662d430cf3bccd061ade3ac65d7b31631632eb6aee6caea05c92e324bd0324af2f4778618b92deb696a0bba86cc865c8708f1de63b165bccd5a432ec28eb1ab0cd5a48385ed8569c70c1725e8cd5a42750765d8b05c8af41c69c5e9073ad6f54559)
(k 9 14 0x6496f0b536e5dd3b0325b72de639d6057ace126c38f70af35632417e4985499294aee6686686c9925f4344244d518b30e3445f99a78a761e218e126c399a2f4eb5342cebd859d890685672fc19a6f5676642ce6a95e2f27baf69d82b45eade306b3819224cad0c917e668bd0cd235675eceb1870c38af3256f067d732bcba9871875bd8b5b5610bd8ef32ecc82e4f75b42e6da98b156324bd02e59730abd96f0af59c65c538cbace31cb78579ee5e8cb8cbae61ee29d6f065d7d2bd674f46dcb38c596765c36e65cf75bd6d2d40ef5cc32eb98b51922ac65d7750c2acb9acecc85cc8718e2acb3b160cb9ee5b49b5bccd564066b2eacad23ac5b4316b496d3ad8702f4c9192285d7624b299b31c3b4c3a0e15a2f59501d6478c32a4bc97e16930a6385a46ca0e6182a44e98e35a839d664ada10762c6c8ca94218962c619da0af64c75842a0e61431c578eb19733c83b16649ea15e3ac3ac62c75b86418b48eb66c2d229c6790770c31c53b3664809d3b44c8bd3acb498e17968d072fc0a72f466ad21aa83956acade15e31c2a4579e224c14263824c5e98e2bc830ad2a47e89d6f409320cc719e668b93240b931c6f90661c1a254831c4eb7a64869cd6aca624b925ced62c2bcd986c8b9031ceb3f4c904b972324ed62cf518b3262e4b48bf1b30c762c9302e5b92a4186d3af2768578c998569c0c31b283b0665c64cc2b4e66d6f0a90cb9a560d690d3b266f4b48cf7258b3256d0b313219a518a713a2d241c3341924eb12418335691b21da2f58966ca10ed17a0bd1da319720b9166c58bd15e6a82bc710d91d63193a4b82f4af1a22f65a4c319a558428ed0758c64e8bd8cf16f30ccd2fd5959d51)))
(k 6 10 0x3067096a1225d44e9a233c5bca39733540cf2a5673b56d19d2da2dab4823cc33b4e151459c3454d1751675345d5613b539)))))))
(vacT 151)))))
(vacT 160))))
(vacT 121)))),
(brp 145
(vacF 145)
(brp 133
(vacF 133)
(brp 121
(vacF 121)
(brp 115
(vacF 115)
(brp 157
(brp 103
(brp 135
(up (br 171
(br 158
(br 183
(br 114
(k 8 11 0x302302cc8f90b0b1e57cbea521812a24c85956935434a4d4c494e3452937c2d26056525263cac80af94a598ee6a8674a716531229cb32be949be13533ac095119d0f12cc50ab276b7e17d3549a9890b29892fa5383c86f16a59a5217b312e1b1657cf91295f457c2b45f9aa2ca57cbea523c53530c5945f4938b73545f52934415a5097d1b96043c5611812fa949dad88344cbab204c9a62dd59312948af9592ca584ed0c599d62416a94aca312d795f4d55d)
(k 9 14 0x58b123b449d9514306f8d563dcd06ab1e3d48370c1b2e69696ec644c096915d0d9585950ae962605890548d92d24a5d75958b1111aa222548758ae9da5b854a4ecd817cd50d96540d522c599220ce264c30c3364fb09901663c997564c4aba6a9ea0d5564949810b2b16284ae8509aa2b457499514ed02e4876046a85646aaba604790599aa17b2be5f4b28ee66a526f9a61aa2222b465cd53ec9a8594cd1a21352d4669720ee5297d1a22ddaf08b0a51dc1dcb75fcd537c364364b50af8832c4b099a1432be5a9167586c8ae8cd16a5b8a305ab12264b90644cd91633468b1a15d334b1354f515f2ca66c26ac595f32e15a30d812d41462d5b91aa122b0a4218b564b08a3334ed076a5e0a319a598be9862c45d8b518f15d66c892d26a9e2cc85f8a30ee2ca53862ca730c4d44d4a11a20a11dcd50c497d634b937c294889590458ee29caf9be10a15a9a9dadf82dcf51e21ea26a789863122fa624c096526463c5bb1657cdf03e8a114e619dad8822c419aa3c4fb30466c5e83c4a9182618d51592224d467435e618ad644c29da2224d421ad298519d4d4ed604564af8dc9593b4a518f1b93b4322538ceafeac9a2df87a8c49ba1ba5f4bd05c90a7c9350cda1a3364086099d2c2604cd98676b9a0e1b2e0c89f2e197b29db70c8a6a6e58b0eb0b917a344344dd6d5891351da3446eafa3167dccbabe0eb0d53b5b90d51da5f4889bacdb620a92b2408d91593543e43742cc989211eadb8568dd7559b0ea9356bce38fd81aa5b9a2f9b6ec5831e7c9ba0a32b4ed1ea3c4484c78519591e24a9aae1b220ed15ade91511510a5c81ecdd1066a8f15ec302294bf0ad166cb8444dd1722f4a718137c9f65551))
(br 43
(br 105
(k 6 13 0xb90509ca0cd122538a13b47a8b92dc1da375611728882fc9f17f17e4c815d6147717e3c92908b13e2d461ab2644948dcb32b6b2e5fca135416e13e2e5931dc3025c8c3142bf80853345a9424c52929cdf)
(k 9 16 0x19b2feb085146c8d55fd6517f01226eab28a8d93540ed2a561514345295b418f14a2dd8b35494ad217e1e218132e788eb14eca84c8d516e7d83c5973448317f0fb2dc1431a2ebb2663cd98a29296fccb94e3d81bee9a0e0a29622e4df12128a76afe0b937c2d46a8ee1432e450a0e252434a768c28a768d91aacb91607697d2a50717d4445fccb8bf354c358c2f653819a3b4a96ecd998f37e65cb529c29cb71ec3ec3c4d10eb1aa3d47896a418252294a941ccb866a2212e6a986028cb099a7694e1b21867883025098676a0e19a354788618b693528ced2fc29c334fb0fb20c61876946cb8ce0fb5848687d87a94619a5f5113ac13514a889726f8b683783891130c5b4b2946c599d1f60a5172574b7434ed076a6a3347a9e20a11b962c14676b0a2b2bd97d65c2ec5c86194283850c9a9462dd7f05a95d2fa9a97e6a8f232e15d2ecd50b909117f484d51526f85c86a816ac598f5b56151414e224b716a30d210508fb2445b4c096aae9da16a1722345a8b7354869b245b3219719d68cc31be18b30c6f8284c31ea2941e26187d96e6a8bd225e90a91a218b5b4c499b0a505f946688d1976b49aa068b1e7c8ed2b2a2b7a1da2625c830c4c9daa289a8619da7882b2cc98662c5fd9d1691762f5431f617e3ecb73559107698b2625c817e7697637cd506a897152618d13c57b028cc2b3610a6a9da86aa20b0a6a14e948948509aaae84c8244b74a42fcd5344830b532e12921a4c8df29c1423b86887925233465d5d29cb71ec1a22d21292c2364795948694e5b8418a705b94329c4a8dd1422be449be3025a55d2c417f31e364b094e5b90706243bada5fca1354b522c4d42da768a72fc58450d6916916d26a29cbf225bd2fa1895b4b08a19975f4b51351975743169a8d61aaa184d4a74c56517d17d174b0a1a51825468afe2fccb8a730ce5))
(br 225
(k 9 19 0xed34cc49593161512867691166c24e6246254341c1cae89896bd8f159312374358fb0e54341a67681af2b535395290ed4358159412e688b29da0568d60a64b9da60825c5645c8ee76aa21ba354354f5068982544f10b50d10d55749714e7290616a16a5c8f50df1da6686701dc9714e6f8f10971762b4ed30421a584789daa881dc911ea65c4a4a73947b0909da3d41aa839be20e354f10584ed3346c8ce06b0be4f89714e6083f89714e7281723393e1fc4b8a719b312b0aa26180834a4a775c106ae8ed1865f9a6bd8bd86a8a7674698344d550c3945c8d09a6c58b28dc961394644a19af21aa88604a8ac2375cd3b40cd28a6f8f12c49a830c6a9da14e6f9a626a0b92d4668f1584c12a21813125485ec9a8b1674c58cd186949cad8826429cdf484a28d7b323c43b4644bd9e2a8b2a1ba354668b5199594fb5f41be63cd528a1aa3c52902e59968426a76a523541971ed8531eaf8564c798278ba60a51a137a508ba14ebd8304f50c13c46f93e0d51f24386c4f96f44a41bad09351be654f927c34ae299b3423e494959225e70df14e06a90e4bc6f8b917c21d0717e458ae906d98418d51ca518a516a1be5c8d889a8a3354c49422c22ba654c4a6a568be08126a294e531e08b146f199b030da119dcf056986c79da3c4bf1a33722b26556131e624a70888d574408922c518b21ca2d46aac2cda0e26acbb321f237cd186ab2ab2b1607c9da1dab09021f23b4b90ed3c40d61da37c5f71c624bd8ee0a522c22c4f9722a256a0e6aa8607cb166f8f10c11e294a620ad01865691162cc7952768d9204116c58528a115a419aa0a1354f13ed6d)
(br 197
(k 9 18 0xa28d51822d27898617d65c445813345a43546f9691b2cc8c129406f8fb5a4d56247681beb4921354a2aca21a0cdac2769892e44d4f16041af2ca5fc6b16d34210eb297e769762be6243547c91120c594c4836ac49aab4b5e5fc1022ca7692e11620cb701cac49aab496506b31e5956d21cbf072ac22d25c90d29cd10c11160c15843366e5813226656d3b43b4668b5169304f106957f58469416ed296ab282ca5bb1257d693952968c4d48881a5594b72be72a522a25941ba395614d4af86a8c10a314a838a7222b69861655a4bd87c9293123e5a11aa625692f6e397f08114a2ca4a4b72fc3e4b292929c889a20f907a8b566469ab25c85987108b1462cc2cca52345b8d33542946646896a0609162cd5f1a62dcd50d30624872dca73952937c344528408cb9aa3c56d0d316e295690f1604fb02e59b2b22b2b2ac20d519a3e45c85a986b08c09595957f151302be8acaf61e21aa2e4f90f156428a2e8305612d5295b4ed7341aabf8788bf9a24a57d1a12be31e57c57cd115f33694afe12963d81054b523345c830ce54a57d5840de9da4459b0b09da15a344f9684812fa061b32769e26243426e4ed2221a6304f92e41a2dc822c439a2cd8c4abe5f4d55b45f41bd63c394b73441cae9afa6a8394811727c863cd50449be30ce54a5696c4312bf85b4419aa444568b705aada5ecb2b2e1aa2b476a526982d486ac2624625652f61ea37c2ec689292d47897b2cab6b322c23c42feb0898adac89bd0f51da1be25c419aa3c57b545951892ca604b48768b116a9485a4a710d172c08d50ed16e5d99706a8c33b52934c16537d811e222234a68488986354c485145c8b50d1354ed1e23d59b5b41292dc17e58ab26aad2cc8c09590f14d4c48cb989159344d50625af34abd8354d305f8a7594b75a5293955d)
(k 9 13 0xd0853b0217220eb6abe2222dcbe84985088b14e7d8949951e298adacb8728d105cba21a2688bf35494b3a624625431f6be813129cdf1da948c308b1da5c85189a98278b021e2514d99990cc9b329c83a863ec4a5315b58f03383ca0e358d30618d34a4a70948d5654ae8538b73448303b4c116e758d50508be2fc539860b53ac788d79da5c926bd8b68684af989078a52988c49f65f56d65c332d7866494b12b48619890869aa6255115b1d3625995f4304514ad16e13130c50ccc9da3447d8ba1b3332768d1224354619891f64c4b55b58f0568df6bc6dcd194e0ee1bc5f9a61612fa539860d31351aa608cbaa2768a886a89516a609e2186252d2853a9a729260a765431272aba17e29cd79a241af633230ab29891991f6be87d82e5994c56d0ac97d66420cd509943430cf15ec21ab297d28c2b2768b117f13514250ced2e420d0d0508a330c2c428cc34d45ed2f3c5810beb1e0b2b46a190d5fc2e42650d0c332a78af63666bc2d45c84c94e2fa83b36366c7bde10d30ab28988fb5b4be8498be94ebdb2e0839da5c841a1a0c118676828cc32fa9a9e2c08f23b4be96924ec78b72f63125b422c51b365ecbf03545c96e5ec8365cbf863ca28b950c3ad0d29cd185c3b)))))
(br 144
(br 118
(k 9 17 0x2ec2ca868b2a8a538544a30a122c21ab294e2f84c85098b12c354930991823548b1765f82b4a18a11e4354c106f0c11975450d0d550ca30264651aada84c8d525c5f46290245812716e4cb22b296d18235e5b5515bc2a28694302650d544a309c91a3025f4c2a5e18ab28628a13548b15c4e41aab282b4a30b294662a8a1774e56d6645945b5292b22ca6a9821b92a46a825d855655162ca51652ba5843145f52f2642b4695e44485aab23e40be5087716e1425a833235aca0a722d39314570a705d8de5682f26646b59422c35a72628c596608d2cca3205450bb9a60c1294284568b32d469434a6548d4e45a98ab6862cb305191a15a1acb5315454a478818abc9772f60c5594aea4e50daf18b0bb18a2bafe06b2b42d45b8ad284272458933147705195a045aba508ad2d415a388d32ec5f354910b70b71aada85396507b1aa2cdb558c5842dd291021666a9a6304cd02b453b1615aa1866c4b96a2dc569420bc9712d45391628cc5166a2850cbb0529162ec7716518a2b450cc59792b25d8d610e5bcb3354f505399728c14e5199705399762c6295a32e5456f0ad1763156120415a08d4e4c518215a2c22b5bd1825dcb55b43142ee5f8a75b4cba8a948f10938d665c284bc8468a157c10e509a62f8bd8b2a4e544bf354c3)
(k 8 13 0x2da5c9610a89ba2d6664204598c334ca89bea281592e56d2ca7a90d29a1152da3258b29c61b0a645452c2a890d3741baa888a972584192629991592fa346374a508d1ba30c628ad5ad51514df10d28a534f14bc19906f2da6998a6fa520c553416a488cb986a28254c35946bc22c1a24892ebf814a575431a6438be2cc304314508629432945f4b922c0c52444b16e2fa5acbf916698b31dcdf0a2ac6788668dd03c9865ac68aa22d62f2be8ac9890a11762b4599ba5dcd35741ba574c88b9132b88b58cc8d35dc27cb15f46745897d0d1374aeab2a282dc9531611615d22c688a520cc50a32b22945885295a3445acc51ac1162c58b2cd653d4d5))
(br 151
(br 162
(k 9 16 0x1aa3245484a5792ca19a62d7718b585990a74fc284599af58c3b43b5991e23741a11a12cadc9dabc866ae29f8c09ca0ad30a056af29f90a768949591595ac2cd65394b765c61468d791a12fac5868cd7af2585631c70f11da2947597e29d3f0ed1aa1a15e53f1cacb8395650f51d61a31162bac6bcb66628674a11ba5e476829ca30a32a4664bb4342f2614539162e25e4a69060b91ec5b85c8992ec5185b84c9795ac6890629d0d05c83c96e2d48b14e7db6a199346b283ed712dec88c698b0c533229da5584254628538a33b4a68314ed22c254628cd15286af2408538b71462ec21a5e5992c64195a0be1ca539867086d59b2de36e71d8b1852fa3aa949a30d08c568d7965c6145c59712966c5acb8b265f43465f9c75dc3d46696115ad08bb856b42594cb8648584a31aa2cc569da1da6fb72c5b321da5e415a508b33b4bcb425c59718b5dc1da5f8a75ac314598a915a768b571c19a768eb2fc64cc594e3423b46a8ad2cacbb4a1ba3545e4e10fb2f256b229f82fc6fcc88aed1ac63020a91f2535816e4be9cab68bc8d114a2e2644b2831459aca1aa2b4c88e15e5b305f5af5945f56d70d970ed18a31ab897d19d1911c27d8b318d2e227cc52fab6b363721f25f5970a907ab2e6bc9f19735e2b4e15e56b1f70e199b21432ae19cb2d66eb2eb782e56b1921cd5bcb68394e15aced1910bc9996f4ed1f2ca8dc98d5f4674324d2ad65f41aac68ed5e5590df1c22a4372549b32fa325bd0a732e32465c53b4ae58b597d6bd6562d51)
(k 9 16 0x384b597b040b7a2e4709da1c216a2ee634304b52e42b4598f928c8162c5991a1f2629aa0a717e2d58b2f637d8b1662dcbc8488a5314d5594789da30a5dc56470b3231608531a468b76542842f46191a2dc59ab26a84698d17731ad2862ca3375651e27a8b69792f615916ec299170c336a89795f42f664d793c54d4e416aca83c8a537c1a5375510b597e29ccb96d395651e22e53118d1a35840b3665b5053b32618c53343146746545ab720b5314598bf6953f0cab162cc57c2fc53b162ccb508d355994e41ac2d4a10f91a26298216a0cd29da51660b729cd78d78a768c1b9664d2b2e1a5312b799729d6b0c69692b4c499d6558b0de9af62cbd82fc5396ed1ac2b2a5216d17a988c586356932e1c25ed6d4c4e516d15a1595b45e90a054b2ac597d17d5b4c89baa88b686c8b19be3855918b4e4316b697d544b90b31865e4316166bd82ccdf5b48d0599be5b820ca13855903145b9166f8e14e420c359910b691a142709a310c5ecc28628a13842e4518b337c850c3166384dd544d54542dcb58264a704c8ee32253ad6708728ed1151ca708f1534b0812eb698234a15a18b594b694eb59c202fda55accaaca584e54a41892da14e52b2a14e31432e5bab25b56b394788b59631a52f2cc8265b918b6443245c8c55e51505b9162ecd905b4a718a2b5b9394e14c43742dabb97d0548c52d4beb1a3321ba19728c458aeb68b59591996558b294ed15f0a3314f14e50d))
(br 172
(br 183
(k 9 15 0xd315d284358b51860b519a698b68ed544b90e506eaca575310e52a28a819a509c25454516d17f4c4332574792cd35204334336ae8c33b42cce54a43949a9151ea0ed146cb8145674b15742c2575453b4a71452fd9b0ed04c9b774c4d43b43d53534c3b46caa2252c699d21ab58d29c3574e562ca70c599b1b2e68a8b2abf8e18b365d650434ae94e518544f51ca9ab125b8654e5030ccd98962ce518b3755d17f0e15445ec709ca2e51544432ee182dcbf0bf66cbf8dd95d65dcd0cbb365adb704a4b4b1a668d28c9b3a4a55d1b21931dc5f97f32ea29a60c597f514514f10df454dd0644dd33aa28dea1a1be8a90a2fe65d355442babc85f0d62fe31a6f4bf8b117a45820d972fe5b94217b6543b97917b16ebf9972cc09122c04b21cb4ad65b97b62cbf3940dc95f3950d2ba948e696d33a39ade95d18b1ca2da78b269ab326a837c7a8ed5941aa1895e4e5464949315b4674b6832e539862fced05f8c694e65d8b0bf32ec8ad69a8bc8c68c326a5084696d19a5f4b9454c1)
(br 225
(br 203
(k 8 11 0x2f64697d0d35949918215d2c428a58b42132304bb12e22cd5594be96d30a618a290d2c5b95e4a290d2ec459aa33278aba22db52dc6aa1a62c619da30221a355712fa7d8595b91b921458af2388c596d2f25f417d20d4320e2dd451e23165e4d53d422c698699991ca5881a6869f66546655d5c46558f5f4dcc0e6a85a8e530ced7447c9a137a655cf3720d530c649bacd8dc8538832146e99ab688695d0d56e422a574d52143d4b15e5bb1451453444a8788a62f25f45745756d0d52522157928430c86830d513b422d5d3741865747d21a688be0a15b47a8a28789eabc8588e50d51e26e86a9892fa7aaba28a594ae8574d50913957917d3d4d120c3b46687096231e324dd21a21a3b4b28595793952929ca3)
(br 189
(k 7 11 0x6a8f52ca29a5ac6883b8bf3b4c116b1a212e76aa221a2da334f50f10f51e2bc8d1304322b58868f15e4434d1544252584a70a72ba162bc92e729066a8b52fa3347690d0788ed1dce38454b929cc10bc8d13543850d09f3c55103b9223d4bc88694e2c25b9ca3d85b48a935304a88729515e43c494a6217932ac78304a775d8b30c1dc38e12a2c4bb1dc4344352929dd70419ca264768c32fcd3)
(k 9 18 0xae99937e05f8dd3551562450cb0b021621ca0c31f6e38a717ea89ba2cab0afa151354a285c8d538e2c2d09f64c414622cd516e2a2afa1ac284546846ccd533618228c14a2e422cd51820dd79ca366c3546fb66438beb6b8e02dc8b146cdada2ba2f21ca3b48734c5acbeb66eb83ecb7022ced1f65b8961ac2f82da574d51ba3b4710b7097355791462b87d8b09651c4594b690d0d35757919dcf2fc19c3048b0429892c23125891628cb708694528c5e4575e722d4307a8ce1793946e8f51f2418ed21a3956d3025f4ae9792d62faeb84a4df16e214b590e2986e8f50f9514869166994e09f3122984d41da3359921d5f30c252b69512f25185ada10ed1c2948b59955445b4be95d5e48b41d8b0be9714a4654b8b4200fb21cd33665f8d994ec5aca1ea675a11151e23666944356524e3e4850694ed51486ac22ba1caa2962bcbae093beeb28c596d5adb70bc971332838bc94e19d5b453486869493b72428b15e4c2bee01aa7690d29aea9856e434cb15e42ec3c4bf14eb6ba6dfb2609920c5d8a31f60b698535478aa233a0c35b5311f6455a116d5e5bb0d0ada342bcba60d08d33eccaada0a28dd695e75acbcb16076ada1c25f5152e4316b59432c219a3b461af2a2825d9b0bc98b28ce14343169c83b579316a2834d391ca86a52538454d528a1da1da2da78a6a316584cea8a5f59916d0ed2d69a9153042f2458bcb7a2245f4e13941792ed4506a94a29d6d2fa17e1ec262b58ed2ec51bd616b6741862e44fada5f5952f2dd8ca97962d5141d8f)))
(br 43
(br 203
(k 8 13 0x6a87d96e2ec618a706e4d5634deaf21796e5931650e58394996d4deb1a4d5d1336ed85388b17625288841993355bf0538ed916a1845a0e11533258cb94442c6458c30ee25cd50cc6e4cd87a8cd66434d7d0618b51629a9e216a142ae85e4a716e728788e54d5290a71160ed32acd96e8682dc7712e0ee25c618f605f284bc8be1dcae96a2dc654b69852fa574b90ae9151ca3b9621b25f49522c2f24a88a8dd26adc8575712d65b4bcb220e522c7dafa419aadd8989cb04e45a9aa50b4a0d56649497d21add83b472a52514be853a1acd8395790ed091694c894214e86b260ed16ae59990689955457117d5741daa88a28f13957950ca3)
(br 191
(k 8 14 0x2e4344d51b3336a292912919b50c354cd8a34344a4342b68a8a6a5946cd4562c3363454550c146354a5435cd3b42d5a964db5336544d097229c1aa3b5cd2dc4446a98614229cd30514df29acd82e5511996342e5a16ec8b3ec352c58da886b72352675d764c31a5f5a9322685bb366bc82725ed6d21a0dd6d4c5a2a6a84a4d52c2435650d31b31b31a63d4bb0e5a86689aabe9890eb8a8af6db8545bd3024d5bb0538f634db364458c3d58b36e6cd5f06faca1da534515cf17b3755117b4a59b6544d4768cd0a18b19f6458bf0768ee1acbb08b14668828d8d664d514d0768b52ec51a6a7882d48b1a22ec5f99318607299929d431423ed9b2c6a282c64594a176708234a89da384a303588b294384bb3550d1b30ed14516a70b320a71166f8f158c2f64d4a717e434e54a5bf)
(k 9 14 0x12a6a8b70142db9aa5bb2605a4b134d937dc1426982d4fb1850b95b55d1294c48b14521a1626e8f51852c26048692909490e5a86f95d2c23b4b922df766c7703c58f6ecb59931a23747696b63cc998b17b3161a65ed61265391294445ac58c2ed511c431618b28d79142728fb4641da5d867486b1e64cc59464684c8a113e699aa1da0e563cc998b28c344832dcbf03b5356fc28ce50c317a284c31461b2458ed664131142459622fce566cb196b05db9e1a93227883556d19a3b5991cadfaf6185514949d305b4f12c29a8bea8a4a59d0519622ec514bd868adadf88a9452facaa862529883b4284d55442fce55e58f06f8f2334438a30f50593b4bb058545272768f51b245861873cc31b339e5d9aa1b322c6c87a9765caa206b2c45f9cac5a0e1651a534ca1819d6656522c41b665ed8b033abe97951486834d8b2f2435295942e4a29f2c986eae25f4c5a8a31686961072a862f6869a20b8a8a4348b294316434d32325ecb0a52cd89899d1511a6c5812e86b3664c34c5b8c362ced0b2b1627e10d34d2966c62c9c94d5ed95030db934ac5ad6db83d45445aa6a454b90b59f20a15c59b5140973b59b43416a6f8e51da1dacda52c782d49c9da3d4668c28699436e4c883d674ca1614bc99163c30a50d7166d450e51da46470876b2213916a76ada948428e50588c9b222da49d9b3ac668e128d0d6fca7)))
(br 197
(k 9 15 0x16d65c1aab6aa211118261866d3f1a265cd51f2c68ebaca0afa0e165312db8435b72d26994e73df304185f21a51865db96dc2ca538594bf14e69baec98264bf0b928a434a708717e5d86650706aacab48bf0b290e2fda522c3ae5383556528a5b4913947c97e418ccb2ed9ad61723542fcf115114e7c99708a97211634ccc9aa4a42d65f4d32a2a29be1021be4d4b91e243411620c4fc87634b2997354fb0d298528a4b8b685f92e468435455940a3166c690e10e22db51991ac2fcbd99725cd513504ba726a85ada5514f916d2f64d45384e56d16b32e9ab322f64e44d4f12ca5155104394229cd330ced7345949a96d19a07cada9c94526a768594ed1e28683556d2be624cba7e32e5ec22a6a83b2c699d2dd29594354c4a1a728b284e59b2e4c489a9e217a2ec0d15b4ce8bd1da4296e22a1f2454c2a72469aaa88bf88332e1ca3b4bf0694c797eb5876a5265c6705d92921a2f8768b28a121a7297e43830d4532e19a5c90d033565186434e51da9494e69b2a1da4346a8768f516a5946f15f1cf354d99d1336594cbb1a10d1ea538d517e65cb110732e694c8a6a0439cf3b46e97e3421a53365f4ed1be2fd2971c1c23b5290b921a1da94bae604a70cdb76cb9a60d9ada2dccd97e29cc49974fc2524459b19b2fae898902d2694a732e5ba52435650b497b4a473d650c31c25f58d1bb166cb9aa72aba181684d49970344d51a91a265dd16357d0ae98d326d983e51528ad0b2228a1b312a5fd8d354354b69850c698521a6aa2ae885159339e21ac0acadc83663844a9aa3e46e56575c2ca27c4b86a96e5f87c8d50f527cb28e141dcf06a92a28d9769579)
(k 9 15 0x4546e8ed1a64c8b09821f612c359aa2d613e28c4a9b35e45149a9150c35b4514729155e4a119cbf1430bc96b2faa290208a982b69792e44d4bc96d0ed1cadfa52538bc828d453444d5290a72f26456b41c1622f24a835494b765091609a9423392620e4f8664be9721ca3b52929c5e45e57d1793124c56b0a71e23554328d970455791425f830c6e8d62f25f99727c65c5f9260305994d4989152e43952929d7b0608df29c1824988b41c16a454a2af2434bf05b4be9613b4332b6b2a21a455792fc2e49490d16d33adf8434d337a665951155e4a70f11aa4a5076ec454868d52be1073546195f0f1252665a55b473d915ac28c768e5664ca9a521a3a64359109a9da13121accb22695712d621abc85e4c31153557d6ed970bf20e08a982bcba60c3284539a512921abc8199264a774d916fc3a6c89616dc354fbb661ea5e5975ec664604de8c0b3a10d605956cc3a6cc878b4a2fe0d5644be9a52fcccb66bd8bd8991e241c14ec29890ed5fd3f16121a3c5810d5181514868434a294ea89a2cd86897b3662f220c5b8769322f27897e21a21a2f6435797345e47a8bfa2a4c94ec785383b5990b117919c2c50708b1dcd50933c42dd0d6ec5144c9071e221add8664868f16e56b28d9785c3b)))))
(br 200
(br 102
(k 7 11 0x37c1064a8a53ec61a326aa9a186538be9f6708b08d53b43b45f4384c3354568f20d50c33847914ab1862c4195a0ee29cdf15d10230ced0df07932eae8c3354d307d9c29fa8a069902b7828d6543478a622c23545e4b287090a6741a66a9862b545018b2b5655ace143529)
(k 9 16 0xa9093354454f90cc84c47d95a2dd511829a85bcad16e8a85ba1a758c59310b5354dd0544c31320b55acc14d429a8c8608fb0a5186a8a6a574d53c43541aa86a7206b1426a86aa1a3c5350a115a21ab29771aaa289c9631822ca0a9265451aa1aa9caa252822cb78f149c1352ca515992c64c8c115a548b73ac3545dd4518d4d43556304b8ad4d4c105d9aa3e5512e416a1165486741c135204a92b42d422c499a66a98676830c649da1427085a8455311892323e5355bc324152324ed66d452042d44e416d66d8b2f2a29da948534bc97a102534ae9da3246e8649c28685fcc30cb9862d45f0672fc5b8a298b2cc25483354346574708df2d47882b45145a9067085b4aea6a789aa1393543540f26a8c94d5450d53c4f515d0b35b435478a6a02cd354e478ada9485082850717732e4c8d55e45e4811a2bb96531ec58b3514ed09389c9aa4d415aa2aca76825456a8a708f14359904d4c6aca4e4ed0d117e26a7a9aa0a14d49894d07689514a9a952789821663e416e869453ac514948a2965434e14fc1ba3b5350384dd594be8ed0ed0df1dadea6a17a37470a2ab78186509c2316332b2979050952619daa28ca8618a1166a282f46e9863b5353c41f42f25385495a708a282b4c5952b29da868b68b5a6a2cca286bccbad6294b28b58dd2c2bea320ad1666f8be9890df4d4f50688ad1ac5f8b33b4550419ea37cb70618ad17ce13555128c17a192575991829a8a2a2a0d12a49aa1a182272244ae857479664515631822ba514a69222b47713e2ccd3354354a28a2ac63051537c2b40a1575453542f22b4aea8a8685c94d0b91426a8c4a1a8a9c216128a4085f4b5a725a48c8e135486837d4521a1c221c4e491354d30d528a29a70a7e262b19ba15d2e46a8664e126a0f22d519514609ea0bca8a14aa695d35415d31a3e9aa2d48685acbf305353c4b1))
(k 7 10 0x30c7da326aa9a0b68e54455d2056f21a3c4a6a6258410a6986a8e116a6185e4dcb1a6f430d810d5222ccb6a0c56645b85a895166314d30b71c20b323470a7e07737c769a66a820d8b0a72facb8599121ec5888d29c5682c4a720ce13955d0b70ad14e708162538c5574e543529))))))
(br 147
(br 161
(k 9 14 0xc698110d1cae194e484c89075456d0768ad1aa9085e5810ceb86538768d534a83ab2a28b28a895d28c0ab1aaa0aba6686f54521a1da2c55d4841aaae8c8a1a0ed1bad2a8aacb2e0d6b423e46aa8a08b63472834ccc8e5634bca8aac85f4d09c20f518a708628b1121162cbb7a458538504c897d6f597342698a09caaeb3e0a0a7ab289e9ab15e30472ab213d59465466486aca4f5591492f2aebae05f4d54f5610664d51a22d476a7ab281893553d3955d6bc0f15053d0c10af394504ca8ed4f4664578e54355963c272868355614f43129e9bd2b25e55d67d7b0565514342b41cab09f20ed2822f82954141c689aa9e85c53d0a09915742e2558689aa9eb320d55c4c09e227a1322ad914359716532a2425949e95d5f4364ae97b11615d36ab88ae9165f48315d0bd9aa9e97d1ac31a7695d18d15d22d3d17cab6bd6317d0d098f2d629d455841993d46987a88316672a821795f46a9955155d15d1e23748683b55d33230457419276a8a1653b46a8b34355128d910ae96552414e106568d534c72a8a056b5a29d6d18d162584c8aca0d78d66a8e55754133415d58c609516b4574788ed3542a23b5453e5210ccb2a18f54466a825741ec294c797d22ce50bea827883941caa0aa2c59cd3e41f2594851ba1a63946045c85a9e2b18e58ad1ca605516e4ed4f56f)
(br 131
(k 9 15 0x4f4dd06e8c54d4669c22822ba5653527a7282a4568b50664a360cacaba9a8cd0bdaba0bf5ad5115d2da30656565504294589594d42f6aea7a7284f4e515f5445745ad5162c28c72b063355d2a256412a565350a95056b0ce9395642f6ce8cd4f55f664ed2ac26a2c4ac9c21222a4564c119a2722f2a093d5f4176ae95162ced2e42b2ae816b395832b2b286c8e517e33a214c6ab2aea821712840a116672ababd8364ae8ed66427cc8aa2166284e557c0d62d59d1712f60f622d9730a654a105a97d394b358d3d0e50c195e6245a8116c497e564e55745645645fad6a8a6a6a82fc14aaca72b68142af8ceab2618b197d50462c5ecb1b3a2e2544c094276a7a061ac2bd82c4c0abea496b066457986bd8b5b3a2cd590c79866045645fad6a8a6a7883958f0cc8e55859f0d518532ece876af2ac8769610709616647915e3943b4584e52fc0cd384574ed66417e2cc66979584ae9cacf81dac58990bc9da3c8bc95eb2b22bb85659d18a17e0ed5e4688af645771792ee1773b5990708ed604c28768e12b22c57922c5e4bb99b3959f56d45)
(br 136
(k 7 12 0x54855a92668ad95f2b29c89c85cab22fd51050ab20c9ab2a09495ec19334a558a1166ac91272831661539322518cd0c2942ac9aa708a48334951412145a9561395e450866b0a2d4b915f051a72c59aa76862458b16066a822c58b584ac979179162c195919a3d8538b317e5b8564588cd29c5fad65586c959354e557418b2f2b78dd8b72de18d37a7cad6c1aa257c2d40b515e619771aa272324bc946c19c208924462c558d52fce557535)
(k 9 15 0xb91da2a28685c83e4c4b22de830ced2de2e478ab29a81624d5911cab78c4862afa5b55b027c57b169085b58f64551051486aa25758b2b226a1bb5bd9d05bd35242a8b162a24850d6443164355128a3325146255115d21ac89461a2574374514a31352325159d28486ab21424352165c5f0b4941322b295b076b161592d2a2ab6cf81ba4349aaa21ba5a55d62c594ae90d6445155b5bcbf35427a7282e4eb15906187d29d6b3942a2b58c33c53502c5bb22cbb83156f29c162538c516635e5dcbf39416a335af0a2b5a624a089a8b2a8a165514a8a1ab794e7096e146146345930af1992a2708a89e23956b0a30adb9e15a314518d164c4771c26ae784f4a0afa2d46c989146aea6add8d113564daf03c8471ec2dcd113d28a1a23261a2d7a7a7884c8791a2728b76541452daac97d3c45b82fa5659316e3c9caa085f49915e2dd5d2cc13d2cc56945028d593c4729a2ca8518be9caae828d830689ca3c53d0a30a32cd595042deac9212ba2bac590d5ac5f0a316631433ab594109116b21d8b3941a2c983c8d128c564a296d5acf12fcd55842b22b2608acb32c995d076818ab685aaf276a4231665cd7b060a36bc64c5b97eb0a8a0c597d484ed0315991a6909695147884d5955854918339e2bc3b45f9a6aeaee068aca16eae9aa3c40a36855d2f2c19593845b82dd5d2b2654d551486818a6ab0619f17ecd9655e43156d05b8f1146cc851a8a32e86aee76ab60b6b1eef8b757c322191434b6ab2c79b70628f5684adb3e2b21da5c8ac9e20ed16290959515970c88b6ab2c78584bc88695d56d99182cf8664a328a48407d354a3242c59790a89591512b25f4ae9aa5dced4359717c146a8886ab22b21da5c8375832ba565451592ba86b2e07cd8b2f2a290d22c60b3e5382ca76b1634c6084a856cbc9dacc8c167cbf5ad39))))
(br 131
(br 175
(k 9 17 0x2cc4a9a11a26fb321795649e9ca0b5b32ac97217137c3326f8c29caac9aa1e21a144c4ab9ec597705c8d55b489b46314910e18b3316c69770ab106d199a1b21aa4a49ab620ed2d42f29a9aa4a59d02dcb697735462a526688a8cd1aa0bb62d355641b162d6d02e45ab166f8f15c53d1e44d44d4c29aa18b37d150b69aa3b42d4b69e29e8c522c142ac8bc98944c66819a70ab22ca9e859535056a6a7098944d992fa15617b30a508b35644a8b6a7a334d50244b3564669e272aba22a1be3c43c46682b26c8cd37c78a7a6a8c515d02c47916e6aa7a7a82b26a9be1421aa5c9c28ab320f11ea1aa2b4df4f4c1062437cb59aaaca2a0b716270a822829e9cab487085843057d37c789914d46e8b297d0ed22acc8c14bc11a2cd35038986528574793d43165b4e145422a6f8ed305594e44a41aa4a4cd07f2e4b30589aa2da1429e8c52e48b11527a5f4654ae8dd16d5042fecc85aafa9e9aa17d2f665d3d3c44f427acc9812ba76a52ef8394a11a34bc65c7b09e9152a4c31652ba5f49491511505a8c79976453d50cb90e51852fe9e86aa2a508c522c5758c0e5172070b16b59793558d0d50d5156358558a130ced0ce976354dd4d462cbc8dd45419938650979166cb83847295617b4e4c49721722dc2d69a8852ac5d8b32f66ab16ae8304be9da3127283043b58b15a9a97d22a5c82e4ed1bab0a260ab0ed355650e11ba8aa5e1b30f16fd7b0cc9aa3c435478966e0827cbb06194a2ed7f0f11ba1ba3c49f2fae18354728ed1e25986f8f11ca294618b71da55af6c5837d7b0b4af616ec89aa2ba1422a4c33c59d4f551)
(br 187
(br 197
(k 7 12 0x186e7869461b5ad59790e51da1ca694bf0e52da0b59412bda50769a233256af270a5e0ad3841e4ed1412bd91595450768cd1b207919a559c28989a8d519a1351e4ed1b22824e4f50b51aa3c8a33840be5589f66c335a560dcf0cb8d12821a54d4f160caf2f62825143342628994117e335cf2f65581bd8322664ca33955d)
(k 9 15 0x16b5348aac60ccadaad89aac29c87a9150c51ca1866a8f153569070ac265c3c4a305a8a373c72a262c22e46a9293355d1a52da1427082dacc9da394bf1350668a31ac419c2cf8bc96131a2c2d296d32e9781c251ab62b65785b8c31522cccbac6c8a8a2f2126628ad8ae9da5c815a1792fcb5394578cd574d505a8af574146768b0a6a9c9e22d22bc19776d9135667d7913519a2da978fa1a529a5f99f1970ed6ad2f315450394912347095d26a578b76740b7514ae85b8d5adab4922bc8ae94d4c4152a08cb8394912fd4518215b2d4548af1829c8728e795e1ca89aba498574b51523040d21aa4c86690224c2c46f3847895e2622da1e25788e43986161183574b49e215d31a769694a439467c7285b4791a24a4cb8fa0ce664c568c1c2bc8d2ac216a3456d32ed5a8a51bf61d815a3148a94616b1c4c78a5334e10a90e9991514cd3b40c560d5d3c41da3d4598c52c2a28334ed5241aa4d4f10a0b2e5b4ed0688a118a518a0b06334e1574790359aa0bca8a68a2a3345743354d28432668d2f2c253428c5e4cd574c501dcae98aa28b595d4d4f12bc1992faa4ad25844d428d4117e17934a5f53544c66aba17e65c604b09692822842cc62ada166cba5e5e42c2708b5b2ecfa8a728769825589c8314b69daa2864ce79c2ae8adb1e2b60c528c66aba15b514ae9da3c57913515d0508c5514aebb6cb856d452bae797b3d40a318aa295d15d64d970a915b51460d5d73cbd8ce1bb32e16c354574669c23b47b2dc61ac626219a1421fc832dc3c4574b487093509aaba50b3a2ba584b498a1c265d79514a305f5495a4b085b9352262fc66aba0b098a66ca09692f2da95d16132e4d59f514ab39457))
(br 191
(br 85
(k 9 15 0x6640a55b59926a08d4d4c13b559030d6d2bd4d0df0e54f44e4f50b29ca3d5490d515e2c25f4e5535690ed1c21692f2565b315965d9f0bf2d20c56cccbb3e408644acb9e618628a91594d428434a978bcac20b15e461a9a629c25783856b05a9913b4628629c2b0819a509c24d5596643849a87c856a9218abcaca26ab08ac96166c44c595492b2be868c37c538ad1a258961384b6ad272a8a17d3444d42b2a28899594d4890aca6a2b2a29c2b588999127a60cc5ac21aa3c4768f929a3545688d3947a9121ea3b5391832261ca5158b1592fa44d9d3856d1830b59c23952f19d17d28a4d472b16acaca03459531edcada2263456916d2ca2c29e85f4b29ca2ca30ced44da301f2c6a8a9786a8dda6a514cbab218916e9a81123f9caa2a26b58204989895641652d2284569caa2a264f5b376c0ed62d652c22ca6341da9c9315b4312b09792e2d7862d6d0df595a560c5343d4728d55b432ac5acaac862ca2aca5859173c186768a69652d2644cbab216d29a728f51aa978ac8b8b5e5a53d5ed51)
(br 43
(k 8 15 0xb69e21ba3d4628d9b3eb485a4c5694b48dd2b2162bc8b498a645b51862b2e7862c564a138462d35058ad2584ad98acfa8a0a95143b4669c236438476819a549be19a768509311452fa58579384a70708cd2a46c9863d818abea8a1424c5910be834a62b6a5e5b31a13226359f5152f0bc8ed3855927a45ac606f8ed4f44e4f526a0bd9be0fa709728aab22521ea4d4f152408b146b68c8a6a6f8c5865d7d322bc84598a7682c23c9461466183b4a118a459c2a2b3219f1812b25e41c2bc90267d9b0d11795b569514354cf8788d558c31418acfb36067db32c45b9c2b4a8a4582c6459e20b7284d50142589c25b49a8b76742d450af2a28f6728c58c50a3152294898708ed2dc244528ed2fc3b4bb0284ed2a4284dd0a338462986a28146979892944d452899152314c33c41ec1c25085948d2ec5b8c522cd503b47f2ec0a13b48a8d55e4988f61422543d476a5e4f48b2e551)
(br 197
(k 8 12 0xf516636e17964497b564582d6d28c8af2708b32bc366b498139435a5ac708b7694356d68db9865ad6d06eb4a0ed6acb2b229aac21aa0df9461ba5f48b385450609da3320f16e56d6fccaa720468e16fcdf06746e91670ad6b4ab20af1ac594ed1ea978f915a5181a23f88b3b4bb0c797173c7095930c30c5656506e8ed6ad2f0d12da7c86e8ed1caa29952ca4d42fa899da394a35848112f27a5646dc5f89e8bf12a5b8ac8c8a7ae79166a861837c6c9663f83b59116d2b29c8b68b6ab25f4e122cb913d0c8959514d50b09592d661a6a04e48d28c4597b30ced3c551)
(k 9 14 0x4d49c98a26a33579098ab21b222a3d46c92617d27a5387b30d512e40ad5349ead215e0c55ac5ac8d0f2498bf544d5018a6196b4d5510aca6a9c9e235617d26ad596b0488a31865f82657d0a93b4569a223af216a2a45885a8cd29c2d4b915a1a35442b4d6a6ad789a85b9aace8fa0a91ca3551309115e978be8bf0d2ac29791616212f3b56119f4d4a30694beaca584b4b460decd96b30cc55141f2d287cad216e2d262b821c24d42fa768b14bcac82b4669c23b5915e42d2a69390de322564b49660ed4bc66959135162335915e43b46e8e112f19ad28898dd162b4939152768b119a375917042a27689c94519a694c513529a334a2af2b090227a27a4d41c2cca2aac84bc5fada2f69e9612faa889a85e4b53225f4ed1c2a297228a22c0b13343349798aa29c2272322346bea8a76a5215e0d5ac25a5452a2169235592cc58c455690aca6aa886453507b11658a8ae0872969022ce116eb4a8a1be12a2344888b3e44caa20b75a4245510b126a2dd455659d02f6ac932334344508b72447b1510ed1ca5f8a8ab2498535691915443845f45ba5e644aca8a45af26a8394548f111627251aa21aa3c49ca9a0df5845346b5616944e57d0df1b333eb58d286f30d6951419b2d2695655140b15a49ca8aa685188b545c116b2da29ab4816ea6ad21625649a8b751417e56aa26a85156513928aaca52ce84a56907095917e8a8a30a34d5510b92521ea78a720d998a1627093567c5f4709651971c2588d2ac297856cad13532635b22a2af21352faa8808d4d56b544b49e24a5310eddf))))
(br 203
(k 9 15 0x97a864f4ab252053956729990ed15e6553956411530c6cb5e1bd1da6152f226b6814a72a5e355650ed2f20bc9aa3c5bd1da2f2ecb721ca3b57d5655103226a97d3b46e84e4b91ea789761e26c8668950950d5334f12bc62c166ac866af26a89a8d53c4e55757b04c45c8d5665592922520e12c432672a26bc81f458b7a07d3b5990ad1432f2cf9caa48394e105e5bd67cc98708ed66467c3849919f354e56e46f4ccb4aaca8a1493348982b2335b509aab2334f12bdbd0cd22612a3359f0898cd322cfb461832540fa5aa269ab3202dda5564950558d56bcd2a262b2669caae85b4db9456e46d59113128a5ecc5866478a6217d4c5b760c9506a8f51e2728a915a30d45156c682faa29266e87a8b91aa1ca375151e2bd8b28c58ce98b3556d07a9151f4629315f43145098b515b74bc165394769561ca2bd7d3160ed2a4634be9793954544d515ac2ba5f45b545354385291512da7883c55d25231a4a4788c6a8ab594214525289833ac09395143b4b2a525188b3155b0a28504c4aba15ea2ab216a286c882d4b915e6c4ceaf65b53d0708b5b72c68384a15e45146ab226690630c1c2625592da2e29e9160ed4f4ae8ae97933aac96d162a085746eab28a8c1951183664b6a7a6a856466af2a285e5451792da604ed3129482da428b12cc2bc831792da459893c5df05a8708cd5149494e19a1caa29290791313341aa4a45b6ecb720c3349483b4a91b23d98616e2e4614c092a1ca3c4b1078b3a06a94a1b23c4b95c5434f48b15d63)
(br 199
(k 9 14 0x24579354788bead21ca6ac6aac2a683344d4c116d394df0a6ada4e4beb2a17d304ed2f20d52fa6f81e4ab50cc998937d99062cdf2f25f4ab39515564091584b485f56d17958583135644bf0a194d16d5a4534b6b22df85b5432fa2faa6b2a0793226a8f15e5590f51ba584152beb2a13e1ec2d2294be93e6a8d697d322559be19d35e619da9eaa2bd8332ac9aa0d2ac2a6ad20f133489822470ac25a4e51436f450cbc98d66430a62ce12f2316394bca6a31a0e12bccc8e567c6f5a550d595142f6c898b1c32f660cc897e2da4d4768b68ed2e4c5872a823748aada5342f6c898b4d4d51353c450c33ae1b16a2ab2a8ad60be9eaa08788e50a937d3d18a1721ea395410f15340ad3559d1729eaa2062a521da78ada9c8a896d0dbaa2162334578ad384e78d616e2b2a88518b10cd162568b9385790bc8bc9aaa886f8e0ad6094b9ecf8a8ab2bc9c25088985694d2c20f95b4bca262d26959f28c4598aa2ab61d31ac3389e8b722c14d5849eba67acc31062fa2869e83c57d534b117e3345a85988b23420ce10832ddad1151692faa29a228a94b8e2c20a916ec89290729ad2529eac25986c4b5b824c436416e3ca7a3354320c322314b722dd7078a8226225266ada32a39462858889151644d51e2a682b2be9c20df2d6a69593551501aace9b15459128619a166c8ada5ad450ccafa5b4354a530217d2daa18a53024a4710cc96a60c4a57b2da4684a478a82252514f92a43946d4569da5ba7aef83b4709523341da3c4a921c2346cc3b472a865385f96e418514789523ae5b8e5850931286d9850d4574ca71ec1e2a683c54d1b3286a2b3e36628ae9ab233a28468c3025c8a174d434f48b15d63)
(k 9 12 0x1b22d4e11da3956514d5a414a6183751534417230d613b5510564c31a2b4b3e2d20af30d4d0729a23b55907b06aa2a68820cd5081172b08f118676aa2dbaf617931a584c583e4af31431a5f5bd0c69c2cc8e550d450bc9c25ed150b28dd54417b394708dd545150c59853b43d468c2b4b12c270b3217d316b2961394604be98b545456bc0c5a2aac9495a418ad2862cc6b821423144598d694e103958b1f4584c55b545068d7d51434a3d5450bb1ca1166a8ab5958b0768dd31aa2ac231a5f4bd8448ab5f4568dd6f58b17219215622ca931498adaa8b6eb5820c628b32bc438629162820728f15f5434f42d6b486aab28a860cca97d3226a8629e2a68674d4a861e23b4b58c51c2bc991515df1430a1a8a534e107695250c19a6354529a708f602fabc98aa2b6609e9452d57d3120be96a385455e54322c5708314d6041da068b9e584ed654b5a8abc8608c0af250cc8a8a304a89da1aa584e508b3c57d09316630d836bd63))))))
(br 187
(br 91
(br 118
(k 8 12 0x56cbe965165484644628b3594b0a5e16690a8a4d45153917e2e4c11ca0872fd3f05952f20c898a29d6294a31725f8ae072a5e585450834e58b053491484ab25c2da949351612ca5bcb1983504a68292bda9a908598c504699a4843345c97eb082cce2aca3323245cac25342da7296325d2f515b5149183292534534a4a5e728b29610ab2fc1762cd8b29a97a72126172d6869b2213f2a420ce50418b3394b1ade176c5a5ea28142488f534c58d6f0672c634cab484ad13934a50451818a2cd29282b085ca22534cd14109116ab094d44c6bcaf8488b313903b4a4868ab254649a6908584b51d62e406752969489192b09110c9534cd2fd5d)
(k 9 13 0x628bd2645a86082b47d21a668c51dc25ea29152ba5346ac11129a4a99a2b8b092f182b78f67d9d625229412620c9114a5a86a90d0951dc19c438504ab68cbf60c15d4a4122498ab1bb10e4195a161574b31f4cd069486ac25a52929218b594b6a8a534434b798b35e2be515970d521a32e5596615629a514a10a521a5853f28a1d96f2b4770c5af65146885196a434bf5052f394099514aea9a1725153905596d2c6a08394ab524a68524e529aa2a5e1134e4668d9145182364ae8c8a72b586093934458c698ae84bc830ee9c9220ad44cd907d16329a574b333541354f50a694632e07d5748694d6ec2c25a98a668514d10b519aa08b58a290d584b1b5e2922caa2b2e978bc9411975745045a85747b60cb10a68fa18358428a5a5790faa6a821452d4c53341caa48bb05796b2ac990668ad514b50e529a1ca868cd0669065bc5d8184cd1762d4ab2b5414bc77015ea2a9a29a58b061615041122bcc5ac2a2840a9a09120c4998a1453542d25757d0b4b5658d45534953345bc4341561dc4195e4085795aa2a5e7d8a684e4b089caf2ae8b587aa822c25046c8cd5ad9735e141272cbb26ae8cecc814d21a508b08d52547714c282b48a094d4e41aa434b098b73c65c86b26ae9062acd315d21a29abf8316ae9aa534b088e2ba2ba6a94d2c22ba2650d1dd3f44ce1))
(br 51
(br 151
(k 8 12 0x1652720ed434b68b2a72b082da768664bd9ca4e478a1ab08614e51e24e40ed4fd8b5b459439478b4a6346ad6f1ab4e59757d4104099a4849c8294e13946e8b78c31560cd5bced1bab2828c6cb3207d5ac5bcc32825f4ab1e27aa9217b2ac0f12adb529432a504bc8fb5a4b196d5f41794349c98a38434a9fada76a9a030cad3b472aca0d5b721ab5249c9815f56509916b0ad2bcfb0bfac6618b096516558c9c9dad298a1993ce81da318b2d6e797f1a13162947d8ed71c3ce758ed33235472ba61caed8619410ad18a2cced73d6565d6d0c31f6149282cb9af5ac18b2b450a8234a534fb29418b2b4628a128ced38545)
(br 136
(k 6 8 0x1b2ae8b49a553422aa495b31664cd30e51ba9aaba18aa697e07958426aae941354584ae972c18584ed29a4d591)
(br 156
(k 8 12 0x1af0d79a689a6a19728c0ab354d318232e51a26b58fa17e1c2c58ab1990bf34c579aa1562d635478a9a60865dab0f1524356bf9c7534ae946618558435ad2cc628dd5954529a57c534a28af9d614d354f114d2be70af21613741a6a294d3d42f2a693528a788a69c2b581c2cbb061e23d59904f8ab1af3d51317e6982fda54fd5d26415d306708f13548686a8ae86ab16899eaa08694d7aba32e6bcc894606294657cad062946cc8558b30b3244619a614d314c148418f514c5ada0992a451b320a35b454a7e0ad12eb69352f6608d32fced)
(k 9 16 0x5ece50e516d2fa5eced2ac78a920ab594252b69da05fa7e94a1a4d5610c899a2d2076af2b2a425b54502b5191a6a296d56c1695045b5293341a6334334e1034d8b2fce54a416d106e79a6a0a2618a162699694855d0465cf26a19158c31459acacb8568c334c65c6983b5792d2b28bcab6ea8beadaa295f5fc15d384788c19ca1992da668f12ba2e4ed5041bb2f6b59ca0a31a534c62aba76a522ba9085e4910d31ca36513048873dbb60dad6bcbea6a26a26a46464cbfadad693f03c96b2f29a8668c3464186c19c20fb2ba3b5ad2d6b6b9e0c98c576c5ac896b4909a6a2ac26a8728728b691918a5e47099173d451ab3c4608b193f0b15ac2ba4fdcf28cd50e13221da1dac8af25a45a49f8bf9932d64fd45204191514aeaf26250d07295d5e46bc6ac5f9af1fc60cc8a6a384b5b5e356604b5afee7a8a26a644f128c608ae8c7ad25ec2d2514c3028cc3584ae9794d5ad061ad21caaea2614573cbdad64fcd50ec16d5146b061b9e2c268d3f2fc1ac69828c61b9e5ec27c419a65f9aa2b8b494927e364768899ca076b267285fa7e518608704c8b5e2fcc6ad6bd827ec69b22c68a9212ba16b27c4fcb1b6a78815d30d351da644a0b06b086c8364ad132728a91e2152624788d92f260a1a3062c25e4693222f24181dad299164d6d515cf076afe17f5ac44cbfb262d6d783e8991da2fac6b763b8ae92117cd32ad4d))))
(br 59
(k 9 17 0x6a8871825784c85a9aa0534e12b46a99a9f85eced3041aa2825699a44ce524d6b05a85a9aa44419a568d54fc3547698211317e4c860d3928a7685649afe0c50af10e205451725689907a8e12b46a8314791825ac7293215e7d80aa244971ca21cad142769061da3c4608a297218237428a3e9411da7295a13f3747284fcad1827695249a5e01b4ad334099574b09c2464af96a30454a7e1c21aa898568a9334979ca1e216244c979ca2e49f92e135664788b5a8a12f3946a8669c2568888d526a5acb912f1aa3c44bd0d374af1ec1da384669a628a434e50988664f51da569a62bd390668bb1e4384e515e3140da5689518a574d33540b927e769aa0e50cd1ca708fb1213b4ad17b0b318a699aaa68ae9411210a52fced4e41cab2961139534272272a2aca28a4fd613b57f0d327229a60ad61f87284fcbd9da608708ed1829c8728af0cd1762bce10728c127eb58ba3b4394788c115e9a9aa3d82c621a4542b45099a9f84295e6484fcb18af504214579f65296b38418aa682154129a86862a8a788be8a50b4886abe568990ad10a2648d15215a70a82076b59ca979560768e12d4831561e24346e95e2d63b53f0f51c2374d30ed15f176438418872652f14d25e5fc3747d9a6314bd87d97e65d9315f32e978514b55fd7d072a8a1227d8b517d1ca2bc2ec7b575350830a52ec234628d32aced055b2e5ec6288c8c54fcb184e4a2921244768ab0ab3d4d315e0b514a2acbf3956b3540cd2fc62af21da5849a97205faba76a5226a17e27c578e1574d544457076b265ac0f1574394699dac98106adb2e3945e5631821352d2ae82fccbaba5f4c884182ada532265dbb335410bcb3ea29a6b59aa0504cd1622fc72aba19a3b45f8e5525930a495d34c708ed1ca0d3574bf5ad1116d2c6166728788789822d63b4599caa48cb8558b3395454bd6f)
(k 9 15 0x6083b46a8f65c8c512f2c2354518378a329ae389a8e50c52da58ced0979ca3b47f2bebf8d639e16173c75913186518514a90488c3534a298a97844d391451a33b674d5f4bcc9b2e14d1ca1a25749128c504688fb0a2ada252729d62e52f1865f82daa69614fc186a69652beb48768f14e43b43b4619464e43b6518af0ed1834d428d6d73ccb9aa16d76ccb9834bd450ed1aa29a3b4fb2be55afe1d827e6ec5320c3263ec728a9514afa5e2fa3b458cd50519da395294442c29f8a69ca1461464bce509a8b29393149114a2e4af9da358514d52424bcfb5fc1aa20ce52c62223542ba948528c335439e224b2986a69ca4fca30e52c6146c48a28a28d53949fada5ed2f2fc570bf86091315f5fc530239973b4789469c8578e5121146ae83148c8a2a6ae797b584af9aa1610515652c26290657c0f22998623a5ec5811c131304a29db3323469fada9782c26a91134c6083b4728fe51836eb6ac227218d504569da354da8e55b48aa7eafa5ec5828cd506456d2ba51a2221a068ac2728c15b403b4c339478a1aa0abe97adee384d48c9462c2978788519636ec0d6729631e2b592f1fc76c0e0a8a6249a9066a8c15bcc59a6d78b689f8e51e23f8c106a939182182214a9181264ed05a8c59426a9ca6985350d22a326166238a485990a27e4a4ad1825489f8a290d3947f5b52f2fc87))))
(br 203
(br 91
(br 151
(k 9 13 0xb68e516d0e11ca56a8a07296d5046646c8a09ca9eade4e406a9da385391c31a562d411810b34e5295b4282b69394353f57c18d5056f27221a0c5355390e54a459a7e1ca665b90e52c43aec5b7a72a824540b3364c49ca305315bd430f50d919a635991827a86356f394ab0bf85698d166b79ca94a9215e22c558e52de1163956b0e516b2b4394810d52fe6d434a708e520470c354ab2b5a30b43ec6ac4b93f3b41713347690d6d4e12141aa728569c23acb1515651810e5302b783345a9ea435210ed21a9c8304f521a36a19a7a90d27abd8e573c334708eb18128a5ac51541394b10504b59cab78bd8bc8b337ab7a2a21a1156ad6f4842d6c987690d5ed3910d0d13b421a708669d640897514850ca96b1aa7a85a8fb3ac3322bcbca2a5141b2cc8514855047d84aaf2869c2098ade5140fa435b934a508a75ac28a508bd966a09ca3324fc16a868528b5172a2b9630457c973b58d5642d67287a8ed2e41da608e51b26a83957f514364728b693d2e43b4bc96b1b26a8be96b5145b4b297d1791b26a85957f076b7ab5a8ad185a1b23946286c8be88d0ba4f4e52ac12e7689c9ea5c8b227a1ca3847d9563b45b4454e10b59412acc29ca3b56f04e4450c522cbc89720c6c8728ed2cc7d9aa0d11522fe4b8ad3b43b45e4ad3854521551)
(br 156
(k 8 12 0x2c4af9729a8ac95f2b65750d165306a29d62824fc574ad96228c2f2ae8ae9514d51306f56d34a5f4ae9aa2da8aab27086242b25a983594a09560832ad8b1595142ac5088d3165153515d10a0c112a31a51ad62f65e4d344cac8a35747d09508328c608973442423b828d6b20c8b354f51510ab1aa2e55d16b2b62ccc194614a26a5c95d08534466c2a8f2234434b56d44b86857b2faae8ae89760c950b318b21a3165990a14e2cd3528d590c510a14a5750d0854a41062cca515a5742f25f483244d5484ed)
(k 9 16 0x2ca159395351da07a8af574a30671822bc930f60ae96a5ec1f45b579345591792a28a96d28a1151f55d56466834c51aba899c22b2314a28a295d1b23e8d10ae90a36466a827a8484ad0a119a2e462aba7690610a6343155d36e22a575631912b24856f1dc0f2ac820c49ab2698c115d28a669f603e8eeb58d10a888b28ab582be50af25a8d13842d4458b31a2728564a28b30ee08b12eac96528a544576dc5455f0a3314ed08a9452beac8acaa27dafe6a872d592a24845755f2d61aa2ba728bd95f3b4b315d2d6594a08d596b2ba62c8b29c332ae98d15d31a868d509a84d5713125e4d56656331613d26ab18354c4a7a5f5510d5090b5a0e533541312c68c4a6a10d3846a962aeadedd88688a8a4aba10a2c545334594316ae90d2142ba5ed0d2c5590c8aca1514f4a095d2422c83222e252454acada99b5145742cd59434853b4594c989e959163484ae8b20f65eca29793162cab787e1714f4908ae418418c51792b2af8ee428314af8ee13d0ac922ae9160aeab27292e419626a8458eb10d2c63162be6aaba2c61c235495162a2ab21592e2b18b88665715bd5d4f53575c1451da53ab214529d650c89215745f4c6a8a28a53ad619a0e11d6cc8e55740a53b47a8e1215511911cb4f5655bca350c4d451815e394d5574b18a3162c18524395415b4524948cd941394588949aaae99a017a53946b79ca1c20b7b36694be94116a558d2a5212a2cc589aa728a08504ab0913548531a76aba0e529c634be8d55e4312b78d531a2c55d1f68aab207b14617a335290ae94e5c9d60b966ca082be488b957460951354ed4f511)))
(br 75
(k 9 17 0xaf9515e4544ed10d151314ab0619422ac5c8ac92a2c4fb038b025e4c4aba6453516328a172ae9514f458cbd9790dd594c4ab248427a394ab21a3c4c11652c605cb3258989574ad1461991ca2bd590fb5442ba7a85f55d2ca282574282528af6f457593564835ecaf82e4628ee27a0a52d45e8b918a418aeb19aaa184545f5af5ec37a645451bd30abd8354570d51925f4ab5fd6d05e59d18aa28a182827a9aa37476aa2bd85f4b10394990ed524bca8a34a948d515c11a538a29ea3ecab5fd6515116214550c1baed9b7544571932ac374768395951828a83048a8852e4788bc8388ed20cd55457b56404356d39478a8252430a72a529f86453d0d51ba8a86aacaa8abe97835478ada1aab281b36dd2f22618d3326adb933664d5928a5256d0a19793541ba579ab51494acabf81ea50cd5252b28788c1aa2ae8a88d093215e2ac2423d54320cd5182acaf60ed252b2818a76a42354898768dd1aa51adaad8788ed1ba25ee184fcf11da5581aa2e4ed1ea3752f20d5f4e42be5753515d07d27aaf9594544549e9b218a768538e505918a7695615f2b2545151514d4314ed0574a73947d956be824c559ca3b4628a8963159394628629da4184d57f2c67d9aa15d4f47284e56d07f574ed4a511)
(br 136
(k 7 10 0x13d070a2aac9491150a315a2f53d0ed1ca1c28a8dd4bd510dd0eb12234d3d0eb2c41c4a3574ac95d152544b1a869e8a195d4d4eb159384384548c53b4b90b69da4d47282c4669ca1ca58cb59c20e52c5355752911526a0cd186698c53b41ec09796a3eab2163564cd4549a9c20669c25f5592a24d4524a88895b43340851eccd3855d394ab)
(k 9 14 0x37a594e51132ac33476876972135395295643b41da89956435510ed0ed2e427a76a1a28a34c60891282294830f6728514ab145282b18515915942f2324ab574cd0488a53b5211511991995bca2aca1894d55d4f4ad1451ca0b5a8a418ab1746453505e9d6304728575151ba15e3650d384214488c13b5590851821565149115e2e53d05147b122294ed484990ed26a394b28ae9653ac70822ddb0bcab21c2ed99f15c356395650e15456f0e519a122768e15ad4505956f3b45bc574b28e22ca649c286946a18b78728768dc9cade864db9385450528ed0e54c41ca528c91daa0ade0b58c694a728ed1bab793f52438462870b1a2c4204dd0dd27e1ba548af141394990409da374850c93023323069f9da2c421a204711ea728dd2b545594314568ed0a32142a420ca33742626c8132b291a2d6709ca5589e9152e45ac528649652e2655a55acbe8a53742b4618b598d1ba214a33b427eb29caa2aa21452a2304ed1ca0d9544710e51b212921a7284090d374a30ab0f55bc868869ba16a7685bcab252434e52148d03947b2bc6c80552856f102a28668e54a445472a1a5183956f2a22de43417286af28a85e48151485385594bc3b44356d2ca2b2182b28ac8b11821da22a37486ab2698acb32c983b4beaa216d62c769151ba435594bd7b0768d299b12f6ad450c54a5651450b909a96a3b529076af686bbe21a514364991462b87a90d1da55ab2bf8698c1061a8a4a4f90d328a664f505695d1592a242b1631a8a97d26a34a5f49a97214694828c56b7a146146468ad66469a8a708515a5316145664ac8d364c544a49596f431acc8d36d4ed5ad39))))
(br 219
(br 83
(br 183
(k 8 13 0x2269ab162ca4d5590e50b72ad49056a6a3346289496b394868bd8552ca2b44349a9867685945053d312728b5a6a13d242569da1892a25146ca1a334565a515919a26a59483146c59c25bac2022a69b4aac82146ea8a4555162c1452ca375a52a2c5a921ca27a60c9ab06644a3654f92fa1a2c188128c90acaa88be8be8a8a8a4d56b13d242b2a92514ca96d2f6c58df96b13532a5f5837042e4b689e96d4a4bea62356ceab2bf89a8dd17d2da1a66e87095618b2da8a972ac89a93d1210a54f4ab0d32a240a92c48504ed1591da375650ac9516753507c8b716d2f6594ed62c9a855b3a3ed3d0b70551121da314a35442263b45bada1c2a893539545584df0e50cd27aa486086f97f34c182528708ab3956d06eb126546956b4555915906c8dd6f53d54511)
(k 9 14 0x182b696115905056d4354d0ed28262d612dc534644c59295644d4728d318b5456137c3b4698e51eb5145142dd0d0b70c2b025a4d362c21a4c539316b6ab21597acdd98309ab0610d564d362d5114d26a4342d2698a290d394a8bee31a28a629511513ec684a8a1af58b495162d615ac4a486845486ab21564355129a14521a4855112105baa2a2a9ad28162d0a8a2724854d1835457d5ac1294e55929a051986ac93d54428a6685192154460c6b545535a514d0a6986a28acaa2beada0df48456539090aa2be854490a9a5650d25235a1513b5910c1921191565510cd306564e537c6ac60da54e54559453462c6290d5ec1da4346eab269539061ad63440d130cc48604ed6450d28c9093d544544146768fb1be9a831ed598b604b5b4aa2ac20e55349e834ccd159161534b29ca13962cbe9ea4f4ab03168a97d19a6f8c15649e9723464e46884596d0b29a2a89be1832b29c8146628a15ac7da9a3061021ac8b035962584e537ce151437c0e12326f8c116e72ab294ad2bf859539038541322548c12726246cada5650d53453460c69545252b28a69455a4564b49910c79ad2ca66b4ab0afe10d534072b4a70a9a16e2b486a8ac188a9650d6ada5956128a1a52da384568b75154d3345142e43843d5395b4a2b161561ca94b3a4c43b470941435595ad3f))
(br 59
(k 9 15 0xb6b1a1392d26a90e10d166b0a262fa1beb4b4616144d7b17b5ac4349896b0b5a1ac0837c7b1a689834c458ac8cd3942b2b28d531270ad62ca35434c428792b4ed2ac3d40fa6a8508cd12a72ad61aa3944c4629160d5284d337c2ec69855142768aebf829a709511ea252584599caa08394ad3b4081394a88f66f8a88509ca10622c559c20e50edaf0629af22cdf5ac1ca2b81161d8ab39470ad60bb15c569dabf8cd9a30af5ec22a4356b1da6ad7f57d2f0769456045b4a290d18550476b260e51ea1aa3b48b1262ad2f1c121a7dd935ac5344645155b5ac514a6ad20d5284629310e11d63b50d5b58312f57c384694e51ea08b3541422d47b1a619a559ca1160cd25e628978cd434ab3856b09795a14d254584a8a262ca66b4a76afe9f8908b11512f660c544d54f429256cc1b5eb584f48b1760ec2d8514668b622c9e9be334b69892a25650d26a4f5bb0b30eb4348707294526a1c23b5516bd835844545453d1510a89be9e8e513d3b5b109e9be1514f4ed159395950e50b919a2d53d5051117b0ed1456754919531a10d304a8b36b68d598d61418922dab086b126095108b3956105855160dc74bc3d428a22cd512f2b23347a9ca25e334e15ac22cb58ca95907b5ac45bae35a2fa625cd15926ab5b761162cd8337c3962a8698792b4ed5fd6f)
(k 9 12 0x16f35462ced15a6256b2be5bce50c59895ac5ad6f28c12231656848942728316408434e56256b28c5ac2525357b0ad1291c56b394af4bc2a2b08498a8ade978c095157cfb05b01aab69dac1a7e2f6af8544418874bc3b47285199ab0ade59805344d7b63c63c20c59aa21c23946f872a82b497b57c44cc197b07295121c2a2b0a26af92f01a2439068881be3b4cd2cd611ab1ca07b10628c852c2a8a5eb788ee386f8a6a820e516c68c8359454430472906b082a2304544a498b14270a8a72876418a883942fa40aa25190623ad6183584306a68a695114524241ac2b581dab6c782d6b088716b0ad1ea438a316c2c24596b0fc8313d05187e09119a768b6b09660728768cd37c7b584242b590623aded781221d86896b1be3d8d315c0a11ecd528a312354544988f634cdf0931a62d63d9c21452a2978909451466a9da29827a5590d1aa7282a28a9722ac07b3342ad3d28a72a522be14606e5595f1ecd537c0b91fc378a606f1547b03d11a1bcaf9167696622a0d52d65953903846a94abe8354c558569534139322b29c215e908d50b295e6683b429a409c24583d88b1d657a5ea283b46aa5e485513ed7f)))
(br 183
(k 9 13 0xed11611628cc5081156c59952b2de97b1452b219a205491ec514565351354a4b11512b6564d50b69ea0b9565150d52424a55d0e514a28c6aa7a27a2ba58a6ac49be15d5245c8574cd3849a9891451723229a9620b6872995574851626693d50411621cb31060a31f64188e2be3b9aaa1aba3b46c9351ca26ad08ae9355241462fce5068b6a9eb122925a49a95d18d22a1dcb517228c45a7a6f8ae8ae902729622b218b2beac8acaa2b68768af9513ed3d26a1162ac519ad394c88e11f608ec590657d5d3542f67282e4ed16219a0cd62caf9022ace55743345746a8b93b4758d94f54144434a2d46ca7a4347a83445db32545b516d21a1594f4869a22be524aca527283425c4c1a8a14364d4158c182d28525935b55908357d8d0a29164a5452b2504c4ac613d1daf4aa237a58d8b33a644caaa222a3d58b54486b72076ac6528bb635b50ac95f22c2daac95f30428ab896d58c33a694d6b16654455915447d0b49496f42a2564a0ada708aca1a7290a2820e527a1ca86ab25258913d28a504b499550c21ad593d57cb14bc2fc4a4a70cd18a4355d10d5042ba6a8668d54f42b4628d52b29a9be0629835747713503358528aa0a1a539c21aa33428ce10a29c24a49ab620d55149a90d6546342cca307097b132d6b4a1c2354c48bda52b4aba16d2349e85eca735e3e89ea862cc02b28c4594e2fc3348316686a82728868d5145176da8a29510992924a4e52b435a3545cb6a0c5b5ad09833955d3b561)
(k 9 14 0x20cb8b460e122c6fb06b181da5056d13d29a39427ab498d306a0ac209cb2ac59cd5645042fc83195314c5aa2bd82862cd612045844c4c494150cb92521066a8c48bf25229a1455058331233a4c4a1afa4c85f8b0b0662bbe07b29c28253b061da5f956b18a89a528a1895a40e1344949063156d0c55f5db0bf14d2c241ac61690b0b32b1b0631229a514c521abe89890d0bf3143766c98920d6d77d5b63c5845a4b0856a8ad58a2961524564b08aca8a58cb491a1723ec9490d62456cb086f8fb58c14d2849e9be3ed692c45446ad612d258d2f009617946458933544bc1a566cc99ab514bdac22725a4332b69452f65a5cd1932f6caab20ed23422c5d9aa17d2e24d4c4b62116e68b49716cdab2f6a8b1631622c3d86a89ab225ecb306a8e13947a81ed633122524d4b337db10364a75446446697b07b116539be0cd514bd9caca80f63545fac606f08c3dac2569da0768e1514a6935312355632a25a4fb2ad7f09ebb61aab1913072ad2322a89ab2c6d197b33a5749e9aa2ba949610948d52c2b4af631e5756d0574bd9063eda31632f6c7afa0a89da598979f6bfbbe2ba4bc44c97aa22264bda1037c7dab24bd152a20b1624a092f5a5ab0d516161415d44d89282b4af6c581c2a895d1ec286c5862d6d4e427258497afaa897b20c2a231a5756d66c31258486b0abd8eee18b18868ed226a896907a8ed0ae96337c66ced6448697b2cc2f09795d2c21994bcb0ad25ed9b2fe0ae99a4bce11da27a4bce568c772ad5f)))))))))
(vacT 135))
(vacT 103))
(vacT 157)))))),
(brp 145
(vacF 145)
(brp 133
(vacF 133)
(brp 121
(vacF 121)
(brp 115
(vacF 115)
(brp 157
(brp 103
(brp 135
(vacF 135)
(brp 140
(brp 147
(up (br 142
(k 9 14 0xbc9a6354332bcace08f5e5510c7b3a19a5f4a2b3e0b2af2ccace0b52f459c28abc884a8e12a224ad334e11451522d42fccd3acb703c59d2d4b28c53042ae5998616ea099a31e16ea08b551451cc1b5e2d81a4ad11266967424334514c696a5198b0fa16a1463c96659c9914630463cb50b52dc8f424e30b50bf0b562c504458c323ccd3bc23c0a323c3c9661265fa1217e59c23cb5146619e26aac20ca9a315ede8d33025a80eb23c71af2de8bc9956341576148f38471af2655993342944f85e56f03ac6caf2538c3335ad0bc86a986deb06a88bb96f05aad2cf81825aad25458305ab2a08f56cc33354918d1b20cd306b795f545414440e32dd69077adeb0965042435e5a8c133ec09c618d5f4f158466cb78c98718c14459f17d0e3424cf93f60c1826a8d08d097d6ecf159d6956c14ab487598108f302304cc9e21a123c888a5182758d51722fa7897e08491e778f12c56967cb286c8b09d618d4245a85a982584be9e2b3aae19363c5b8c90af5dc3ee18323dcf3ac2549f8a315e78ace1815bcbe9770a5326324bbb3e18d30ad099b2ee5f457ace17973c2346486c8e37153f60d5b0538b134cbb822ceb1e2b3aaea2a4a0569c2bc82f2c78c95156102d5615147883757d1aa65428a3057701bcd124ad7adeb29710b51516556128d910654dd5bc02f451b86caade5eca70d55042f2a282dd6f634b558411e3c57924a0f15e4d355ccd0d918d2ca302caac20d928c5683c8af0e31d6364a7099336354569a2ca87882d4f11b2c0a4a19f3361e24b8d9684bb8bd9ab1b333e345eb18f0d92dc52b86deaf2a294159d43)
(br 146
(k 9 18 0xb10b51b2b085bcc15640c115e5ead215b2ae565bd0b0b1a5a591334e30568c119a38cbead22d2ac8364ad056ace27c23cb397e6bccd584eb0b785eb02ac85e8a90bd6040912f5a52fa5b4c690211215a5a956b09ca2b2159284870584cd6bc15e4b8ac96f2ad671ac28a31231aaf90eb38b797d2beac8cd2cc2d65f4b32ce564584be959272af97e1590c6ab6cd98b33e65d575f5090b795657caf0909451b4d30af394594b48bd2da2be25c5659f5f4c10b4ab215e90828c7d6342b23e97a17e63c589595b4b50b8858a22b4857cab9264456115715e57d59334e30ad98d5a427e5985dd93146264930cd2dab5ac20c69935acc7adac4832284b1a2be56ccd09f96627e55c9318d5ad615c40a165cb38bf55c376ad9432dab484f847aaeb081625dd674e4b482c4bbacec8a8abe9e204b8cd4fc60abe0d7b1ab28598528b76bc2dcbeaceb4ab619d31a16211e4f98d5f569051a12304332dea421a625d6759557078afa5a5453d40970b59a666b16b085b4b0adeac819a5a9162425649704487d17d2b245897126cb84487d0cd12a458935ac3349091e698b28a12fd573bcd508b15b28655cc795938c6646a9570d315e3ad610b797aaca4216d38c5b456ade2c25642f25a9c6c09820d31826a83056f09f96a30418f2d53f18256ac27585a88d0b51592b6dd9575b41261a62bd592d45bcc59832eeb297a71ad208f1465acb518a35459cac8ab96f2c25ad8d15e468718af1a60d32d4648b13d46aadaa28b083263396b584ab97e1810ad31a55dbd5842ae5ac07b604b534246b1a5b54559c0916046a97a5b559394f9)
(br 162
(k 9 15 0x2f263495162b38334d31cabe82cab392a1625dccd00831a6d68b129d6b16a09516656a8266ac25b83946e9216743445a8dd28c2b2bd9772d217d2d21cae1906332394ab06e93219a59cad34d6b0ac9ca2b428c569ba68837a5f5672b4c89590a71b20f9664a315a66af270a8616b22c2fa378dd162332374a360c1427281bd993025a451b5a5f4c692a2c4ad0569ca33a7a91a15e34c2bcb59462b4dd59d3915916e2fc31e565932ce0fa5b88f6540d7b065581e2ca96d60c8f73c51cbd9672b2519860e52dc674b3ab2a086357d2ee2b2d185bd592da322564bb8bf594d155c18d24c518cc96d295650be986d88bb97b2c22b4beb2a17d59463c38c72afa6146156d1bab3a829c838c72b2a0930528d62b5952b25585dcb4b2a4b9a2a185659707b0ceb388b0df98b19c628d106d12a578c29773946b0791b22ce578568d95445f0f91b25a43e55130a31a1c246a7e4785a8c6961162459de045b16778bb9e216719f2cc6d0871165f459b167297e0b11ba4581bab2b165f42642b46e90221c62cb686e96d59c710cd1f58d714594be985242334f505a90e3e4b4a8613219a67c2052127c0dd204a399f2cc5f8ef21c484cb96707d17c935dcd35acd5)
(k 8 14 0x2d25796a5446c9462ce56a862ce14671a7216f17eac85296b4e4a88be96b0d164455cb5ace2f65ac34c4baaeac8294a32ae5fa126a82d4c10344af564a08282c597eb08bd9571a2718544c6ab20c32b4bf02faa0ad6bd99a55a220b521c5acc32ae2ae66821d570890b095769468cb5b1a5ab3a2c25ecab95f0439a62fc2d55f634b3564157694386b5995635591572f69cace6a8a18b395917eb084e416eb08ad2fa5998d50d672543055917e5584c9c616b544af8b582d6c58d62c25bcb59665fb0604ba86bd85eade2faab98d59c5ecab95116733a8485bd9d0c2a12b3943635593556539455c1b24e5413540cd12e28cc88af8c595f6456b544a09aabe85acc116e50c31a31accace9c89c8a88635390ab98d2652134d6b0c6b5e62cb38908ab5ac17a9086989759d57424d5594f5)))))
(vacT 147))
(vacT 140)))
(vacT 103))
(vacT 157)))))),
(brp 145
(vacF 145)
(brp 133
(vacF 133)
(brp 121
(vacF 121)
(brp 115
(vacF 115)
(brp 157
(brp 103
(brp 135
(vacF 135)
(brp 140
(brp 147
(vacF 147)
(brp 163
(up (br 166
(br 162
(k 9 14 0x41b3a31430a419af5ac1a25ac912bc9f9ba334e31b216b6bc32a688a5474668d098a7883449519a1422ac628629a2d18584beb3e1772ad3f5ac1e4628cd5e4e10669de38c7a85dcb28b14541795a567474528c50478831142ee3491d254cd384b708e84799a77830cd33d41a559c3369f9462c4910c3334e12b45dcc88f51e21c21c27a9650b126ac891614658458b5a3e4cd1772bc326bb9a627e2bc2cc2cd673847a8f235e579a64c8be8b38b13d42c2709652348b5ac2bc70c28c5291e4b82da508c51c2254af0bdafe12ab58a3544ab17717f6545dd791af08b2eecf8af5acd330c374708162369c60831563c9c2578ca9790458af26452b22789a20d58f23566982b479585670d35646443222d6449662b5610d33222946dcd5a7ebb99a7d9aa04a96e7d80de7a91d2542c4d50973366291e36664cd11c6bf97b0688cd38d9b2d60bcace4bb860c8af2bf83744a9a25acbdace5595e2ce06d354588cd6b41c2488a924221c112b099a478bd8bf97d2f6cf9935acd31b72f60db8c8b26c1ac2478ac86ab22594d10db9932f6315835ad5106458f5e42d2ac8d9b22bf8bfad61a55b4ac8d197918a5fd6960c64432a588dd60cbf85846e9915fc6c583695674fcdf)
(k 9 21 0x5b8df1464a9493356918248405891634d153848f2a20df1de384cd35603346923cdf0d591e7098a11311d18a47afe11d3bcc28c560d510b38b59791792accd25417f37c70ad262a7eb081be3ed590f51f63bcb10ef1493d57d2c21ad5ecbc97103bc6d6b45781be36b5a2bdb12f26543ecbd2c4558831f65e4b88bd6f4d585194917abb8b88af29258afa1ab1564fc5792a0f24fcad05c4ad14a2cc559f6bb82cc8b0830891b4fb15e58b6a0d327e28c5795a11231e9f96627e15a234f908f27ea49c215a4fcef584cd0b899a095384384a499ab09b2b4811e2345099a6f8284479a6364519c22ee2cc63dc30df1f60d120c12e5888d11e6fb6a05190615e6f962e1b5604b88737cb134d690c155c322e19a30ab9be589774fd15057ab20ab03c9915a46c9f64a82dcfb224508c89571b25ec8315e668a30518368833647c99ab08dd5440ad1662ac628f222c608d312e1a237a508ad0a118a3455902ac6b63d7b166544af0588a123ccd37c10660869986041916b58c3334ef484d506f83ec6f9aa6982bc6f8c898f3ecd54fccd17b0df2f23ec5acf516b594b12fa03347d96b2c489355613043447a8b58d11be2645ac6fb4a6e814aac8a30a3584d51593d4c115214a1692551d0df1f6584d5335510df05ecaf37c689aa909c618214629e3ec689825293518a29e16b2bc699863443345b5a50c8ad63ecbc9a6ab83ec6296214a30c5981a4bd1122f260ccd98f2fe588bfb464583ecbc8da1422c4bd305bd063dc30b125d4f1a219a25c589f6d58b39210fb6b43356b11e69ad2322584bc82fe4f97b322345a356417b5c4a10bd584cd54429457887052b3e2d6438af59c2d611625cfb5a4b10459695e40b12256919155cfb3353f354f1))
(br 162
(br 106
(br 171
(k 7 10 0x2d5295e4b097d17d2c24b85dd7d1292eebc9613342d45e4b55b4be91616a6f820c59aee08f25c41afa21220d9b28c106cc97d1f666b220599462d4990c333a568bb8dd04b9be20c23cd34257d0cd3e52116f30a0d35e47d841b3a6685883b8833145a8c89852ccdd0689791bd5fd095f559)
(k 9 16 0x1cad18f614624c5f0ee2bc14637c7b5bc1463d46fa124789f8b72d4930ee27c1f4568a118a5185c8b718a4589f8b51be0a3116348b716a8491e0c522c28c4596f42423cb796ad78b62f237c5dc589a20df1e25882c4569be1622d4f14248f0b11721624c8425690b559d1d07d1b32f63595e7192e0dd5bc17964d9108f2f22b462a42b28344b10af44c68c1623e8f5425af0589a20dd1f45095e4759d0f11ea628688be9292cad18c8913162848c899f5dd795a42fae08346deafabc8c98be837dcf66d6f03e8a12bc62ad2ceab20f522c578669be13f66d770f1375672ac23c2c461b622ee56430c5a9baca81b4990fa12ac896d1652b659cb6aee23c9aaf20ce25c4582b5671592262c47d0b39591e49098a3b8899210c51a4ac8b723d0934c6ac2b5090f11b24a8beab22d25b46ac2dd695dccd3ec177665652a25a4594a88a88af2ce1b159c34d215e59d2b42feb486b5696141f241af22f219f5fd695dc332615692c4cd0314ceafe615692a26e8bd9830b3aee375a55b41c2374a31e233433457844c3752116257b821092345897728c789561462bc38477b32544831f618a058977665672262f25eccca422a8cf97b2ce789a6bead608b15e28cb30991c25645bcbb9671be2dd8f1de159112278831465996a1c262889863ce56545bcbbaca2261be36472b2a60dbd0b50da2ce728d91de3edad2b4212c99851be3222d6644b36bc2b2d298a0b51beca96b59c16ac190932a0d35dcc1ad627e614b59bece9ba0da0b39c2254af1790c3384a31e42c4f10448a3674b5474322106448b90b511630a3c87d1125882548915e16737c788fb39ac88d2ca8224b31727c8708618df2541f6d68da18637c7db0a8e8695791f61853edad17916f20c57b3aac99a0469466f96b16b306ce8fb5b561))
(k 9 17 0xd22c4ac99a043ada5a8c50b12b5350848b519a708669de8e86989f88e97d34c4a4529ca6689a84248f3847db224840a3424d18cd1655e47db22564b755c2ca2f6384d696559cab0598a711eb38adb262b65f4ce8bc97d342b3b3e6983e4cd2ca7d86e82d4970dd212cd94635a5646e99a484334b68335790e519ab3b421a3212b4a3a2da734374548e5224548b114234ccd68419a9484d4848a96848f3142ca5883699a8eb3a2e8578dd1674743345a51d07a9622fa334af59c334fb6c43343948d1622a4334a10469922d4384b11b4336b785a8dd11a718cd0cd2acaf0b10b12d423ccd4759d1c423c17c4fc8491e518971f60b13843351d34c4a49a96504aad2594b38d9474ab2b41ca4259b1ad2b46e8425672ca8e86e8e51672b2849515f4995fc2fec097d2f209717d29d7930a588b697d06e8cd16a5189493f2c59d0d317d26a5946d2b45f46e932c88668dd2f290819abc9656745f46e932acaae0684578f622ca716614e2ccd30d09127d99a183674b39ba19128c644b14d460c3362c4ad674b68728479f21161fc47b36669c20b3334628c8884b065e4112668c56b44d18319959c29c598ab1f634ccd6043845c8339511a6668b5019ccd664848d3684314588645513346923d1d584df))
(br 138
(k 8 13 0x2da2b55126a6f85b5352ac31223c588c4af66f95706fad650c1c22e460b22aba6abe89a97d07091e3045caae1652b46756d0ad0ac962b68af89f8a3524ac99a478a89592e42cebe96d3843865182ac5cad62be479629a9be1025947083866f8e16453550d6f02cd6d13f3742d27d8fb68c385091babe85188b0df34c314fb5bd7f057cdf1a63957d0df1ca3757b50c68c5f50902c48f5f4fb55d590a78b51b2b88bd2da0832daa79460e12c57b037d09182c8aae9a8ac96d19d0ad334b6ad22d69f85b57b2ca1625b569664109146ce8a52b433ab899a564b68166d488b2bcdd5bd490cd15f1693ecdf1460b9334ac9914242b4a18c50a32ccdd544d5)
(br 142
(k 9 16 0xa48b28cd58459c1992123345a962478c18cd38c162c18614be9f61f637d9d334d50b105a8cd68c589aa94afe0e1694778668c13542ee5fcbd99a718a78589833ed6f444087664cd1ba2f2304334609be0558d337c7799a3c59525419a6f8e10df424c50df0698c123cf107906b46d2b4608b717a51a1215a0691c2de92a5245dc518bd07daee44b3a1861126f8559f6c283c4778af6ec5b822c5b9122e4df0df28d95334d50fb044d893265e4bb82c48f0b16b489b1e6a8898df2ee179355677159d0af12e23c778a36ecc99aa17a19a779672dc354df654b55856905a8f158469433234d7967425431e6046291e3326ab3a08966433e5e59923cc0b0ab099aab8b38bc85a97f37c335575a40e1665110b797f5a4df5253f037c911115a5950b0afe0d534a6bcbe9955bc37c6cacaa185a4d52da2da355110d79aa314315bd5858328c37c1225a487146b0821cdf1c65ed111112941692f6479be6283ecbfad255c292bfa120ad5a45e45999d2ae3c863cc88255696546923d61354cd11144d51)
(k 9 13 0x16aac9aa0ceafe1be33a50cd52d5595a41a284aae19d244718bf959355511690be90216a5e4e31c32d2b79092f234c4b97a057ad2d18ce9794257d355592ce30622660cb785bcb3584bfad215769437c608ca8e34442fe57d9d355695642f6ce8bdaf2a8ada728ab85dc5899a5b8589be09f2f6908a1b466086fb563956906757f5a4bd8bf99708f33452aae84ab219a0c135619a19abfa126aad21be34c6087056b425215245fcbd8908bd99ab582cc791e26e827c52aae16b2fe6985c92e295210b88bd234568b897266a12a885a46caf2072ab20bcb4694afeb495137c544bdad60b12ee34ccd1e254406ab3a50b461a369579565575b45a49095106fab254490ade5f4346ac8ac9574246c9510d18d92345446995a1061321022650934cbd484d5594f50e31b216a364bf9aa16a2ca57cdf0be99d1b41492f260b3a5aad6588352be99d4242d40d50dabebaa17ade9654242d47881aa569c22fa2cc5a9c63c50928d9155d35))))))
(vacT 163)))
(vacT 140)))
(vacT 103))
(vacT 157))))))⟩

theorem cube0 : ClosedP 1 [(145, false), (133, true), (155, false), (115, true), (179, true), (112, true)] (rootT 1) := cubeAll.1
theorem cube1 : ClosedP 1 [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, false), (92, true)] (rootT 1) := cubeAll.2.1
theorem cube2 : ClosedP 1 [(145, false), (133, true), (155, false), (115, true), (179, false), (95, true)] (rootT 1) := cubeAll.2.2.1
theorem cube3 : ClosedP 1 [(145, false), (133, true), (155, false), (115, true), (179, false), (95, false), (158, true)] (rootT 1) := cubeAll.2.2.2.1
theorem cube4 : ClosedP 1 [(145, false), (133, true), (155, false), (115, true), (179, false), (95, false), (158, false), (144, false), (116, true)] (rootT 1) := cubeAll.2.2.2.2.1
theorem cube5 : ClosedP 1 [(145, false), (133, true), (155, false), (115, false), (175, true), (99, true)] (rootT 1) := cubeAll.2.2.2.2.2.1
theorem cube6 : ClosedP 1 [(145, false), (133, true), (155, false), (115, false), (175, true), (99, false), (147, true), (103, true)] (rootT 1) := cubeAll.2.2.2.2.2.2.1
theorem cube7 : ClosedP 1 [(145, false), (133, false), (121, true), (155, true), (95, true)] (rootT 1) := cubeAll.2.2.2.2.2.2.2.1
theorem cube8 : ClosedP 1 [(145, false), (133, false), (121, true), (155, true), (95, false), (99, true)] (rootT 1) := cubeAll.2.2.2.2.2.2.2.2.1
theorem cube9 : ClosedP 1 [(145, false), (133, false), (121, true), (155, false), (115, false), (160, true), (175, true)] (rootT 1) := cubeAll.2.2.2.2.2.2.2.2.2.1
theorem cube10 : ClosedP 1 [(145, false), (133, false), (121, true), (155, false), (115, false), (160, true), (175, false), (167, true)] (rootT 1) := cubeAll.2.2.2.2.2.2.2.2.2.2.1
theorem cube11 : ClosedP 1 [(145, false), (133, false), (121, true), (155, false), (115, false), (160, true), (175, false), (167, false), (159, true)] (rootT 1) := cubeAll.2.2.2.2.2.2.2.2.2.2.2.1
theorem cube12 : ClosedP 1 [(145, false), (133, false), (121, true), (155, false), (115, false), (160, true), (175, false), (167, false), (159, false), (151, true)] (rootT 1) := cubeAll.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem cube13 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, true), (103, true), (135, true)] (rootT 1) := cubeAll.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem cube14 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, true), (103, true), (135, false), (140, true), (147, true)] (rootT 1) := cubeAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem cube15 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, true), (103, true), (135, false), (140, true), (147, false), (163, true)] (rootT 1) := cubeAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact useT (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube1 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube2 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube3 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube4 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube5 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube6 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube7 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube8 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube9 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube10 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube11 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube12 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube13 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube14 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube15 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
