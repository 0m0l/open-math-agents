import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3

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
theorem closedS : ClosedP 4 [(129, false), (130, false), (135, false), (126, false), (144, true)] (rootF 4) :=
(pb 1
(vacF 129)
(pb 2
(vacF 130)
(pb 3
(brp 135
(vacF 135)
(brp 126
(vacF 126)
(brp 144
(up (br 122
(br 105
(br 178
(br 159
(k 8 11 0x5e86cd1d0b1af2b68bcb02319812ce21c3025a95e15ab18cd5acb71731a561cc68b48b4ad619ab995f29d6b33664cc798709b56c36666abe6f8b191d2da112244ce99a689b61a25ac5a8688b54dc1362bd6b09763c5bb0e0cd514b5866b6665447d6d5ccf3322d99a315766c689a32dad9abe64c50a3a5e4ce85c9a34f46ccd199333ab6b0e0d16cc23eb6b0e32257ace14234462824c8116e5a8afaf2b18bc8611813263f91f09916a5d97a11d25c5d99516a23aba846b3a2da9c9935cce7)
(br 158
(k 8 11 0xea0aab49b12ce284df61cb39952d62eaea13606123457c9c9426197a30230c16612e47b4ac384b94206d23c2dc459665f4b38694b88da509724c8538a98b4b1e57c5a56b37c4dcb49572ce57c5e97664cd50911421426f9771870469122be5098637d391231695ac11ac88a12e44a891354cd1424e4284990a163c5b95e2462a65b96363c54d5739c5ecf31572d66191e18f24657861cd895ebeaceb195b2d656d8f58cc9aeec09570bb59c66862d954e4cf1570c35ac59d8f37cba9b1312be850b1e33c5f46697a59c6c42ec6fb1231262cb3a7214237cb393261827228587312e08d8b5e59cb757cb5)
(k 9 16 0x2fa326c7ad65cc63d6316b0ef31ebc8df166c38179344264bd61c5ab4a30ebeabe16d2d434857d79354cd06896767458c30e322ab9323225cb8a18aceada2d66c4891b12359d1420a23624495a678553263caf211a6f8798ba334ba97208d34ad893238211f605c50df0ab9be2f655d8133c64cf32b417630c39cdf2642f66f8b39865691a334b504c8c3234d15f46fc779670c395ec785d8669933cc6a8db18730d1f0334b395ec3ad6b9a8a0b6a8a6f98119aa9863cc0ad62e6ba81b6d59be33415630cdf61d532f60cd1815ac6246696b54c5d99eb195f0c533aad82dc8d15a1775f4b50d19765e8cd52463c2d6619633821be25c5e8cd3142f4d28cd2859719530230250b221915acc3afa050a3ad98bd0d532a5accd30e30ebeb1611a0a9942618d1ad663c2b4f333448cc796b2a631ec398a30e1a32ed6b2f59d55d3715f057d8f2d20695a4cf29c36c2ad692be6f8991590a148cb995f02a8eab49862dcad1a22461164c83b8af9025b8388990ababeb699e1570e719e918adabe5cd6d174b50d2945244634b914516737cad0459731e455ca2ada23c4c98d1be59d8f2e4e7059d8d2e4559a20b3b1e48cb93cc29c458d12be5b80af48d572b657d6d1562f22ceb699e1675b4a996e5a83c8d12be0aace82e5532bec6868ace2846f4ce98a2ce22cad0ada462beb38b72d4c3234224624910c6abe468bc8c499e4582a98d2642d2bc96704bae62eeb4a3e11a578468c6942af98619e1a52f259d231ac4085b58f62448cc318f1ad62c59cd1979605530af9422da8f96756cb52f42041a2918b70b72b22b69198626e6791a11a56d5f0cf061c814dc9195f30c33caf9be1b61be36c61abebc94217715b48cab035b1e7982c6af9022ae9199e11e3162e6bc91f2042f2409426188f82457956c5e5532dcb505e58f1be31eaf8c7b0ea983cc6d8cab1ec5833c6db1ebcaae0c7af2d68619796045659d56d6933539)))
(br 162
(br 185
(k 8 15 0x9316e618618e75f415247db1346a389915a798e70c366c3441e256986a3861caf0af30c30cef0673457717d2d45e4688b563c3cc5b8579f21de61ad60669392bd770e71e636c59cb747c0af55cc351dab12c6b46685dd395b4be85a97d0b55b4991771562dcad09d15a1575f44aa3e618508ad1865acd52e423ed399b31e16a1575f4c30c32dd7718f2ee31e578bcafa7c9461561de2bd6b0b1aee2ae33e6356b0a91594e5772bc51c51d5b1775c455d7d1775642256b3bcc30a714730cb714705a95e5b9f228e31ac78c697158c2c6d899d5f4b68beaae157326bc8bcafaac9ce035b3a152334c9a3ead8bb866afa2fab8857ad6ab8c9ace15b2dac79574e4f323413234455ca716a30d1f2d661d53)
(k 9 16 0x1e63e45b81026f85699a6056b0ad47cc30ab1f230c5baee1e60df5acc316b31e5b91a2e2605530df04b94237d713541be63d6d09c97537eb686f8d167567061ada2345b4d108d2d411abc9aaab85b57931eb180b518a2e5bf356c7ada04995ec789eb66b389cac63260c7ada9c8c7b26605575dc4e4c082048d16a6faa6c39ce0ce88b234c508b33455c142adaee28eb38668df54c0a91466faae272334284c5146678469472ae36233eadaee1322b446ad657b362b614e2da6348d1324f56b0df046ad6579021de498b5ae22b6a9b0e618a389914715ab58234b337c2b45eca115e6185dc931712cea398f06f986a98619531572ee63d9d31a335796445ac705670af2ee24c4c97130ca9b0e6a862850a7a2f20b3af25659d3141be6a8c330e5082cc6f2b24c8a918d2f2564d1234e73c42ce1572b4baaee5a8b595729c6882e48d05491a5a93217b37c3626686f95a2ce5ab7e05795a15a5c91a3c437c5a99acd8334a70bb3025aaee6782749904c98755c2a5672d42a423455c992d4df02a499234d139c2746882b4ad9be5ac68b366d80e62ec6f96a16a4e8a92640df0bb1be5a8a923463c5793a4cb62116362448b593a284374a9132ce81cd2d581275753e411a2b6e6942204ad92a1a428c578adb623a84493a1a936256c8923451cb5977284cd08fab65acb39521ba6882ee449e206f3c4519521e4362c09721722a45d81e4ef1522bcf123459c234579e215e668358ad96b28e549bebb9632ae2a4b39c91e20493748f9beb69020a937c59c54844ada668d25681beb58aa27437c37c224af28e7895a0df15a66c812d4234d11c40bb2d46f91a2a422c5c93a23e6885d8f116b2ae51cdf15e0f12bd770b50e62a46fa3e0df1765a99e5693239a2d419b204ad2a415ae6972344604951812757530d7d))
(br 158
(br 111
(k 7 11 0x272738b49865f46046d1912d25f45d17d31a32236861a721748d2e43e40aac493930c264b917536ca105b55f08d51cf92a630ccd0b58b39ce51c8d0e70771b339d7d2645aca990e1472ccab08d1326196a2be2a6c397b0ad9b63125ed472beb48b4ace1872f6b8848ad26356b0bb0c32845984881e46f154b95d4d5)
(br 181
(k 8 14 0xa115f09b06d23cbb0b891e08723c8d0d291e4d95210e136a997711e788468bbafa3c4c695e2e218d2ec61da55f4c09724c8ab953334322624284a3b3ab498d0a15c42ec9919d166285753541e6cf8cf9562dc2f417acf9aa2ce1aaab9762d26696333c354798a396e9f8669de4583c42f47893ab49891762f65e9422a47133a0f15c4a111627448ccd19f1ccbdad22ecd5067d8d2ecd286957d17d634b89e24c8c38c3afa634bdace16713a5d8a90a13c417a788a135575033c478e25e99d0af17a2a58914701acf12f4cf1de2bc99604c30c30bb34a4698104758169415ed88cf5f45f4c0b2a4c85d08f19e1321864a8bd09905d2ae5d99e09913caf60434ac39572f6afb1231e4fc2dd1d09f88f2a45d97a17654c5dcbd33c30259d9f19e57cc35d4b5)
(k 9 15 0x2eaa198933c9f82ad4317d5d49c8cd1632dd5f1751e627e738810ba98957cbd1810bb624cf28431eba95728e54c17abaabe2ae1ceafa721375d45dd6909533eaf8a3aaec491e067b225f4798e72eeab9471632e25b4baaa613958c55d751895b40d9aea67a72302c4aa65a8c08dcaea5f56765431a6a8ab95b18158c54d7118159c2c6b6abe2ae33258d5f5f4b52642ccb49631aa2be39d572a62b6275b115b25d7d322326b887397d604b38a11391b63c57d1895b4b89672c67380feaf95b3e473a4654c2a6c78af2b634aaf97d5dcbd0af9935c4d52642865b8d28bd57c1324e48d18154d230bb857b1219b23c57b1eab8bbaa60a7204be8d2899272498bb96eaf9ce0cd0932a49cabe59ca995b2acb561c1e2b88509432724a86aaea35655c6f0baabe09550c5a5472b6cf85f54358c51d5733c57c255573bc2aebb8c08cfaee5c54719f58ca98c49390715f41265d9395d45d4bd9565c55f23c1b35f4cd95b5d433e33d572ea2462faa3b02b3867d675c448d630b1a860bd50d7502dc956bd7b1632f62658b0beb3eb38ba8c5af62d57157db102d575302ab8ab86aaea525772e22eeb685d4c0a8e19eabace16a3355365455c2fa24650ab650cb389cac606f102bbaae5795313909cb2e136d58cf9262ad43036d9b2846ccad92e2721dc9305092e1391dc9313dd31ab17512e35427b3e2dd670a7272c584c85a859cb95b4baa7232e17a9c92e3c46691eaf8bb8b915f334ef61cc3)))
(br 182
(br 156
(k 9 14 0x63d8748c6d8cf0d113363c6f89b63c5782dcaf5dd8767461d5f06ad87346af86b466ccf234c4b1e15e18648d995dd790af8c4b0e61867b1e30ebba3e062b0e68cbc9ce0689e636d8f56d3f0799772be15f61d230579e65dc1232bd873e437ccf63d5b59c2f2af833d5b63d630991be30d8d0db62ccd830dab11f36c5b848cb396a3565b926c386d85a96ecc8ab57c57c57d8763c2dd7750c18726c644375a9069334c31bf3e4c4abe0c30c357c4c936cd9950c395e3bc1debb9ce0d4a3e62cc30cc986bcabe19a798bc99e15f644ca9b64085e57701ad7730c798bd61ccd8bb8bbaf22f2cb83e4990a732e6acc30f91866db0eaf866b2a0c5654af99e91811e15ebba4657cbd0a708f32a5a9f20b5374235951895e45a57733c1364e967136204a717613a5798a2a4274d108b0bbb0e478af10e26cb50235132c65dc8f19e2bcbd39c19e5a8bc9672e4234af2ee62cf363d570cf0b499533c8d029c3d1852748d1321575a4b39732e4234d11332f4e719b0df39d5f015e738bd63d335dc5cc336bd8cab16ab85eda32ae4cd77177336b395f30d59)
(k 9 16 0x6256b2f4624b50bd1892d5871872cc08b55cc796a312c382dcb557c2d4b32641a22be2acb51232fa30cad7b41e25f58f0ad57dc504c8ad17a3665aaae66cafb120bd16ac4856abec385a9a530ebaaf21e62ee3cd7917917d2d4e71663220c35a42ad9137d534cc11f5ccb49e61e67c82aec8b1e5ac5ac688995ccdb02b5792ea2f27c96e2ea6dabe19530eba8b3826cc52cebaabe1a3172af97330e4c811ac799555cb9969674e74fc266558b511a7989324617d1772c6d196a2b263cbe9be5accf0af9be61cb59b617723a5a96e2ce102cc89999f03babe5ad6316b03bb7e6ac8fabec3c026195a0691021d43695215e2dc344af9862d26293a15f15f61cc30e74cc2bcd12f419e2e8548c32f46a48115618157d712d423abe8ab986186918918b3aa666d690c3302af82d2cd95f30c57d1d61c186c39711565a95a2ce079b1eabafa0c333e18657aae918c097131ec3861da51ab39e47d8131aaf932e28be86d8618de8f736c2a4689cecd85f4ad3cc1126a4c31e633d771790cf67c33d8f0c32bc15ebe9a291aae0738c31e6abb362ae919775a40cf1beab9775a455d232e663d536745f4b18df9ab246c38c3ad25ac5dc738f34cc63cb18b1b0e66c7b9b639c799230be9ee48ccf0bd246c78c78cf1be5aaae17637cc0abee68102618df3744881c42ac912ec408c797d37cb503989197637cb50fa96abe93239a69c5a82d55748c245693142ac36cb31761ce5a8b7345990bb9862345f56b33613363ccd96b2245dd690ab9a2918c78df2d4af6243c419e2f4f166c675a52e62a60c355d231955dd691772d423eb99232d2266695772ce5589185596aaf855d8f09316e31e24cb5246af8c7aee5ad875d543))
(br 142
(k 9 14 0x5f45dcc7af25ac6f864d733020d1346beaf634abaa8e2fa614c08d2aae142ba8d298d2ea604695a750d5f0b71a20995e4d50e737c264bd4fc2be3989f8ce8c5a7e132c0b4a302c283bc9fb3ac6ad6332132c69a22e25f4c09be1a2172b58df5d53770c389750c6ad66f8e71262f25ac2ae569bec78f30ba9ceaf82d6af94e5e4b705b95f5d4b513f08f67c398973545e8ad0ad2a5791a532a17964c54aea5a8ca8b5859b2ac88b597b6145ac62b3a1525d45cc97302bc94e15a1c513cc49422f211ca9054b125d4b50a91a33bc116d1b3e302af8e617967caf92e6180f26a96631424454b3a18a0f215664c91355790c9b225a9bea3851d7d32a0ab22caf85a91e2bc2d4b75ac5f433ebda8e0af55d6b19f564a9832eabad616acf97b57cc30d50d5704704b515f0b519eabb162bc9f8d52a651ca10792b454b3a18617451d7b16a6294e0479722b4d51472a462cb51a51522d4c537d375a434a604bead65dc345631572d6c38d397b17b3455f1a52ee1af33eb5afa58c2fac08c3b12af96a1a916b2dd5f15f5f4b318d1632d634ac498d61c18f61d891a56045ed8d5cc30e30eb5b1216a4c8b59872b57d50c57c3445ab0e17a1665a9871870d9abe5ac57d872dda52642d43ccc3932be83c8458c3b26d29aa1575f4ad5e549)
(br 190
(k 9 15 0x17509b2ee738bc99e30e33aca98133e5dcf306fb0e6fccf9b615e33d230ad2ea17ac49b50c58b5625c10b598633c67cc797a3cd9d4dc0cf1a330cbcaeea1ac63161872f461c388df246568d10c315a5a8604918b5735890971b567cbbaeaa1abe56c2745a830ccd674ba8ca98f44c2865d5950bab2acb95b30ae383dc63ccd674ab8dbad664c3c45ab1236abaaee13a1122a4cd16b2f4186ce95a1ba2d65eb120ba17a388ad2d5810d5b3a28659cbab2a061a866959d68c14368d5f7346245a99d61468d6b0a19a517aceaf2cfa8e1c12b4265ed09932655c5693a3aa274d2b3a17b2f456aea33433c0cd2344095a6f99e2ac15a6f9b63cd9b133132bb85d4bd08d3444e9ceaf9672ee60436a6756967c69c2bd774cc2b4cc8668dd15aceaae34eb18704ad5ec33a4e98d34a4c856848cbdb465eaea61a860ad2842b58b066b32ce86887397aba86759f326bba6eac857cbd0b50b555cc68468e716a4e8cf95930230267cb52f4990c3943187286af8a198755c67d7930c2f6ac96b2ae4695a15f61c61d6b326bb8bd866479a6616a16a4cb02b586055f0d4abed2b0e2d65e5731770b35ac2be618e71e65dd8717737a1b61b65eb3ebc85a99eab8bbab6c482b45aa862ae17767caca865ac5accf2f433cb35d549)
(k 9 16 0x8739c55822c4e4a739c8104cdad32ab49f2102618c285589b94e30cf10c31e4cfa864fcb589fabe1864dc9994725c2ec558590e27798628e539673c41de53b26b48458c30f2a49aa2a430c1a5951696b4b908f85f2ac438f31b66881c43129c8ba73824d393e415b4e4f9065a724096e15f204c32d454c32637c5a8ba1be3499e16a798c48c5aa65dc5a8452ac114c3078854cac95f30ca13264086f9b61cd64c37d690c3284cf0d2d6858cbb85d2d4b70ce845b9a3c83c8c2156116788e22e437c614c3266508789792d62f2a38af94737c3c46faa615f37cc396b4dc37d3f266b48458711931e549354ad05eccf2be47ca10619e211651c9f942bc8c08c0a6e4fd6b09d112688509734cc22c355a50d10d15e59308f17933c68823d9f09b33cbc98678a920e218750c598c211e5496a1910c5b1e67aa617718130d871635e55f15f266aca7228e4fc12ad18ce8c23462d650a6e322a393930c32c5ac9c986e681e2cf98623ebbb0e33e05dac65b99368ca39772d6688de9870c3abe63ca38b1aa6e696b2d42a633aac94763c51d3f4cc6b4684b58a3b1e66c57ca3b5acf95315362d795a4bd)))))))
(br 115
(br 117
(k 9 15 0x1666f91a4695e2ec57c9717b22c4a8be88d2a41543c8a94f45f4b485b9424e986116152598312a99635e45945996d4fc37cbcabe468a49472be292be9451532be9e8b995f2fab28fa658ba8ba8b19530df4fc5a5435b450c4e93213a51c61d435f462caf85b4850855d4df17530d3d36c15f5b44cc5f4992cc8d32cb90b19321329f93909d1522924bb0e2be1735d44ca9217554cb1a722fa5a45a5752a6a399627e998a391f0bb13a25d5f15e6197a26e4fc57c0fe4cd7530ea983eaf2ba93330e2cacead227e0bb266509795d5592f43c432c99b9a1331756927430c59437d594fc604bd8ce83f94e30c244549beb4a8e50d1d1870b9ab227e61d656754518713316950d390c1ad258cc3a7e0bb35637d430599be2dc53a7e1a750d8757c4ccafaa630ea2ada628564df2662665e8a9050ab22662a4bd2bc4cc5e8a72c45b8a299633a2b21622847150c284b703c942af8af95362425c58cc0a8612aaf85791f2ec9d0a14e4c3374152515630b118a50d7505ea8eb48c5858d4326eb49495f42f68e85e89d5d4332c98d49995ec5d5635f55909114516327eac91ab28bb94518f2b29f899aa630e5f5490b9b1e5a4c3a86b68be8c4ad22d2286c393f5b4b285f5db17d3c5751871592ca9f96d2ead282ccbc98d4fc595631a95d53957cd1)
(br 120
(k 9 14 0x2b22be9f8bb0c558c15937cb114313a2c6a49aac6855c50c204ab98aac93ace8a4859a860c3564bb04bd635e4af169143312e6aae61c3061fc5659d5e4c38599433453f2f416732d3302a5755a4df2ae1790c4ac617a5d4af3442a46888d37d6950c17762432ecaaeaab8ab8df57d495f40af34458c59cdf5f41326887797b2c4cb18a30e6a8fa15e17d5ecc38c795917b5f59d59c61cb8aa62b22f2bb8c3afaab8628beaf231ac3ac646a8a0cb1955ecb50af0af32ab185daae618d50a761c55cb38b497d50c2fa346ba96931a186c3962af8618b32ae54cb3851cc350cb51672fa2be16aba97b30c5d9526fa7a15615322c5796323411a5984eb2a2fa998a293f5e4cb187149286c48a19452644e97530c2cc409be4ccb195706face5dcb3136618bb04eace58c5486f84eaf2408b395322c5c4c1a7e11a599965a8ab82649b2ec2cc9f96732cc39332f459c102c48ceb1e61c2bd7755c5655f0abaf231e356af9be0c337d871594cc30d6350c55c24d591791beaf8afb0e22d3f06fa66a98c381bec7a7246a8a628332b3ab257ca282ccdf50c4cd5309728ab18618b355c2b255cbd2bc59c60caf8852cd3f1592a62bcba9870af55d773456d)
(br 93
(k 9 17 0xa4850d63292af9670cf1b657d57036c5ba7aaf94917b1cf12eafa862be3bc13a779b648d570c58679425255f0cf0c312eafa8616d48d572d45a42864b85d4c55cc2549357c315654fda30b1b1e26e9189c98627abe847c9d50c26e30c50d7d275590dd5240b72faa18c358c27c67827c59ada2e86e8cf5f461aae5ab2a0b6afe0b758d5f2faa48ac86d8af99eb18bb8b8abe61a8617f5f4bb94317b59c674b1ae6a28a1818a5eaca1fcbb94315e628a199eb6a46186ac82f56d286474db05a85aabe6956d5242d461833ede962a4afa1b656467573515570c7ae618ab480853151d0b198ab68bd1fcb8abe1262dc6948b35464463d730a757cdb4fd790db1860790db4fd8317530d5f165514156afa921b6a1816acc82d53d5d55f2ce1869b8bda8a2bea484d8dd186abafa1ba0795a4c50991692e4588dd6d45259f046abe55cc31834dc0fa588dd5f55937c1627785dd5950c13acaa92177565571631b32c6b48b4859d691626e84685dc795a4c509c8993145cb4aac9915b41deab85d4df15e58d435f533)
(k 9 16 0x4cc61afa0c34f430d4559c5157116751ca48ba8d114708ea8eba9962fa2eaa393913959cc35a40db61d4518d30d530af2ea186186588d516a2ea2ea598be93d0b55d4c32a55713d0c351d670d5187122588b502d4c34f4a954d8918717d27a474b308b30c6f57d27e13632abeaeab4a8e52461c4fd455941ba51cc319608d2c489afa046afa589662fa19e6198f0dd2faa3936ab88e8baafaacaf60be98664cbd8374c361d4518f4cc54d59292061afa18730c8d13d5a4b11ab2ea61cb90c31362ccb50d117530e5c8b568c2666584d9866eaae0b32e45a4cb4fd6d18f169116d195903cab29f9452a627e63cac9452a61594e455d3727e51c30d456748d02bd3718661d5701522159d2cc674c35a547474c50c3b660b51a2beaae54cac826c4f5532fa5b58736c15eb39872ac0d6ab8d5aa6044ab2998a3af661c1ab5d479058aea2643c96a11a578509baabafa6184fcdb0b34f4558cc98661c564af0b3ab2c683443895ebe86d9590a916abe9475d56950c1ab5b4c6a8617d26c2c4549861fe5a8d54f46a41ba61afaa48a18b68d5afa4e42e45a8d54f416ad497d5258705a98730d9f04f58730c61cb35ec670cb16616a6183f9620c35ecab0abada6289e9aa1651694f44f42cd435b455ca1afad9b562861b138a9e8db10227a50d7d0b5264c30715435b4c51aac38f22fa474b68cfa7a11d2daab89eaf62dab3867cbda7a508186cf96250d7d6cc2cc618bc97d26c4f4a16ac4749e85aafa31ae6ae22d24e4a997d0a19b62c45a84d9aa9eb0eba860cb918a3662ce8e93d0d9b0eb68d8ae2598cb4fd5f))))
(br 145
(br 123
(k 8 11 0x37450c50cd15b45985ad6d16a5b850d6d6249e85ba922cea184d9deb58374524a1ada5a8b96544c91a58932be97a4c8b5162b6858936286524ef15abc8a38a98b6b1218928cdd50c77855ca1ada5245258d234b29a26781e2ba99e28e2eaa496e05ba924d8a49562642dca74f42f2a48b5a860ac9369baca0c4a92b5a7a5d9aa2ca61c3c84b97928455ca38abb0e58d7d0c496d4f44e5570bc9635fd4929c55cb184eab217d50c61d495b425d65344db)
(k 9 14 0x1635b4970b693d0a1ada68ade518b68d127a5242d268a8e1ba147375570dd5bd432bcc3057cb793d30c9717b1de1de1deac94918750c9eaea579aa16f1aa57827261ade5181635b4972ea2bcc31aaab996179030d575b462d4319c4f44e55922c136a995716f30d750619365b45b4c558ca30ab9491395bd6d046a7251cc50b6ade5ad43058ada062a72b689916a468ba8711390e2b68992f45accaa7abd95e678a496b0ce986ad8b3a8651c564654ad95e32aa9857a7a1472b250d9d15abe85acaf2a6b2ade27a54cb28b393d2fa524b295ec38355492722ca2ca354c332a5ad3d2fa15b4e56d58c6c41ba9c8f30c536c15a618db50d6d19e69432c5b4db19e30e15a4e56d30d9d09f13933cbe8539b63545f49c986ca830e62829c974e4db1aab2aae668b795f0baa922d678a92469695ecb3a7a2ea57d5702543eabe9e8ceab2b785dcafaea5bd4330c18a2b2186ab9632356d0bdb125b5490b7afa57c4f8af50c525653442da2ca5b4af97d5ed490b3868ab6b6a72061ab6bd86196b58c2de6182656b58d5f4f4524235652fa312b686189b4e5570c4ada16aba830c68ada5f5570bc96b5d4d550ccf008d10aa19a204fa86ab9632d4cf5b42faab96352459cb5a7a189524312a493d5ec2e29e94919955d5f2c615b2ce9e89ea86b782b468ca4b124e5572c60ab50d6f15715750d9d5b4c337430c2c43f85bcc350c18a618f2cc8af8152adade27c5e45bda357cc35d41865e55f15f17d27c284beaeaab93a27a524ca8c51495e56336cbb))
(br 120
(br 106
(k 8 14 0x9b94368c75450af26543143bd370b595aa1b3a2860a198e3dca1342bc8a1ad65e8a1b1a050af22f2568bd51c51d5f2a61472b4ef13a6197b18d57c07d22cc30c3274c515f0c3314bb4dc31aaf97708b33c5e547061dcd33a50ad6a1ad230e33613ec3b1a2f433cb998750c634ef5243dc5ad712ea2d6c28e68235590ad11ab5865b1e54d9d5e45dc4984d89354cc78e687799a6f4ce82b4b16156b61c2d626c1162bc6f2f624cc361c77b1a0df2ac2f66f9360ad5e4628b995e6581163c95a1be33d7b16b26cb30df0a39163344baf62ae18abd95e6186f97b057af65580af33d6b5ecc350d9b0bbab60bcab6a39532345e477b1e12663c9b6454506784e88b30d6b037d8d5a463da918d1876d5a10df09330d9932230e30eb5ae20c898637ca116659d7557c0c357d7115f186b491a18630624c264c31f42645591e77837d5f15f5ac5ac2cc9316b17124cc361c57cb594718b37d6950d3d)
(br 127
(k 9 15 0x17617628e458a72665882848313a2724584e8af5ec5b53308b29257d8730c514a314526e52451c142314ab30c9b95e03ba8a46889106578a48af22cc316b1863125d966b78c48c516d2ec30d5f58c30c56cacb2617557d3d15f58ca498e16f2f6a2862ac64dca49466788d8af93f5d409d3bc2cca92f256c5bcc3abebea9217a2bebe8bab1aac82146383591a2f41649d14a9caf2046b7e9cace3155b04e8afb1659c2acb399d2353916726559292b685fc2a4ef5f466830d6327e4682ee5d91a2c6beadaa29a20c4a720c55653f1ad57cad28e31230668cd5abebe8c398d0a90d123462431a5dabe56afaa484695b0a359c5f46345ad9d2342b6c395abd8568b5b0e62a8a15b2ea61862cc19132c42d4ba854b0e61abe9e84f55f2b627a26cb10b52a457c5889f8b10b15149914533a624a923456ca50bcab611a9f8b3a8a524d116733661c37ebc9674e459d590c74fc33661d6b524af95a2ce30e0732c55f4fcc55b4df)
(br 103
(k 9 18 0x57c58c1265d96a1752d4df0f71be18637cf737e51aae5ed9b063ac6b585d4df15e2deaf956b68b68af9261a2ac8bdad6b486cca198f055a862b25dcc30ac976176a1abedfada0518469be30d595b58d0c78c9b36ad9530294bb6642cc5eaea58d5f0c7902668a9b1abc85dc3663355766cb1adacaa722be315371571eea385bcc48295790a318e5eaea2865d4af1756545d58d66c2c6c4abea4818ab6ab251d850bb97b1530b558d8f28e28e6191a19a4d8689de2ae19aac846ad634224c3349b0ab1663445a8c315e5ac8d5b45d45dd6d0bd91aac867cab2f6b3816a7b9461865797555d430d5830c8d2bd9d0ce9162725796b5b4ba98acda8a3022f6b885d8a31750fe57c4696a2be5385a8afac64cb4608d2d457d471692c4df17519b5b5951b133a15e374668b697a4d8b4a861627782c45eaeaafad69e8618bd962ce91a3444a8b519a33a5e4b58ba1ab0b33dc8d264a4822d6b16b2cc55d796243dccc82d5992653d0991de0af5a58951c0993629eb32af857d3d5d45ac265452da6241865dabeb186245288d07b08d5acbb2d4294589be17720c3d8c4ad61be59932176578b1862467d6b58cbb22c58c58caf9764982c645ad619b2be589be4d8588a10712d452824d5f1325dcb78a52ec2d6b795e15f2d41baafb566f8b18389752d45daae1062ee5d8cd95ebd98603d90666cb519b17720cd106e88d66cdf186518b382e8b79932d41757b132cc85b57b3265a5bd1775d4ab50d7d)
(k 9 16 0xb5aae56451ca482dea1902b68bb9472d62dabea8a568655594e451c3e8a998a2b24e8a393d2f42b29c99a2a65dcc3ada03eb12a494327a2f2334c3adaaf9d633250a7a1269c98930217d4f58d2b2614b689e84bd8719d5ad45049a72af8578b3a7228aceada292c491a0de4dc2664f86f61caf87d05f4714f4a294228a9793630e1631462ac54c8b31c6f12e1260b527a388612da5e8c3916578b89594bc1565b4c704989b31cd89875f4664d898725d5f50cdd01432f54971455caf9535b45b5691c457c54d570a50a51772a451afa0a913abe91a65430ebeb1aa485b55f2ae54ca3ad2c480ccab246b3e33e52aee13a11b2ac8d57d3909d1431395dc2355f2a6b69321de0ea548116be96d1c48d0548fa2341b48b15e4ca8a6883bc7d18a17d1bca3852454afa25c5f4b394631a458a48a92744e56d294d1050c18438aee579a218a32d6f0eb0d15652f1790973445d8c757cbd5d44f4b4967065d792e25bd4514a1b328656aea0b36446cc5599b59cb4adaa984f55b5f45bc2bcb3b06286be85889b95abaab233209c94accace16967cb79490c4979524b4a36be81765c56d50ca4b562862ce52816ae29b150c332a1b12beb0e1695f4bc85097d2b57504c8265b12d57d2ea9eabe15f5b455d530b52da2fad299530a31215a2357d30a6558752454c5b5431431532b5495d42c45a8c39329e8379c30e60d6bd8c39160fa5f456aea0c24f456c588bb234ba95ea2ad63223742e26f42bd45356569b11321815a5895f42be4c8b51529e81f4b514a3145f4d59692b57551cdf))))
(br 155
(br 178
(k 9 14 0x2a6558ef16e0b7354354df06f9de354cd23430cbb3546387596f2dcc70a491a5d9a21aa162619be0f34e44e49715a354cd15f3126956f19a19abda9254cab07798e2ec5b8469621763ac4697a06191a31eab9de2b6bd8ab3359d16f1be30cb51f41be4b9772ac5f5592ae778b18ab57c1aa3449715e2ecb70329363bc25cb73342ae4bb3a1d61860619deacb3a354cd11330654cca95937c8d07faf657c5b96a478ab97b05bd992341be2ecc31e6ab9de1633355f1592a65586655f2d58b05d9b604fcb736d6b31c29ceb0b598e6a815e1e6459deb599a0ef3544b96f2aeaf8b78d52dc5bc33d573bcc70b71de51855cef2bc2de778b58db55cbb0551de272669d66186cc2ec89ad636cac9361461595acbd96f306619de2b2ad86658b57c302afaa66f8a98d9abe5a9421b63ac2b2759a22343443c9762d654c15730c5dad65647fb7e6f86956f2ac1626d86888d28c16246846939204c315a2accd18516b0a32b2234df1871be75846b2a2ed9d0db0df13f36c61c56caf30c5648b674cd132508b58ff2d4c5)
(br 158
(k 8 13 0x1aa2a45ac618b50a92ae6fb122ea176b58b50c32d6638d48bab3e6fabe1aa2ec31c4e8af1aa6189916a5b8678bd18110a668668db0c32d58708d35457cc38c395f5bc51d692a65582655f3022ae57d891830d5312b59871b315f55c57d8928ed1ad250b821761aa6385d9861aa0d526cc337c2146a99a2ae186af86f82c4df19aa4861aa65586a8678c31626f86a99a4691e0bdaae6185ecbaaae638af1ee2ed895acb18c4aa60d51be1d637d7568c4c8b1ad6af9421ba17530e2be5095337c5b9863341865099e5ab5e2ea5a4186a39be1ee0c33546785498e2ed570c0aae66ad60db5ac312b59aa0bb354c30cd0b11864d8d537c30c6a86198937c65cc4ad650ab62e25d55367431230c17537cc306f98654ad6ab9630618b5625532f60df186b4837c66b3258d7157d8b)
(k 9 20 0xa994715730cc38ab93f0c49427b864cc715e2ecd50c498e16e618af1572be5d9bab5862808d6f4c3ad661aae57c2e46185ed9d15657a8e6f8ca8b594737cb50d519957c6285d8df30c64c37da36942345bd8d34411a6296f0ab9be5bcc36743dc1ee77b1a0d53bc62b3a1a21769f8af0c337c2e4f76956b5641563288d0df06f8c3354790619be1be6891a3126e83747b864d8737c2dcbb5ac2ac61abed2b5e1a237cb552405a9beb58a3837ab5aae5fcc2b12b49630cc8df524b195757c1ee274992c6acb823361e6b48c48ab9931894cc6398e5ab123125d86695acc8312cc9565786958961c36cf75256b2e258c1a35ec37dab524b1abe3561b67ba8e0d19332b5991eeacb5e2c61c555c5acd9b1257d6962c266cc8df0679bea38d5861ab261ccd0618df664d598756c30c64cd999e0c3334f31b32e66daaeceafa07f9763ac799a21e6354c70bb169316688c530c23c5b89798b34455d8718b29c629b60b930c6d8d518a6f830cdf0bd5244e55b0c31a21a2d28c556437d532be558618c485a47d31c7b8b595716b1595bcab98e0bd564eb30c2b23bc54989275951532aec39b619e34a3bc30c77ab257cc73541deac84d8a3959354af95a5f4df04ccad6b41596b4df0df3545a4bd0d56559d314a104d95f30c5f45e9a233cc58c52d575)))
(br 110
(br 190
(k 9 18 0x14236237d5716a0970790aa6f8c71993625d8c596a61abe1a24cc2a4df16a2754705b8664df5ec186b3ada0b730d877154506fad22be2c4529862acdf0c331c59cbb6642beb48b4b325a830c39a4098ecc82cecc9865d93a2ce5645a43cd9955caf1576f42ae57cc703c96957cdf61c33cb5812e37cb79626186f91a3e42d4cf7041762be2bc9d30c17ab398e17a204b50b519e6fa7ad8a863886d8d28cd33c33cbb96b1e61366182ecc31bea18a90b785b95e33cc31a22d615e679be186bdab60bb30c5ec8d8f75ac332618b58c350cdf05b9864bc79b0e2a56751446c46d7b0df15219af0ad20d10891a24cd69334334df6ac1b6a19a53dd4706f8d1266cc86193aacb3a1bd1542a5a50c32745a46fa8e0a918eb486386392e0b15a4799520bb36c9d34425c2545098e3025bc9d16b2be5d98619e57cb49be13a0ab9864e9a25ac28ca91bea4a8614218715f316605b130c5393a2d65482a9a537d3d03898633657c5599e3cc68c6ad8737e30eb7833c7137d6d0df1eea3837d57061a36b58d8ace2cead84eabe2b61beaf8afacec3a7a1a219e2e9870c31f5492d58909999a046af6564af9862acdf1330b493a1e4998b4a3610e1024f8bb22c334c394619a57857c61d575a458cb6ae2564c730c0796345645530c1166199a2ec5587b86183f9463c8af33cdf03c854ada7c838879174624cc9025aa8605dad66782059b37c1be679561be5885a96e36c2bc704ceaf633a1765bcb75b41565d8cd1bea1830822c6137c8d30d450c30c316adf861cc32be16a559be1775ac6655f2ec3cc1e4cf16a61d57524ad)
(br 175
(k 8 14 0xdf05296a31c66b0e1be9f8b58cd58d710eb09d0b72ec668cf96331cc30c318eb58a19130a3b3e6185d8ab62cdf0c317a5aad20c39866253d27e1862acd11d62d467b162cec38c582956730cdf4e435658cc39868f86785d86acbb33cdf0559b66882de4bb465ac7c8ab11b1d631d8701e4a530e9c8b116a16ac48b78bb0bb1e48d9ab2b4df30d435b41865a5a50d10b730c2e2564c3163344b5a861a29f976136186286408ac9a25b85dace2d22d26253d284c713f0c098731a624b731ca90d11470a1976389867585251b2ce0c3524b3b324fc27ab3b0e0cc8ab2b4c48c499eb68b38c36354337d1d06da7e52585)
(k 9 16 0x58cdb04daae2ce5b9862d616e798ab9b69f8b18db163057aae5bc6fb1261a86b685b42d6b7a866181832dcc359d5b4f405b98e618b519a186354c49be0b537c30d396053d54c0b7334f30d136c2ce54d8116d16d0df54c37cb7ace388b39812dd7130c162344db0df2da0f96042d66f9815c54330c5ac605532dddd04fcb73cc334db174066ad6b6856ae2618f31a24686186fa8618531cb7355450b79aa1955ad890d2b122ee58d8d1890df312b5adaa1a920a90c32d42b4549bea398b2ce58cad82d461a8eab86faa615947c1eeac8b3ab6688c19be37e24cd11b66559f2de19b3445599533c5dcc48624b7654b50c30cd967564cf37d430c4ab663c63d5761c564bb8a19e633aa98bd4cc2dc37e689b69fada14251c2dcb50b718951cc30ad986c38e28e2826cbb1be17a36ca916ac486196e50ad6186b38619470c098330c679be1b6c38b1ad6a1a7ab48655890d2b126354302a56b16a30d475a4b88674bb56434aac9530ad8c33161a2aca725241b660ccab3a1956756b4fc6b0c385659530ece85bd87624c317712f37e63d892d40bb1eec49b62de618850dfab29c9a25ac30e5bcc313f1eeb595aa185a85a94330c334c4b2a15b4fd6b47d6d06198b5b4a4b0a28618136ca90b53e43cc8d0f32dc11a36cac96b50c51cacaf619a28e7596e6185d827c8b2dc5b4a70f32d45d0b598e2865acbb0c71761595acd10a113a2ecc32dcd551573)))
(k 8 14 0x2ea3665999e0bb33c5290e11333c5b4be9364f86789eaa65885ac62ccf50ca99562da1962ed3f28e1762ea55a7a1564f4c38b888d4fcb33fc366b282953916756d6d1b11b156d7d13d13d28635e176a193d1c4ab0b7a7ab889eab62ca0a52f268db31792ceadada9cb320cf96d2ad491692daa1856cd9ada9ca362fa1673fd5b28e35259c0e2be9569e89c9f259d6d23a55ca98528b32ce9e82a53d5f46b5476cc1629eae2ba84c846a724f49b13920c47b5620434e5d4c4a7a528c59675ac204b5aae27aa9866a9218b16659d3d15a2de5a4704bcb562f2adb12312525570b12cebaafa23a4f452446d695f41bb37ebeade0e6c1ada2da1f52d238afa5d45bca56ad4361cc3)))))))
(br 158
(br 90
(br 115
(k 9 18 0x186b095d15d28a6545958759c61c648cb1fe18f2fa57a8a1752daaf8af28a6182165791632c25c57d5d2cc4e4ae8cf30cc158c57c5786486a95e8986586a95ea289c83998657428461cb318625444c9f1875f49707d23a514234c322cc155c24c30eaf9fe30e30ed2a3a1aa61c60a8a9f817d10b654ae8ae9362ce4699230c6a972b1858c355a362c68ca12ce2fa598ab840ac60dd205a350c2fa68d5f30d1d02e4cb57c57d5d1867f8b38b317d12e2047fac657433cc3514bb1872ba19e19e2baafac66196d14304cabe4986f11e6189c8a963c40857cbb67c2c259cc9575630cf08132ac7a8a30e2ca284ca88158ca3a7e5c8b185dc5dd470abb02be91ecf82ae5c91ec78648a91475755f44c0c168d5f1a32ec31e5db2a189595870610b312a6486498f5858117d04aac2ca85097a142c39528e8598bd09198758cb694516eae8c08a3aba254730bd4e4af34c166608b39922ae166af98309b324b3b0e28654c13669b0e51c2ce598618c155c26c61a8634d7d5142eca18a195613e192a19361362ea549862862a4d30c4ac22be5a462d61136a39668e8166beaae14227c598c957c30d5302a55730e0d56255326d8f44c57c356af986186b3857cb089b61cb33fcdf)
(br 111
(k 9 16 0x19e2c2b588594a2ce30ea48af2ca15f060abe59857d5750c57ccface3bafa0dd2be5a56732c3046e8af294c30850d309b196608ab9322beb08afaea6186195e648af96d2ea6541a68596b2a61a62d6609860fe312186be8b3304d9abe3b81acc307716730c1dc9b42d8717d17d57c2da6255f19f10b26c34cc35f48f06098659a9218e17d30c9b8d330c3055f23c7709f19e42c85316366b38304c32cd6510b13e2cc2cd472ce16b28e6ea865785a5670b357ccb4741962fa5955f2b60b357ca52a615f34d8f33c2be5297d2d64f8ad95318b33cc90c7ab635e1e4578c11a6ab8698ab8a1304baabe0be94a18e6a94262d8742c192c19572a62ca55c648cb57c2bebd83598361c29260ade15e2855b0cf9af316ab98742d7d0ab8b31dc2be3e94230ec08cb5acc344c294678d50b597d1dcc30a52d630c284294c35f49f1872a461c6a81dd7d0cb1875ad7509f2bcc319e2aea994709f19e13e6ab1e78861818133eb595b2ce3b9860508af166ab9655accf5f4a981dc85afa3558f0c351cd351416d59c2cca9020d3f42ca13c49b89baca1421066591307716732cc30cb2cd5f1612ce2da789372bcff)
(k 9 16 0xa985ad892842dd6747428459d1d28a6785b85bad22262aca38b72c64d8b797b08f1425b8b2972919433542dc659920aa0a121c26cd547447491077286284b928a699ee0a14742cc2bc8b18e474a288e8d34dcd519219619515a4095e4e4508b48665652c25a57b1694fc699aa6681aa2a94212634a0d36956b189654a14742faab8af5b44e545085142668be8c321619a2ae619a65a56718116b16b32ac095e0cd6555750cdd3cc5acbe89c9432346641c44e56d2bc8d8ca8be8cb28ad88caa72b1832d0b0a12a42859517a15b2f455d4532a38aea618b396f0af14215b244c79452a56316b31eb6858d8f57cff15715e46cb196d0be995204c7a72668578ca98512326d6316b0c3574ad8baaae2eac7a262e226cc79875140fa24426ca11b53356315744d5f1570ab98ec38c38a4957157654c30c32ba48ac60ba95e61cc2ad65c4c898f5145c43255d3350b18719a2e2a2a866a85b455ccf13e0c3285130d52bc5509b09b0e26a8ca8d50ad5f4c30d52bd450b11962845684f8cf214cd374f11432be1372dcaf0be9612922b6b2986bd850c30d8721657aae15e2862fa5bd7b0bf55cc328c5d8a18c746c0c963c234af18757c77142698698698aeabe5c8af03b83b99a698498b2abe638af3245282fa6991e1265d5231925f425ca50a50ee66aca30aa4abe1262ccbf0a51774dc50c85afa30e5f56b2bcc30af8af97d24c5d465d65302918c09655acc30b29865297a0d32ca3b850c5955f31c2922ed5f1dc3749b95e618bd2dd6302bc9b19a79850caf1266186198e15e61c294c33741326186182e96e42cdd5f435442c2fc6947730d7d0302618e6be95e69a8a16342c334b718f0cd0c9594bb186af858d650a12be2f4b7165624c73fce9)))
(br 106
(br 162
(k 8 12 0x698b195eaeb0e31e2cac882aec79a610b61d530b8b0ea19472846457b37c16737cb78af0b3b1eb8817eb5af61426985796eae8a48df2de61b0e6e830c932b62b6a39570b314e1ce5784daae2ce1b32bc286579debb834cbf54c9315d0aea163789f2ee2bc4989f166d08d48b3b42baaae2f616269a92b5b0e2a658c26c2bd7b1221a6136858ef2fc34ccd61d8f0579862ae61c9318563ca38858c30b31495ecaf0cb1575ec9b0af50c2844c8cb18669ad618e34c7b8af06a468557292578ce9161572bcd35ac685475ed5d66cf1)
(br 142
(k 8 13 0xab8698b1b227387b8ef0ef0d32642c6539922645c853942699ce4b9932de3358716f0bdac25d4b18a4ade2f6aba6e0bd9765bd491962eaababe30eb49861ee16f16e7b8ab9deb48b487999a2ecd3063ade1ee7787795e2f6668638cd2dc69863cc49a65da6e14931c334d31deafad610b14734d69069a8e60d370858c3324584b49ba2ea0db5a58734c3125d56b4dc1753049f3125ed5f55c2de5ed3718930ab586a4791ba2cc64abea48c18649915d461c325915ec63d7114719126464abe59c3062cc850d32e56939cdf)
(br 137
(k 9 16 0x2d62d6ae9573cc678574bf1962ba679ee0f1574bb03249196b3c4284dd0f3334af176618608df98613e2cd8331e33cdf08b15d37ce702ecab98678848cb58a72bcf309bad65a45ad2330e17748c1725f8cf5ad5d3dc292c1827c524cf4dc5956930eb59be15757460cdf39c2461825a4c39233dc63ade1820af246508c11ba5a4f757436c11a4889f5ac67867aa636ca14dc6e8e737c4dcbb6249b029c5dc5a57b575233dc0af5acf761c9b8dd1ce5b830e738ae9632ae61cf12bc2ae15b2c6c395e2c65f8b5afe788dd31c63c5d46eaae59455c459ce15e61cad98f050b7a3345caaeb483c5572d259422caf1cec89be0f155cbb42c0aa2e48f0739420a12bd9508f1ce5caba0b595d23d932445d8b88538bf5dc5a4aea8e1576fca38ca89167c42cbf5ac2d64899563cf109195e23c0ee284f130c5ac8b33461ca48a49654dc0a15a50b1ce21622d6b16630e19ab49b6ab81b6c796b5a430c63cdb61d5b37cd305daae1e21e250823c599e212250b5218b574b90f10f15acae99a6983164598719ac78cf8c30eeb58c914a2d634c1742fc6f22c6484d88b294a11570c1284698d48594a762d8736c30462d570a509b324b5b3e4f855c6a58736c5d4a4ad6294b337d5f)
(k 8 12 0x17b1e21492ca5a5233bcaf1760578f13bcafaba1e2b48919426382f63062fc9b3bcaf17618742ca198e1422f6a48919de2be645572ca6994e2ae1222b4d30699e25e855d691d22d6789422ec55d1b0bf26e2d65740a1574f35a4c90a495b4dd871650c1574b4a4605248d13aae8ae96955cc915d2b6918a4ad67895e61878b1e4595719659455ca4b2a78869b1650ca71ee34cb4874abeb585d9ce1ce17e7b857c9734c66b0e5c85c56517b18273834d23334595870e91821e266abeae8918c119a57ca50c7a9a324b4869a6e09b1a62dc85b2a9185ed5d39c1a6858599cec395e2460caaf69b8c68cd57c32e5ed9561d491692beab8498aea4617b4dc17e69b0e1236345acd4b0aafa921231871a96156b524a195e2be2eac8866ad20c9334bab2aab9e204babe7887895e6585d83255d0c92ec48c23571123664cd3a56530d63))))
(br 110
(br 162
(k 9 15 0x136524658af05685691215a408ab96215e644a388111a509e2618c582ece750ca70b7869a9229c59ccb0bb18234c3dc9f049b163a4bf55c30450ce90a19e633cad2bd6b1b117b5ac356a4ade58c236c096f065b62d5ace17758ce70d30d310b1a6669d24e40f2d08e92b46bc2862c4af34c2bca186999ed99a519f35e85b6209f2ded8982ab986be8508c30d315628e2b6698b1106508284d33a451aae0af0b155cd359c31e508b395ea199e147604a483a434cad182b5aae61866465ace19f15a508468508ad2c4549a612e2c4c10e92955742d7d167286644e737c2ac284698ad30c30ccf0cf2bd5d0bf0539a67c8c08a70e9524b70cd286284db19557457444c759821822dcaf39c1827395309b1812942c42da5682b57d31ca5182ab844cc11422c4e742cdf0c7074ad62dc62c74aee2aea195e157604a482d6a18d657b5e07115aab8e91772bc295491ce5f850856caf5ac27c4d85884fad607742cad5f41bc4f8be9815aca116d0ad42c4f91a3021a942c308b5916be94a54d5729239cdf0af2d65256f30d87)
(k 9 16 0x1432c657c33587057b0eab8b695f0b3a1657c61aae19a21451caf50cdf0758cd10a37c57a865386686694e6043ac22c61cab97d3125251d2261d2c0ad602ace95acafa3a15eb69130f910b55d8b0afa26604a137ca50cd30219aa18b79812be2be758cd2844e57d55cb696115729a58581292508c70c746c398971432bc758aa142668b68b6ade6042daab874a92604524685811e5877342bc0df56cafb122ae2bd4d15b4e4a118108b12a5787597aa18c25298618928466abad28b38638b71ce29a668c08cd4743cceb22c39c668af18d19aa187998b3aca718134a7145bcabb122aeb38ae85099a39cb7b1615e55c274e70af2aeb7a86618c585855750c3aca10509d62e889858d811a555cc31c45acb38d2aae2ae4e93f31a58c58d810cd1d6c3a9a10b05b95e52450c85aae6199a37ce92945b48585ba3a19689818b2a4e73ac224cd0eb284a70e92261d6508c399aae8284e72860ab32413e638bf192858e761c2d6bd8a14dcdf2159518b15f14d2d22beb3a3a316b691337c62c59cdf6541d2c08658c794e508af05296e3cc53a920c9524df226b5810a3a5493ac1820a13058b3ace70eb6055d1631822be7495d0a15bc24c27257ace1635346f8bba72508c39d2c082ac509be142758af39c29a2ba608af97673869869942c0873ace4a8508e90a49be2a99506fb0252461149274a530d85))
(br 102
(k 9 16 0x3242fc50cef0a19de648649d2c38b085f85faaeaf8af9926f81a6c385b85f98657aee1575ac55c579a679855cef57415729c42ad6574f107f97a29c34ca49860c32f5813ac61c5bd230ef074a4661ad61d61de3052329c21432549196284df0b09be292b58b0aae1d2c0a6e52b4a2ba1d634a2d674861ac652a9255c4e4a10d2ac258c524ab9d21770b09a6579de284524eb2557d0674ef2bc29a778e9604186b18d31dea48cb48c34c9c9e21561493bd370af2c6918234ef0ef48c5b4779e2458f0850a46116d2aba0cf0cf48cf11562fc3c58726e538ae9572a66f90aca87986099226e57cdb0579630f3574b72be748468b495d15e648bd8c702bca318ebbaba919de07fa6e16d5bd231a67785b96316348c698afaba7482dcf33ac8b0b30919dece98b1420ea19e15e479de6987f8234b71873fd371a636ceb29c25c698bd86ac5eca52bcc90b6857aeebd860ade192ab91a15e5f8bb84089b1462ee5791e699de05dd6955c56c5ad575f4d32de7982dcbf02dcc11872deb0a6e468479a6166648b78d314d0c134d5f284eb05ba6e5ec5795716b5bc655631950af694a54dc8d1630b194646a4630e46cb1981091b02332469a52957d0b18ea6485dcaf08116eaf87534ce930c294294c318318218744c6195e2da3043059957c55cafafa648678ab1862ae42c30c558a157c162224c319eb5afa04795a2cc770b32c4509b615e18f2da3a95f2ce3b8a1324d3061d135ac3062cc61a3a44d5f01d28e91a6042bcc930cef0a10ea11a15e3a9862d6678ab34c7fa6e6faca2c61b63e46588b1e63a56b10b1b6c387787995e1126087795a0ef1d4e90e9284c30594db186186166284b155d6b0cf14336d8f0db31ead82b50b0b111a67850986b385085895ea39be2c62f658c6053f0ab19e69ad61ab22c69aba1fe0539a685962c38bb8b18ab9422bcb3afa30e524102229422bce903bb0e2043fc752b4c33c545)
(k 9 14 0x36c7384c8a90509524e87518512a469a62ca294df0619a503e8b7176b59429b8eb0a50b2afa1866954915e316b291e52a6e10a2fd6937c2740c3594df1542fad88992ca3a84c92a698214a2b0e0a930c5d92a37ce73042fa264d30c0aea9b82cabe8c0986698b28a2afa6f80a2a29752ca69b0e0579be30d750aa215372b437c6182ec6f9b615737cc30bb0ababe6f99e1de2dd874dca51ce7483bcaf9865d9ce3dc1b4738caaea69857c930a9284609d60df12a3682542bcdf2a5752b43aa32a7392a6948d0e90c29675a45a459ca9b0eba824abe6f895132428ca87496b2143020fad0952ba93a03b9366f85d4df2a42c26f8b59262ae2d661caf30c37d933bc1752ec2ea5d98674889860860860aea618ee32c30eb2ace6f85d4a10c137ceb57ca53240c91eec39b60918da2156b1867480b9574d304c9a63fcf16940e72beae8d36941a6509867592a0c11b6648c719d15f50c789d60af1a62ece70ff3a40e72846982dca3af664a6e19210a598e917735650abe7586986a4c93ac30e858b3abe7f96d3c55d048cbb3a42be4298e0c94dc918bf3dc0cf42cb68cb3fcf108b34d6b0a19e21d65a4db09539c2fc4a87891e1e2b39a60c118e3ad5f28615d3ac639523c423c2ba7597e2be4a8cf34ca130d7502143047d324c0aba30c31c31c5d8855ac57d5d0c730ce90f713716e57ceb05b8bf3aca71695ac48c5f9866d8264b902fca130ceb34c604618c08154972e425cc334c12e30cd32bc0c35b53912e608214b93023042e4d3574302758c32ece7594bd)))))
(br 142
(br 115
(br 111
(k 9 17 0x5846b0b0972a185848910225c1c4992cc42c264d316750c2cc29c4c9a6b086a0773249b6d42c2a19130990d123c439a62924d8ca1a22348585488d15f304b31761668989b0b32be59c2ad61136a181c55f1522c2a189b30e618fa286292604bdac2644b485589b186c38be85d8ba9022ae6057d1873254357cb38a182e58b34c50c649362cd3f5b41b65c49f8a2b1e5355716d1953aa6f430cb55854318329a22d6719b37e63cb38ceaf660c55d8716716730cbd8bd98213622c3c91665cb3966d9845b4660c5659317b34d470b3069aae408971b36242fe59a8e1b31e56714768c535834fd691670ff08116660db35b4625690b531e695430d3286648264608854fd5902a4489a64fdc90c918663d875341612ba5998250c618d99a66ac34c458fea3abe18919d6046fd79045b36b8aae3169f8ae9652e2624316b8b0227ec2abe28e22c55cac8a3ad2d985648b44c9fafe2c251c6cc5a54722d7b0ceab2585830698609692cd470d9936abb269b98a15215f2cea6827cc5564a494760c2bc534a944c5c427c578a959d451132d413651cc51472d4a298631e3442bcc91452a42ac6556117d2ec4d96a061902c386795262a866e860d3f04db0e29ab49930b909922cd303cb662d412ed9ad259aae3220f2628bd9912c25d4d30d309b2cc2cc4d81e4b322c4f98ab4a8e0b33142ed3f28eb38a48132698ab5ec27d8356409b60cab51c62c1671e57b56428e349365984f89b3255f1752e20c91b6c397b5841472bd911762ad671472b23255f50cd5)
(br 117
(k 9 13 0x30c5d45fd45574142ae862d5d0faba9922fa64c5482345499358c65d5d5145d4750c8a8a5859534429c524a3aba26e2eaa384cabe1326982dc549322fd870bb1a612e2ecb71492be51ca917550cc332428a5d4a908f152579931892f657c64aba6892a15d15d324a68bcb22191534a10215475e4c3ad250d750bda9a61cb98534b30afaba292c39421932857958c2c6ac8bb4dc2f2308bc90a9faca5e8c294505dac61961432ed6317e54b2a0bb2545f8285452bc2555f30c14e4a8af14317d514af96d2a4d1374b19795146ad610bca8aac9431654fc58c618d29453454d0b1a9a11a9f82f2d5a7ed2851d796055f01fc4ab5612ab1abe514a3aba30228e0c9b4abb982186bdaba0c3604bd95d58458d651791635653f4dc186a685fd4d57460cb9870cc15746547d15d1ab5fcb99163061732759529c2eed28850d990a64dc5173326b0af2a3842860cc5a9acaa7eb484bd951615b4578655615c46ad5f1811892d2508285636f45fcbd9772da5cda50b714e2e64590aa68c29790bc8cbb26b1acaa28bb8499632e6a6aba2da60c595732e2306b485f8a196e29c29ca957d3f61cc5)
(br 105
(br 159
(k 8 13 0xb30d52741cc4d98a17a50826cc52a457c3156d0af5942c6142ac9aa2f4594b198abc824c64b0e2a45d9364c816565495324254c107309b95f21c2ca5c9951cda315e1873241524cb4a2349b06f08715f0716cc732c6d182e936b498a14d2e45d4b1b2a16630e62ad212216e5c89d5e461c1596346cda31cda5284d529c57c515792c65d455cc51662e44d97957ccaada2da57d711810a1644605793260e6b984d85097368cbb5945e45d56d312b48654b4aae57d472d42d4a284a8d298aa68afaea2ae58d791755646544685496ab684a8c98d198a39897594d1)
(br 163
(k 8 12 0x16116ac09750b55a417916ab0b021525e56957c11e5a8af3161a32d55f57412a6186aaf2cead206a8b55e5695d4a485a4b9986a68bc8d12eaac8b48d095f30a30abeb623525e4c2b1238ebaababd86298118128abc8ba9a21522542bd730c5152b4b2a2be534548bcad215f29cd50c32f5a51612d21816fccf8c0abe3985148f2a4b519f0732bc5e461abe4b85a85ab163be6fccbaf62f662d5f19b5a55d55c2e626426d693142642e4cf35426c4c97a33e3bd5d0ab96923c6785c8cf136ae96a28a11eab9611615d43bd5d34593)
(k 9 16 0xd12ee2c63024a832cc5b3eae8c782ea6192a64af62ba68abe33e63c2f412a64b1617274abe2be316ae9aa14264abe5844d97b15e2c6c78b1aee62b0e0ba99212aacabe05dd5d5655f33acf9870bb63d7318718130eaf86a97530e6557317b1875dcb2861ad2ce8c39655b5570d516a1792d4255955f45dccf98f58c69c57853b1e1953545f4b50a763d5761c5e460423d6d15d5f41266aaf25a9850608bd5ed6508d1812f61895948d2faae85f55d2ca2d4cf254704354478a12d58757d4918f1790e6b166a4cb8c9af24e86091a1a962ccb92a675570d117664d910a905dd793142e5931a52d47058155c55c1d2ab95eaeb0e1592fa34477865b3e1521cdbf16aab8628bb0b53022ae5d879aba57aee63d7351457cb186a8c55e464cd10a9039ab2d297d1933545a8d1aea1616cd950648c51b32d5810bcb02af8d1976b284c84c97a2f65e4a71a23822f4b563d5717319f0cf64d7719f2eaaf826ccf864b46af8af55d5d0609951a24a8bd0c4abe5f464d7731e2c2ca8624d15e4b50bc9a7574b197b3542ec5a8ae8bb98f2ed7b595494dc18ac386797b062ca72ee7799b0af6fd87584345590cf58c58d970e98b530ebb85a877b0ecd8538cd9860af254d10af2d57d55c2aea286892a097345632e60538bb655630d15859109b2c62bd87091187172478b18408d155cb990e093584b69362bcb563c314bc85f4c358c694d105d8a91a358d6d179604346b6aea5a81aa2ac618e62da5ab4a16a324d28950b9314a91ab6058757d43)))
(br 93
(k 9 17 0x15f2546a85e4b72d42d58f0d8b2a2ba1935cd7717363d0b1796454515f28aac818b32462aba19e3557915930d5f4dc2eeae86e8c50b718aaeabe2165a45cd6d322caa9a02fa5cdb31265aa5e16a14ec88cf15ec7b2a0b50db69cc8a5e5f5790caace32a31467b4e618618be96aafa8616764459d792c6628c115916e6a8dd5cc2ce6e9862ceae8c88c32ce0b74bc19297986b98b4abaa68254aeb562baba830a4a986b1abe06a8dd4bccaae615d3545a85a986afa920c92545e8c10c930c58cdd0b7355370b9af259c5cc32ab9ace1954bd7d30cbb858d9563d435ec5cc6256d2ea142a486256d50c60c2cd691492cab98b514559c10e3124082d4a129c2d4853745c8b993716a6284297532416a524b4922324d505aae66449958d9515f16e26cb68af8b9ace2beac9693545d4b28baac62c66a9592f42f46a9b61ab3062b2b18b28ab68d5f1455ccb498abca7e31e4fc18ad9ada524205432e62e25f42d46296557c59457cc504f2d5a30b995e33dbf30c13a3757d1370cf50cb518b0d9ada5aad233e1020bf6cc931925a8cf8b55dd7314329261b2a26e33a4dc6957131457c9b9aa18a57c57cd52faa186a9955241aabb86aab25f5455e45cc14d315732fabb8b98c9aee598b9abe30c5dda357557)
(k 8 12 0x187585432b22caa295d0cf2c25953705997d574ac8c2ad2a385dd5d2ca0d55755f09716530d870cb8c35cc34ebf9775742bc6d8bd986c3a8a2ba9b836c61859abe4ba86b183cda51471722a4d11975ccbfb86cd966216499131e6ae85fd5d1aa3cc8598f61c65c85abaa2846868972a18c997b2be2ea5f4d151c970469452864b82bd452a4c308d51c62846a923999314925c314a90469472545a8234b55246a8a398aae885885aba30e628ba84a8dd5f4a95148b55c594564b6825c62ae6b2b4a26e25d9318302ac7350c57d836942dc07324d57694f30ab16d3cd930ba8b8adaab9690c559450d5f215870469a25a4a90b28b52ac2be126b696a658594b696a428a968d3f)))))
(br 155
(br 171
(k 9 15 0x15d2cac594618a5783746488337c9b19a28c3a4c759457866af63745ecdf16a61828cc118e09b2cc619be0a1574f736c0b534cdd0d33a414e5d43356534cdb0564cd17628ccf3bd8f0e90c937c5d9730d52ccb78bb0c52bcbd99737c314d502f25db7e6f9a60d3594594c53a4c31930c72b61762f619ab29a637c5708b1bc26c9f30cef0bf0b137c44d8f1952ea548374d362411e698c71761a6334df3140d537cd332a6941aa508df1bac48c526c16534c5d986779b6b586d8ae87499a31c33c4586db2e30cdf31436662cdf0df30c4381beac9692bac59951712f2c997533c5d46056563c2ba2f2b49812e219a37d6516a6798f65cd354c13622654c9f0c1179664c30c31ab3321866996abe8598d31a330d650c3192ba9be2ba186be867852986d285d8ae9a614225c2b4d318e2fa5d98619e366619beb29d22e634a5942857530c5742e25085092a6186a8c5aca2ba594c524cd33bd5f06d89730430cdd0d52d43345f424cb5344624dd2a413630e345b34fc17eb2b7e1aa5d59f17917e5d43164b8cd5958f05f8872842fc932d40cd5945ab7e3f86684396a62c0ba5494e316ae8c5986679a60992e46382e4d333c5f4699a216b17c699aa18f1b333d791a25accd0d308b0cf34c638d5284c33bcf3)
(br 164
(k 9 17 0x14218634c284dd3043345acef2f60df0cf304ad6142842c65aca1654dd08d1422d66e8ae9d22f5a52142ba1426e9e61920c95757b18675834cf30c3099324ae9d631223cd116133430c5ec3356b3745ecc93a59525419e284c11ba5e42f661c6ad5f5f5b506fb261875ecafafa0df3a47930a3758d0c9ade1be3342ec6f9d21d26ead61821d62ece90ab0cf304619be0df3a4dd57da52941a527e68ad658434d5d2de19227c2bcab0ad15e0ee609866f8324df3dc2dc32ac497d284dd2d46943123dcdb19d34ca10c717a16e5d8ef16e638cf1862eca10cf29422cbe8af8ef2b4df0c4aba154d33a45ac2dcdb0db1a62ecc30cf1893a42f4db34aae852857ca51a6be9be60825c479795f437c5eb4a0a51a6be9661e617b3fcdf176469a21de5ec1ee2bcc3af66accc82aade5757d15f1de508574ad12a698b7874aba3bcb732418326caf9be1611946485bb3a7585ed611822b42b4df34c3ac3ccd328434a5b8d317b5f4508b98971bd5744a91a0af23457cd330c57c699be74822cf30af60c518c39a637c32ec39832e61a62bcc3af630eb79867799a2f22ba698678c39866f8649ee5aaca1be0b516f1471c15ad5d3dc36d636242ac27cbb18633c6eaf64d8b987bac62c654cbbb0e1be2d6618cf5ec5e4b51732f6326a38afad65dd5d34c2ee798136c99732acf719a37c30e579862ba61c3257b1872f630c5ed5d284d33bc0638faae82ed7b30c15a6985d95d1e46e916748b52dcd5)
(k 9 15 0x64b2a2d4624778b998f34db718337c37dab18917331215e7bb2a6156f16a698c318a3ac6f861ade1a65eb3e0d30ab1a6778b51d637d8117ac98618d10eb57d750c51aa33419a57857ade618db0d33745ac5ac5e4d335434cb53dc30c2f661b3a0ceaf661ae617336c668d297abc9d60c51aa5983559d18a618cf9a660cdf5a418a34ceb1b61421b67b8699d218633417f64c9310a648c4975284eb1bec08bd87ba2630c302cf8c08ab5ecd32bd5d1810db2d624c67aca33a32667ad237c2d430e66acac78c38c08674c35a4b8825c61b0214e30c5099ab29d60bc99ab2ac630e6f82d58131e0cd33d650c792e19a5a4595812844997e0db61cdf34db30ca864aba758ca9ee0bfb02ae98e0604ae96ec39d61d6b18f759417aae858ccf0f75756534c324df65c68c0cd3ac69acabc9750c730216e604eb5740b297abc9753ac2ca324ba8ba97a7587598eaeb5637d5f54c0b734431cf31b6b2819ab29e65a85cc62581694c28778d367434c748db36e0ad34d810ef2ec3cc7799ab2ad60639d2b28302bcaca7587f8ab37c5e5710e91bebaabe9f8354ef18337c5e8bb96b34c2d69f89f9be664cf9932de628bc8eb1ee1931eeb59a63458f0a51421a61deb595d1be649a51a533434cd297a1792ba758758779866981427596f30cb595d36c6e8df315810bb0629932d22d669d5d179142ba9de699631a50bcb3a574c530a2ba17abcaea758778dd0bc9de1deae9aa7bae627e34c5bc6983359734aae8ae96f3142dc674a118134a628b199abc8d99970c5694d13ac2f4f70b5a7e34ab78af1a66f8758d316b3069f8ba93f3445acdf06fb3ab786f8c313f2f256961334ef59559)))
(br 110
(br 195
(br 162
(k 8 12 0x34c5385696a17e6185a85ab1e14d604b194e2d627cc328459c1a6ceab65dc2b6e08799970f350cbd8ad9a6cead61673cc3cc9f15b2ce5bcb763caf0c519a3045a83ad4d16a5086d8d30b73dd6b16f30c18f615b716b694c99710699861a63dd6b604931710b74bc56d773660b534c7bad615b694b7b1e57ae63059d2fe25c34da90db0af30c2bcf333415e7995264c186859be18618ec98858c337c3cc6d8b9986d28668db0c7a166fb6ab88a9850caf17e79828c588c51a66f8b398e8587b9b60cd27c6fcdf1432bcc36055718f2ee33a0df6754317b186c2837d9b302d2ad60ce9d334ccbad6186bd9732c6ca854cd9ae663cbd8b1aee0bba86a9adec685bd9d1d21e616e6186fa8634a18229437cc3704e90df34d6b5f549)
(k 9 15 0x18b33a59d6d0f310b2d663c79ada16d42c79b2aab834aabadab88b18604930b533a5e86ab1a10a605955842857d0d2ae62f4c0ae22be36c5b4c318e063d9d584c097d2e2858c337d570674a30cd30ca531e2dc79b563565a8d50b709531a334c308532437cd518f2d5955841e6ca96d55caf50c0c133a53860986509af0b595f30ce908518516f625d516f2862dc69b1a30a6f9aa0df3a46a94a2d416a0af336be9a730661ab6306b98a18294bd98530ce957cb685a85a98221433ac49aa18130a3b9d214a4682bce90354c1624669e6bfad6d286a8c496a2d6428bb860d895aca99632c2d78325b107983ccaf30c9516a37d6118d16ac486f9aaa1837e3a66acc1baa6f5435845ec850669e63546188555c39254adace8638cd1be1aa2546698674b2aa48ca8a504ab0a3542c657d8519530c34c7b9aa2a8284eb1ee5292e030c5525595604354578c48d555cdf0499810f92a4c515e12e5e8d50519860f22a4c098a18e6a94207718a2922f57b2be758a916b3dc186579be061abe7594252b4a15e1a62fc6392a14ec282dc951421aac78da94a2fec292e1492e652b4a14a6fb1a31a29219130261942286286c895ed282ac2bcb713e30c524810c3325952546042c4af1426299a1d61d6458458468a32fe53b4a1ee6a87b82dcc519a538b596728663b2a064a925590b37c5ac3ad8b18a37c37d670eb285852154d))
(br 175
(k 7 13 0x354d30d319a305a50c2a926385d963535730c519a658324d318eb5a9ac0866aa61a6a38b6aae12e0bb33d850d56942ec694eb2954930c31431429a62b4a698cd05e98a524eb29c2dada9a52d434a5e9a229a5b4334528d30c551c59d3f32c0e26589f8c32a650ca50cb2d581075a7e55c3155316d50c8505287f18216d50c74956d28c69a52866a985524df)
(br 185
(k 8 17 0x28a51c314beb5e2ae51ca297d28433a1425498b0a91671425b8d52d4f70b51474fc3cc5a95e69836c5b95215ea189f8cb28410a5b98a75816e63d4d29c285492ae22cbb0db28e5f455d4d0a75c458d4914729ab482c4c516ab08798ab13f2dc8594722ccd65428a16ebd8caa8657842c5f91628e57aae15eb18b794316f514c115725e5d8578a394928604aa8e515952bd6f3ac2fc28e57aae6998634a29a29a758b52946a83ad531b15f4ac8a1967645450514a93ac5d8a49453344fcb515eca9a215e14532acfb1e030c7334c6697e17e5d8654d316d0b534cccb4a57aae1a68d8176a1b0238267c605b132669999176e08b51c134cbf9913125c41e65a85b98ab48d16941b62dc0e632d4534d4d6342a45d8b76142ec668e998d34d951850b53156d4fc15254d9505096a1af655811b332a9f8a6b1a5b85245253f2dd8514d1936756d1811972dc294508c1695453dd6b)
(k 9 12 0x34a18b2c65385ed8f5ac2bd6765434a34d6b16730cc506199555c6a861ace6f825eb19830db55d9515716e5ab4a0cd645950bb15b34cc519d6156b0d30d9aae859be9f86f8ce98b18a5ac214df0c530d951aaa9822cf70cd34c61416e509d65382bd670af3146a9be19a0cd314eb05798a6f9861891823466a995284629672d5470619955a464cc32ce654cbad234cb519d69437d590b5ad655cb7942584b50a12dec28675572d6ca8528669955ac6f9d2a48b58d58cd86947156451c518ab584af2926f834cb58c08c0b1a55d616549516319555c34cbd96f055d6133cdf2bc1822b4af5245096aa1834d9d1a32d40af3a56716f56415eb7ab62ce55d6330c316ab9430a188d305592c659cd10cf143216b38b3a8e14a1826182bd4308b30ccf1a651d5737c1866757b2dc675431a658caf1672f634cb19961e630c1866fa1631669aae0af3cc30caf2de3dcf3674508b7a8618e304668295c130c42cdf0a5694e90619be67cd35256b5157d))))
(br 105
(br 175
(k 8 13 0x12a304508b72dcb31792842925babab285955d314bd06292612a5d462aba648594a10c0973284c50a151c18ab297a2ca2554930c19eba9650a68c95947703bafa33415a459aa19e599655242d4324c532cdf0d298a2f40cf18730c772d4df0b55d41dcd550c16a5d5571967c8ab8baa8e132b28c08c0ad65945ecc39a517b5ccab85d4ad19a0ee62b0261a9a06499a29a56aca6f825462b022f6ab9655740c33346f8c3aba0c3334ad5942746356561422c284c33545942858d15d5f4355a50cf1a55f4648b76157b524e9175050986ab93f0c4830d6b604a131e0d997568d5930c30d6b285735341cc1cd752bab9861b0261d4d0d5173302a6b2218a073694d53029f92615616b2854d32c4fc6ad8106198528455af61aaab8d2864b0237d7515757547024c50b666193f0a10a12546284a99a1269f992b281e429da51792ba509aa0cd594c917b33c19e0cf574a135585524ef)
(br 180
(k 8 14 0x1e62ae778b58ef30c6fc6698162cce9750a119ad2ad62d663cc529c32430c12a61b16ab86759f5ac3cc19162ca10c91aace86d98a53b1eca82558b1732c2bbaba2d60cf62d5737c33ac58d799d6443226741024a942668c96546457518f0ef3347355d3541f2594db16b17330cef3142d6579bec387c8326bc9d6ba8ca92a2ba36c2fc2bc6fd7b3acc33146a8354326574d515abc9167b822c5acb98b98af5ecc30abab65ec55aba64cc516b17b30255cc30c95749517916b334334c33262f2ae9aa7785e4c28ab2bcba8bd8bc99d32eab8abb1e6a8cb37c37cb551c1427998f0c0ab6142c898b5ac284b728e0a11deb580ad335910a15cd6b3cc8b0355575ac15715a798ab5acb50779aa2d475a8ebc87783355718f59431e4e8b298a334a136c5b90b0ce8b9af2346b597b3bc75a8e5386d8b68bab16ab857a8e16a32cab37d3f)
(br 190
(k 8 18 0x6f81dc7999eab96a31eac85783ccaf63c5dcc7aae2ee2bc6555733cac92a15d5dc2ee778e08c7ab65dccd61c31e654f31953a4950778df5ad850cf30e5dc37d8f0a19872d66f95d3047b96aa48524952ea0c0975655435842f6748ef0ef302584daaea1d42548d15a3355d0cb0ab2bcb551c37c3898228837cc11545a88115215a508569320f22d4508569522e86f858899152688e9194182132574e926ccf06f982284c31622d45c8799a21a25795a3681de6895a1867482f256aae6f85695e3a818633cdf0479527995a468304eb1f218f24c659e62bc2b4ef0710abb82ae8c78f322ce92741de3ccd10f91525c8ae9820cf1c4e925430433c950ab8cb2a41d4b10608a72546f832cb10d46891a0eb5e460942ce8678558b137c2d655cdf152284db05116a7995a0ad30c524ab91628e186858cf284e933545)
(k 9 15 0x2a57b30c574668b53cc3cd8f1453e403c92a274b715d3547c9321aa19a51c55ca39424a8594f32b4334b594328e629867495e1ee2eab09570e90bd0f33356518515769461d953543cc955242ba5e8798952843cccd0952cc12ec88f735430c3e4509b66285d4ad0c330e1a561d5d3542dc6199a18624cc53a54d06694e28e36c669863544c9d23dca10db03998ac095d1523c85b824c6b3cc8d0db079354354a10a133446b4a0e92dc334f31aa36ca3b22a2824c19abca92799472d4bf1490d5574574c9a8a0a13242a4aead6192a48bb9bf50d870ae9aa524514e90539aa508508a71a2a6829c54972a184599a79829d8f0a750cab9b61a70cd59469d495ac5ed5716b50cc306549528a315810c99b9185750d5694346bd8629a555c1b668b2618a64d611cc28428a3c961142628c98a1324a90870a115929abd8b0aae6199aa39de0c95945e4ca85aa925354706456336c6955b0a75958f1472ac1b63dc74b1e5b8d18508649de3e4ab0872ca634e90d99d22bcb70c694e6dad619a5b4ab866aca1652e46a93219f5e4579650a9284b50c8a8a322668c892a2f25a82d579594d13cd3f))))
(br 175
(k 9 15 0xa537ccd0e931c3a4639aa14a1867485299e0c322c6f99a34417f37c5b8a169c659aaa486686a9bea386fa7e0cb37cf90688cd2ae4fd7313f31c618df3bc165314c315d1a5344bd19614a05f56522ccd2dc618694652f5491734fc3346f8d117530c3445a5792ba5e8d38d3ae662a8e758c298a59425585534ba8614953042ccbaa8e16e2ca575c109962ca1b0e1872ea61461c60aca508cb0c389d5345a4b295d30e4998a618ba8a494a2fab28c53442ce4fc66949594183594ba95a1672b553286428478a4a8651c2faa486054d694b299a32c4fc61d6559ca508517630cb296713f32cc537c574b0975143524d51750b29a531c4e8b292e1725d9322e628ec09490852cc55cc0965149614c719a185524c1181181524bb5745346685daae1267585855730455cc70ad1811e4322c392e2ea5daca2fa0975f5a50eb61431c6684a976b2a92618b0830261d7d295492ea27e30630d49594df3a430e61866a3619aa487598725c30c61d650c31c10a51aa61b0ea498e1915ec8d852a925d8558c3187524df1730bb30d5717551c29218a37d812dac19852ea0d10cd37d83594176b5ae69f82c25b5873026391b06898e4b8428c098a5d8c39d61d65acc383455731d7515714961cba88537d433bcc90b481ddb35941567f8cb6058305e57d5a4366bcaea186aea8e18230c9faae54c186ba868cc31661f25dadaa183e833cc15b432cc30859822ac0ee609993022ad43060b5e5e5131660cb15a2ccc115661afa1863545689f956668d4866986186be850c5b2ad87524b5)
(k 9 16 0x3dc29c2ed6b3bc3bcc30c736c30ceb0c50db55cdf0cd02dc8b16a6a8cf3dc628628a736c16730c5198a6f855c2ae354a130ccd15e1aab7824cd53dc354df3bd470c50b9965314eb1aa51d530bd0eb14e668db0f714e6a8b50db37d3f0629952eab3861ad60cb354f71b62ae18e2d657986778595873ac19d1ee779aa36c2c26055d3ac152428c50caace31451859cc530caf37c37c6296aa386f8b52162ba29a6fb2e18ab68b69eea98b586686596518ac19be18337cc396b36c1be5958318329cef0df2d4314eb4fc2ba152574c5ada152539b61261764a96e17b3dc2ec4fd652ea1761ee5baba3e85185199a29a51ca195e16e50c62976618ae8c30568952dcf7264e90bd8bd8a15bc9516f1692b2584b795e628a485b98654c142468a90c32dc2745485b93262a9a1533065bcc350d870b691a3145b4a90a95d4124c9a86688548b70c1b0ea68524b72da34a62aee54d5d3ac62c8d84e9a22dc850c53444ca7e29c5255d15730c0e9142ca93a13a2dc1564ea92ae8508bb29c61c973dc1d2a6855d4d2ec2eca127e51ca195e14a142314bb2a409d354af11b0a14fc5794e1422de61aca1765255d3343449f825461b622c22de61b2aa384a8d150c13a6193216e14360cc361c14d24d77574eb3bd730ae9d61d6bd9a517b37c2ba758f71be778528b0aea3ac5d4e950c2c250ceb095304778574951862d6529d22d5495f4c9))))))
(br 162
(br 110
(br 185
(br 97
(k 9 16 0x13a116cc99a2ec67cc155c638eb09718e19a21663ad628c75b0e33617d2b273b3e2c6356ab8c0b3e50d7d0bb2ddb11ab61cae85295956d770bb059c8715b2dabb9a650c5b4c567d6b15715707711a69ad614e378a51872dcac8ab8ab9462ec674c88acb3e2d6c38ad8b76acd315b3ad776fc0b50f16fcd355c2ceca9575ed472bc19ab1861cb728e7583549d1622b44a86cd6716762c2b59f0a33142b467cb53a49329208911ab58930a70a75acac8cf92656d77066ad65ed472bcd32fc15914a5f50b3c41a330e858c53c45a92632a19551d7b163126c395e0c39e2bd9463562dc2850b0a117d32aa18b72dab198e32a6446c50b195314b6813a2dd676557b19518a1596557b67cb59769782ec5b4608cd4bc32a5c42d57d25d0b2ee31d630810c88cbb52675675f425d590a136cc394717758cd308d1761762c62ec9718231d0b09717719a448b527279afa2fa49868d39564284db07708925d4734c6ccbeada10262aae14730e6996332e50c5f4534815b4eb47c54c654758c136c16d2c6d392f2dc1d2254b197631d0b1bf2ce58d4312f12f2dcaf06f07725457982be8b18c115eac8d58c11952bc2bcb751d6f)
(k 9 15 0x174409561a658a162dc0fa6d84fd6b1392d4cb3e428c9f82c454a7e28c51c8d16e688658b72d421c5b9162d61022c4b508d08f9624b82597e2dc32c87344d33cc354788cb18a28636cbeac627cc988b42cc719a29a354bb05b90b2da428d1a7217618e85943354b503dd8b2fa2aeb69e61e6658a18f736c1b62ce659ee5b9a219a22c4fcbb0d290a5b425e5da867b86d8bf46c2dc32a5da8642c6d98eb594a11627c64cab84fafe638d317e2d627c2fd0b07b96f32cf306f17e18e4f9b639d5d1530b75aca38beade0f727d8f0c52fc7396a196354698ce8ce9aa5b8bd8d359c6d85fc9739cd144c09747cb105651f2c4a717b32c2b6468be88f91a69853ada5f8ca9432dc204ac88d17b5f55d0a70e795329c64c5dac6ca858cc5143344be8b196ed8817ea694e2c65bb0e2fa35e5baba738448699422c4534a90a90a6962a188f86934cd114d1a233a3445bd4354d870c1074b2e5b96d1a6ae8ae853b2a629b6758978c5055b0eb58b5a8628e6986895d0ae98a15250cd13ac29cbb16a73834415d1f4574d115d22cf75acd50d296b177574d52d4b70a516e63c2d429c6a9a6ca87b8c5ada1eea18d35ac1a65ec5acb723434cd5574f305b9ee2da2d65b96a1963dc5a9160b73dc354d361c2a4628d314d5aca73e4af))
(br 195
(br 115
(k 6 9 0x4fc08d30c4995eab84b8af58c2c657a26185314bd94e29a61ac628658d6d1532f6ae9d614326c0c55c49b44c2ce4098605f902b8aa609b55c2dab39862da59d435f4df)
(br 164
(k 7 12 0x55aee1b31572b6bd8b1a865b57730c2f65f44695e65543045a866f837d435b4c301dcdf30c5b9a6b58b78b7986a985297b15d3345eceb17b046af63555d2bc2dcb798619d5f41d2beab654c3a56b34c2bc15ebead62fab7a8631e182be87b8bf15e30d6b5b4f305498e5b426c758cd29c654b69a21aa334beaba0d31dc58d9530cdb)
(k 9 19 0x1ee31e6982950b31c314eb0ad8a9ace5f8c71d6618322ad89f15654cdf16e1367b8334a72b66d8b19d60b59622a6529be153294c70a72ba6d86d8eb2dc37cf90cbaa6674be8a18eb27cb583b859dbf2de56d6b03bad65295337cc3604a10adafa5b4ae8558d306f0d308b235bf1c327cbd845a866186fd131133dcb70cd0a730c6195d2342356d13e34dbf15d18634d9b0c32c45eca19aa79830cd32da7cad603589330d672de5ad2f05bab62b65bce9ad650d7717700d629c775acd316b29a6294330c3e4698c313e5dc2b67485b5bf59cb716750cf36041be34cab1672b6798ad8699f2354b763caf12f1621b64989f0db2ac5345ec69ace0beab6dfaba79856cf30669e669aee0c70d33266face2ee2955b0811b6ae852ac68581bea69a159c604858df2dabe87992f5c43cd5d2ee2da0df42c6fce085ab4a37eb69a6be869aee2ee62ab617d4bc5f5775bc5dc42c645432da97ac661a3e0699aa4984d95d226334db0c10ae91abe8cd17d0af57427c9b2fc09f11a5798216b2bc4d99a08faf6df8beaee3e4bf5b42ee354af50c26c5f82d4930a73545ac49962579a67980de28cb119116b2da589366f827c5b49b1066f84d89f2d42da6f94e06f31c62946528f306682594e5889334c29cdb42c1bc5adbf05798a0a318ea697d1675c50b0f35b46bc6ad7150ca993e33654c2bd6b09b1162bc468c56fcbf0254499a65f83155b0c529c2da7c92657aee0c0aced999b2861a631633aa1afabb84b8b397127cbba1614a62840ada8f8ca8eb8518458de1164f8776fc7047056d6cd7d04583bada4681bd1bca11bf1dd6713e0eeb6a160830d322c4d89f7055b0be9952845788313627d975ac6845296b54cdf30d57)))
(br 190
(br 97
(k 9 18 0x5dd5b06098b37c37cc5ad6ab88d8cc8cc8de8ceb32abad66face58c6acb1ade1b909f4bca11973360df7046fd915342cedfa722d660aae182176ab86e5674e4e7037d6b2854906fad62ee292b58d996b59cad95e15e39dab2366659d5ec0df56cb5af62d61be32274b7e0c137d6d19113a2eccdb5eab8ab91b18ebb8b68e758c5ecd5ade4d86acbd96d5bc2bc8f860adead85796f236b582d6d79bf1ce5787398215e8d857ade31d6716d58cb714908b1826f8748a112e3a466cad14a6f8bb0cf2d46bc2eccf0810a112e5887494a6f91f6648b09f27414246837c8d27c51982ab8568c114623e59cbb18ed58146ae8e185d99eab8c76ad6f1af05288b2ed1f0b52ae4b8bf08f9572de51996b1a161ab5dc6ac7a4c8b3eb38b59472eebd8ae97b057b7e15ebbab60e0b16a3ad633a5b48d85d84a9396fd7b09528ed58bd81dd7b16a574af0cf6542d63b94737ca10af19e49acec08678af33ea4874856b5e12a29c499470ad069284674b11dc62c3896733a3a5951460ee6bc8d2bc2da2eed58cbb2a51caf0af32246b3e1e20a3254cd0bd8a35343894217b284e92722b45a99e14607715c28c812845685196a11a15c8b0e6234438439022f63b94225c5a8cd98b28d0b05893633209244860b7a0aebd9421025a840859c6f1024595ab58c8857b165ed4737d571ab0d597746d6715d037c8d32a8586fb221bf6cd9d32e0eeb6acecf88dab60df11a25d5b06f0cd068b52675391becd8cda16b38c8b3e34a1becd90b62c0eee09a5366bb825d9b5b41026f95d32acbaae0ab9422b45a9d24e56347cd30a491f5dcac82bc67b3ab3867865d6b16b604af0bb15e1af33a5796d5dd4919539d7b16746c19e69897af6d58cd9970ce83cc4fb3ad7aee64467c356e099d66d676c466c34d1f13e1776bcaf1ce05766cdf6fc17b704e91c1644705b109d15e34c45b3acaaae1a333e5dd1f0bb2da73ac61af58cd58ab5bd43)
(k 9 17 0x17634c578cb3e447c7b859ccd34c3a55715e7985299533c73867439d4355c5ed5905659d6556f0678cb2ae47c73b2a2b4608858f91ced8ac653811f5eca491a798234f32dc6d859d7b0d30f72f64d86995e678cb9b6cd864ceb2ae58ce702849b33c5b86098517b704f35dc33cab8b3867aae23eb199a226b78b787498b55c9b42d5d0668a92c417e668cb04b99a5885ec56cb147c498ad8ad962659d6798668af2dc28615a3495e678b39570519e22f679a9a36c2bc710638aa3c43095a528b18ac8a1ac65b4eb39cd10c717e1c162cbb8bd8f759ccf2de0f7284b187bb3a2da5ed671a66586d8bf0bf3ccb78418f30b50e922c7991b33419ac5ac62da62c508e926ccf55c3dc5bcab9e606699e3057734c3dc5d8c717734c34ccd3a54919d0a90abada2ce33acdaf65bc8d19f1475ecb13ccb18bd8bd855b3e679630cf5bd430a716a3ccd3079a9a58c534d30e2302749f257ad614650c6982d56b2bc15a2ce668c5850ab651c55d671673165b49b55ca4ad6588a39573e4d314a0b128e0b555cbd9472b67c84686916d2c56b34caf0d30b59a658a261672ac5acaf13e045bc6698b79565acb11f2a18a18a50a326c7b91b0c796714655c8da86578458ab035943316ab8ab26c0d23695a29211626ccd2a45a8272348f92843e4830549472c463cab99d3e4890389422b48d2bcd319d1675b469a26cd99e2f659c66caba86182c99ce14323427c39c8b0c126c2ec7494ade844d5b11333eb385891355c1628998215756ca196b26c55ca18a195759ca566419d31633accaae18f25c43ace56cb1065ace5581dd57043ace33ca144cd342cdf))
(k 9 15 0x1962bc5285ed4d28e5c434d7715eab82bcc30cf186b1829461ac6858508d50a39426189534c54b2a13f294c78858a1354a3854c9b15e34ccf05c4a134c579866f8558409e60ba678529862866a96a0d50a19862a5671535b4df05ecc31432f66f9421432a66f952ca86f9952da5a9ce097b2a39cc79bf5ec33c234e70cf54d6d1535bc2bc55d6d15730c73aee6885ec9b17b2bca1837caf34c26cb51164fca91562d426cb697e2ba2ba3557b16a579430ad116574d33cc34c2bc7b8df06a91669ad61aa5a96211604396a6584998e9f8529be1be69a160b6943294f705ad8f26c294c71433dc3dc872de4582ae2f6509626f8ababa698518b59a66680ab3457b50c5acf31572f66986a8f3574af33c3ac579ce1be28e1aa29431428d570abb2e2d6b79475ec8d08b50caf0529462f651cb782344f8de629432bc684b38c0a8e45b562921be5085ec1b5911be5084995a2f64b8a355c2242c42cea39123b85dd57234af34cf130d9b))))
(br 120
(br 106
(br 185
(k 8 14 0x13e8995a0c534469458cc8b2a16329d8529434d6b53425e8588595a534c729450d6b11a3bc69b1a30e31e2f22f246ad62de2d6344b795aacb3a15a1a6b5b1a0a508d5ad8d33a3e83e8c530e33a5d4c298d5ac314d10528d161c538ad6454d2bc176ac8ac8ce96b42c23e8596b2ee6295e15e1772bc8fab2698578d31de49aba1632e254d2f1de31a24c314bf0b1a9a2ee6c4caa9ab3926126a9a5e14a77b6614d5d457427ca198e1de45b0eb585f96b0933bcd31770af5ec5342bd9d55c2bd6f18b30a6546b52f2eeb1ab217b2bc3bcbd9a65bd4730c2b423425e538ca88d30ca695e10b2a6538458ad5e46745698669ab2022d0b61caf08b34c61c699de1a69fad60509a639a46ae239abca8e14e116778b50ad1911a4c3294cd)
(k 9 17 0x2f251c1be34d6763c63d5b2a63421862b6bb8ad04988d6cd53044d5b234a9857acec7af2ce863d856b41864682946191aa9856acec68528bca8e66850855d475ec51d772c60c36cc5794759c2842eaab9863449318f30a52a9a18a63426c459130af3cc558858ab34cad0af53466839c26434c859772b42cc7d0b32345355d2bc22c5f8c5057a165dca9aba1be15e5995a4d8bb8468ad15eab98637b422c654c2e254dcd3342bc58d1f292c683cd8f534a517918f08d5c4bb861aa6c685f85395334c22cc31632ce5c4af2b41b36455719163c58c2bd676854d03a668d571a664d7734e59da12e254d5d24c034b522855d2e2ab8ad96722630c77866b525ec69bae3421f466b821e6bf8598bd9862f6798599a646b3a11a5d41864694d615b906fc669676855d2e2ab95e0619de34c32e57b2aae9855256b61c2945985689703e9967b85996b37c9b0e728e1852ba4699e16a5e41ee56ad633aae9e65787b8b3857ade798e744c03795eb5b3a067ad657a922ea1065784692eab98613622c8986f9862f62345ec55cbd91a618a383797730c4995a0c35ed132bc22626c498c32ee5785792e31c2bc65916ae98a0739169f82b56b0cd2d461d5d11618755cc331c20c55cc337c37c618b595d2b60598dee1ade659ab15b22c2f26695d2d4534575570a495d6156b5ecaf42c5dc2ea6faa619ab88af14d31e30ece8cd59c5eca498619aab833ccf95e33aa483594930d6b09b16614a55c55ca99365acc70459ee5ecaf17b30cad50c51c4d8508cd292b58598b137c3344895a12228433c9557421c2d622d4d2ba1b49b1220f30de5ac6593624cad2642f6ab98618637c29a4c8c31671495ad5d15d15aa3af632caf34d9b))
(br 102
(k 9 14 0x5cca505793e778658b19762bc8d0d11734fcc386894a628538b98a33bcc396233a26c16b234b322ca513e26c468234d14fc5248f8c719645ada0b591a2c53f08d23e31c8b50c1962b48b34c22caf3cc2342bc6898a2da18ea188f85688d344d30d32bcf32ac4fcb183cc9f18ec38508d305da3e1562c4d310abc8c395b2c65791611611679861cb595e31cab93eae847cb18af08f9a62c6c78ff5cc58cb58ff61cb11561875cca529c2ec4f8af2d50b0850852cc54c5e4ae8cda92b797b0419662faa187982156b20c3cd5d156bd95e458be8c78cf92f31ebe916b185f45fac65385e58f23e52412abe94729c284beaba6999e077b0e33833ca71462fa5688f34c2fc30e8588d1de338539a63485694d05295b3bcff2d6638eb61c3bc349a622d0b2862b6778c51b30e93fc6454d2d6c3877947102698698812b5730bf19e0451a44088d15a6983385f8ef34d8755ca116b07534c2d6c38d30b514abe9d208134c3a8a50c694a142be96d61cad18d32a5b563524314b18b79633accb046ab21f43a84481f440ab662aee0b11122347508a11ab68bd8674ff61cb68faa68a68ff01d59d205770ce8b9b2a62ab216a1de3aafa9c829a44b6a29ab68c529408a4086294d1f4448448268d2529d206b03baee628a32042047507514a448b6875184ad2bcc3)
(k 9 17 0x2cc5185791a126126bb856c574755dca692f08d5acaf0770a6b4e49b0208d6743665ad81534a130c2cc1b95acdf16b2bcc327c2d6578689fe558498534ff058936ab85094a142c784da3e6f8538498bb9025acc30ce91a30c30d4d14d2d64f8a537caf11f1262bce942c5b4a697116d0af186a6ace29a30d6314d54c58cb89772a6ae9ce0d129a234ff0752ee2bc51c234af08d07710e08d4e4af3bcb6aee29a15a578568bb94d1d4932fcd30ff28e659860c398e4fcff17730c6593e18606595e5389c840a9a2ee51cef04995a5f9866996214e30c2b254ca6b3a5c461cceb0a468ac85d1850ab9535e4acb3a46b2a0d15346c4c3ac6d685fcaf0af1635dcff57453458cff5b4e70c3295730a51850678ff18659c30d530d327eb5af20c315e1bec2ace55d950cbadeacb3a4686183fc6195337c5d4d12b5ad0ad8af2358f1fe54cdf1a23526196b0a984d9a66f8ba0ba33a469160f22a64594a13933a468a559d6d0ba97b058b02858bd8ad99e19eb69670bd99eb59472bc4f837ec7ada2b22857505995eb3875a8e738284cf294df08d14a6885dceb0b39ce604df18161c302c38d08a15d44e4d355c5b432abaaae6046557b1b361c5ed6b2ee57986a68458d30ac91a578898bb9d6a383adab0acaee14d604aba8e5acaf15761c28e5ac235392bcd330c2de61830caf34cab055d592bc2bce72d68585787532a0af17b37cc3b3a469fe1161865785185346f2bc8d0ff17426c5788d34ccf5759b)))
(br 115
(k 9 17 0x5d869b4aca8d299d0b298d694af05391a2e4bb5e45a8284b28a3ace6f84589715331e5c434d650ce9a6a39be46855d9d29a5d854d790bc9365d93a2d59108d1713bc5d8b196e1de47cd316aae84584992e2ba2ba4695e14e26434a2e254dcd6846d8b75742e4264af0ef23eae92e6983e9852d414e12e85aa62f62ea5959d55c216c7ace09b36ca9aba6fb0e075b2ae6827e688d3594362b2b2a19f6555902bd592eeab8c79572ec9f84fd653ac4fc579a6bc91a0d1274a982ecc9b2a5dd636b42bc5c45d97755c6b4b297105ab2669cbf976b1833eaca3e698695773ad5d0db0a711a11ad2b2a34428e17ebb986159234d13ac34a2842448d654bb0bbaae1a6b18eb5754d1571535756d03fd6d594b18498b955c2c6d08ff2eeae81d45ccb1aca5a86aaba2722eeae8ae88b1665a91a57863c136eeaaec79674e43bc6d85c89b63d6518f5d56d1530ab93611a4e4af63d9d1532ce1721651e4c31426d82a49b04e49329caf63d4d09b1a747cbbaba69855d4d0b294d2356706daca3fc59c4db1e5356d16722630c55d935742845e4b891a342aeaa66f84fc235536745b5630baaa6302b696553454cbbaba75b0e6297d)
(br 190
(k 9 19 0xb2864cbdab62ca16240aae0ad2c4b2aceb697b31e59447c9b33a4687f2b440962ab816240aaeadb366f85395b3bc23e29cb19572c4b2826cb10adb3613628d6561c1024d8538a30a10ee4d8732c55737cdb067cb155c2ae204b39bec78ef16536c870a71650b12842c44daae6f86f9650890459122d4b155ccf5ac36650c508cfad677aee23e2c4674bd91a3a4bb8ab9de23e2c4db51c5942f6c78bdace36c5ed4716730eb59be5588f881156029c5188b33d1f0a711f196b699d08b2b4508c7b1658aae0bd95e678871b6ad828428cad19658ace30e15a10e508cb59cab37d0b02ce859167496e0db0cf3bcb12ee0b39be3baca08d37caf0af1574e4b502050b37c559967c82343f99619e2ac5b84091a8f80b9234234b155c7707f32c33c5b9650b52c51f22c11aa48b285182592e588b39472345ba3e6887c8b1102579e60779621ab3bc3bccf17ebbaae03555c548a6a8e3a41348115a254162ab9b63ac5ec32ab595b61c5ed7309b1472c55702295d32a3224aaaebb9de5084d8568813a467c3a4a123c5ac28567050b0e37e5697b56c06a2b4b116b26d5737c28467c362cc858b56bb867c895ad5715b0a75ac29c56c815dd8717b2aea39de3b85086c4891d426856d771e61e69c92a040b4a2249516a7487785f88f3cd6d0b68f31445a95a578ad868ace09533c204bf1a2ab859d8710b55cdf1571122a4096ab8b69026f95a2b65342b59751c56c1525694226cdb0a6b0e758568694892540b7255a51d4e947cc3)
(k 9 13 0xa38af0a12ae33eac82b58114d2a54715d15a5956b3bc8f807560479534ae9d2618778588d28ea64c930eb0a730d1f05d13a0772b4c3132574a136c2d629a5acef2da5c8498508b5b0e5b4ef0ef274c30a69865acaf3e42dc8585c8b10b92ac5b8c895a798a709f9420a3284439653bc2c51f36c6442ac32c8d046a9a2b46db22798b73441025dc5b9d22f6a388d1911471d25780ce759025097e1a732e67d6b19f34ecf9575ac0ee568a32057716b36c112ab853557644284655575ed473bc644509d22b4810bf28e7595916e36d1f30c0ea5b85f8569962bcf30ad1d26187485f96e7c96a66812aae9720f3234a6b4a34a12e498498db574c30db2ec0936349716b2ec5ad4d4fc14e5f85696a6685a85392e12e2dc568a39e6618ac82dcc336d5d19a8f829da51592ce2d55d0508b596eae9a53a42dcbb02d6509867499a34a7c95e0e622c2acbb8db57429ccd0ae8abab2d28c3ad629aa385956b0af17b28547334c33bcd5)))))
(br 166
(br 110
(br 117
(k 9 16 0x2ec7d30e738af99216e6682dcbba6613f2c2999cec08738c95642dc5cc316d5abed48508c96042beb99490c89428f8b73342bcb495f2f6ac9860a932c5f8b99770548af5a5470b497ea983f93e2a62864fb0e64815e54992152658c58688a95b4bf0c92ece70d115d2a45a4c394e6d8b98b997b30e2d25cca167461cb4973116a196e28e5dd1f17e6186186193a2a4b116330e979530389865ec9f0e92862feae89789f17e6196e17b57415ea18aeaa6c39590a195e15e508334c5942c7830e61a868fad20a934cbd8d119a15e67cc32bab99e60a92bc30e2bc4ea86618c497e34a274549892ec13f325431432a4274a12ba5b9ce4ab2a15e31617e788af87394e2dd8117330e5fc8f95f5749d0538aa0af23e6193a58828e6995f30c30cc9099ab218427595073afe57d5d2dc2be6198e508739872be18717e798b74cc04e96e57d5d3022ba548de6482e8f316e5382fa5091f28e69874861cae9952bc1549f284b72be6192a2da39c39ccb18e2ec39ca10509ce5b8539b630e35257cacaba2e661cb6a666490ac28998ad9be1962fc50ca73cc3252f1872e6a9813e509beaf89996e0fe4ccbd1892a630e32aa19a26d8b19ab09d32a634d28caaf64682da8f91ac385cca130e57cb7057ae658c142695490af5ccc082056d47d871a557d4330ca51732a60972dc5f812a4289d2dd734cc25c3eabe15d2dd871692a66f847cc384a8a12bc284b998557d5d05a4b995ebb8ad97317b5a54725e17756cb68b6a5ec385e82a88b2846048f8c394232c7957da50811961dc47c9795f284cd19b0815cc12e8f98157c205870c09424a93a6182bec0856d5f5ccc30c335658cce95b5740ea2dd5d10a33412e619420ba53b0e6d825461c584ac96d234508f213628445952d284a8a9142ae86f84a95d2dc5ecaf09529c1746548b2a42b26a4552848503793309530cc915222c9d39cc5)
(br 137
(k 9 14 0x59cab855cf75ec634af2c6688af8aface6f885a662d663d7b2ae57861a3631c2ae74857cc32845e9a61a95ac16e3e864a66c095d3dc4cc5acc587b8af3a42d6c8942bd837cc90bf3cc6d899a161be2bcc355ca569433c33c5b8574cf2bcf70af31242c5498e0b724618648d7b2bc5eca133414730caf34c63c30d7319f5cdd546c57857b2266aae15e68aae15e618c5a664e82bc42d8b55c5eca169459cc7b1a1e2b194a085b823825bae658cb74ccbdae60bb5ed911be5085b8af15216ebd9a2df952136648f91232dc7d1ab17b2bca167419e668bf1be2ed8b0649ee1a25d8e718e2c6678918f916d66c7395e0a939cdf59c85654574658e70950858e75748b0e74cc5ec8d9862c8186325672bc7395f37c24c5785d8c74cc12a699861926f8e71ac1ee4985297b2bce96142be61811a5daf616e2eda51367b85ada52d263827c5f8799952bc2bc2bc9f30d7b17f42c30d5f3c414255cc326669859c2957b6445ecca850aceb48284d357cdf0274d112aca8ca9d218e34c6f9420d317632a5792a2b42fe2fd9527431c6f942348675a514215613a57895142ca8fa17b59c5cc578d362c4cd9d0950d3675570df1a650ab2ae9aa0f122c668c7066916578458738f218e2ce6985b8e722c39c7d654155a90ce8e755d590bd60466aba13a15e0af28c5d89755c4e85f8af46cf105514212a579a611632c604a1334c316d0cd5fc34d9b15e09d27c2bd7f0c32fc34d8f5cc73a6616963c5accb0d355c33c850b396b5a4af0d59167385091b0a16055f37cc5)
(br 97
(k 9 16 0x17e09f285330bea6651cf32bc5f91f34c5ed57236102c388d82dd1f34c0e6698a328456c34c56cb7286be85b8bd8b72356b28e57b4a17631c47ca318719c8d85cc5858750c0d11cc46d9520cb72bca50a115e604285693141a68f88f9be59c2ae2f461d6715f50cf102346955c6584ba3e6684683e8c3a86788b72bc50c61d67085aae34e216458a361d1f37ca502bc528e2204f117b0af0eec39232d211b32c5a51f204c099a0810fa18737ca51e91021f59d1871e2c0b4a3c8ab9871a62ce32cf10389f25793a62ada1aa2864a85ecf131439c998bd8da985266694aeae65786749d34a1232bc2bd7b6555773c6145a4c50b498ab68bd89f50cdf09314237c8f82ba3c95a2ba5ecd288fb1a2f6b49422d24e9aa11f27447c4e9aaca8b98bbaae142c085e8a15ec4e98a0ee13a18e509aa17a6295e15733c2841cd9f2bc34aaba3e4a9a6ac847d81074857959285730c395f255810af9428fb0a0b5aba509593543024e98a2b615f604ca82dc9791f614af93a3149509192a2343c89d354634a52ec0d26549505696e1c44d8918fa6a8ae985154c7097b2a17725e509671496545cdb530ec68e084ea5e30a5f84bd952bcda8ea3125746d4c2ab215eca8ac99527432a30ea4b1a529aa0a1274458c3aba629e20af30e2da5a42058712a62b6a0d214a5782fca508148ccf0c530e8f815eb991f2952f074a3e11f65cb70af23e6984584b94aa18c50bf25ebd9232559533563)
(k 9 18 0x62c5b9855ec5eda50bd9aa1e6bb9a60d35ecc509d0a32ba50c851a66882c4d317631c12a3cd7b0f72dc69aba10a4585d89d3442f634ca11a22c459cf33c59519534a4fc638bb2c60bdb36ca8b9b0a286156bd9aa7b8538d134d6b05f44a91a33a2f64aad2739470429ce558d30e727e1cec796e28612a509e699850ccf16935410aa198327c33cb48d32ac73852afa6f8ac8b39335b4b182da689e636d8714e2ae57c42d8737c16e698698b707d3525a4b099115661c3aaee11a5b89f4ccaf3cc29ccf0b0a7e15f2e69f86faae0af50c37d4961c1bec3a3eb684f90b2d661c42cdf0c2c0846d33050cf316e9995e34577295a50bbad21694fcab9732ee8582fc4bcbb95e7989199ebd832c579e62f65a4cf17b48c6d86f992b68408af1563e4858c91b6c38b69770f92bcb705399e36d6305f8c3a7e7984fcaf08b61c8d833c8b10b48cc3ac6b5861caf15762c7486394232d3305099e53860d8737ca513314308d0a52a4a18a38fabb95e15e5ecc393f2dc6382ac5dcaf17715e5b9e60b7156579f26985399e19e3e43e4d358c95654266408a90d32c404096eca82056b5b4cb3e45a446c45891ac6b595d33c2042da8594a21634c5b55f30e589be16329cdb314cd))))
(br 102
(br 120
(k 9 15 0xb58fe3fd6d1de068a7e798af2345acb688d42c588ab0ef3242d646c8b09b21631eb6ac6678998798ef19e32255cb9a16ca8a48bb9a21a246d5727e62ce0aae4fc55b16b98599c952466d676542bc9f8429a22ae2e6598428bb95ec58abacecab2205eb4ac8b0e6056d15a11e61c5988d8ca94958c5b43bd5761c5b4c38612f43bcaf30c68446c9fab258caba661875b42f431d7342c30caf1de68b6a52817581050b4ab48ca96219e30c17330c812bc30ccb0cf2140acae661b2a58b6a1a20658fa29cff1a24f8164a11871771422fd572045cccb0c3897ad2408408ea5798632a19530c42cbbad2ac98f0c348c30d6b2c42aeb497b0af5dc2b258b0267b3a186156658408b12bcc382c4af0af3fc1025dc5895e32cc319ece829ccf214c0ada6282b64f8b595e057ad64584f986c8af610b2bc4dad21865755f02855f29c5f8b591e698ce83259d52455c698bd8a528e0ad2bcc930d91029caf6442d6c8b2ac38524a563464434c574af32415ed2ad6b4aee0fa34c1a65a595794568528654a56444bda131e14e1624da46daac61af0faca9a515d15d1952bacfae62ee5cda509d2ae19767cab9a63169fad2ce8488690b9ac61226982ac97b1659d7b65434a488a515a61862d690ef15627d734cdb5564d5)
(br 145
(k 7 13 0x17b1952cab191631c58d5707faf66041aa594a134c09b55d9518ab19862be15f30c5b86198eb1b0e1fe2ca618b58a11068589b2862daadb0e2b6c79472bc6045ed6d062986c39a6778db0d10af0579593555d1a2bd86a83bd650d15b4c72aec38ab8594cf5ac594d134cf3)
(br 105
(k 9 16 0x7799e42c5ccc3a3e2f4579913a5730c89d2ab9695dc19274b021422d257ab26181d2bbaae1774ccb595e7c830d7718130e448bbaf63165ec6442bd7b04795e285331a2bbad20af0c3645775ccf31770bb9471025088f97a142af986758648c306bcc795e23e284ab986345770a10c32bc8fb2e798c78bba3e2dceb0a395e55cef30c558694c33a45b822ce933c2344cccf8cf8d1186bd8a1b0e55d773cc0c5aaebb9e61e655d1f42c58cb38c8aae604f95f408b2dce905dcaf3a4c30c33bc30c159284c34e44e4d119f30e2a675b2231ebd9e6b9b2a0b128436d1f19611f0ef2bc3bca130c558619f232a694db5cc1866f85dd4708d18642cdf2bc6d821633d8b31e186c39be8f8d2830d771d61b62b2618b137d9d28465ad26286955918f2aeb58bd95915919d2842f6ac96b2bc5eb16b49870579d20db18677ab2b98b5857cc35cc6d82dce961cb4ac6011a578c930ce908d10629c439deb9834a0af325872c6b9986c8855cc318f056464b3a50986142ab9e6b4aee6a8ab9532d6186192798344c8aae61d6b5dc645630e918f2c630ceb16362c898186b5b0e29d771871a55ad6d5cc1871bec88c8ada4085b4df16d0772b44a84a9426199215d3a4b696e18a44c61d631875b4db57d65)
(k 9 14 0x116628b28a530e11a594c30509866286196e758459aa0aea3630d733bc226858658b2942618d537c204bd9871562e615e5795730e4a9862dc679de0b73bd650a1061973284ef16e6a8628d53e42bc5ecd50bb9aa9993f30e2ae32a9f965344f30628b9895284c316d3cc594b705baca5e9d6b485acbb17b3cc7589f8d28d29d63bd5d2543cc779aa16e3cc2dceb1b13bd6511f1d21d61d2b1858ce91de3b813ea18ef61ca11541aa5093a15b3bc3bca51430f35ec55cef354af30c31c316b69430952dceb0a11d2618234bb28e2dc46cc393e30cef17b1de6aa661761b68d8c315e5380fa2665091f11f30d9505b986b29d617714209f266c3899a7e42b2a13f5cd650b59652ec6195e778cb9650235952da42a7e6f818ebb98626628e4cd7b3ccb18579be6aad21aa29c30e77aba0c392e2ece930c61cdb18718623e528c3981186b29d62fa59413628565604286b68ff1560ee61b0e2da5953f159354df57cc9))))
(br 106
(br 137
(k 9 14 0xd32be215a50b3857b3e5a45eccf1d21ce1cebd99f57cd3574694bd811626d7b21417f694b70af5ed5d48c33a5b84d85796eaead20bf28e2dd5d1562d2679a67b869823cceaf611ab98e90469ee5756748c16e16eae9eeb4855cd31f25755f2ec1591576ccd35ec594645575d433a5d5910325676457b39c26c628d30c51b32d6699750db62434d8f55c5ac63ce75fc18aba8c59a6af8ac8c919534d675a4df1950b595ed98c7857ad617679567674674362ceacec28b98f31bead86fccaaf6157142c8aee13e37cbbb2e32a5ac54cb59bec785ad7b2662f66fafe4d8b393309198f2bd571a15ec32c32caf1862ec638df14c2fe63830d732fc48cbb0ae986578df56c13e8d95662857848cc733ab99736fd7b316644ad95eab8bd97e2ae2ceba9be08b2c655cc716b1576fcaf0ce9166f86facebfa162d62ba2ba5ad6715d2d6a395e2ce51c1863b8a3916cfb2a15751c116509865f8ab9be16737cb5b1e698ab8ab93a22c55cae8b495d5645acb4b3e698ba8699b35ecdf0d10ab574b58a49be8d8458509a62ed6357cf1)
(k 9 16 0x16e47cbb8c934c1925d95d57c6545acbb48c634b9b4248c6796b5d432d85048caf92668491794de85785d573284624c6a92528142c3a925cc2852f65415e48ccb19530eab832ad9a5e48d730d98af654a5173325673c42be638ad98734cdb15f17e7c86988f8c6abe16b34c648b5a465d8afaba74814253b0e17b5a5330cf1a157d5d09794e4ccbb39c39c39c39d332ba5ac7c9a65782fd6917648c2ecd3177246ae9ee5c89983e95d1434cc5f2ce0b99a511aca94e1761deb9a6631604a94277ae616755c2857316757ce70d3ae68faba6984f8bf8daaf657c6997539c8f834d6955cdf1671a52ba15d59d691566986585b8d311f57442ae6648428bb17b55c5ea467b855cef0f30a4abaaf80bbabacf8e62babd9deb99a62925a4df15f2ec2ce698ca95d097ac6b48caaea4cc6157b5cc63431a8daf619eb182f4cf5d458c4eb2aa4859c971672f68d9961631a6b98ceb165ec37250aeaab9e2618b38b39852d6bd8b59955d45ad8d17536a34aceaae2d6386ab9672f6ae81becb9ce342ab98f0e18f35fcb5b3a11699976574798ef15709f1a6ce9e22ae13ece9be1567b8d2af6c5837db51a157430c65d5d286ce8ceb2ab3ad21a60cb31d5d19d16b2ec9785b95616eae87797e7b8ab8b4ad611b1eeb4b2a5d4b18615955ec5ac85977574f10a19e22ba32cd33cc63c67442c9555c42d6313332a5757b0c79955ecae9a673ae628e58c574524b9b2a28ecfaf61a65741cecaaf6b381e28589565466c1e2255bf6557b10b1a65ad9d55d232bd59))
(br 117
(br 115
(k 9 15 0x5657519d57422d6d1472ee63c306d2ada65cbf8bd9832ee25e5dd8b2fe50834a99aee17226645b1617f2455d14317b695591335b60114328e1a6c786558b34615ea1aee2864fd832fedfad213a1fe69d3313922c5a4ba9393446544289d654c2ba63d24fce5b4a1a5604bab4e23eae8b1aca5ec9506d0ca98f4cc851955743824fca191f6547f15d1696d49516d099b1eb195d61422c4cd3f695c90578b4a7e4297b0d10a3b5699824cd14fda518519f5a4bd93a5759d5cc2c6978b192a25ebd85c9ab5d46acb18dfb3e5ecb4869849916d29a93442742eac088d1f45b8274b72e43026488d6a5b117309562cbd84aac6392cf84ab0aae86ac7f37d5f17532a050b8ad4b025b4c28df81d4c91fe618b49852845b58f0c32dccd8b0b06bd8c59d12ea2e45b85a4c4b7eb68dfb0210a0f2e283caead48b49b730257422cdf0df9925485989b3c59519d0ae8e6ad2ca8aa302654575752e4a11a71a15ed85174694d08598ae936648d0b022fe2142e6dfb02574235a52ee5b4b70ce9926143256d1535fc36cb712a3a86f4c599d5a43245fcff1b6c098528457c2345ccc96945fd531422a6aeb52186302a989322c730b9b7e1264584b885185604b70b7312ae8ca8c5b02624a159587)
(k 9 16 0x17554cdb2ba50859a3e2262345097a18715d10a244d12f56918715f2b65dc2d21e446abec3a3e28e57837d5b16961ca130c3442beae9b617513ab4986b9832c152cb9be508d10a157413a2ea2a942618594ff2ee30c5fccda8e17f51cbf0df17ea9b7e19617e2c5812a60aa274c317f574b704297e132574b318728c47cc315d04e9864ccaeb022ea196998990c3575592843c9862bc30d7b08da66c082ecd14fc3fc518af61c2bc61cc3574a9b7e2ea34e998654d291a2661cc518f67f8274589a26d861d7554c17e518bb12e2bcc30c32ba65b523062c6bb9530971a70ca9623e90a998c39530555749905d8f20aa579862ba30c30cae85faa6ca97718726657585274b75cc47c1766049315d215a915d2f65e9651810b2966ae8ae8a934425c4998637c750cb12e61c2ec58cc392e2a4c08d49812b2ae9863024c8c08cbaea4fcc39be508c08468c0aee54cb2987574274275812ca13a659865babe648689691b319d302ac8cba8e58c2a447c5f9691cc9c95d0a912e1ccbda8e2ba1cc655472857330c63d530930c38e611e0dac08952e6498bd2ca2ea614ac8baae659461d81284c357c2841e58107361c61d5d2ca1470a157cc31392ea688afaba0aeb52d395361d731870c35cc5944e8a3986574a15a4db34c0ff574bd17514a0ee23d5b17a6185cc7b2a64bc30e37851d6917761c162a3ae6578cb30c2da5e85e88d5cc56cb4973196619fedf857c57d8156c32d2f0204bf2f457b0e4585cc5dd9d15f32a65816b02618a5284f1))
(br 120
(k 9 14 0xbb8b121669850967059b7e538559a22f65748b39c55c5ed6b19d5742f4b39a26781e4cf1ce28e336738a656cdf0c5ad26d42d2bb89f5a4bbaaece8d28d29a6b984bd7315728411a5093aca8ce862d9d55d6709d19d575850658e722c22d810df284abaea0672341e4c38ee181694c395e2f661c65cc09871462bda52f46246ad5f073b0ec09161576d4c2839d872d637d9d1875d413a32cbaad2caaceb69861a230e1461b35cd9f30e2fd6718122c59cc3ab6187614b38c498532a30a4e8caaeab9a5e12f614ad98709d654a130d630d306397a2ac8b19228e23622c6595f17734c6fbd661855c604c92bc312116b69a6604bd19615e2daab9810d11a6b98cb30dbf0d30af344192658af37c1a65e8cfaae13a234345692bc6f84599661ace057ab2618b105d5592d6618a537c34c61b2a508ab8750df1a6b38578ce8ea1beb38a60d3674579421be4cc8b0538d355c564df1474cc7f18f08f34c5795673a2617330c638df17339c302c38df61430c6153305acc3ad24f8a315b18561cc314a6f85a4b19870ba7386193aca88d8a314e1866f99533ca118f6acbf98532a5b5870af6047385e862cb6b8628cc19232bd690e72da146c385790a12268ae618737c5e861cdf604345730c38df5a49f9ce3a8c08c39330cf30d690c3ad26f942df839c58d732ea5a428d8730c61d5d0579866785a48d9735ec46d7517358c9f85785cd772f4bb0de9756e5870af31cd11750e757c39d870a363cdf59cff)
(k 9 16 0x1f4851422e4bbae62bc55caf986649de0aeae64cc274990b9ac661992186919d228648cb9891ac60b1aee11a2e58f56458c142bb8c91262dcaf5a42dabd99d31e62cb185ecb0a7e13ab48c7ac62f669d755cc58c6e5695dcff4cc5d45cc316ceaae5781f5672667f8614c958d5d0af0c09955cd2f2ee185274baabe09d65469c274baa5e5dd732462da614325750c95755f58c564648b19693fd330b99de1595dcaf55cc339c2342729989c94213aca95d39c27439c39c57ae69996b047d732ce73aba1690a7654e72d2614e72ca36d8717330e57d5d58c3e429caf98729c61d3315f5cd6313273b0217531e266b4899899564c39ce2d677aee0b289961c999ce3bd6d2e42bacf8b9aae16959c59cb9aae272af9ce2ce2ac11a738b9942779575ec5a4af867cb3b3a1b657c59caf99233e91b0e2ace70e70c3992235731575a433eb98abacaaf9deb68579572ca39c33ab4869d9f5cc2bc4a8254715a4ba9ceac8f91d2bb85cc8f8af1a957ce9165067a4657c1e446b423249519f0cf48c8f95f14ce758cc303e46f1567496916b1d2af863d570bbb16b484aac62d2345671a2378a718614e4684a9621fc5599f5cc34454abe0de26cb3977574e744cd30e92d21633a52311334cc70c19662ce61859cff2bc08d34ca199e1424f90b1331662cea198339c2f662c3258155d6d16b2fdbf073aae458ce9421c362cd99830bf5b4ca97559c2ea64b0e6182da15ec59a659c07f2846d2ce214c9564c39721532d633ac79160e71fc63c63d6b1bd54d9d0c79cebf94232a1cec7ace89839d472d63065ad87073aea63d673fd690c0987594152649ce32c2845d4659a60c0ab6509860d330d5717539d590e70d316d39c50b9232eba8648852ae2ea50b662f61532858156d130b29812841fce70a10d49672cce761cff57cdf))))))
(br 174
(br 106
(br 164
(k 9 14 0x186578538578f114261b0e77814277a4636a78af630eaf8bd824678b3a0ee5689530c12a788ce8ef324a70e92d4d306496e36c2d62d6c39e2618918648919e21426e9860c49e247cc361d9558c5ec30478ae62f66e855d732c673855d732f6698ca8cf69434d37060cef3dc51d7b17f58c42c6557b55d230ef0f313734c5ed2306fb4aaf9420c133a7791a34a634ca857d8d25465cd2b3a788798509de37cc93345cc2f64dc325572666085d4c931c27464aee55caf97b13a508ce91a699de1a619233c3048d57cdf0d315f37cdd08d9752ac65d9d19d654f130d590b5813e6fad6234911426541f4b56249b0af30e5ecb74dc39c85ae616b1472d4b2a6e0cf39d7733617eb99a61ce053af67995e2f60af6a5af17e1a6ac8284b5654f71a932a18273b3e2d658cbd99e9186f8ac8e73045d837d593526986d99a16e74abe0cea6e095655875ac2ae4f8d49952bd2318519f6541eecf8af26c1a96948d0c3b3ecaad65657b057ad65bcac97742c2d6bb8bbb3615e918cf8bf51cd304aa3631a624d31a961d5f3c513)
(k 9 16 0xbb99ab482de778d32bcab817e7795eb486d57b1de7882be6f86f95e326699ce2fe2feaf8afb2e0bc982afb16ab83dcb48cd3bc704cb9a62ae5a42dcf71be2d2698cd6959d56432c7387b86598a2dc55cd305f8af4cc5dcd339d690674f72bc62457aae05c8bd33a55c8f67c678cf95e69a4616a116ab8c5a36afa26a385e8af1de59439c314df0af8ef3055732eabb4e55d8b1335dc254bd0ef5cc62d6534c34c39d5f2ec0ad55cd31360d33bd733dc5dc5e427cef55c3cd7306f98231669aca6686984f97932a62d5715f2ee4cc3bd572deb9833677aae0f362cd315337d6530c5ac919470e0b3abb8738b59be116778a13145943bcc365c5bcb719f2ae6995eac86acf70bb64d230df54c674d4ad6ab85ac9f28e578e7050b7ab28579331652ae2d65098229cc38cab56a99be1be2e261caf0df22cf11530af6542f4ab96515eac98e0af48cbb3146744f8ca96b48d7b0e71761572b26096537d5f17b05794219e5e9731575956b2ee16a594bdabe0f72f419ebb9cea39a61ce5ba269b86ac594cf16557c57c7bab21a11a133c65cafab267cd31762bce74dd63))
(br 117
(k 8 12 0x16e9b8e716d26ea98bd864b2ea385dd490bd9ce17f5ecb705796e618c49a6a38a38ce86195e9b827cc91ce30d4965c3cc5b8cea8e2f451cac95f05bb3a9b98602bda96ac5643e982a398739c60c324654c351caf8e7525a52542dc1376557717766cbea920304c95fd4957c564565774cc5dc142ac8acaee5bca10a147c7530c1423a9b611a73a721ce12a618b70712547498632c4294217e2dc739520ea1a4234ceab260860c6197d5ec6549b9af34a142be96e57cc951d850c10c1986142bb95f16e39d390df17e57c2fc6f8b19875fce70cba6e5bc6055f36c4dcaf96d325530584c369415e284c362424ce70af23e1821422059d39c26ebfb4ecb8564c09955a45e996356af826e578ce95b30ab495f30d7b51cc5)
(k 9 15 0x798e70e76943cc73af61921e65b8ea0c10e75b585045b0a5b90a19e2727385598262864848c9b992428f31ceca811a678b71b6629390c505ecaf3cc62aee6054715917719767434ce92c2a38648b728e3a43153754d950f30f320451ccf2d456434c5dc3cce933abd9630c3b3ab6b2aa499a1b616a5e8ac98a2b237ce70bd2d4f316acab120b534a7b96e57c2f45a9a619e32cc0b0a314314e751c18a2fe55c6091b2de5ab122c655c33cf70c719ecb8116cb9ce6f8ababe9baa60af51d3309b09b2f45b8cf16d39c123694bd067b4a7982f5a52dc951a50af1d46d8b687d2f4c51590c539cbb9892fac2a72898a3857a6e58465d491476942bcbdb2a2fc234af2beab8bd0af39d130748710578d33a597312ca8bd60411f52595272b18654d327229208d5245eb4a60ab219a22656447d390c1525a50ad03595a3242dcc12bc73837d5947c47d4902726995e2726fab250b0a3a819726c69aae2dcb1a6e1631422f4beb52334b6a722da32ab1a920b72be34d13302a396a2da5dcb781e4564b6b4a6148d05788d564a116d2b21a5564a12f5390abb2a16b2dece973564565770a117ac08c097358c13915ece94266a6e0625ab0bd604f11a63351319d56547314c3)))
(k 0 0 0x0))))))))
(vacT 144))))
(up (k 0 0 0x0)))))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1.H3 := by
  intro c hl hr h0 e129 e130 e135 e126 e144 hne hav
  exact useF (by decide) closedS (by simp [e129, e130, e135, e126, e144]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
