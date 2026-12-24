import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H2.R1.H3`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3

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
theorem closedS : ClosedP 4 [(129, false), (130, true), (131, true), (141, false), (144, false), (156, true)] (rootF 4) :=
(pb 1
(vacF 129)
(pb 2
(pb 3
(brp 141
(vacF 141)
(brp 144
(vacF 144)
(brp 156
(up (br 105
(br 97
(br 183
(br 71
(br 171
(k 8 17 0x678c88d1ab22ba68c88ad219a222878f934236c335cf66d7716939e50ccdaca1ea21c21c7aaee2753509aaee50d7d1b932a5f4c69610bd68c31a5f511286bb8d1aca4d58f0678ad66cdf8db31e15d565772fa38633a2d47cb36336c597d4d50b19532e63cbb8645ab31e65db90c0a1ed18564a2b22e18615bd2b2634ae9952eeb485a8db0b54459b19d312356a199717abeaa63362cad185f5ab346898bcb7e312898bcbde30a709976ac80d8f17972c3855b185226385a30f566d951a316565c5959b4c466c6fda356474c56cbcb5605ab9a9a95d68d7748c0d2538629320f91b63499a26a5682e55d3644e8988c79ea364b51cd0b5594ac85aa625e83d4b908d314ae848cf52d45e8c690b16a6c86c93a4a8ce93d1a3634be95d3055f)
(br 59
(k 8 17 0x48c889352ca5a84a9593d45a89209212a5aaca18a578a295959c5bb1a222608578bb3648d0b50a99232d4f51493a4608ac8b91762d4888b736416a7a9593155d1650eb1e2292748e11652e47d182be836d652fa54caf91133422248c6c88d0b5264f51d212a1ea2e97d1b2234e10f511a11a4a9821676245a4c399150cb907a9321ea4aabe9e80cc7c858c91124669de1465c8d9026248946628c79722bcf10c118e132224225112d448c889352b2248cd3d4bd1a32ca222335532be302ad898a921d2a283a54905a9d6888bd5e4254625852922f56301165a8cd54d111115dc624b38bba86919412b22b29a95f3d4564ad94942cad)
(br 199
(k 8 13 0x2b415a4d462959254918630cd2467795e15905d9132558d2924683855f0955653d185274d90b554caf9590b55249a93a1b218ac68ac9721b64e84a9852925a91a28a66428ace9432ce4a81bc8b12a4d58529256868d590d8aca5a5234f45145945956948ccd3d4614668ad1855943ad990e0b0a181282c2aca31a3d42b4eb0cd3cd9922c9a845a92182274524b50452924d4ad18a77a222861dea98b48911b239a6753356419556c305a32ce62d5960489862c5f59d3bcb386f0ef68c33a6c4ef5dcb0ac61e219a998a993a1e21c4a30a32b25a4c10950e213a2bc89165264b53d4bd)
(k 9 17 0x5697d19a09d3bc3bc910913c4798cf2f41c46d81f50b2dc54d792c6274d90db1bf0cbaba6659b1b968d591592baa085659b2ee9a81e50f57c57ccd95948c4d491aa67a89197d1232fa504a495d26acd9650d933c798ae85eab2df82b5b90c71b2cbaa61ea2f44eaee88836c4eaba3e41de988b2ab22265dc3c477a62ce97a2b217aaf85e90b595810cd17a4d46ca920f9346316334ceaba2f5590a0ab261c68c33d5d66c31cb719b36d650acb365dd350b557c4d5531650f92d4ac868d0f31aa981f4b5575233d4230b716526a15a12a31dbf5650b11105aa22778628d92547c821c48899444564d92f42542164a8f93a4b71612b29aaee0ef5943843d4b55746fcd1ab21c263a4657816a2464e8d095a3789196e13a9a9ea16e16e4e9b20fa1ea4e8c50691e6668a99352b5110cd09d15a70866aba4d4384384ad1d2a48ae8cd0cd5144e9ea1494f41c22e48d574614c513a6c9b62bc3024c4bb963444222a985250f19abb95f022b0a4d43045ca7a5752316928a6d9ea1115dc5dd232bcef0cd0224a33345a8a98b52be4e9ea26a48caf09d364f910b15d48cbb870a92292b2836d0b06da16ae93d0db274d904e8c16846142b5650b55752309d36c3044ea6a0b3aba379b27a92a01acef6c5231b64d40fa5c8710d622248c6b1b63890b2c648858c9107d3c4cf0cf3044d49d28c038aee58d233bc2247cafa0de2464c837912246389ea4d4b507c9b9342444f515f4c46d83bd315f5691770c113a7a84e9b6878d92f5ab))))
(br 137
(k 8 16 0x66aba889572b615d52431e2bcbba2eabafa0cd3e45c8ab05c8abad22d2524ab63cc38b9b7e292d3856a163782b45a9493a43a55717a28a6eafa156888638ad0bf2e4db5943d415a3b8b39725e4788bc98ead8438bf0bd0873d55d0bf5e4b4aee2bab085e57731e6346540fae6aeeaeaae18918f5ed575f43d4558c75952306ea8a02bd6763d453d417756c679eaae8374af58415a74a929a8574b905c89d364e10af2b42b45f97a0bf2f45798a3740a32bc9d0dd1451f4d91822f4f905dcc10c12b45e98e182558f113a12a5384e95e372d19952eac786fc4e8de21d2318f06b2bc43b3609d29c43aee15d31c5e99ec587c8bd31433633d5d0af63d673d42b431caf09515a11a578ee08d6342545c977574d93a559)
(br 60
(k 9 16 0x15d4d4b28614bc94e14e5d85490ebb86e9352fa14e6689d60463531043d351356059b0b0a6ac784d58154cb28ceafaa286e8cd0cf3143149d15aac8514589ba274568779d23354905c8b70b729ce10b936c54c709810a318eb184a8dd15aa29d23ac674ad8cd0cea46988eb19d0b92ec56ab213d254334c133ac086d9351355f4bc90b5155709a916568910fa0725f4ae92a234234a29527481bcad3c46e8cd524770dd18a1ba1c25b8cb9452b22b255d7b5f51703787c96e565450dd31cc7862956b2855ce109d11a13a6e8ad51433a62ab29a8b194509d5654115909514e708569e23bd232bc0f9514374c6ab2c786385758b5657704a95a5754104a9771bcc095954c09894ed08de2baacabe0dd33ac089d31a5e462c5057757457470d9d5653515f0b915f2b24d49562c4d5791412be116ac98a858a98ab15e1725189a95a2742b4990a31562e456916182274f91572ba4f454ca32a429c2bac293a2ac50cb9254634635791b95d49e96507715e4a8e89ad574b548c15a5c854ca0b0a4e94518e6d9ea14e1565a8639ba0ab29ccd07a9de1ba1167a98e2acad0b2979234be846aba19e29c7d0a19ea569721c236c548ef27511)
(br 49
(k 9 18 0xae8aea822ae336c58cd98f50462d5f09554cf51412be54ceb15d2be0ae9b2a0a2e222a98a9afab18a985f87715a9a8be85697d2f29aa9221e63c6e5532827a8c79b2a28ae8568f91f409d3e46908b3d488b1618b13a7a84e87d364950ab0ab674bd17f12a19e8bace0ab5742749517a62ab22be0e14445f5730ef3d5532ae09d2a657cbd5653117d0af45c5942f457afabb84c57d57c514ba87aa7a3e9631632ae6298b28c1bc5e42558b514beb76c783d46f21c3643d4a310e2bcb705ba2eb385c8459ea0b93d49515d18a6c82ac4e92a5781ea4499a12a6085393a314f90b91565eab214e12e1525dc6f19e5c8ab0b91567787793a18a2e44e90e88b2e2ca4d41f4568558ad2442ac9517a15662ab219aaf87a888952328d912a20cbf13d25c29cab19e132222489de0911826e8488b13345e90ea982445499a1f42543b95a0ee6e89e8dd0a9334af0991527a89e84a9ba6ca8a12a0951223b89710e20c459672f43ac9e89e9b23e83e8bd5f44c4b395a5c89a8c793507cafa4d51709a95945c8889894918abeaeee995f275810d91221ea384779561cc7887a98508b91174c3eaee26aa293a0771b2a2821d1126a515531453d5671872ce5f4afac62ee5948881f45e9721ea7885e9852224ea820d95045b82344e9b26d8aea6aa2b161b62b654d1115e15f334b1a920a72344e9b21823346149d3d5796b43142f42345e9822b263ccd06915e4e85c89d57cef09d3746c82ad0f0bbab2858679774d426a608a90a92ce558b907d30a4eb1e0b91565158f2eea084eabe7a82354517a1742e44e8bd14e2b5593c4bb)
(br 93
(k 7 12 0x15931e778a49d2132304f503a4911b2ac86cac6b086b0e622453887b0a132579ea0e626ac29de2d49d15d4d4874d56748cac9ea1de3b9573d4b28488f558c275592ba888db1573a41eaae9b25c83b8f5099364578ab9de0af314bd3c414126a2a4f563c2a43d46c92a274254cf0e92bc5c86d95a858ab829c870d6282419ea1dc2b4af1b2bb8488f1034aae26aa489a95e778d945d45)
(k 9 15 0x14115d0cd3e44aab207c8d2ac8beabe2fa91aae0de2dd490a70954f46282254537414ea284a9726849184aab24682d46f274d90778c728c5b8ac95e06f1f4a708d1123386352312328257c9525c48c564f904325487054b421532a58f2b2419ea07d0a9234b90a92ac4e8c744425c5dc3bd315f42623ad7d21c1464389d15e13a4184395615e4ba220a33bc5c9790a99debe843aea9197a2545189a90656949062aaebe853848a926e812e6d952524cd0e108717ec28ef274db2fa48c59d591c1514cf36d3d1ba334674b9afaab8c397d2ae334ef0ddaaeaf8af97d1ba2fa66a923b86d8a2aca16736d530b1a7a9189193a13aaf86753d0953743e49d564d91ba6e9562b44c477922315530c5594b182b49e97d304adaae0fa33462ab20b5664549352751116505489d132888db0b90ad3bc5384a99e91aa60ef2743145c90e264246ce92abb8a29574d42b43649519a2755909d19eaf9ea17d55c585350255652ee5b8358be8fa59d355141b23a49526a3e5590254d9565232bc18a1f5751494d452416a5ea62314bd18255cac94559d7d17d6b42ac2f46285f4952d47d674156a995b17212a7ab1a05d2222bc8717a1451622ac8729c4587d0ab314cd0710c68ca4c8c50cd1f45e83a54531618b364578e61d22b26c98e4a85e8c12acdd06655717a5257d054a2259c748548bd1d16257d0c3acec7aa62c62d42545c8a93d41727a97a9181acd9199305594f416a29c870bf16a4587c87a8d91ac3d4c588e2d42d5670b54c49513120c3747a8fa1162d42d4873149d08581))))))
(br 135
(br 169
(br 103
(k 6 8 0x15aa29ce3746c98e0ba5c85c9262b424c950459ce63cab3842f463c7c9561564a81e5792ce2fe59c9331cf5)
(br 153
(k 8 12 0x17517539d450b4a8a0caaea7aaf2c7877877aea63c2ea6ed8f34ebcb0203c8c8b02c78d918f445690c788b18e7a8c797a3657562c0794d4f505e90e316126a2849b0277aeabf85f8e710e1c2375451792fe61c24d8d31e31a335811894f410ed598f62cf559c2f431d1104e9061812f463ca912a3229a90e1676ac8f3d463cd90439721566287c91e73aee172c58ad11e254f517a364645811ce2ea5dc3d45e975302c5b1e15a24c2fd8f0b918d2b4e759d59)
(k 9 12 0x4f45a4ba8c7ae6c686dcc3b1eb2851454b1ebc8b98ba96563c6cb1609331ea28a29ce2baac86c98f62c62cc55fc2c2c69692e618d3658b0f95942a439c9b5e426c4792aab823cc52f20e7634f518f26c672b42a5575e461cbc91e11e21d67514ac859c8f0bd0a92b5791752ce1dec3895315811752ca7ab0e28a2eac3a8630ec087a89b0c6936348d931e889571ea23d8562c2a4b28b49653d42a58112a6287a8c09453bc2a5850669de4d8c75e4a779c0c67a9110633645e4930c514507d3d46918b44451463cc3a865e4629263c8bc8f50dd0fa888d90ca97a2f23e92612a364dd87a9bb24cc5604b098538415ceb14e3225e493514c0b0e62c30e6049357cbb91e18d30a7589b17f35a1f57918ac08c391e5649330eb48c5aee30ec08ae96561463d8d29cc08c75cc32a53b0e63cbb9de11e4589a98ebc9ea1222ac62dad17723c335591870ab5e43d4c56051104e97e2b223c255810c0b1a274a929c2a4c73646b6fc0b9604b390e17217259d8106f274e717e2be3d42d43d5872bec091e06f1cec38bcb1e2d21deba97923c12a3e4b5152b3a8a0bf15a3387a9360a2916569ce0ce438468708f52b45dc5699a15a4a8a4b0e779450c09debb8114ad22c24c5dcf5254b523c1ce7a87390e2fc15a7089a8c2b161f2bb9ea12636c9aa8a1b24a91e4e8d60f22be4794514930a7a83c8f50f523c498d92543146685cb1e11e4a833abec081a58b30228662d4503646f09ec395f23cf919506ed8f6041bce75a461d730bcb022e55f09b274a929dab)))
(br 171
(k 8 13 0x2b232eaeabe36c6158f15d4d462c2b4e10c792344c9d0ca93aac823c66b5618a11e778e72ec67aeebe8ac98526a30a7092a2b2778629b630e9aafa2be135222c59815f45f5772a40d957d8b2eeae8be8af8ae33c4997a15f63444cbbafa1ce2ee88aba2f2574f507a93a12a59d5d565992e42be4784d46c8db57cc7b1644c5945e55f31ec08318db12a33c5daee18536466ab2b0861c7c845b36738db0e71b65f54d0ce98b594336b28a90e9926c3ace2fa5357963c5f46058b1736cc3564385c9ce302478a766d350cd13a13a2e55d31eac8d5823cef152e985705c89a9ea478e715e5d8cf5dd45)
(k 9 15 0x372ac8e49790cd3160e75144d4ccb162eac293a2e55963cae817a18e8884ea6a7ab165f45a54907a97357473a8a1f215e4a8b90439353d473a8a1363d4c753423c39cb92fa15e26c4784d98213a5e9f215e2e420c568b911e13613a479827a8d917a638708ad1c24e936614c715a08331cc109b2e4479ea0c593a7a88f2f462c479b24aab2bb83365cd7716505589192a7aaeec5aba15a13ace85685f57723c39c9d1992fac782f58f1ce5ca6605798f4ccf508b17a7395605e98ece8ab0ab2e55d5641ea31a614a08d98c6952bc95d69cb9055b1a2f65dc2ee57b66d895d30ebea9a3360548bf385771ba5782b49359421c5f86e95ec785481bca926a458499351b620c479727385349308b14d2ca4ab1e0c74cc7c86094113a4a8bbabaac82acc106395a254b913a9a8a6855aee24ca93d54559c04d93a34a92182384e70cd0ef11e39c9d2f42755905a85388f3d429c5e93d26a5744a94e21c479ea4d93ac58738eb0f962c6ad810d911e27473ab2b08a68384a912a0956ac8f3642baacae61d65e854981262564564bd39c574534c51ab0bb62c9515d13a18b2b24aa7a2c8a908f2f4f52e413a14e1f426c9d3644c453581131274933841cc2549316a13d24ca90a72b41ac5cc9320c2d49d19707d4d44d47906b24c9b19714e16a1812d4951824991e7a87a8cf0f524c4584991e5e98eaf8b9855a462e6b282f655ab258435698afa336a2ace18b4d4a08708e75f4b396161c2544e8ab2c20cbb2a6943e57d0b95d55962c34acaaca133565450a917230e4a9651335656763c1492e616a26ce717a98afa2faac8478bd1971766cb161792e6988bd08f1b2c584aab212a09533d8b3d4b957d43)))
(br 171
(br 175
(k 8 13 0x5c9160f1386584bb09b15c770beab23e42b2788ac8d26694e0c794e2e9350738d929d5917c5f43142d57d19c19c8b09d0c7ba66ece73166fc5f24c1a41b253b0224cbf09897929c2f8be43aa63c45e4c098d31c6057d65c1d2c08cb8cbafa5c85e9e26785892e21d970d60be1a43e5810bc8be7a94e116374930be9722f224cc733c7917d2c23c4bb04eb3a5f84a84a9d20d23848b1b62c632eacafa15a788df9ea334334f90bc9e25f47c97a47a460f10b131c4e94e2fa5e43cc7d2e4568548953a42f6ac9970930e15f47c87c8973d58b07907921d770ad2fa5e462ac60c55344e8ad6046f07498b254244c733c5dccd8aeb1618b3857d063b2e62d6323d0b)
(br 119
(k 7 12 0x62cbcb1e2bacd8c5aeeea8568bd2ee63860aa61873043057918abe8a685e9595f49d0b29163161762757d2a6668a68bd2a63e466b0231e356c28bd3c426cb90af274b0afa31e684bea9a17d2e56558c62c459532c215a788a99f218518a7c93a3660f262878b3a31660afa12254c54c9b1851364e99aac83e4a711614e19e2fa538f22f2c08668a1979152be9763b8c781f5ab5f4bc8568cd644690cd2bc2d49351517)
(br 103
(k 8 16 0x18a748569c2be8644be92a2f57704ab1e22c5eb161c21520ee2a4cd16a0e72a4ad51457063ca319a29c5a91eb08ac82b4e10953d45e91ea98c68a298d2a42a654a7a0e12b6514a9534b50ea23c3c96545cca8c7b1a748f31ea4a84a8f5095564a2aba15a514e91e63d495046b1a5484a8a99529e84a85e5452a54d1591ea5155d6fc31a468cd9592a69e8c59455348b0f52f429a5485495a2f445c708f5254ae8b2ab61c2a2ace0691e4093254b53841731dce12221a4a908939c798bd5f4b905f9461975649b16259cbe8468334a72444983b95e28c07d1e4be8cd1dc9b45cf11591bf2b2b98568a32fa2544daee1d2cd845b160ea2ee322bd9612b61d2b985357b2e6bcb7e136c58588b91ba2f43d4b522c2e674afac08cd87531622c604b28c895b5ddbf2fa47891823cf52f217aac8b294d4c423d456fc5e57d65c0ad5e5bf2bab38364a30de1dc2bc5392226c1e4935fcc7)
(br 191
(k 8 15 0x5f4b3b0a4e824ccbab27884449a97d12abb98e5141e25155b2a624c9998b655532a4b09451e218f2a654ace31c63c42d652b248ca9899ace4a8be3162a4a994515328a2745905c952274631612a63b8c716118e54c4e945254750a713a2b258436ca72e442cc708714ea9848c63a26788c7a8adf88585e4c589d2ee709591e4cb9450b51c2136274f144c2a45e9cebe81595f4c51ba29c9d18f514f91bc11a514a99522740d90d2a9952274a295b60454ca29f23025e83146308b933605672543e421cf144cbf)
(k 9 17 0x1bc3342e478a26bb8c58c5b365dc59cbd9632f2e19131261872a649b028b82757d04594d61c2459d26a2744aaa60e25e44a8cd13ab085ca262b2788bc9135144d46d86ca262f4631670ee1f216a42c951cc15a499352a40e76145a8e11e6be93a132093514bb8708e91b2ac90b09d44c5d92a0bb15942c731dc314bd584126ac97d0bd2ee2ec378ee17a9185ea6a7881eabb8d60d929c568dd1f42464aa623a4b398e57b7e1f236c3855304e8cd1a4498bd48c09a8acac285b3630a644889595dc5f41c4f118e91b7e5791e3020f93324d428d7d25462cbd0f92fa2c6316ac98a5e4b384aac2c28be96a30256462d132fc9d1812262ce1dc4d4a92bc364548de0692a45711315e4ea8a30204aa66c095b59c749132e42265645685f2f42b43bafa17ab38cd1132b2334b397e788674635671536146157d1852746144d99a22829ccd17930a4689d2fa2c8a697d13aa48384ad18213ac58a9b1a4f5990e72742b44ea8a22839c7588abe96105aa7a1ea4e8b22fa2b54917d4d42b454ca29ea384cd22c3164e82f96a22c16a2e48d10b126be81e57d1220772d45d2b4514bea9a748df9b23ac6745dd8b153614f516318744c99ace4a8182ea8bc8b56fd531850b95f49a8bb98b564f118d26a3c5670919e2668d90cd36c266ac9ce5e8a687a9822f462836ca70a33d45e8af3345845dd531692fa584ca935346c593a2fa3d4a28cd2d4f923d8f)))))
(br 195
(br 119
(k 9 16 0x26629a286be8be91154d170e995b7bc1bd9748c574a08604935346a5112ca08f4457d69c534b286daa6366cb8b48bb5f4ad93339c3a4a68c29e2584be899aa616a314b091e29a334be9612a6ce8bea86c78739a90b55f42c44d88f2ec24d9757c13a5755f11154cc705786ac8f54ccd03c4b0ac63b8b1888ad2479761792ca1dd4915e538bd9110bd6355b5dc29ab195f2cab19352f2adaee504a48ada9a1956fc535a72eeae9650bab0258c3e58d2ee2ee605bf1773355328c2e465c3c87c982a98ad9a9116788c587c87cb0aa984daee4e8c58a191e15229c51847acaa999ab482e57708f11206b60423d776fd5315b22c24c56c1ad8132e5598b0aeab65c8af86b12647a465a933047aa6639ea17244424d232fa0e758d431635dc5f47a85f4b52f43c54914931d5f0b1afa535651690b497a594538b2a22df85f8c09792bed49260fa25428c548890a924cbd1112ca1525e98a356524c09112757d093091594f916503591e5e97d0ee66aa6988be95309d12222c26aad9362c62748f39c54c9aae617d334116608f908f33458d7d1dc234e759458caf1ea1e21ea5c8a913a1531f4275172d46fc458ada6a5f4ad24d45)
(k 9 16 0x2eeadb8e15b69d7317726a578ada2218b445531a71a7604604b1aa62a64792602453118ea68374b2a2e5354559c12ab08708f5575431771131615dc7886ca8aad88b96529ab397e18124c6d87088f44424c5e5114d5536fc514514126a29d2314bcab628a578adae613d514b08f10f11a51727497e1e22bcc558c2fab1a861d258c3a4df8c6604bcaa6226035a261ba5595ea2857ac6b38a0af24d4b3856d99594352adac2898b2aa616716abca461c29eaa6524b08568cd0d92c29e94d332adb0215a37e56ab60f959cbb0d94f56529a2ce5f4ba9614d44f553514a18789490d5a466fc9eaa651456c3e55353412aa28d959409d6745e8cd56d61286bb83a4bb185594694749432ce9e8c49451456955b17d2a65dd3358c8f63c18b262a98a9a8a2b68997e0c0b4e2bcd9a9a28ab297d24654d63054d1724c578e759c2c61b358d4d42c2ca36ca6b4e0b742dcb14d6fd5b2ce1453a439d1154c3d442d631ef16e6055b0b715eb3a4637afe2922f4a985c85a8d6ad2499490b911e6c9d21b22ba5f4bd3c416a574e931c2fa2e44d97611e5f44d9267382d2478b518e5e8b097d18eb28d91cebb84784e98e0f22c66388f29216a31c47b023b82d4cc95d58c31d4909d16a12a4789117d0e9534c7604931792ce316cb84eb0212a479b21362b424cb911e739c218e13a31c668b55f41c2335491f2b282a674ad211e5a87498e0b5524e124c1e6be97a0b95f4b49ce9885c823c9b0b711e5c83587c8bd23d530973c5690a709d2ba254b92a63c4479b212a12a5383e92e63817ad48cd1531327c91e11e4984a96e31cb53d55f))
(br 177
(br 175
(k 8 13 0x588eb18f09362c9b09b13abd89196a0cf5fcbc8989430bd5cc54d7969c274d917a5f8b705a9ea364754279264785babac5b9e3322a4ae8bd1b319535a316c79776ac11e9199e09348d9754c670d92ba09d6741b2e7aba17a9eb5217a669e21360bd6b4594595694f42554d2ba0a924cb72e448c3a49354c57426cbd0f5334f125c39c1ba5e89317f0dd62d1718b6547385d9ab216d185eaf2b48bb8bb91e17a39c58bce5a823c933ad7d0f517a1b20b925cf542c674c59622a423cbd27a57423c9e96a275a90ef22c23cb70c0ae62f447afa498588bc93620c4984991e17a5cd7d33cc7)
(br 191
(k 8 15 0xc65e85eb021f21f2c089515916e3187305ba66246ad92e26cd900b23749d3e43724c12e91acec79d636c9192e62cf52e45e5611313165e54507cb2ea981465f9c23d50b1973c418a25cb3ab665ce71bc10e3147481dd2334e51ab617a1dc2f4b28b0b02d59111ac12326c378aecb88ba660f173c26c671b65d8a992322e1722d4574c515a15abe94517a3385a94514519cf924cef0ad07a9462750b09e8f542c931de6381bc4381dc889362789895309e12354d7904f39ec59260a921c54c9319c5a4a2afa12613c43ace5c8278b117a7883d40dcbd3c4a305ea220bd564be94617229a548b524cc733c2a45dc5d90b1cc59cbc85193316a42d7d3165149d1233c42442b50b31caf)
(k 9 17 0x1ad610bd222a99456adcf1cf2ec2bca9b2e31c21c2e4d98ce06724d530f109354dcf2ee1e21ab1ad772bd1718b15b15b584beaeedb86ac222ad841b2e2edcf18ebbb4e2b60469b625448cbd15ed68a995b605cf0d915e4797e1621625c82793611126c5188315d24cc715918ea2831dcf1a908f31c31d994440a2a824db9e2bc638b9abaac8db8c715ebeaee6782f4548951ab77cb928a1162545698e3565cc54d812fc19e9191e19e48caf59c0a918c3a4b39722b64e9b213325456c696041cf5143a4b915b6043724c2b64e97a13613615a32a9ea862fa6284985889b1dc4f48b09b2a4e909314d36473ace3d45e9726784f4a994d19a17e5f5ad0e766433456a9245828c9b19d2fcb397d2f4f104d8a333c28d9706f4ccad85e83c4bd16a35839c8d15a7485ca86172584c515b18a1592f488b1650c9d0dc2a43a4a98a9afa62cb08ca0b12c2c28c50b213654824cc52f4b91850ad292459a917a33439d7d3c4673bc17d25432aac85aaa65043044e8cd16ad18b21b62a65e84f26c5646cd53282b0bce316604569b24eb3a2b254d3d29ac28c293359c668585850952a65853d09b5340dea98952b466baa0c2aa63c59d19d254675612862c2b3b5a1ea1e22ca24b521611e2ce98b17c6689994159cbd0930b918b274b08f15a4255450954cc2c24984a8ee5a89ee785a8ce8b21e254cbd0ceaa6dc8a9aee0ceb16ac97729ac2834ac5a6661429ae9aeebe8c295b2fa4d8a9ac2db85c899afa17a4686c93a3343045e83e88d0f5254b913a3789190b5842745e8db26c9723c564a086159d16a26662afa59c5347c8d58a306f1ea68d59614b09432822d58b07496709d62c951de524504be9f229a54a8a08a5245945855929a18a3857d2464a8739612f48f1490ee2ea4f4be97a514f12bd8f)))
(br 153
(k 9 16 0x73dab18b24d53031c45d8b28a1c239c79afab3859d5928ab9b7e578564a997a1526c8564d925411ea295e2a62746c945011ece9e2ac8beaa61e2ad97a1b24a8be84458b5a4b3862ccc9852743e43846e8e92545e9560e92446c89d31d59065da5564c88acae616e1f2575595a42ad67514af6fd77078ab62d2a2822d5b15b3165eab22b65145e46b5692ea4583357719d564bd0c5255530e90bd3c42f5135cc254a995b0d951567067549316b483d4bb97d5a4ab0548f96ad7d0dd13aa0ace50cbd83a4c5aceb98c8973535450c509d2ce156bd89eb024a8374ab2f4173274b392acc82f45dcc29f24eafa0ab1b2274951f2a2ab25784d4af0b3b1a2fa5dd99322b398b2fac08c5aeaac9490baab2a194d04aa9a3c4b382f5595f473cb3a8ab485e4bbb3231a664f117912aa2ab60b3916bc83e45eab2254a286758512a3e58b5a4564254eb5f421c3d58b5d46ccdb8955dd5323d8f1690e7aa6ac8c5afa5ec644515732fa5ecba8a98a9a8a5f56917d13539e1cea2ae617aad8c5aa62bd5963cef0504b91e2282a2ab62e62fd4d17d574514c585bab618b2445349531c17a9a84e8c74455d0beaba56ca28952fd77088aee31e5face17e4d412e5e8c70e12fd1107097ebeaa60a2ab6c78baaa67783666ad67514ae94d0c71561d2a28c5aba59d772bd7f)
(k 9 18 0xa732e05389312a47b1e65d5308f2e619923c5e55363c172c78f118f23cbf32ead819a5f48f04a9265c98157c585771cf05e90e08b17a49af22555f15f22224cef0339de28c4588714512a5f8af92608b5342b57d045a226691e3164bb1ea981ceaf8ef65457c2a6c79dec08779cf31e57d7707795f5dc514ca9770ad29a335791772558f23d5b17d04aaa656c6555f63c5a4be95f2ee77b2ed582e463b7e08b23d8f59c3665c8c7073843b2e6fcad8dea996705dd5b2e4789452ced5afe39e222b28176acb7e0df92a558bd594af0bead22bc37e738cf1cf2ed5909d584ef17705d92a1c22ee62cf52ad6516506a57d5951751439c19cbb05e9ce1e2654bb2bc156738bb39e6542f4af33d5963c63cac8bb85e9723c4a28b2afa12a2f5591cf574cf65c39c1655345595d62c27473afa12a565611e231c1ba8b977515bf1ac0a29b2ac83647348dbf2ecaf1451816acbf05585ca62a18c70bb8912ac116548952e45744a8f509115ebb88b31d4d0ab15eac873d1715ea299eb38918e70e7246bc8ca8899992c21b2a297ec78ac8e718e2265fb4e1a759431d5965c69cdf92359c1b22f4b3b7e73d7709b302654ac82e6d39615e58f1953c439ec7a8a31c515670b398ebb99e2ee53448d651994442ee62ab277ab61b209562ca70d9314bc89704aa625742b6ac8eb2f42dc2545dab26c8cc9793167a9722ba0c62ec5697a52425cf53c43c44b8ef0975244f43858136414e4d9ea4e829a42c954c42b2c097a17ab986046917d2f5491b23d4c71810c5564e757d7b)))))))
(br 160
(br 137
(br 103
(k 8 13 0x74961332bf98908d17abc83d54565c15ac78c714536c28a15ac5b1e5585358f1b615aac8bd66d670b087a8ccb6e55ab62bac5aee1611c131ea2afe11a2f57932e2f2d385145e8ac956ce8b0854a8a6e9773d45dd6519b6ac584af0ab39c2cc584a295e8baba1bd564ba87aa8a28a5a9172b56764c10e1fc57ace2ce6386e8584a2b1ece98d167574ab5cc5dcc78332bbaba15ac59a731e12a69d4d17a5c8bf856856b4a3758f0a68b1136c795d199152568dd65d450314a315a8589b026cdd17abfa2e59c574445cb1b62f57731d630c298914565ccd973197156c5a2e2ce614b98b3956d385159b0ad11aacafe31a3745345e97212a23c3d4ab62c30a56854935374635990912f4c75dd4b)
(k 9 15 0xb09722747f1633666398b08f18d66423cdbb1661d8f06cb1656c56d9943c6fd4b13356cc70dfa963f85cd9915952dcf0cca66db99302f4f13264798763c33232ce116715d2ce56c564ad664f5011e999eaaeb165850f2ac5e41b2adac21c2c597e0972b6e5833aee6cc3c4b08b3b662b659c6cd612f456cdf9563f8b98df8ab59caf0ae95632e396d582f24ea8ad9ace2cec397f04097215aa296156d0f09a8b115a535670cc99359d5905584d8ad172a2a1e14d2e4558cc9452b45e91ead82742f59d56d610af156b983222bd330b729aad8bd694c499758d8f39c0aca96cb98f30ec3b3262cab29662d456fcc98a28a298b63d3305bb36d5ace58caf1970a2ace5ccb1a663661e365c5bac664c1baa285e9e2d59730bd4cc7f5fc34263c5bac618e7097e8b83325788d15ac797f2ba34218b6b41612044e95e23c2dc56aeace8ba9612f58f078b3a2dcbc8e5b1669c31ca695d75c16ebab1e13a575595fd6306f18e17226ac39561d25b86142345eaf247b1e1e211e7097ead817aba813a7ab3ac7ac60c9b4ec28b0b1e61d650e91591c23e5651b233a172365652dc674c6b1e15d3c45b97a18a2dc16e63b3a2bac59eabfa7e8580872fd0b176bf8858c591e11e5db1e15d1ab2f56118ebb8bb97918a15d332bb8bd43c5e4a28c686ca8a4786c83a4b92745e8dd5858f06c92a3743d4c528a0ad51463b3a13a2e4628a291a2f5795fd5b04e8d907a93a254b90ae972558bb166314374bd1fc3325145148d14553461c9d17a47b1e2ca3142ccd91762f50f59c58c2e463afe29a1ea167615652ea1eabf973664574b3b16cd8b195b63c59411ace84eb1a574d918f2f5614fcdb))
(br 122
(br 133
(k 8 12 0xada7e5cc27ebf98f6ccaf859ade326a2aba5e9595bc3155b16f4fc5bd730b7b2aaf90e2b218ab998f16f61c5657f2bc5fcb78bd15ebc8c38d2afe2b4ba8ba82bd7f574c50cf15e2be31d9d5ccc88c791e0b72b4d686397abcac61751690f95d5632ca0cf58d5363c2ea5356316316eaeafe0c50af6fc23cb71c22d55d1632b256828c57aba2ba5948f2f56f05d8b7966ae85748f2f47cabe2c618f58cb729a2eab49850c99b616618e5e8b52dd5d4fd8b)
(k 9 19 0x59cba822c3d07950d652045a4c292a0bfb66af8a9ad256c54d4515b2d22eaaf8af8b7a86b29452ce5684eac617554c2f2a985aaca568b2abec586c858c2ad651652a6a29025a8fa15f62c57d95185274b28a9a8a46b5a1772be1e42b48512226457c5692a7088d030abb89943c9d09d244274810c293a3c48d31416e4e9b2040abe54cc70cf15630a445535dc31d63067a9658caf9533125a454d8562c54c6cc65cbcb1eb38bb97956d452d59d18b3522ce15659b221a164462da9204bb96623c2ad67342444ab1e6c58c592615e2ee4896e3a8bf97710a50cb39022cce7055b1659cf30b319959cdb0852dc5d0cf0b931649afe56cb988b10279b1654cab0cf58c1021665c9cebb848862c7d2ee4096e5a8c585caee1672e4cf023cb95dca99564a811ebb84aabe3365a8f32dc2e4930c5a22558bf9b64e857ca996650c514b195f59c10a7989d16736cafb1606156f3ccaf9530e758d112d410f2cc2ccd49851341348f2e43e8d899d21e4eaee4c85dcc71672b25c8b51772b6316b796e7085bcc596e54c2545c99e6c89a8a99ce5dc62c2ce3cb425598aae85dc9518717530a1b62c667887aa62eaaf96617562c615772c6479021115dcc58b18d4aee382c590aae8bb92a5c8d9054d7534ebb98b3154d05b89118e4e85b9326e8315952ee2b6574b194315f2c6598d3ace5c8b78c295d5dc8f16f2ac11ebb95b2c611eaf96731c61461595087a665bc5fd955d423ccb8b7b2aae8aeac6a98598950f323c614b295d2e44cccbaa606b3cc6d84799e24c57d3f31c5d443d5d15365cb79652ad8b059d7f27e04d90ea998b43c54d5f0afa1e6b56f5d457ca98b3afe28659ca9a1e10e5dd6f055a1e1725b8af06923d8b57437e18a23c8754c54d6708716ec58c7adec293a08f20465cb1858d756b465d5d54c2eeae98f5bc2044e95305b8cf126ba965057a22ae91e19754cae956c596a3c4bd))
(br 117
(k 8 13 0xb70599b624c1f4799532e423cc994e6d85792629a5bb1611a163574b71b6b79b22a6588564b72a60d26d95a09931c5b8b137418b634910af8fe126c595b2e42e4674ef15f2ee3f8acab6a986b4ae90218b6b4b927eb797a32a5842ba268b50e91852e48d15f2de3e8ad06303fabe56cb92f4b7057449843b5a4097a365530b333a534574549653142a42a4889723148d15a2be2de5c826aa65e9b687858ca295228a3e8b518a0c52ce878b1abe4fc14e598ad98abfaba21e152a28a29723c4ad1532f4e7)
(br 112
(k 9 16 0x1651990cb2e69abde1b2594db04eb3254c6e8a995a535d90b095376447b1e15663cb7b2e055aba21eb08ad4d45b9ce1976345f85faba5349f85b8859722acd9aca2cac78558b911e31c57d7327e63c93032eb9aba584b2a2e12a31c5599e63c5750b2bc61cb395f27e09f9265c89d15d11a2748f36c29c49b662dec784e8614b9166ae94d2dcd962c065b662bd9d59cc582fd6715343d870cb1533645e45b8b497931ad99ce1b656d655fcb98c685b96562c5cc635650c59b218b365ad11eca9b65e56f0bc9965cc2bc6596e1222a4568b729a21e4e9ce2ca6daee0e5594584585672d2d68bb9671ca62d7902a5bd59cad8568c98ad59d65046aceb097e32c2bcb31621d21d25493a13330e468a92d415e4e88f2542a4ad5a59d0ceab621ea98d696f5858d0b3aee06a2b5791692ca4aa9a3758f5142caa286c8932caae82e44e8ad2beca9892ee15a2dc2b4b95942742ceceaba6c9b629a594bc88f27ed9828cb49721652b42745fcc5b5a32eb3b3a3754529ac7ac62e65942ee4eb0a0e92545dd430f92cac584e97713f62d85634196308639d230a4d4991852b42cc7909a95a4884d4ad2144d47d0851330ad65c5dd8d2bcb28d9254199244ad0b32748d67428a4c84d8cb1ce5cc39ce91676149d0b992a51455972ae84e89109d0af31d9737559)
(k 9 16 0x428b52546c4b4979394322322b99d21cab38c518f2e60e56a56562c2cac5859d7f316daad212a1ce54b12a68f286c8b318ad39430e562cbd0d997a36662cad0c5535751cd3be1d236c62cb38d916f5cda11a15949516f2cac38e6a22ae833cc707891a1613a47893ace865cf113aae8b193311a1d4b384e8fa2ce5682ac7996762d5d31418abf98b0ad18abbb1a32e634136c58c52ac3c465d852744783e93f11e638c6ac25e83a4ad0b7156ae8bd5bc19745c5b93a5bc22ecb98e26611213a388b3932245971764fcab3740bba66bab0a594b196f1651735d42e654cb31d2c285eade1536145696559dbd0ad11a1432b4bd0a997a234274e917762d850991161e22ca3c8d923422c9d31415e30abbb1e31e5e819e6c91a2f5652558d0a9b0a059adeb99110b7ad2b29562fe5bcc517326632e6c8b9ade43c95574b95645645742b4bcad2bb8bb8e716e65c5dccf0c5a9a1ce33a7493a10b2dc7495ac7ac6366574c7afe07295abc8778ad0a715adfb162f2c3a96166126568499b22d4f915a166738589e28b863ce91ca558d594b2e61ca6742cd5d64cb199e3cd6705758b0992b4bc9ca3c42b4274173254b7574644ad3a4342564d915a15ab28d6b1ec597942d6f0b3ad23a45fcb78e958432cb982057939c704bcaca12a382b984095239c39cb2b5a7495a2345cc598ad11e5e42a6564ad12a7496563461c39cb1afe5bc36456cb39cebb8599672c6b297357432c2bcbf8c3ac6356bb9ce10f59c1cac8ac6c79731675954d2e41f28b8ab1b621e73854d7915b61c62d6363c2caa595b2a62ca63d7965c0bc9cab1a2e19d56c56c7d2960cf2ccceac62b658cad39d7f0e931e0fa2b4bc82d50f0e92a59d39c2f2728b55945e4cb1b2bb93631603e9565d833a18b5bd8f2ac7d65caf37545)))))
(br 139
(br 112
(br 162
(k 9 17 0x49aca266bb839d575f4262ab94e65c29cbc8b90668b16749b1692fa0b7335654c41a54c5632ae1acad0b1a9254c58cd92cc27a2344e9722b4364b359c7f5fc0a76b45e58113165d770cb2dc1724387317d10e3f96616e2ae10ac782dd9b364a71772cd8b18b58d6f15719b59ca985956317d54c2ee6c96559c2b43f8c593129d5718c2d21b6b3aee61cbd8d08c5aca316c797d58ca9b5a2ca5e4bb836d652eeb3953604bf0a704289362c33653aee58cb51622ae50ca72ce5bc5f0a71ac3b9632a431c950beaa659c5dc66a9611ab78488be952b182c6ae9b24a96607710a6693616231cdd093093059a7a6c92a214564738acaca2c64985993d63c8d2e40db5dcbe98f0b35bd690a58d2ac6bb8cbaf65fcb7859ace62d651652fa59d571772d25ecb397d39c5dcab89b1ce20c31e5491a24c594ab8cd1fc5dcc79352ca42af25699e2ce0ea59c59c994f426c9d167374568b384cd6718c85b1e19d55c6ccc78d0a7ab487159d2f2b385e46319565ccd073a7ab083359b0b342d5d20427a1724e93209d2044c95a15766c28c810ad1bc498d20b35a4b185a89d59cf915d17958caba16be8c385a8b919a2165684cade2fd7d13d0bf3746687395ad084a82b4e512a5c81bd3d2cc4f4b384c9ce0e72b57d16723465ccd2058f5940b35bd9d1ba18b5dcb7aba2f65dd5704e9620cf18d7707f15d5bd9b0e72b5674d42e45689906bcc0adec58c5a9658c5bd672cc5dc1e452d8162c3344e8ad1ceb38d60e724d43564af)
(br 99
(k 9 16 0x52cab9591575fca98c28a49575dcac8ab9594d56f19d1810b12eecea6aaf89a9591692b2bb9530b31773a55f6349d09d15e31a5496537415e58c2c691ade0d2af85c8cb16685874aae14ea993a13a29c4d84e89b2d42d4931f413a3484ea9214613a3495e4a86e8ab898abe4e8bf065a4655d6f15e4c8a994b2be2a615eab95f2c63c833c7d09b275812a57d15906daca336be82cd772caacade5842debb9612fa2ee1b6b78af5954b15909919e36d770990e52e45aaca12658833c7d42d5716f2d2292564408ae24c18724d8b19b1b6bbaca31685849962af85990b0991263f842d7d17d6355f17733c196be9110b35656f54d3d15f2de166c58be8abaca2faa9854d110a755d7716f2bc274598af56454d631e45dc48cc58bb95e6556f091b3a5e56304ca22a9b5a111196ac8b55648593a26454b3a5256f2c62debd82cd6f216c38b7afe2feb982f2918db2ca42d6f042af25faae898b9842d595bc62d5f1a52b257d6313d0cf62d5365d5d)
(br 92
(k 9 15 0x2b259c5649d0abb3212a1fc3e8693956517718731eb2b0aab8cc8abb16af855d792ca5685e4ad056b16afa8619e11a88aa60d9b0a2548d0c28fe3c8855645e454854abe2b24a8aca6a2de262ab9536149d6345bcb48b4953594b196118d57c2b49a9650b319e5bd8d52dad0b48fe4cc4d4b0849af2ab8ab8ab8fe11625449ad207f24c4389514e5aabe0931ce42c6f63c2dc152888cb21cabade0d22542d49333c55c52c28c3f9ca55d7909516515e7285789b39c52c4d952b18ac83eaae8595a0690b1a86584acb1e2ae8595e2ae2b23f8ac9ce2622cd535fc55c55c6909339c55c9a8fe0fe2dd8757c55c57ade4eafa2be27433c56463cbea862ca63cb32bc594c08c0aae4985f8b315e6c92a1692cebe885ac22ee2eea98bbace678be97b18d55d5f17d2b2152ab95ed98bb8a9a6257c364988af5bc614e91590b35dc54cafb662de57ace3f862cbbaae1ce5948585fb16af8afade16542c59aa61ca5bc3950b585874f45a4e683f95707f5bc33d631f42ee59a7a39a16a274748919bf5e4b38fefa8b995716607f4445dc5dd1355c2ee3fae62b8ab96339c07d21d7732a2aec583eac60fa4285a47d1d24e84eb0a34b922a60672cc518bf36458c9315f3520fe6c86cade2fd650beaca2b25f5972bc5dc70d8b0bf44d572542fc55d130bf5dc5dd6f0d92ee5796361d5d)
(k 9 16 0x1f22ca27abb8538b712642d5f2c41b2b787f2cc2544697e1b211a2169e9625781fc9b08b2fc4a96f08d2cc5749e94e2c62fab28c0abe4996a2ee0f92ca9ea929e9b21b24c8911f4469662dc5785f5130cea26b2889aba2925f4ae9665a8548af33462c19d5644f54933c55ca49591fd132b42dc52427a2a46f3646696610a1b25996a16611a4184694e5785a8216ae9b25992a13d0c5b42a5aca57cac8bbafa56b2e07d07c9662bc954f41ce3e8bb8e74f4b50598b515e16ab7aeeaeac24085487f0871265881fcb1136162538738ab94e5a8ad1872cc1623f8b3126bf8e60acafec98889ad246565770a916225439b022beb1844449a625642b58b2c62f2c0aae0932f288b0e5f859816a4394e2cd772c6b78cf0548b50b529d5f09106325419a5995a0d92ccb50b5262538fe17731659832ea5ac662c614beaee568a707f16655c9b33c2b4548888b1ab2e197d2fc8154c08884d966364c097354c5cd611fc5a4b09635242a6c996356416a498518fe16a2c49b13129d575fc0d6bb8e92b22cc32e12ad7ab21629a8cb831a66246df8aba16bb8b194317b584ab96763d8b0bbab259cb09630e952cab8a58c7a8655c690999662642ccad39c5dcb195742d7d2bc15721c55ca72d409355c872c42fa2f8a72b4598bd849962126c396e0b526c2924d96311a5985a8b329c2cc499622c25b8feaf85a8898c2aee524b310e26a6582263593110e5a83488732c1b237966538ce93d159574be93514b2ba2ee42d5965c149574b08e95dcb1b5a04d2cc74b02578a4848d9d564b75bc9d))))
(br 162
(br 119
(k 8 16 0x2344093d26a3a8a692a17963c4991a4d8910fa049a9a19e54c55afa4d95214d19d27a409351351f4b12bc152738ab0b12bc9d02fa6788d1f4e70be936498ab162058936244e71567895a1265f4b2824cb1156163156be96516363cf926c6cc5753509e902b281f4499f2be95e5a86d8bea6260852c5956f16f63cab2a61b6468b29262ca4c43e99e2fa2fe0815f4a6af22f2bb8fa18f58c2f2be95361c21c2b5795dd431692ca534bea62738379532ca0faa69352c4b919d2ae36c15e588abb662f217629d5736d770cf54c0a32c457b2e0812e4569b6b282c6319620bcaae5bc815dc61c2056536c33c33d571b6a6b1e17728c458a493636c43afa1b633a176a1867b16ab8af564cd)
(br 120
(k 7 13 0x9b4d4ad1620ee5c8b339c558394b909a9622b55724c26c5e4b119aa485c9b2162b782ac608635572c46f63c2ba4d4e731e36463cbc8a191a29a3e9620fa39d7d0b1334394564812b4af09a90a2b4bf18d2fa1571f55d046b1a4284d85f577524428448ae84d9024695e668534b9157574a49222ba4a8ae82049504a91aac94d2bcd909b19a608668a68de167535352c4cf)
(br 124
(k 8 15 0x1b229c488cd33c33c7393616326c6581cebb9532ca3e87393a5a8c11573346cafe159364594438cd16e6597d5bc24cbf0d927aceb82b496113d68459d6507d3348116953459c9316f2dc1b29e8ab04c93a0b1b2e408fa0e7204b3156bb8b1a9a0b766c3944b12626655acec7833cd91ca1362cc9d5640abb1659ca939439cb55f4af16f15317d0cd5fd572c65bc2fc588429562de5b857926c58d619a2a41bcb11612ca5f4ac95e0af2c58b17d163594b71f42645b98f087162b785bccb0991fcab0ab33c5f829ad98e60bb2de3988d06798f1bd772acac95e11a2746fc7324d6718f50cdd)
(k 9 16 0x4985c94e1725999e2b216619e5489e9025c8204b92d57f01fc5a85a93a5c8a716617256afe1631525c99e6085ec5f4b3849ac62aebbb562c6cb8659774cc163594930b913626a1a4b10b124d5709326c9a9672c45a83e92e5697626a49ace2f2535c114d4c4b915729ce70b38b72e4d91fd7f0c71762c456814e21663cab16289aca0b51723756521c55c2ed795dc7706856505f4d4be98f2ee05caca565c10b94d4872accb0b296e6cade0568d22c55719615a2c4931652dcbf029c2c4cd0b3a2652cad18f2964d85dac63baca03f936568a739c498538a305d8be8f2408568a32c46683487387d204a926d5733ce50b28375352b21bab28b295ab786458f58c2041bc9a96224c274990beaf273aae0cbaca5f4aca9663c2241cc6755d2ac63c8d08d2642a45c96eb7863c8117d0815e4e7126ab8fa14d55c6856f4c427a558388990fa0bb1ad8f62c204738991561592ac2ec5590215a738991f59d08115219e5684084d88d33c2a4ab1f40ad6847d265791634c5770b198b30e498b295726acd833c4b5dc5dc738b48ceab2cb82e5592fab2956044956bd855855af6ac873aae35ab0849ac6c7a862ca1725885648d0733164d4b124c33d770cf16ecd84c8b939c2a424cb90691721f49911219710cc78b299b5bccb08d254ab59ce50374b759456458cb91667382e4e753417226417ca739d77364af))))
(br 152
(br 120
(k 8 13 0x11a19a0cd6154d31aab8ab0a99591fc578a698d15933455d7733c2bc5bcab5f57305348133cbe8b795aa48bb865c6756f624266ce97531abbab216f5dcb1a922e61b95a4b3a4635691ac65e421cef65cb3ad25bd851635645a4cb87796761c312bc9ab58c6ad8d1975bd7d54c5645dcbb0ac97744d8d55c2facb8bd9752ec2ed9517d2f6d6abe5e858c9311a1b354d8d18d29a56840aee05cb0a46862a9a2ae56ab22a632659cab963564ba97a1595345eabe1323145a47d0af2b4b195f5f4e7)
(br 115
(k 7 11 0xbeab24cd771875cc564a6ace17955cab9674f45e8abb1a30ac9ab2594386af899ab258d7d13330e5f454a9a5c84895715757c57c2c6af8d22fa2f4c1156438cb8538c3b2e2f93614e57c14ebf85e95f2e4870812fe2be9e9570bd21c9b1fc3265dc5f56321c32e5e85e96211a5a9361362eec99562f216abe8c997d21c16abeac62faa6972778bb85cac608b55c9b33d53)
(k 9 15 0x54cb797719710aac95f1635f42fa29ab1926126afb022be29a5f95f58cc395954c2e4498b55f433cab1532be63833a56ab24f56f5942fe5c8674a698d33d5301e4ad0fa534cf31c6fc7cabe1261622148714d604bf1232b236d6f55c15ab18ccafe16333d531532fc3e45babe2bebe82dc8715a5f56f52405aafaa1aca2c61265f567534ab85a4b39635f5771572fab785dd7333a55c67455b2e156b7ab2579d21652bc2debb8ce82f58b2e433c2bd6f31d6555c1694f427a5caaec58439575bc4f4c757c2b4bd85b8ab0b758c58cbd069254c70bd0ad2bc43ade0db5dc33a4497a5bc9d16516f4f4bb97208d614b28558538ad5bd9d335590594b958cb38b186786fcaf59c31d5f5ec58d330c4840972172498c72c467aaec5a9a1794cc24c3e4ca9623f84d8b99260fe21cbd65c604bf0c097a33a4f4b28f961c32aab98130e58abe27a3342b25c97ab7861d972662eeb79561650c755c9b33d5339430aa4865d4959457d7d0af55c2ed5916315715757c21d6f0bb564bd17d2be564990beac65bcdb14917755c2bc88a9a5893a17b56456563088ac6a682f45bd3d5dc5a4bcb1a2de635590cd916a6aae0ab8cd62c335632fc50d7d0af9572c4be9165bd652e45bc5f4acad25345f45dc5d8bba92b7aca558d68c0a7a2ae2eec095963462d6508135ab181652c59365cbb8314930b557c4cd7f2eeb18c08c499758d6f16f2ac8705a8d69791892742f57d5a45f56561c2f22fad5997051b2e5f59d2ca5e84e98213a2f4b558cab9362c630edf8c3aca17a5bc275870bd30e4984e9322ad7d09355c31a615792d21566356519756419655afa1975a4b28c6afa49b265c85e54d2d2614162b28c284db2e634bd2de9182244e8812f57d0bd564cd54cef)))
(br 137
(k 9 15 0x15716e2ae2faa68589e22ae85b560b10f95f4bbaae57455a660ab31d9714d14d18e216beac6193564d5ace26c9b39d5d29a74972bb9612ca534810b11592f2b093a1723a47c8694d9b561724b9cebe87398929a2462fa6cc9b17d2ed770c697aac9e217a1726d98eab8febf82b211a574ab4cd7330e2b2bd8558c58ab5a4b2878acea5862c631b35f41ad230d09020c72057d2b285aae18b4cc2fa316aeae6cb85583198b14d2ad670ab5654b0be8be9560712ad650815854b61c0c75cd0b2b2216be8594b118c18c2fa31965204e755dbf0b118b58c5f42fa85ac6ac8bc8ac9e21362f44cafa1f22ca58b16ab82fa3e98b17d5e474aaeb08316d9aae584acace29a1734cd592ad8f2bc58c2a44c872962ab8bc8be98b1623c462cbe9b6ab8b21e25983c557314bf1b30558ad64c39c39caf2e55914d0ad29a32e1d2bfab26398b0bf98ebe868559585630bb9630835ccc70ceaca565990a762c39c17a7298ebe82bc39cbeaeeb28c58dfae6ac9565842225cc739562bcb097d59d4b33c2eebb97d55c2ae3eacace8bb86d94e3e95a2e54b5958b1572fabc8be8156bea96c48558b959567123312b196104399629c36cb9156ae810b204cf2b44c8b90204ad196ce8b92f421663cad13a2f40f22f99659c2f4af0b9a661fc5797255ab217d524524ab0ad1232ac2e57d59415e4a8c10af0ad594ab5642bcb294921c524594cf0c695615e2ac6089d675592342ca428d90ad52431d5736c55c9a8bdaca589d21692c217a3a5495dc27a4c8bd594ac84eafa0dd27a6355915918a2b2c4afa2fa5ccacace17a2b26e93d594b09492acf9048d8d29258842d7d05d8c710e1bd575dc5f5492f410b2bc675892ad593c56f)
(br 102
(k 9 15 0xbf1364e8409791fcbd0bd33c568bf54c68426c5e85e8cbb3a3152354cc7840923274ef15316f2dcdd0afade6d817a7c93a0c097a77aa6be85f4bd05eafaa98b28a336c332b292330a534b10ae97d2f42865eaca2c45b9ca5c8ab858abe05eb2ea995715e91833aa49621a1615570cf2bd4d0c898535aa6b1e04daaea9afa7881fcab11a33c2aeaf83f8af15310e2bc9b1572fcbd05797ab784d8a72c42b4cf0a598b0a95f4af2a62a6bf8a6b1e2f254cb295d5bcab39455c5782caab95d6645954315715e2f58b2e417a9199754c15e4489d0811fc1464e8409366d85c99e21d7d0a710e32e408cf2fa176604db15763d6f3bc2ae2f523065c5d97a32ea4a4643830a4e8fe21d7d0b30c29225e8589362fc5185e95e40865c5d8b148c6148123415e2fa4d8a32042054908155c5a4b1840aae575a10b4ac609b5f55709b146a6b1e678409731732de5e86796f15ea48a6b1e559e2bb85d854c816741f45d9de2a62ee5d9e20ef275810bb87f316b785c8cb936578488af374674b78c784098a26caf3c4ab0bf15e3bc28c4286284694e578a99361532cc4d97a7884884d9e20a1af64d9ca558428bd1de1e24d9726784e85689d05690a2fc811727296e18d5dc8583bcb95942ca33c3f9725bd5736d59)
(br 172
(k 9 14 0x2dc9d062ace5dcab1e20f9274314910cf3642ac7c97a0ab0d26e8bd265811672de16f3bc63cb790b33c2de559f2628ad1e416f2f4810e5274274629f22de33c4c9e217a314ab2ec2344e842d9d31c42d8b2ce316a184e9de0bb8fa2349928617a4485ecc53bcab04e96e16e6382744698a559d205dcab2745eafa0c524c5dc4695616e6c84d89d2f43648162c364274c517a2056f3e433c33cab1ca156b48ae8bd98a2ce5e96f0c698a5591a2e663c2d263469132ce96f0c52ad89062ade859e2cb95718a5ecc68d913259cf1033db33c4bd0634c517ab0967274398204f119522225c4d88709d24cae98a26459cbd5f42343e83893a2fa5e82865eaf64d956738ae8cb97a1654f4604bd164366b38af16517a2bd8b18b0c5ade378518bba665787f2ac7d0b28bb2bcafa862ac998cf604b78498ab2345cc6c822b02578998c257b1e15e364cf5dd971732be30ab183f8cf55c302abafa302b7a162ae65c33d8154c2fc15a32e4692a32e6099e0af254b70850fac08bd85ecaf2965bd9713d604ab594e91111630ad1766daca16552c5956f2ac604bd0c08bd32ec5855d8b2e6614cb98a50d89594538beb2e30265d8d2ae1565d85589eb02b78b199e3025eaee0872de5583e862b025eaa67780fac78c691a578850b394d14d55c8d14d1f43655d33c2f6c79732f4f10cbaee1749305d21c4c88109715e5e98a17d58c21c9d50c33c5796634630a58c99aee63cbf9670a9b1ac9bea1574f45f42fa4eb0a62865d7d09d1776153d3a45f46c9660fe33c27a3995eb385fccc9d22f454ca5b0a2cd8d6cc0748be4b91a087126c293a11a16364d5d08713abe98a03b9267495a0fe33c4cc9759c599822ee2d2a997b18d32e29a6785dd8d2bd4b17b19eb385f4af4ccab39cb9)
(k 8 14 0x316b286ed6555c246caaa62a62ee0bcb2a5eaa6c2855ce918b2f41de5eaa631e2f543595bd0c5aca1de302365232ca445530c78c597ab2a86d686b43bd812f4b291117918a16aaf97f39c3bd6f1890fa126b28e7102d29d22c25e9ca614748269852f45dcad0a91773945e8fabc85fce759c33c1ce7897a19e2f4ef07f1de33cdb315570b99873bc31cc5abe1812f56f52c1de5e8d38c3abe31e3043fb9673849849b1e6785d85e8fe1767798f36d435f405e4c5abe5e97d54dab153444b982d499afa738cb96f5955d0728c39ceb38739660a924c2b41a4bb89b1264a8b49853224699e2ee594594930a342c2fa4d9ce6d833cc711a5b824ce52d209524d65093604684c0b0a15e1dcb71021262047d2c4e917d1a918b2fa2a89d6143021a4cf2a41776944eb0ab38b28c396739d5d3154d)))))))
(br 153
(br 169
(br 135
(k 9 13 0xc784aaee7095919a28a1c2bb95931e4d8102539c2c589a97f2ce26c4d4d69d9302182302668cca6a2548f5dc18aba9792ce07d17c6283e936bb85dc9b23cc5b6609b1b35a4a70be1a30ed7763cf508f18f5e43667a85a4f563c34eba98f0ef5e5812b24d831ec08749796cd45071d7526cf55fc27a7a8e131eb39260e90ab1352c549514ac82c4e92e463c5e581316312b784085fa22bb849ace708bd1b30ab1812f575195316ae97f6ccac85e98d60460535181624634d5b16b382ac5ea6a6247049ab0211e605595bc614bc99118118aad959366559ad1c22f42f2d9b1ab48605350792cc12ac0b1ab38d985e9261e76cc22ca487970cab07962d7563cd688f30263c625592f463cc495617211e5ea6a35a17ac084a95617a2ac8f6cc2e4e15dcf521c17a2d4314cc956102599ea0ab2ee568a7047aee63c4f44f57759cf56cc664d985a8b318a2f58f0608bd16a6cc8f08f3662ccab5dc7090e0615691b359cba8c6ab2c790e61c624204ab0c28a91024790e2cd772e4e7)
(k 9 15 0x136659771563645645bceb1561593cccd2f427a5c85e9d609715923cbd62c3345658b2ac70b1e26a2623ac395775f4ac861559159159334ef0bf12a75b1e1d6cb962c79de3845984e9ca2ac31e5f4e52b22b27797a6585889a877afa5e8f31d23858106687597ac793552487026cef4c425cba8bd0eb2e417a5cab2c78c78c397d3bd630bf59c14e759315fc2fc63d812fe709261d6738ce8cd087087394379d637458c2046095b21c4c4302438b397d58ceb09b1632ce499753d47f2f42b424cb91667081b36048718126cf5316384ab0f515616275879859d632e42f43167999aac855b126cc870b39cebb85d4ab26c59cbab1627a59d630d9ad25dcb18d9ace5e9ea0ad1822cc5c9ce7591ec781964e8ce91e3ac5c97a09d2f4e518111e21c2f4f523c638a710e11e5c84799abb9e616a0fe5c9c20f5564728e12ad6f1310ce935204479d613a17a758870ac97a4d8ac972334f30810a92e4e10e10b9262c588724cbf4443025c87999a2fa7089889a9ea17926a7a8e11fc5dc58ce1262be8be97ebf817d4f4e10bd62cbf19ac787985c8bd0f50bd5d45657d62c2d27a9cf0e717aab9455dc55cc585e9a93d56363c8f1451a3172bb808765d915dd591a363c55c65ced90ebe9635bd0b))
(br 133
(k 9 16 0x2f40c55bcf50b52ae57aba05593a37e5695e3341ca5b8e119ac5857afa11e1814f4b901c24e8ad5159d1854f4af0e133423c57afab18579750af4f4c697d5ec322cc8e7a8a0ad3d58b16933a2d2ae98d0c71c23143844c87496e5cb3208d31431e4e8e562c5c9561f24e95d3645c83958f2b433a568e117217215a5b9d2dfa8a0ae97562c8130a6695e28a2344c8b72fc6742e447b1e0c52bcab05698b33a579c213a17213a6295e73afabb8394be97226412a748668b962c274c5833a73aee3cc815f4478c72bd570c69ea09d3d4569570d908d3140af3e59b0af2d2384812742dcad6741022acaf31a6681d2578b719a19a7ab3a1ea3345b8709b2b49575758b2fa17533415e2fdef0ad0ad2adbf0e1156c7b3a1ca3a4b70899560cd384af16eae82bce15f57305c9560b73a49d0d913215e5591a16e56b22b7ab22c61c2524384cb1b2bb8b185a4645590b115918a5584a8ab0cbb3a6aca490221ce15f45658b6bc5a4c897d0e728a07d1813a54518eb9ab22b20ea9c2ac87496e5f56962dbf5dc3e4668c70e71c2beaae5785787885b95d62c574574e519d197524ae9733857d5dc69c1c25cafa3c43665f4e131c15e7496eb1844cf1070afa5c85c8409c224cc70d962d575fd4d)
(br 121
(k 8 13 0x18131e0af5bd9b0b79b215e21c2756f60427a5785792a2de23cbd63d771770bd63ce719b05e89d6256f0b395e7397d2ba59cacafabeaae564ae93a5787f18a408a70a72e465902314204b90632f4af5bc1ea5a8bd062ade668668bd5f417aac95b2e48f0f50bd09d2c4af31c35ac588f18b31c23c5c8cd5bc55cac9a55f4bf5dd1115d2ae302b394515d3d45bd59073ab2524172ac8f528aad95763d35058b1663cad97b15761c10255cae9592bc2bc2b2579022a5450668ab0cd2c4af5f42a4bf5dd4d)
(br 115
(k 9 17 0x9e843d9957437e4e8d791e29287823c23d8555c5a447a92c7afa30e55c18abe82a545062ababea1ebb86a56309d0e52e4274e15f4558ad8ab3c4336bc8879135ccbb82a5732bc1cac8ac6a2b1ea682b457b661af0af1916cd0f59d7730e11e17d2b5b359c5f4ad98d5e42bcd9aea5ec23d77057aceb9a8a50c515491455358f0172a2a1ebbaba0af5f5574d459cbb86e56704e8cd91ed7aeebe8bba8a2f618abb9562ea1722ac5145c85cafad98af59ccd8cdae6366bd821cc11c213a5c8204204ab0ab2ccb969c13a5c89a95aa283047493a102568234b32e5995dd0f05cb2e7782b5670875ccbb840972172be85c9b31992cc5dd7b0b956c18226a568b96cd672ac2cc21c559725e82e43e4c517abe83e8c52fa558568b904e8de598ab1caa295e1722bcef1690b317abb9450ad056b6689afa05eb665f4632e428a0ad3945eafa3195e2b61855f456d9928abbb3624c39eb380ad44c5cb6e2bd9928a5f5772ac8f63d59)
(k 9 14 0x69c63ab611eb98d917e1b24784788d19d3e4af62c33a57857b16638172599b2d3ab21d632c564af2ba5257d0cb15e59c43c18e23c451f257ab2a28a48ae87597a166658af5656f16f0be91e10223d6f3345645695e0d991e5c8bf8fe2bc102bc9433161ca47ade2b2639d6057ade759b20c597d3349d37409d66d7d15915d13a2b4b966415eacb16040a7a318c58574be9029eb36b78a48b7ab2639c2888478479b212a61cbf17b1f25783a4b915d366bfb4e04459b1316cc7f5fc3745e4b943c274bf17b1723e4af17f1c21ba8798e0af3348f5f438417b3a4450e92c45a4f92bc4c4cb08136545534346bf9490e12bc2fe5b97d5147898b10f56c32c5781667aa1e06b73caf5147887491311ec5b1e15e5f55d0e79e236e7a8f70f11ca226c78c899d19d65ccb13d31a7aade0cd0613a46284e9c21766eb1e34a5f57318f2f433274b025784283c9665a4c691a204cd0952b42049d1851f26083058b18b2de4e97a06163ce902344e99617257ace33a3d58b3850f5642f456d7f07f19923cf5159181384af0ad94944c62c6747ab22acade0f559c0ae6a4f5574322614c58ad17a304f55650f4d4ab)))))
(br 174
(br 133
(k 9 17 0x3a45a823c7496ab785a94d36418ab7816f1d44698a2659d3c4314e716f39419733c7d13a33a629d2ac829c2d4b33945645b9b22fa2cc5f4f12f42f2658b339c2f473873afa628598af0af16f2a4cf15615218b2a47d2dc458ab96f5f423cb53a51315916633c538518b7956081065aee558fa579e207d5f40fe2cd2307d5f4f12f40815bc598fa29cb70578b532c15eac98a798db3343c45785eabe15626a5e8b716a2a56f0b796e0a333c7d06b2a41563e89d0b72043c4992f42de3e82ed6f48ca995f2d4951572be4fc3e94e0fa16e5a8679934d45b923067982acade0fa3657f0b50eaaf92a0b75642f55f4fc2a42bcd917a2465a8cd2258b05bc7d2a42a45e9320fa57854abe2be53829d232d579062d352be0af5dc9f95f09907d2dd6f24455cb19165e8c293a16e26a54caf97a54816e5eade4fc48d5f3045bc458b72d48f0c587519aaf8316379b648c1f44eab20cf564cd05b8de6084c97a10e44c8b16ab78bf98b15f5bd3f2cc36c61caf862d892ee166af8ea22c6f1231b64d458c3aabe478b29a12be9f8538b508b11e2464d447ade1166394607d29c8108b2accf1231574d4af06d93a2be498cf0b793a4c85cd6f2fe55ab2629ea15209f87d15e23ca72742be4fc2c88f29c29c9d023c8115733c9f94e3e9526385585f47d2a45799601a90a5489508d0b196f254d915e4797e0ea06f31c3f8fa0fa478378e605793f28c810770751bcc711e0ea3993213245840899116488c38afafe4fc48d6f091ade5793a1235bcbe8c396f2fa11ec5abe4fc579525982fe5399615f32cb317e2bccd0478a28de3b8599ce2bc5bc21d5304797eb186c88f62c5257d15e918be9562fa2265f469cbeb5a715771572faa99652045142fd6318b5f4932d4e1)
(br 169
(k 9 15 0xab8cb1562ca17a594cd0cd55d590d915f2f41165e8b53342e41ee5cafe5bcc3acab18b18bbade17f64cb19870254b36756f36432cbbb562eeab82fd7723ce118b01f49b33dbf18b3dc6fc1bcbd1262acef18b23d9561c32a4d97f55c0c8b2adf823d8b6a58757c18d70c6446a5c30b318a3188f654875bc2cabf9790bfaf2c48c485199e23d6f09b3562f26456f57d6316931a31a2d23e95723c6582f5d916f32655c8f18c2d45e8811b62adad5dcf50dfb0e1893d4c39de0abb56758cd0f565c55c6fcbeb0e70abe37ebf8c482cd91316af82d45e8b7972af8ef5e46259702e59165c59afe0db5bc66b0eb187796f0a92fa3045a8bd17d2e4c99d60ce91e5e8871872d2c9856cb936c1d4993d436c1f4bd3345e4cc86d8c291e0fe5bc5f90ef78bc8ccade5fdad08f56c64cb7b2e39ce15dc64c65d5717e14e156cbafe38617a3e8c899723d6f5651105c8bd0c55fcc685ccce88f5bd3517f2d4870c3aca37e4d57f2b64d85bd35047b366d8abafa14e2cce73ac10e14e679ea3846d99a10e0e136c5e8ab0ab2fe4d4f53dc0ab1ad29d112e610eb29c22be156c39eadf8d68e795f18d4d4f533d8b19117f6742fedfb5e69c594c6b365cc1e447b160792cc3ac8f5bc386df96f2ad59053afe2f27a8668b55943ac39ce190e62d7318d18b5f4b28beaf2ab87586e8b9972334214b521d6f514244e783d48f07f12a438fa246ad87a8b92b25f4cf04490e33cb514d36c0fa56c8f19e16a445ad3845342d45c85c8b523ce10eb2f4990ac8c50c512323c7d1321ee33d3507d2d4f52ac2444d95b15b2ace75dd0f)
(br 145
(br 178
(k 7 11 0x2b21eabb8ab9591575dcb9087b0e8996317f0b959c2aeac99a2ce899635f40f743c3d5932f6b387a8f761c2f67aabe17f2be5c97b18731d6362c0d7b16478bb062ccd19b2d25cb82438c5966ac8bd88717b2cd130bd2f5b1264b919e16a5585a8b91432ac7902d59d30e40862d432adad15e558cf0d79564385a96e264bb9761935dca18cdace6143145c8b497a2d25a8c131ac591e7a8c495f58d6f)
(br 70
(k 7 12 0xc49b25c88888897217226d575642ce1bf2ed6f2aeac95e2de2ac16ed58b1a2255cb90f317ad08ab1f4c6862c7d5bc19655ab60bd1dead8b79565a99abb8b38ac8d91a1312655575bc2f4578bd9895bcf144c33221e69d7717f332d5823d7755cb90578878b52e455a2209333c538bf15e6cb161bf674a49ab17955c6755b0cb2cd6102cd132c627444cb18af23c6eb121792fc2e423cbf55c658ab15e15e59aee09d2cd595bce1)
(k 9 18 0xaf18b33ab785bc3bd5b2e5630ab98d21ecc8b3b16055ab65d88110f0b54f4bc98523c2f42f48f156d6ade15e2ce55811eb397a4c9e27a82f41725e91e13272856cf52ad6f0b9156bf85989915678a2607f684558a704448f62d6f16a1566655b33433aad8b795e55c14e0fe30a4a966b78b79562de39a53b16316bfa2603e9b232c5393a06f274af0d92542924e956166274b515b2e5ad16f15e2b68894916f55c8f3842e457c4e88f172172b7ac61992c62c6bf9722c67882ec43b8e386b1ade7a86c8ce8d688f444e116f13a6741e370d6f21e19e2d5672ac5bc8f3d58b0e399d0549ea364995bc5bd5b2c60995bd870c38cb2a43d4b90549ea4c8f15fc2fe4c8db55d1311316119d5bce12dcc585ba1e59c2f26756f66ce78ceaf63325bd630664b76758706253d2f26145a97b5bcab3d459c5e56313d30a6656f4442cef885fcab132ea82dcf516a2659d56c5bc29d9d0b7844c7d1fc9d14e5b88715b16f64cab0b7a264c9960af93ad69131ea16a29ccd52417e4c8bb10e1792e48f0e514e6daaebb8ae16f44c3c456c57dab2e431c5c8d3ade708628b195b2e45fce118538e33ab18af5bd951950dd744be8ab8ab8f55bcb91e289b121ab1ab3d43d447ade0f557d63226c4b1615f2fe7898b2fa2c666c6a56709d1ba1ea21d9b644172304559ea2f4274cda22c580793d58b66c2f46798944d9d05999e26417667b1257adeac82f4bc96f3942f4cb0cb2ac56d670be8cd2f211eb797a10f3d4674674cab825e4bd56c10e5c8ab166708fa16f20455c27455d9b5bc2aeb799a6d8ab29c2f43843d579167614bebde0c7156b787a91e584788b7afa2de878be97e89823cf52ec44456cf50c50bb5e42548f55cb91592bc995dc69)))
(br 187
(k 9 16 0x159664be8ad97e58456c8f0bcb7e132d58bb16156c62c4d49d15218926ad78ceaca61cbe932b782aebe9611fc2fcbb16156d7f0728b90d90b95959b19d33466cc52fa61d6f29cdb05b89d0db2fa58c9b1fccb95b39c1b64d4be85a4c6acaacade2cac395633262cb0829cdb0a30c11972d26c94eac9352fab7862c39eb7b26b28e72e65599e2de09d152738e1156be86c85c9c22f42e4e756465b16acade2bc65c3356f5243d4bd0ceade6c8e7062ccd5bd651995ccad96e30e5f45bc2265145cb1622665d7333c4b1cb39c2445489d2b632e56ce70c533c631e30bd674578cb2921ea315652ac29a548748d92dc2a45598a2cc3acbd0e159c55cb936c6f16515f19e39c55afa14539d352d42de9a826a7aade5b97d0ab5643d423ceb57c16a7a8e11ba2e48705f9c216e6e87598a2f45ccb936c1fc628665bf6a45d8d92b67393287830a30e2755b6648f0c9b323323e8cd887b0eadaf22fe5e4c28b1b32598594cc8fe19e6095b59c6fc2cc3fb2e2c62e43959911e59c2d4abb366784c8cf11e29cdb1673ccc70cf15f1e6539970c10fa23c29cdb16e14e65cf30a7176c39672e41b6d58f315f65c55ca70b72ec9d62c58c132bc8b196ee485b82744c9b670b0e1523344799e1c22d45c9ce0fe61cf304eab2334c15f461c7982bd9b2be3043053d30ec59850910cd20410e29c5f90231cb70c713a6d829c8113a79b3a39666cb197d19b334264364a7172274668f52c66d83d5cb0cd36c870ceb362b6708ce8c3b1633a66da330a7a87aac630a7296e16a0b91f4cd09d3645e9e64784c83d4991466581c25b9964e8708cd0cf16e3ccf523c3d4708cc99a3646094e19e3324787d2e5795bd11)
(k 9 17 0xb797f56462cb1a9a32a33416e2e5633842e4f51932fe5ccb1ab251461d8b5943ac5bd5931658d890adaca5ecb98b3ab22fe758b39875142ce564bc97d15b594b958ce711115918e11a479d6316708f50dd51443c9f83d446ab2b7828ab79672fe9aab68986b58b19911eac8b385f8875bcada262ce43c47a8ab2844cc59594fc1d64785948f1662b26297d44c9aade1d626d7f29c2ae2bd4508705e8c119a31a5cb1634821cb91564681825155765c9b19711a57ab209104a8b91f46911ab7825455ab2b3a2608795762ce11992de2e615c8b0b52ac578a710e23d6f62cf50889a131614eacade664be8376acade2de5c97d65c664b798b59d1305c8fa0fa6687a9972fe55ca71822fa5aa8ab299e2fe172b28bf97b1731e2ab867ace31abeab216526aada2617f0b521eb293556c6fcbf8cf1652d42e45aa1eb382e4af1352fa548b555d4539d9b18b19b32ab786258b0c70b5264244cd1822ce30eb7972b294d3d42faab97b0cb982c5857ace05c8813ac57b36b7ab27986650f19919e638f10cd90eb785a85a90e5b85cd9912631c11a594b70b72f45948717333a6dade3c4eb17f27a5cc66436d6531c66c6dade7085aafa0b9594cd0468469728882e4c124c31cbd19d11a5b85c99d0c715211166cb91663482fc5c9b624c8d38426411e7096a1d65ecb79872e41c25ba1eb287996516e36ccd0cf16e664498d091112618e798db5943042e44d99e18e498db1a4f562c6346342444ea1e063b3a87b2e3325f5570bb5ed8905eb161b614e678d2b78254664c12e478819ac58eb6756f2342fed386090f6642e57b0c15f4e756431c599890f50f50b5385652dc5957d19a39a2de3646786c9c2b28b289936cb905b9723348d1a71795f4e758d5f)))))
(br 188
(br 69
(br 175
(k 9 17 0x2aea990b07f2dc7883c472afa35a5b87899a1cd21672872afa6b4bd2e448c6684eb1a13531a335b367412621c264cb8cf1624daa6a68a9891936568b28bd8c6a1e5bd110c724c604b2b0e04d0faa69b21535f4c6aaec58ce8b299a1ab54cd68b121639d7d58ce115709326a356f1aa623c5ecc70bd58418aa9ade0b71ce674675ad23421d0f2ae24d5318e126b08f12de5e8638932de3c414e87aa62a67395a15739c17ab49992aea996f5f41027982c4812dccd6542f654c21c49aaed9829dab0b117a798931a42f45b8933058b09335a2dc54d9707f126be85badeb19d63022ca1f43942c45c85c9e6b28e716517275b9a39aba97a08892318e4d97a1364e854cbd3ac78b3a17a1ca39c9b05a96e39ceb1ad384ad111021d1154d652ea42ccd1990cd17a43dab0b15bc1fc5a8eb18eb18b48e718e6c54b0b284d8cd524798ee3143ccbd09b39d875f421e31c6cd570c75ece10e133419755c24d8754ce51e20c73958b17b1ca314eb53531)
(k 9 15 0x2e54510e3d56733c28a59ccf63c6cc79aae2ae3c409b63c67952a29ce043d4559db313662c51455d8b1cf3d58f2c62962fa558234e15841d626cad0c79a76748d29aa29ce2ce19a778b395733cf35940a70e12a54d2c6ab85f51363cb7a1607591356d8f044d5b654634bea8a62d6f0678878f539d45073b667591359d350a594d6046b455d7d15759470ac616f312ad94d18b594595633d4366605672ca58c6655714b2aeb7a6221e56c0be93a58a1e2f557072b1e5f87a94b2ae11ac4ade89a4613117d17a335631ea678eb0a298d17ad997d65cb98bf6fc2c61ead999e62daf55c1353858b61c10e678aba8a26c55d8b05e89b156d984389b2ae6787bb167a8604bd2ae15739c8f3ad8f0bd2220558bd48c9ab2a634f51635142fa43a622c666819558d8548c6053516344458d7d384334be8bd08d17a799d6b7826c1723e89d21ce90c094e3025c855c2f92616a738c09561572e48702e47d604cf6cc55c1b339d4563c9b38451413a4394e3dc3dcab19ec586054d19519524c8d0b10b3957514ca9ce5681025bd9521c7397a14ec59d628a33c2742e54508d13ac685158f26c4d4bd21c31e739d637e12639c10a4394e10e678558bd3dd8f08759c655576cc0992b4444bd0bd2adc10c6b1e31e5684c97a18d6ed572ced98d9a6ac0831e5595a2f46798d62cf543d53))
(br 83
(br 166
(k 8 15 0x5dc6cccdb162eebe8bbb7e0815dc9197d65c37ec38c728ab286cca29d61d6bf86dceb1815fd8b0df9d66ada702acb963c5fc9a8815150f14514562d9713110f37e30ac59ea17e43ce107d28a18a7a93126c36ccd61c3ac17eb4b5619e6fc77a9617e63d875dd5317b0e562c6285c887aa63647d2f62f6638b2b0ec584088f23431a21472b025689d38431ce78c597d0a9b7e62d8718e70aee1b21b2638f10a5966316bd9872e4629ea063af6548204e102f98e2e42e50f2a48518a3c42043854927431ce54c436c42ce519e2a42c4b73355f0a290218e5883855328a33c739521622e4628ea1b31d6a9a1e22617728a549c2be86d94910b2a4cd05f45d38436ccd0e744c30ea9a6208f42d4539557)
(br 102
(k 6 9 0xb9b1e2ca22267aee088aeea596f1110d999e11eb2b1eab9b642c5243c4cf234428a914b2ae5c84693a6d8789621b685abe1ca2ac2ae5f45d384172288d68791a4478e136c588588878589ca5585589b177614db44553)
(k 9 17 0x14b39cb28f10c71465a4196a995214b39c8896a16aa484084096a524524af95298872aae708a595e18f187444e10a955c57b160b9162498a98caabe5dcab8b539c798a496e758729491575cc55cb7a96898594e51692d454a8a0c49c2af855870a921c236c5b85a4e15f4c6abe5157707095f1a5610beabe514b09ce2fa2ee1855dd7d48c5f55f55c36c08717d6f063afa2d55f11e43ce10e722236c39c992e410e26aceb261522f855899316879ea0e743c5a881515532744d4584a5b0a2ee55c6cc166708549eac582a4f55dd5f0eb4d42d4364709112aec586146d9c21c25caee332734c98c995217c62d0f3d41522fa62a9b1a1ca3326157754cab9612be2eeb28a9b2a708b09312bc594af87088109b3146c8a954c6546157755cf519518a2de409611e275855d6144d9d0709523d49a87aaee21e226c78aba160b155d7726acea8a4686055f18155c2fc55c24c5589d6046048f17c366c08e630243c9b54c23cc085c88f078aae15743d53654e71492dc1a4c09b67585b8db08f149296b48beaca1561fcbf95f0e723c214bf19ea99c209d0cf23ce155c33c7395e2221ce18d3848f55c3ad4b0e118d1d6c7a865caee0bba46ab863aca17f17c63c9b1d63aa4d45a5ad0a90bec6aee0eac584d97733c6042ac731351816ccc79363ac31e558cf62d0f54c1d454c63a1e10236ceb0810ea040aa6738c719e87b6621ec597716eaf9ea0888e75f448d575dc55d65075ade3325257d0816b47882dd9d3955f02d55f5f4b78bf0b11b6204594beafe2faaf86d9235bc5f0b78be55ccf54d3116510b55c2fabb88797738421e70849afac582050f17763cf50be9ce36ceb02a58f43c9a97d26d53514ad)))
(br 90
(br 190
(k 8 19 0x264b91572ca54c8f1ce11e8590229649829240aee558a99231ce4c852c23d675dcb18a91d4e10e108585691e70823d773cc810812a4cd042c2b5532ca1a52b549204e11de0f214b3845790273a621022a62ae8595a15a665655143847785b84d9563844995a1c24c89a28a3349891307287390255c5495a708ba2a6156918258570ea7386f1e61ca33a2e4559452a487153156162408b7840aae58d0b28c5a43855f0e155c3842cc7288115d110e116e1021c272956b28385570e1226a4a162bc2e415ceb06f153454859c2152524afa62102a29ce47861d8b0811cab18409494c43954524c7d072a2613544ce702be889ce222a99ca1ce4094938429270a623322a61827396f4d4a4a8a4e811e17e5490e98829639d5f4c42c47d26c3cc9895e0e72a6778cd58c1f5130499022a63887d3acbd)
(br 198
(k 7 12 0xb79b318e7a8498589522f4eb0589263d485b160bd52c44463aae2226655b28abb87583d4bd5dd890f515f1c2598988e131c31c46952057c9923cf52f5230eb1522742a54504cb1247932918549264448d3d42ac8f31e2fc3d455a462cc21d11234e10e71de0ef234f509310a33c514709ce548eb2b41367784c9ea3acbd11117a66aa61533ac3acb909d0eb2b54509915f1664e9c22f535)
(k 9 14 0x38440aa6c78b7028c55a262ec2acc78b723c810812f565040aa6888ba8afa222625dc5bd751572b6c29612f42042641f4813d411e408ab1322de98b2a3ac11e65c81047902ca91108f2220f52ad8f614cd54c2b689a6a10252c2acf52c61f4811d6a983e8f531c56c89ac211e17aa990b1e62a6408b92227a8c79c2558b733431ea48b75140cf23c8116e56acae68bb9350c4ac65bd492c21a72c2c29891771772b53556c52c3355b07a9021eaccaee38452d8b2b452cbd2ac34ead94b31c16e66ac2b281025c8c73d44d89d0e73ac1264e9c21ea5e85b99aaf888873ac619a1325e8812c608795a408cd07d2f575032c9d204204ad0478cb204bd167264222b491ac29ea21e162668bd3ac26a4781ea91adec290f10f29610239cc08994d443d652b45942ad11334e154dad02f4499d6604b193119a8a8758c70cf19b0af1ea79adebba221c23d4204a48859ca16e1c2a48e52b5451131b3384a2ac222257c858cf31c1e45dc2ad6110b514813343d444c75ac25eaca1a72debb8bbb1e2ee5bd95058c9d5bd891995952305888d51470977089aee2deca8bb8e15145dceb56c32a5dc70ab60c139c46a8ab0846848d6f5dc18e70b02afa6a07d3bc1e4588a93942c65f8889661664d49d1b326a156205772b4e106ccad3849aa8a1ce13243d4509d35656c4445991a70828ce165c2645487793a5e93609d6146cc26cb32345e843c9313654855c5f2042cc408a90991025e90e19913ac28815dc17a10267a461022f51158cf5081023c5990e8891a3cc152879260b3204bd3ac3cc1028895608111e65d771991522c54563ccd54d9d)))
(br 166
(k 8 12 0x15315a2a50f61d8d59cb954cc743c6357d0b918eabaee18d18ea5861553604055b7ebbaa6c3b525f48754ce114b2e439d570b90e518aa9b022a65f4c0b527586d8b70d92fa5ccb28c396e70870aaec58b398b0b30a93145c8d90b3215530813c4f503957d316ab9811231575fd4b0f156d1301348115f2a655ca9149177204c293a708274a9314614f14c40b3a6a5c9ea1522342dcad0852164082056713543c9d3840fa42ca93641965797f11e2cc4d8ad39545)
(br 190
(k 8 14 0x918b7851b56595530bfa460e52f478abeab84e9ce1d55dcab8c5a2a2e63422a6c2aee55c9d03faee55cad0ad15f274638afaaeb19c212338413a709ce578ca87895365c3486fd5335a2a61fd972e473872857d4b1ce17a2e454aa68a8fa03f9ca7096315f654ad3ac57c2b4e72e618757cbd075abeb78aface17a5bc79aee888638eb57c1d6af96f674b98e752c2f56503c4bd28c28c146778e72f5150e10bd28c9d05ea2a2b43849d31c1022be59cbd454569d61de5bd8d54c2be4e8bd525311490a59c24e8a49ce1ce274e505bd2352cbd0588e109b1b32e4e548c2745e9ceaba262ee59438456aa639545)
(k 9 16 0x594b9072a263e8215654c47a85c84d4eb0ad9d6b28e13943c8f12b40b29728a97a2962ce2f5533958515b0af9c21c229263aee2be7aa6a54c2c6a994915363d852743948a87098527457cb79610b7ab65858503fb2a32a63d9564c6ada9185604879d6187455311eaa9831d1321e2621a952cb962c2466a5631a91d663d811934c4878f554c1235fcbb8dfb0e2aec7a26b0aca1d62be44c44d6f6547aa6a5e94573428a4d4c118a36419ca91532c2c28384b0b0a514e51e20349b66388a8e554c07f54cab85dc7f5bce53845954526228a7a8729e25682c25bd772a61668a9c258c988bb840aa6a280b75bce15dc4d4af0b3aee7a8d985bce15dcb1aa6c2852c43d5b2aebb85f9b639c4d58f44c9d07d07d31cb0854c5dd6f204b0b2a604788d2855d77274f50f509d1d6a9ac61ea3c4b095e11e5bc4e83e98e2de78a2624657c5bc8aaa6042aa640aca9897ace81567a8f23c423c1d63498a11e7a95226a2e4ab8214b91e2bb8429990b94d4548b3957177352a9b0a7a89a8788d91527ab2a153614e10d49572cecc9851572a53103d59936c5cc7a9674d5452344c4172bb8cbb327a93510e1572a67ab0a16f614e11852bc9d0c70aa1572a657ca904d98232830ab7aee11ec593a05d9975dccaa46789ea0ee1de36c7f2224d426d5f10a1e27a97203d5775bd531530f12a69198955d312f58d))))))
(br 195
(br 76
(br 112
(k 9 16 0xbe9368788f3162fc2ca9897d0be9654c49b16719d26d810b11532ca5f8a989b23d8b57c578af97d58c54cb1b1e28a584a4888ade05691eadaca58c2c47c87cb160c595a4f4731bab2856d65292584c0aee27ab1abe05257d5dc18eb2b16af8bbac6a696e17d18b5956f27e2ca54cc68bbafa37e5dd4d43c5bcaf0bbaa60b711e5bd77594b3b1e5583b87f0b90b38ee6e96e15744ca718b26c13a5c8b291a4784794503596e8795a14d2ee4796515f59cc70f71652265389eade59823c6b16626c595132c62ce4283588506b29c49b165f9b62fa17d31a4f4ab13d5842ce5693d5144f4be8c2b1e5caca17d43cc78c7a7aa98578be9362fab1a9a1652e4c085a9812ee6357d0ceaee2cd612c6af9ce2b658caf85795331e57c2357758434a548e50e56754b30a2eea4819658b42ab823c55146a98539f24e8b18af9632ae2bebb8de56afa1616943e57d0bb9ed5842a69a8f9286524b3afa2cec293a6e8c48b1afa0932d43faa62225255f17711e2bcc0ac29e8bbb1a18b08f2bd6702c58d62c62d81312af865d531895f5635352315b05153d1452b56558cab8b285fa7aa989eabe6342e458c6055f6a457cf927e2c65dcbf0f92bc58c8b5342bc3953d0b32743e58d5850b)
(k 9 15 0x1ad54c395651532cabe812ab29e65dc394595572c28595e10b2bc2e577316a687388595e15ea6922059a1e2fcc794d36c798a994d39c9b0af16542c3bc50c788e557d112ca57ca69671ca6d8728c08c5aca5e9263dc3dd651765bd7d0e52caa6a4611e2be7296e1610b2b16728fa3150b16529a2fe57c57a1673972b18bb8bb885091aee39c7058f2d553085316316214214b960454c478a9b5222c4a9672e58b1e2c6a9a1e22e4c6b0a1ad13d6555329a166c28bbadea482ce5bcbb98f605531672c65dc59d8d535450b93321b2234a6858d6f2a65e8aa2ce62c62cb70bbade11ac58ca98b54d9d0b915323cb798b09b3665dcc59569e84797a5a85dc5b9672e4b78d9aa633a6146147c8a997a375c114d68411a79b32c5b1a1021168785bd0b6841ce878af63c364254c108d08f4f4b51ba5b8db515653d43cc17a2e4e71f24d8f11e6be8799156055f21618919d26cb18afaee2beb7afa59cab94948c32a5e89e89eb2a6b58111513a13a63824c5c9de5aafa51426d8d54c25454cc51f22a648c7397a2a60e25a88b15608b54c5eb1a18d2d5453d454cc6860a8a7987394928a1dea98f35f5650ef02a553634f51853c54d4c40db56c36d614d4738abafa16e3941571a4e51721caa28b79ea0e5514514f50a291eab872972c79b62ae2fa5c86057d18f2e599059aee654d9ac22626bc55db30ad8a763c6db3a3661cac795a172bea8a73aca13d17231418b2e53d3945140dec796a394ad16117231c5b97ab297742c5dc19d17aa59ea2de728b79bab2863a921e22ce6eac22c258cb3afa2fa366b098f2ee2eeca85c8c75955748d13))
(br 90
(br 169
(k 8 12 0x2ce9e81f24993610f26c26d8f2ac2041de5890f31e4d8c692273a8a136588b79569190b0bf09b3942742becbac67792617a738738499653bc7cb1a0594ab15f24c9b3bc26ce75f5310bf17723c7799a22223c2341364e98f674931021494442cd6513d136634ef27a59db3077a22b19261b35d458d650932745959d0a74f48139c5dc2b8813025bd8123c634bab5e918de42c0be204951123164782a48f26c9308f39cbd10f37e0b4a22df90b32ec583bd6518b5d4b48e6b02918c78df9692b665d2326c17adf8889231736fd8d18f37e9e90b0b496717d976ccab3d443c3d4c793d31615743c9d2c6498c78604c59ea274932ee58d110bb97d2c6569571576342c6c78d4abe9e9ce1494f47344f4936055b2de65c55863cab44443cc792669d8518b2eec68ab9490d791e88afa918be8c09651632ee62d7d57c5f4bf42ce1)
(k 9 18 0xb758c2fa73aae18d5bd5b1c10ba0c7ab613d63cab38456ca29ea58cb70e518e88852cab5f4d98a4889ab62ce226ab8bbab658c8f04797d3662cd1358421e9e98d1b321e23c23caf2dcad91a1025693d2ee55cb18568ab5cd8f1972fe366b39635f5451110ab9455f49e9025c9ce08d19a578b91493d4f318b17d2feab98f03a4b72bc2bd7d17f55c5f8a2b1eb193f13f0b92fd5b42d651572b62b6bb831e66d4559c2fe73ab6898524b716117d55c5855b39ce11e60af2b6a2a169a8b48a59495dcb39572c62ee33470ac2113199382bb9312ac5bd8b0ab2e444d615940f9302b0a961635854905bcab0f33345bcbb9eaa58a5ac2292b1aca21e5f45857f04991ec7aae1de13689863c9b384312b79ea16f3848f0b29ea628b7ac6adb9a17750c0f95dcc098b594594bbade5854b161292b1844c5dce15f4b08c707c8f35f458d612bd576bd2317d016c8f12326cf33342e46382f4c719d2dc6059912308f2865badee68bab2212608f3cd6562cf502eeba9ea5b8f9048c5fade5baca13a5886386397a3169e9261623a57d2161262e4e74c463469cc596124c62c595612dc59429c525235845945247ca46be8c097d1654c45958b13d2fab19261262e4b19812c273b9a2c20e6478c092658cbf18b27a5942ee738bf5f50b3855f))
(k 9 16 0x5a4ab88d0c79b62ae2c4f91de9186da162ca57cbd94d15f292a196e2de558a695717d584216ce8b093663d530e989b1cc4e8b357c54caf91e2922cc55ca9b0a2fa334b7ac230285ac24f55f15f5849d346af98f17ea985bd53246638524a9ade558668638ad36c738a494d2dc5591ece82aebeabe54c57d6115763c5246cadea1aee17d58413ac6911302af88883655f5a457d812e6a6849aae1b611e24d5f16eb2848cc086386c91e49abe1265f855a1ea9855d5f2ca2fc57d3f15e85b1670831c668b318a23d5315f2a6a48b299d55c31c4787c8ad31426cdb02f89b54ca5956292534b760419aa99991531f455c7889e98d54c8f0638f157ca9966166674c2ade30a0db61455a9a62aee0b70f94f5692ca1231e62ad6552c5dc85885acaab8b49650f3156778baafe169102af9772ea4784d4ab0de87aa618a1723141d4b957cdb6a44584799a38457cb70ef2ac7ca9ac59ea03845bb3a62d770dd3cd6518b5343344f4c59c22ca4daa62a67384794307a9266cc24c9b316a98b743c1e6326c798b2bc62cbf42d451651655dc246bbaae12355cbba9a049aca15a42d7d14d0815f523384234f30f10498ba902879727384d8b313d42ca68cd2c462c3d4810811f239d7d1112ca3cc738a69025c96eaf87391111a1115fc2e4be9de5585595f09d3bc7c8ab8ef13658a462d25943d50b1e62467089e8ad39c2e457c5f9c2be90217e5f4594d488aafaaf83855f070b165f89b6fc3e4be95f3bc9354d311612de17e5bd7726a29613d063d45335c118a6256f19d316ab9b631e43ce718b15736c58a4627e858b759513)))
(br 202
(br 90
(br 169
(k 9 13 0x6457f58cab8c597f20436ed6842d692eec98384a2aee3355710b17a0e142d9d0cf1c242ccd1853029eac61d6514559772c6b7b1e19a197334c6b1ee28b1873aee15738455c2e57f58d0b19ab18eb36e55c6dc859573858f049843aae708eb57c1c2abb2e0872f421d0b0bb996cbadebe8c094517255c274e12de9a843843a6a31e378ab13516121c67aee2cab7867aeac7b5a0e12922f53523c3842deab91e33c5eafa11e11e758ba97f3d49317d17a33c3d4ab0e14d41d6384872be18d714f515b0e92ad8f24d810ad087087674ad9d60e15f5770eb2e45d4bb8c7a7a10e63d6519d56cf518f0ad5d4be9570ceb5656d77514e743c2fe57c2f455ade9880875bcbd32e98aee08f19eb199a2c631e64c5956f2ee21e2eeb7aea31e5dd692ac55cc584086f10a438624b9102b18c5887634cf165264244548448c0ba2558478921f24e8991972fe62c23d7508f614812f4f51770ceac6c0863d812c62b6bbac21775257d0cbac6b48cb8b197d2ee4798108533465d8d55c2ac36ac6ad25f56f38523)
(k 9 19 0x16f4f557292172ad842c8797756c0e942d7758c18e85a7e10b66d6f17f0cdb325145150f56cb988598b102ab827a5ca16515636cc56c55cd289fae624c55db31e6b08abb165bc08f42cb796e0e11ca258abb661ca8599e216498d799d17b2c69e8b1ad233ab99ce3cd45087ab65a4b985a56f32643d451a52e6a1889a7e55b1e18e18e102d9840a8656c55855a921127299e081156cc9ce29279a22b2862dc9073ac6a19495f418e0bd23d9b1628885c9610c74c431cf56cc19a88ac60eb56c9e98b10e27a56cf566d6f19b19a3ad610eb19b16523cf531c4c4748e12c613a5898b0eb585b32dc4f42b675ac2738204e71d658c3843aca49630e155ce76cc39c5c8eb19abb83849d3e57d19d13d1b333ab08c73ac4f53113d10f31cf513d58c4fd8b073a6255c2ae739d61a339d635f49308107d31c31cf52c2274234b908133417a254eb5f4f309e99d16562d8f09e8bba92709315f466a16af8a483165857732e055b323e4124bd08711e409ea2e43d42ac409f266adea1aca0f95f4638c6885afa708be8e10b2a629eade1c25c8ce84f56f27439a4f4ceade4784f56f2e4f507aade384cd57c3d4a4870ac2b18ba89e8cd66434abb95f5841cd334b0aee18a33abb9ea312b1adead8c68c69615bc11e11e7a97a3345c9992c2b287984789d19a7c811e439c285afaaba461491d6d5870aae514514a1b1a0eb1c2abade1ab0cb15eb784eaaece8384bba861c2abafa1d65eac22c25142fe584479ce5dc2f56f44c584e156d35))
(br 169
(k 8 14 0x1bf0e76ac6acc58c52625f87a99eba97711e439ee326e087a98a50c23d8b0ad19a5f4eb63c5f42d2c59770873ad8f65c39c6e4c897d0b990ee19ee2ea18ab0819a3652318cc0aca196be8859cec9afe2c2614314c58588ad6756916531abf8c5ae62464f57705498b286274e118a3ad7d0788a2972678439b623c5899aab84f4ce9c24c439c4b9d611e62c75afa0cf55c5f4e116266abe19a564a28c79d60eb32d7d1235dc0fa274e10bea7a5984e84eb3a7a9310d93142ac152ce8c521c5899ac08438bb8bb9c21c22e4870e12ee66a463186687a87a98a2ae3d4cd21c6c8eb23d6f0668234c51572b4e73aca28ce8a911a28631ece95a1522accd08f27423d8b38462c6c85997209113a5698a0b32accd3d50f)
(k 9 19 0x39c1ce878af65d592ca1ce15943d975cc1a72accc866a8ab28919b7585770baab218f3d4b28559cebd9732d219a10b18aacafeb0a7e15e5145cc6697d07c95e34862a266787a86c8f536c8d08d26408536d132ac32c7a90e08733cb766c6642349508d4d42546453562465cbe833a4093a708cb98a7ca462261b27c8395131f267b1e09d6247c9e6ac8a1aee19d156ac85659b51405686ca7a89b362e6c7ab20cd5cccda8a50cdb1435dc798628ac9b20f9564cd48d655bc5bcc78d998f5942b2b09351e22caa283155918f50d7d39c08d18a2b466b36ac8a2aca19731e39d590c7595b333c2fa888445931435f4669b62fa67aee18a798c28c51616741f2b28cd62c31ac584795a1c2ce84e98a0b933ccd56428a9a8c5b1ebb821c4995e33cc597f5f50b1650b098a50ccd1971e25858d0898e127450ccd5f42b436ccd16f274638234cf2ee7886286d99a07d274e15f59d48d5704d9b62ee478f1062485b92332d98cc9ce4d472ab25c8584cd16f4f45ed7d17d2ae302b78bb98131c5dc8f6745ccbb97d50c2de478b79734fc27488ad22de4f56506790b23d571115f58b3841723c4ad1ad2745ec5689d2debe85bcbe9c29ea623160ad1fc2b44e92ac68364951729e8678a48fe668634b296962c0f96358b334788d698ed984e89e9652ea5dd6f1353c59d3d431636c33a4096e1727395a0b115739c7d5f41025c8a91622b53d14318a3c4568b09654f4ce91a0b92dccd3ad5f)))
(br 169
(k 8 14 0xb129c6ac43cab3842aeaf98f24c2ac4998f2ae57c23d693d485855d8f19d5bc674246ce97a3e863d8d31443cabb162ae5bc23d8f19d1d22fa2de4e89523c873842ac628c78559c2478abb166681f45e90e24c9a8b7afa11ec79d6c082f50f3566dc871ce759571752fa0cb32e23c873ad6f0ab08708f39ceb60439cb91931235bcab8ab9ce3f90f2ae5bc2debea6a21ed6847b0a438b795670821ed596f16f2ad751814f4f55dc2ee3cd8f26a156be90b0e931e23ccb95724c24c85b162de1d6162748b28cd3e4594c09c20fa7aa1e43a8a2fa1fc0fec99815945a4b2863afaaf8be9975dc594bb8ef2beab83023051117723ce290e2ac22c478ab1850cb5f48748d6f4c41e713c6397f2ae65c930fe2ea02e57f21ce715f3857d17e1c213cc5b1e858cb90b5bd63)
(k 9 14 0x15b1572c65840cd48d750ccaea5859d56c48cc5888ade9e9455dc56c674ba9435bc7488f31ead8a2ade50cb70eb15744c55c2ad77664204b939c23463d4527a2f4669e60409ea6385bcaf17ea28639456cc2d2744d8a8a316b7b1e13f58cbbab68585e8ef1435bc2ee5584794e2dc438a591ec58e0b3a7354327abbade7a8ab874ac262c1573d4bd1ef37e55ade8983164798d087316558b932ea185eaae98a46b28ab8898a28ce8e71ad1cebb9c24e8bd5853516f0514668febb821c4c52350c172a19e62eea28a28e142d6f5945dd610af1ce0858af515651cebb8445435bd630b48988e15bd2352d7d08f1692de798b28ab92642ce10e15f411e79811e8796e16e1e647ade39c439d613239cb91ab05b8d96b473af635a594beade55ce15dc3843857d09e9728585b99ab18b48664c70675235dd6f594c68234a710e21647835eb291e5b863926c58b79635d4f505bd6918b18eb2b3a3126757505bb3a2deba99a2fe2d2c585dd235bccc99116516ec4a7a1d2384a48d596324c594a496e11e5bcf90b79de5e870a162c613d6650f39d7d4c55f))))))))))
(br 123
(br 145
(br 174
(k 9 19 0x5fc55cbf9670cf54d590dd1b22bd7709f1db13528c2e4ab326bb9670f10af2e5874ec0a35dda558c18722d4333455c33d650c50ef18a5ca7618a18a564639ba578a183f8bb96f12e3789b16f29cc51662ca1653148b15e678c11ba7a8508c719d2bc59815ebb9ea1462ac5b8af4ec46856d7755c55d533141567a8acaae679c213e33c558b70af1662ac8b13b15e7085bcdb2862ae4ece11565399a3c83045e850d5709d1523053b0b7aca4ed632e4db0a316f2e4bb94616f314a70b92ac0da6295218a598cf0b92dcdb0f115315327454ca91532debb9b65e8c13d41691af58d652ae5c9ca15b3bc3bcbb8ab29c4599a1ea59cad95727627655c8d051a7655c578d495b2ae5c82aca7334524b314931c4ecbf5dc62c2ad7754c2a6c393b13b18a31c579ab17ebb82dc5fa76ad863ac61ea4ed670cf17eab8628cf169146578679696ac2b6bbaaeb7c0a7091e1891650fa778cd58c27412a284cf96331c598bf5dc2745dc4599a524285632bc31cb796116f0db2e45f85c93629c59aee17ea982dca316626d8b364e10428db13a5c8dd0cf3642e46c96613a1892742756f364b70f10b78de4e97a17f2ee4d8b3156668538cf304f504f9b614e182778af5dc61c62cc399a169334e106caee2ee879725b83346c94e384bf07d67c36c2fcab59d3b6b43743946a42ad59374af09d94336cb90bb97a2e4156b78cfa6e6e84f96f314f508b2ca2faab96f30e66831d8958cbb)
(k 9 18 0x2e60b129a26ccf16e2fce518a988634204c4a9a788bd3d417a314af1672dc2dc274b33d415e33c534b73d4a53642e663863ab633a56d6f17d276b0865cc754c56cb78adace2b62b6b7967634b097d29233e18eb998729662c4ed5b53431d532ac55c55cc71a718ead83e85893ab093631e2a6b9857ace52c54d6f0af1b2b096670826c534595631a5276604bd2e44eca50a9b0261455d650c553431417647acac69ea6d81813bcb90c76256339427c6d8b72766c826ca697d0be8fa62cdd04bc9b1f4b3b0223c1cabe98d284c70d918d13abe86d8c7156a698a0a689eb0263a5e2dc479661b64f45dcb989e8850b32758131cb93842cc5b8af0f5153274a9b0ac68ad3d4a69633142de54cf530216f3d4a996323cbd04e98a3d44d8ad4c423c4ed8d29a1fca515717d2f44294d2e4db02753136cc705c8ef58ce505998e3145f85b84d49d31454cbf634394639372ae172314598bf54cc5a9a18e17e5585f8ad2bc524b316e1ca5c85c9b627662afa70af24c85b89d8b7877acac58ab953276bb9b60f516ec083d5855dc528315652c24d8af3742ee364c51432dc63ca19b665c26c2ca5a4db5dc459de668b485a5b30c71b62cd771692fa5dd8b54c3346749e8cd6045f5431731533658b5845dc63aae708578a993a2de5f82bc9d584ab8594146a996f3d42fabbaae628275532ae62cbd0a32c25a4b28bbaae5c85f5572c29d9b618109d524b78a9897a9ab985796f55ce131c36c5b8c59614ec534a5025ec0a9a5494933a6b42eeab9612a653585384d95e428655cb78cb8b7a866685b9ea161274594b94ecd916f18d2ca312b48a9ab205c8bea9ade087285573d4173564b298a18aaba6217263d3b18f14318d18d5dd5316f564ef14355ccd36c3d4579730bb9b25cd432d22c2a4842823cab16f11e5999a05091e6d8d90d92ccc516f3160ab3bd7731c156bb97ea98be82747f11e628c70db334578bf55ce1654a7))
(br 135
(br 153
(k 6 11 0x62c31caf5dcb702bd5d292bb8b999731eac8428a156c2fd533840b92dd772cc0ccab26e9455dccb06cc59cbeb0263aa62a6ae9452fa5a4c08ce98b564af0a689d2bc529ea1592fd8f04a8bf54d495dcab)
(br 160
(k 8 13 0xb72e47899616f2a62a6598b78ceaa6ac93b36cbd18e0b715d17a6d85eaa6758b085185caba31e0f2b48a6aeea996136d3b3142cc5c99330654cbd0bd50c528cf84daba629ea36c14d2ba628b916f146146a997a78aee514cf0c516e18a584584cb4ec2ee56cb92c25bc09736cc554ceb17715b2de5b89db2eac8564b316f33d433645844ec46ab2a98a694a1565b8a99265f854c9316e2fcae8ab2e454c5598a2ee2ca2ee7ab0626a6cd5331c5dc2eeaeb2614aa999e0af2ac4dc9b04eb2a1533d457aee31eb285b95d2d25942dd614ecc50bc96f0c1ab6bb9ea2b2b281f5772f2a998e16557460d3b18f54ca697e518ae842af218318529abba76478c7ace0b0a764e8518b09772758d1775342ca51953574c50b933c18ab289d31c28c5758313b0951425193a5bcb736ce1)
(k 9 17 0x4ea7654c55828c5f4c7aa65cd3b2fc156708519533145e99e2e618b2ad530509c26798e1462a65f9d60bd4ec679961c2594a693b2a66c85f49d05ba6a32c499431772864da8a3d4294b28374a516ea289b14d2e4db09f16e4ecd91830c692a3155317e1531451569d97e2ee56c56d4d06f10224d6531c5c9462b62b61bab294d28cb716513e2b65858312618e2ad530b298a2dc5094613a5c9b67085589315a0a69465598a2bc204b904e98a534b71650508b354c69194bd29a0f24698a11e609d617d1532f4a698a5c855cad97a4d8a689d135314e136c302524b28b98c0aa6a69c26385b8b08813145e85e8b936ccb0628c71662dd4d0eb2f417a758f51c2c69b2bc93209d93e2dcef0eb0a54ec60cb750c6587592f0acade5b8a99614ecd90594c510a2848718f2fc498c7159146c18335652de558519534bce11831732ca9d9530595532765585196e1532ac5b9267089d953365870b70cd16e7585853b25e126a99b217e314668a314d17e31c9307b4bc18a5196e0c598e334c7aa64ecab3857929c514a6866ceb316b28cdab22ca17628d930d92ccad8a28e11722b2385931666d8384db5cc594565932ad770f50eb0d962c4fc55875adeac870aee5b8316508d93845e8bb98b314564b919a6db06173286cd809b98b5cc8b65d9b5645cc364b31932ec384b9946bb87a85dab238437b0667813533cf528c2fcc3855afa0b288f172c59562fd591267087a8cd2cc27c5989a97a758146708ab9d66284c9726daa616e2e65f427ceb0eb29c5599a16e28c61c5b85bb2e13ebba8a13e2a44cafa13e265612a62f4dd0628498b9953214a108f2a4bf05495624cb90c18b930e4284e89f314b705594e669c209f3141bc5b8932e47898b2a66c85841cc4fcab09d13f264a338414670aa626cc517a32c5d8cd18b1732844c8778479c2bc8a989d13228cc50adb325e5892e4db4ed5d)))
(k 9 16 0xa992f65c4f94305292f15b2dcc532c4ec97865c9a98932d532f4778cf0cd0af0ab2fd3b15333ce50c717d31e5f831e57ace5bcab99e0cd296b98b98b9acaa695b0669652cc67aa697854c2358f2b60a154d6717d55cbf4ece10a697230265c167604f32ee2c25dc9b4d4dd2620ab2fc514b716513a374db0b92f414d23ca989f36cc50af1b665a7607f4ec2e55718e7284e8ab98a3022eea98b31262a624cdb31c1735dcab2765f9c21de2dcbb855d3b0c712f29a628294c554c2dca697225e24c3cc2952f0ef24c5b9725e9d665826ceb1ca0bd3ac989452b44ec9898209711a2b55329a4ec2a64794a2a69898a1435f45e86286297a1632f4ef15aa983bdcd08f5f5650215532aec68bd234a69726d8548be942594ab0ef24cc705297e5184e94d11a5784689d2e44bcb3063a9a274b715709d2e4db051a761b64e957314e15e49902dccd196bb8a185b99a6e8a1854d7714550ccd36c594a9a622862865a5570db54c3946dae65953b0af0cd27c5f4a69692c2276335652ac5b89b0c724c5944ecc5aa618e498b336ce10529812762865c9b6063c6f15736d533ac63c75a7662827ceb1531572dea182ca348bd54cef36c4ecb73344d4b28b485faae9d8758b90bf2865293b19aa99ca29a55c314a68bf2e69d897ac213b2746149d8a13146145599a2cc5ccab98e15231c9305290a24c5097ea983e88d14233565385790c50a954c2a69d854d3b2faab8758a994a564bd06255913b234bd2ee08f3142f42f4ef60553143594b936c2f417d54cac9de4f8a51562765b8548b7a8617aac861cbba869d8a1aca6d99a28655c26a638759962865caa616e50ccd0569b63345b8ab31eac8ab85faa650d3b3942b2b9977042b022b263c31c2a45299ab9942a986383157d36c5f8548db335570a1185234ce87d594e1654a7)))
(br 120
(br 108
(br 161
(k 8 13 0x5a433c950bb2b2578f31d619e5d92a19ac389d6342044aa7a1d167549015e7385795f30d3b1d613a2bcff634b182f68b941635592f427457ca08ceaee524810de8fa2b2e682ed1729c5dc2b258dcd1a4c307f5e4564b1a822b2628a0861ab20cf19a3fd4b0c5342b1a2e2be2a67faf2ce9872f575043c579869d82be61ac609357cf528a14539c39caf1e624c61c479869db4218317b39d8d057d7533c4fcba9ce4d8f30f310f26cc3564159674c39861162bccf48c2bc58cc33fd5d)
(br 133
(k 9 16 0x2a6bc9912b24085846b5634bc56d4104099aa98578815659d0f52a65dc15739c52a262b2618ac9eace822cc31ceb188985c8a554c58d772f432c2e56314130c30ca09533d42bc32c284c358c9fab246862c5285e4cf58d532c25dc55cb18b18b194233aab98609d27d33564cd6145242465eab608b31d531ea5142e45049795f091aeed498628228c5782f4c32fc6593ab1833d1714a22e5e8528ad8c5aa640af22b66199a0b19865049d5657502644ecaf312abaf25d42be5dc2f53b55d6906ad574ed610bd17718ec393b15727431c8b56c19e5186688b31d530955142ae11a4a95e5d55963417955c33c70cc30b919a0de618cf295631732ea19eb1b16099294b1aee2ae0b91428b88b99ab193327eacb0a0ba8fa6194508133462cb186192620430c993d45ecb1a7617956c1b42658558c58d5f29418e2bca5266102b1aeed687a89d86cd8958cc35254d11327613b55caf27e57c4fcbb8b19861ce1732bc2bce73145d8cb15f30d3b1a90dfb0e4fd132ee17a2bc2bcc517e2b66185e92a9d9220bd4ecbb8cf13e6682e84f85095e6188112a2640de5799e7a8458ab8468bd8fa9d95e30eb196f12a06f2bcb1aeea2b422ea5cc37ab99752c64fda916f09d15e2beb193f74c2344e9d2c886fda9322352285e55fc18e618bf05dade5ecb99632bc2fcb193a5d49fb160f319e4ab0a33e2ae2666193a2ae326b995e2fe9f832e6795e08b1f4628756f4a111a274c327eb784fcd098a274b7aea2be30c638b995e1865f85f9ceb1b3aac861c6393e09516a22cf50bb15eb199e0674af564bba260d233ab78b797715ec39762f231461ca158cc348d5d)
(br 175
(k 8 14 0x30c18624d8d0538935fd412f25e8a09792046855d5d4126575954fceb0cb13a16632a14ac684d96631d872ba618b495d4fc24c31c6790257452aea7a861cae96632c1b45e5870c52f46855d30d3b09fb2a19d30d5d1952babaab21790c314b624bb2de7f84f8f3052b5655cc32742ba5c867575893fc4ec9f13d2babb9762cc32cf3045b2e13e22ca518d25c1b49e9490a717926cbd0ff534bb0bb574c302854914d674ff31d870810c717a7f85d8cb14ebb82759d0ff2f4c3177574754674bd5657501764d8bd25cc30bb2f2136ae99e1361362f4ae986314c758d230c70c49873fcac87faea18ab19761fe2925d45dd5d58c58cc717515d58d5930d17)
(br 98
(k 9 16 0x2a66695b1611d6274372e09890a55e4295411b4acb1a5342822824e8468459862de5d4a554d1329a246116a9891861aa64e867c36986a69ea15e15b2ae6193a5357706189f0c35dd230d0af25299a1861869182745fb3aa985f8e719a1a145ca55356308b8c32bcde93f1412661162cd171864e88b8bf986a688b82298666ab2c28918c30a7186978acaee2c65bc2954b45c1d631d79089b825e58954c58c2b289b3a22658c8b0c343cb3a8213330c5d5171864cd592ae56c61d531772a6bc8ad845ae65d456567505130baaa615e4fcac975504eb0e712330c2fd531a95dd6361411a2a65285c95b505790b95a4b08226a092215b4bca0967045a26625531675dca55d432a45dbd16114b5045ecc306394a8baea2ee2345ec4697745c539412bd59634bd1793123ac61ca098918754d1309f9e630cca96310f27e1fc15e5e8f30c327c3cc0fa579ce4085985792615ecb9832c637b0e051b2e24cf32553b04f8c34ed4d0738de30e61aee2c627658ce715730d1768465cc68bbb4219b5fc5a4cd9a559cb1b5218632ea9977183266306b1858caf65ce704f95e15e73827457aee61a2ece815e2e51727627e7997a27c955641269d9672ee5bc658b78af31c32c9f0ac845a764f97621e2ea4f8ce8bb11361cbb95e58cc348d5d)
(k 9 16 0x18d13227d5b14d59cb18c2ab25083d97225e3fc4f9d628c03d95e22c9f9fe5d94e19512362448d832ee2ce55c3fa76534af3cc0f327cb91592c62bc2e49f28422c758bb29ce70bb02ee5095745cbb58c5cc60c5852328c45d631e65799e12e1724f8524a6a4651417a5c9494bc5153b22c29a176ab8a6ab6574a10971165c85190f29d87048d5d29a2baa29423a4af14d14d6140a1534a2b5a459491235742e4bd58c2ba3a4af2c6ac98632a5241bc2bc8113e9d97708153415eb3ab258ccb15d0b0b1a1feaea7633c4f815ec3b2ed0aba09d57459ab258cc789db0673873a9a2b2116294ac9634ecc315d0a5534ba899ab219e579635dc4fc585451615d4a594d18f1135e461ab631eb1a5e2c256ca695d13a13e1592f45298eba8b30ae976578ab9e62ea654ac99e19eb18898b197617a43c5516314d56c27d3b2b24584593a61a461575e4ac81f5755e4ceaa607d5e55b2c65a439aba99d564bd1632f2a68bd8d597905e8f55e55b5d4ab891ac6a485ec54d752d255cbd2c60bd5e55b0a097a1865089d6745dcb1a9ac285a4b18cf1ac634b325454c60c22c4f8bd0fa9d89daee255a10ab93b2bc30c9d09d2ae60cbbb3a5d45fd3f0e758d5905659d2f44a8cb97f33a3e9793fc0fa6386388b30c59822cc311a30e1323e84ed872349f2ec55ccf0ad97f33d6348d5d6249b)))))
(br 103
(br 135
(k 9 15 0x2cc4daa6a18cc97514226d5f18a66aee1414d44689a93657455c5e99a5c80b557535514af16f07d5d419d57d7533431e5dd572bd95050a6a2be6684d54555c26a505452bd8b0a08659622bc50a6a0af4d4b51353042f62842f450abebb8af334c308b0b35241866ad5f31256ca4aea08d19a2e45e9862d5b11531d148c30654cbd204bb82f57557c57da1057cb918ad08a1102a68a994d15e5d460b12bc8af862d431363146248b09f2bd2305d0af0a1956cc86645d674c50af2f53509b15f684bbaeaae82354d1850930af2055d2ea1265dd4d31457459caf15d1672bd350afb1eba97a31e5a822d8903497aba94aa09ea2ae08d55c11ab3a9a618665952eaaf834262a96524a18334664b5182be86b57533a22cbd57cab8614b90813154d0af97a142a4b12bca621861864686184d4c30cdb3aafaea0a755caf2f457c2ea5e98666832eba8ba8af39ddf0a187d5d41a4af18308b0cba86ba98648b3a15e12a9a8598af1535dc7f0b98f20de5789a9164685788b26cb908d15f26c29cc68cb936a199aae85d4b912a2945ccb786747d09b734735435d4bd0bd1726085988b1820fa488b992a29466b327686588b0ed5d450caf0ceb2622c60d4309ab3a2be63d430cba86c59855d4bd50559)
(br 93
(k 9 15 0x7a8ad9feaf96326a026d7d1f4b10c6abe5ec8d07d16a1362be9797a31a2d24d91a988459ea11ab1af22e6312ce8bd91613507d26c9f3d45bc23457af67f8348b08b531226c8d58d5d02faa5abe26c5f5632de29aaba6216f32c32d893fced063460af62c4a11572e43045e4c48c497965cab8c4b1eb18b1afe0c16255b06d0cd52422cf51822c60ba5d55f182564bd0c12c6abaf64d8bd85eaae0a156cff17b5653518926255caca86618b18abafa5345bd3126a17d58c2c67aa9251427aaf848d6355ca298609a91a5087d14aacb2a0f52ee2fab194957c3345dcbe852ac661aae2c6a28ab88b535790f51575655726d451ea30ca11220af1865091a1824a860c9a9ea5e87a96a2be2bebe92304587d3d422c284c75cd5909b0ccab250aae66aba0f55bc2945eac65654142c55ca5863ca1186bd82d2cea9655d430ae8a15ec2bd6716905995eb394952c2864d8395435dc5f47398614a63cc595eab870c9b9862ae26a57b26b7a8a0c328629a91aae9885bca109b2f4a49fe32660c143334a6942bd85bc234c119a57b3a057982bd8b394b2e4e70508b36749b89aade63c30d6728614363d7b2f42bc26d2310b04d906c78af50c14260986abab218f2ba508bd14d2f2ab84195e2ba0c14c4e51622e42ae9897a17e4c557674a294262d8f1232bc738c78beaae574bd5ec9b0bf1592965e8930564c3284488574bd26ce7051aee6ccc7a9217d31e418bf19aab9de17d28426c810b939c1ce5087397233559040942524bf05e57d20c5f8ac84dafa534a12950b18f0e75ec5754115d62463cab8e75f41cea297d5dd4358d17)
(br 99
(k 9 19 0x26d0b06257954caf9fe04d9462be2ba50a1666ac619aac852c57d5326c57d0b4c45ec858918488a110624cef58c9a84881f56322c9b30c59cb785854b197564ae936246b18b1845d890f627c5bd95282ac98a2b258c64cb18c98a55656f42caf085b1658c0a12cc628a73342cc4984f8a7166859721262163bccd066942b19862b24d4a6862aba29a574b1a16578f229a2f415d314b30b18bd22c3da165c8b18b92b22c6ae9162ac598ac94e858b18a331428d773340459991f5592842b25088358c499861260a3574574b356457422d592c6858535594d4af65c564b185657714d22e5e53117758ca098a4d42ac598989455e42a6a295922c2cd170a2af2654a68b918ab185ea82858535351850fa2f50b30ca55cc09b5d4bd16a2de09b142918ed58c589862c6578af96309b15f4c5772942945e8b13fc061a16b7afa575450ef15d57ccd5242b2b78bd96613508b282acade2b2adb260af5bc45ae607964c60852aea22d5317b15914a4588f30c50426c529860de5185296f0de45ac67a84c4b193620c42c42c1bcaf28c2bc6093658c61b2e15e091a16578919361366694e18a1313145c9363351709b13128ced0cd2c6304589863c82e4988f515f335990b9036a8a618ae9ea608af8c491726cbb85f4c342d6323c2544788b8bd9590ed58d2326c28cf309893649858c3ea1611e2f23c9364d4c329557)
(br 81
(br 183
(k 8 14 0x4dcaf0acaee4d4f50f5177334989632d44d45657d1595745e9862a668419a58d532aebe98f5e45743d4bd5042f454c8b14abe872ad22bcb09535d4b0857ab22b22b25e8cbaa64598655c5d4ac84d5532f43bcac99a584ab94e32e625636545f454c52854cbd50cff0c4a96634aba6231a7aaf20a197a7f9572c67685e86585eb56189234af3fc54c4d59510b5642545ab1235a0d21e4c1634f50a99893d45e95930c625635752306758f5dc2a65f431ebbab2669de0a9b2e5e852cbd5eca49fe18f29255cb99de6183bcc78a13fc2345e9861ca305596242ae668ab94a2b261a161d2284564514ac9428595e0cb97a7f9450b329418d294cbab2326a295e9a82467f8b998612365cc7959334be9de0a597a7f8509862bd8958c11a61833461ab25084d465d5d17aac95e15e4c55731517)
(k 9 15 0xa2ae6a68bbac25642e631eb0a2e2b2bb95d50c35a46867c5e936618a6a5e0c11862ba579362d430cb16246241f498a7a65d532d4588c486d19765432acb97a31e67c8f17f574c30bd189574ca83eafabc9de066b2ac297912a3b430cbd15e0795fd5d3143345289195929261867d8f22c5f430d2331ed8848d9d0a997abe8a9b565257904d8c348c669772faae87a98f17aa089198f35e0c4aba9198f62caf42c58450c850be858a9a11a5f458a8ac783695d30c534cb9451775cca199a5085897f25e5dc504cb8cbab2db8cb867282c78bb94114a2e6a1b3e5e80b13354d3bca185eb1229549020c5091abd90b1364dc5cc9b98a57a2eb18668e50632f2578c105e9ea21665c0deac9ea608305593345f4bd89b95ea2847aeeae8312919ea4c4b505793e1623c8bd098a46609860c548c2fa91986b18be9313b41422f2588468952f223cc126c2f454cbbaf214aa698d4c45f42fc6306326c394b1aee17e314a511e668b18b194a5145cc528f211223cc130c35e5cc314795645353128a58cc78a52bd1755c58c16167c5a5772f42ee33e7797ab19451730bd5642ee67ccb9de2eea1ac630a5f5493345dca2aae2ae2e660cbd8df85094d5dd9718d55d59059a8665d4514318ab195e8b8bb8a69de0af55d450cb97f3bd311532c65cca19573342ae9898a1febd8ab8cfac6c48c1850b127aaf21772c6578bd5054b))
(k 9 17 0xcb3160d58cb1fc5aafa635312c6262a495718d189182988ba82f4b5304ff15f0cfabe5bccb0b12a60bd356af9967f826d9d17d2f563036b127a867d5f5248b5e4292458bb85154922c19aacae6558cc8b9ac65145643f99a59a2ea58a18f30de2863cca716a5e48b8ac9171ab2f4c30aca6e29523017aac98648848a9a2d430d5718f1cea1848d1726c2e68b8b5284658bd13630c63c63d7d1452baac8cfa5e458aea460f98b42d630acb2e0ab5142ac3d94108d30c65cbd565350cd0cd5141e6ac89a8aeab25f57318f58d97079a8a58dad0b0a8a58c2c633517117634beab2504a542c58c4d55d1610c49eaaea46a1ade09b1735342eea189b33426cff28a58c2d2b181fcb4b3a5cd590cd514b345c1668b94e059a8a58d170cd314b5059aee58c166a2858ca29571ed7d30648ca0a862ae3d4b1b12bca962ae2ee2e69aaba2ae29d591572d45756312f2ae58d791592ae0c5162a682c48d6345eaf22965a8558f31632b260aba2922ae58ca6af252a462fa1735655d0de15d2b2b9a6a182528bd0b50bd0dc334791829198629a1595cc831450bcb3a19ac7a8614d63d2317d2c252c5d54d2bab995611a2945389a8c2935234ae9422ee2baac98a08d314bd30c234234bd0c310685ac618f50cab96326d175ecaf)))))
(br 102
(br 119
(k 9 18 0xc38ff0af17728c63a465642ea2de5644795e9194e1fe1fe53af22a6196918a984daea2fa25c51ac62ec5793f42cb509898b17d58cacaa6998998489332865d8a703d97651814e5191a0963490b0f60f65d95e8b86b50b0a996342c534af93b22c5a811ebb94629a5dc15c2aed098f18d631634ecbb45c810af2be7f8438c70872bc146bb94e29a8ba465884ccbb17d28c65c30aab9534cc8b88b14eac85388b8f22b29988f12c2b25d9fe1532b29984ccbb45c2665d8a315e5a90221632d2327c22c4d89993e17b5dc524508af1c4b1b5a14655c538aba662beb78c628658cb795f23c17abe8c684784e98abe8d20bd5f4ae85257d1a5d105d59d29aa48348b1942be82857d1225eb720bd1871570bb4ecbd07d2baaf942142ccafad08ba30a55c2f56316330a6648f17715f2e658cc69337655d16305918a4e8ad18526eb797b2c628ab995f2b6ca8b99462bebf94216f284b189d97322c4e92230a1822295d33226e5cd63234bb17d3165fcc68e997f11a6742ae56dd72fe5db0a17f2ec468ceaba56d991e43144699d142142be8468de857a8a2ea5cd9d1d3304a119d23c26e3498a2c6352609991772bcbab16ae8be95d05913323c2ee879424e96319d5d4bd1632ae43d8565d5908f16f16f18758ca363c61c5e8c7abe5d858d532de57c2ecb7aeea485ed372bcff05394235604313e6ad5f65c3d4ac94e878a995918eb784dac622c50cad97b0a6ac60c55bcb496354c2f55919556d9728c2163c8a72de5784ecd58afb0e5bd0f15e3562bd630af31c8f48cc3)
(k 9 20 0x3b4810ed634bab821171b355cb1827ccb142a9afa2b6ba9612b2cc8528f3186c281a4ed3425655d0bd1562463d8b1a5e2ae4f8cb03d96a1dabc9d613e7984f90f30c292348c29422bc524651ea0b2358ac94e1f4448bb876a46599767f85753b0c130ceb07f15e798978ed1fe4ecac996468919170c31daa68b095d4ecac98abd854c9f0348a1234ac89b0a114e5e98617a14916a4f84394e182664ba98627e5d55d3acb304d9862cc2ba3b4538c31367593e5d84f98e13e2ba409960ae91a7681f44797a6186194e3cc14b2ee5d45dd8714b5bced1fc57461ac62c62c6b791643c17d27c26d771622925848d3b4bb32c0bd3323957d0e5534ba84dac67695d18663a461662342465d861d7d5242a658c9b55cb998e2ae5f8c345d5f05e91e0bda1e57cc3246538ae830ced0eb5755f0ed56430d5324645cb31562bc14e5e829cc32be759763fc79a8609b2f4588538bc8a716652ae60ad8fe2bab792f5cc13f574812fa5e8514beae6588428ac979266b98a7294a104daba136be857c9b2665285294e2c5570b783fa462055d0bf891adeae9560fe9999617a2b661817eb19869d84f8bb55c2be4085297e29cb98b1857ca72b258d730e52cc4d90a1ca1ca4d8ac8c56645f56327eab98e1772b2ab84bac62c6638998afaf62bec385fd7955c7f0a763c2c6a68b1ab697825d6312f514bb8a995f2623f88708d13a17659ab2b785e85d9025f857cbb1734cc5655727ccb3b50b))
(br 101
(br 117
(k 8 13 0x15a3c8c10c118c2042ccb918216613e22c5f4815e4b10c12f53b15f1ec60c4d45193e3065ea5e1412ba2d599173306ba89a8a72be18a338538f2598c106cca72cc8b39c574ab84589757d57574b30b357c60cc518359d350518b393ecb8ae2be4d4a709713522d6f0c11793bc1723e82c5952cd3505e92e62afa1852b45d4bd182ac98613b5ccb38a58afb0656c60d2f31e326b3aea26215a2345aabeaf983296574ab95b1f4116588ae902628afacecc85cc8b0ae9ce30d75306398c124c63c58d4d2b22ea52cbb95d15355cb18a6af62f62855926c1fc2bcf30b78f322cbd05757f54c9310f0fe7382ea58cb7af24594d1675052f31513)
(k 9 18 0xbe98f55c63c0fe31d6f42d5325e2fa574438312bc8cbb2abe83bc7d575574ec2a60fe85a265c8498574ef48c216a9a2610b2e52f2be2ba9dac62464ed5917b2be98850831e3eaa62deac828d532dec38b7a661594cc9b44c2168997205695d2fab7a1626c0a11f50b2bd450a994d624bda620fa2853b2ac2ce136ad98e1754d54b1952c2b78c3861da9187654bb08b52d5f025c6f10e628ff0c526d6302cd5f0cb92e62ac6618314a30ff0b11575dd5f2ec315634ec55c5e4c48569764f4ca8c38568c113a2d54b2c610209b24c5bc874bcc48c393e5dafaaf8332afafa534c54c4394bc83e97a12e21cc505d4b905cb5eb08fa09f25e63c9b5e54502fe585af33a728fa26a62ab204d94d2ee5e5872ec5e44f59929215f10ebe97ab185dae61362e55905cab2b7a622be2ba55cbb1460972ed7b1792fe2ecaf85e8beabe4b85e97eb1a7616f2c699827cbd55c13eab9631635bca330d0b3b44e9352faac94d043a1627d772a656cb38266ac8af9eabd97602b25ec9f5dd134cc7f18f22c266bd92e3463d49d9731534cc89b0e2262d25cd5926217ebb82e5452763d42fe9d8bfaa61b34ccbfab289879abe4b82d2999735644d4f52765daae17f314bda962261029d8664d789eace9995d5641168985f53b5ec142bdab230c4993629a17353545099942ac85655730c988b98c34ec30d773bc3064081025a8204b5274569ea2625c898986498a085eabaac8575592cd5f0a094d0f557c7308b14d4c4c313126c204988c32fabb8a68535412bab395744c53422d5d0aeaf240a766285d4b918507d1865c850b3a26c9d18230e2cc5c96704eaee6284e9827a84d86196a0fa27c2d4b32e460a8a1760971732f6459862ba59b2e9da6a8784bc9718325e628c1af60499721264d85e8b925c55c5a90eaf81cc13117cb92ec93033b3e4d824da131e16a40850ab204524d7d0bd26c9715921cef0bb2fd0b58ce7))
(br 114
(k 8 13 0x56458c2849357c09b54c5b0af9891f452af21365746909358cff0ac8c3aa622eb1b12312348ad891aba0be942b7aa685a261970f68b9231636245353516f3bc294b094d0b1a2eac850aba8595e0978ac856ac657a165283f98b24c58c7d1592c6528ac96628424cbd42cb914d4c45344997d17d29a2fa4994a15b22c4997a2b229a56457456ade3f8a6a5e2ba5789514e55a26b982ee2bc9b48c5142f42f4b18931315e447b122f2529368b86242ec4c47f2e52306253126c9357c17d2f4768afa7a1da284c5a9a3162fa534a5142ac972049a9a5c8136be8fa07d5f4b92f423c126bf96f0932bd7d17911e4cd4d295130578b92c42bc28d6f2954542d5705e55f26c5e46246257957cae9fe2bc16676852af24c5770bd10b295630a50a55f457a8a15648c3fd5306904d8fa2857d1952f229ca69332942f2574a1050aba3495614d2946257d2c50b44d49)
(br 99
(k 8 13 0x1530ce26a4586927e7f85745f4a98fa62a261860a130c9b049a2662ac607d30c77858cb793f44cc51a54d5590ef05b16357c9b4c41232d49f1132c415f58c9b1de4d4c304f8c35645ed132c68baae2ae2b25e8ab827c55a2eac840a9a13e45cac8aca825dd5d3147785bcabab29a95e1fe30c0bd22cb1a460c33fc2d53115d58d5f26c2f428424cbd30cef0ef2c417d2f4ff28a5dd355241fc6184f83cc9f14d2ba5595e1132b2368ba98553454d5d0eb2c6af92614117554cacaba3e8acaba4a8a31a51317515e988eb15d0b62ba4a9725e98a24632e619de0c115eac9454d573)
(br 174
(k 8 14 0x17d30e1a95f5970bc9e6ab95e0ef5f44f8af17d2be5cd350af0af136c3957204bb27e08b30c6847685cb1a2865e4b9afa5d82e4204b35e430d7365cad83b49115e1da618cbafac1a1e059b3e2ecb90ab33a2ec4b9862ce5785c87995e30d5727eac82ad3b0c3306378cbb2ad399b67d732be59c6557f4d40c32ec23c4fa663053515ebb82becaa1e33e5fd3524c55c9f8af10227ebfab27a810233b321269f860d9532eba89d9832bc32ebaaee56ceb0619763045786f0af204187245a124c26660d9d5642cced58c08b655732ae60c3ad53157066caf65c2bdbf0af60daf1772c65f8ab8cb9d632ebdafeac83be9d8df93b55c6345ec6f59c61d632bc66cc19773ac50465cada7687b4218743c43cbb9872ac2ac55d872bc6ac858abb2ebf84cc9f15922cc15f513)
(br 154
(k 7 11 0xc3665734cc4ccbf9676344e95e2846196731aab97509d0731662bc4d8c36342bd755ec30eaf85ed67534ad85d8be986ab859d570bda2ea6b122f6ac8bb84eaf632abeac29d85dcbdab205daee99859c8b30c30caf534f50abae659c33e45a9a0b32d5610caac20a76ad535d4eb)
(br 194
(k 9 15 0x43cc39310a558c75aa614b45c294619694cd591632b2ab8ab9a108b2a652d412d2654692ee624a09ea58c1e44cc6751759c508b394b13f2c6ce916ac819d590670a5a664596744c810a715e2ae18299a2e1762bd631592ae618266b395717758d5929632ea9a26be93a29658420468cc399518d5e5131b94c4b1aa62c2bb866459d694cc34ab3a2e2662668b8c36755923445d7f2d26546559d117266c6ab22b2a595b15b4bc5a44cc8bab22c41d6565bd2042aeacb2a0c79594cdbd14ac4aa62ea32a3d4acae62b23d4caad22b6bb856457a26b3a822ae15729c4cd77564294ac93109758c22ceb54d7d2b422eb38504c38a09165d51309d5dd5b17d55cb08998b4840a265dc48a1e1562947f13125c61d7d10f2ea25ceb54c6f444c63ca9916998ab97b2c257875aea4fd5904b8af45c45c8b25e0eb2fc61aa618622e5d933116beac65e859c458458a09892ee3694a5d51318d0da2ce49857aee7a863553179186b3a620a5186d088b98763d630c395767c45c4e987266b18c3aeebe8274579751728b9335654d)
(k 9 14 0x31a695730ed59cbb8899310f5262c788137a6756932a14d294408c69ea655790cea963b4af876ab6bab820b35dcb195918643d5f1d621e9d96732a5e4654811f42742c46d2942264f972ab8899631794c54b1572962ee8781b440b5665ceb26612e52c99860d3b43c1b4eb5e5530a5a2e2ae769831131720da205314cc1e4408508dad4ab2be82b46cd131d615344cb1afa2ae9d867d41266ac902ce859c45ab23b44ec8d0f55e45657d1a10b113b2fad0972133234509a15647a8a994b2ce55d3111422e5dcbd88bafe2ce76ab22b2312b39572bebe8aca8236b1acc829489917186564910a5a262b261af6102b48bc858c8b2ce25d413ac7685cc7a9312eeaf8bbace14e60d532b6878584ab9755ecabab257857a1e4cc7589893b13b55c4cd592ec5d44c55f09db0eab9612b24b850c971761362ec6195eb18ba865d5359c4ed692c257c4cd592c645afa0fe176338ba9220baa26378348aba76be8a590f176504998c32945d4bc9ea4e8be94b2ea5a44ed5f0a51eaad96122c4cc2ee99b7a176baab22fa5642f6acace50459caca962f665455d3b584af634bd))))))))))
(br 117
(br 174
(br 137
(k 9 15 0x17735e4dc03598e18eb995ec1ace2fa17e0dec193718eb184a95e2b260afe19a199282d2815235b86378c5ae663a7e27e12a62c608ac9412ca6397d6940b3b329f98ec4833ab2b12b78b7a6a2c62ea2deb19892844d84d56f2cc639ca378c116718217e23d6307f39467d3709a9cab793226e26eb794ebb8bf8ac89baca9f8ac93f304305770c726a21cbbade18918e9f8c19732eee49450b92c2ada821834fc5945958926ab7823ce55dca766cdb0c517d03f83e9c236c29c2647f11e62b3213e2fc47982bb97217f5dc5fc2b2bb8c16fcbf17b2b257a6e2f62bc2ce5ed5930545030456cc5664b960c33e9aac273862421d9b057b369aade2ce5bcc18b3a6acf85856731260cb789b98318ecba7e16555cc185853f32eb98ab95e0930c7514af0b92c29face2cebd8bd9355bc10eb7982df8cf86289f17eba862ade18e14eac982bb9e61165fcb7821d7d2fe1965f4e71632de7086bd5727d970e1850b06b18c12b61af182ab93e36e5e4ab8c1afe5f88897d0e50c525c314bf0599ca305af3366d8d799b0b55f4e15bc36c22cc51775d50f62432c16631c65b225e414e314871b6196518c75cd6f1bf2fa062ae643ade5f818a43ade31c60b2e0db5bd0f4d553)
(br 135
(k 8 13 0x618a723d3b2fcc196a708619ba0a13844c8598a7204c34edc30db23ccb8599ce4898a18a658498126489ce30cc508d32c2b6629b65c84f870a7614eaf8db13b2a65dcc19866687385cd9b55cad86259b54cc59670439c2b78a9862dbf0e15bccb98632e57ca998a3465cca99ce2ae66cb98cbabe5bccb6648b0c99432e67385d89b8ca23cc30b92c2c18628cd97758418acc9721935dcb9a8a9d95e1ce17f54c50cc48cea6ab79976542de5f45bd536555f16f26e2dea98a19732e5590b796e36c60d9b2a6c5836c61b4664c30cc9ade60ca9aeeba8306b38c1afed382be7385b99a5c857cac9726d87399b4ed990b98b357c60cdb62c19b5cd3b5853f)
(br 169
(k 8 10 0x65d7f624664cb9c232e7796f0ec93e65c778538668be982d5860b2eaf8c4afec5847866c8f55c17d6ad5f65d3b32e60c65c9b624709af1af3bc25ccbade34e2f424c6386091e6d8d596f30609360d9732c62c1bd8332e1b630421ccd69c69cc72cd5f58c3169a8d6979625351deb196f65c65cc7070a661c23197e1b2729352fc7099723daf053aae17e2cdab05aaf2b78668e50b33046256365d5f07f06727d7317f1421736acc1abe07f284999836bc5e46246bd856ad7d3260fe3059739d77)
(br 99
(k 8 15 0x59cd79950991332ce4a8d794226d7707fb5e2f6bbac617f15e9989b132bc84cace7f87f92616e24c2857557c4cc9f15f1522ea669e60de24caf8b72cc24c4b8830952bc60986cb822c36ce566c65c5baca27c2dcc1060b32386728e1aeaaf85bc2dc7fb2eb2ac60e213eba8cb99919c284e5197305771342c66d89318613209357ca119c2dc508409b60bd56493132729762c62de618f319f0e15bc304b760c3cc24da309360c24c6dac612660abe4781b6d3ac65cc17324c334b32dc624a917316e708c49fec18c19893cc1955bcf3050b2a32ace96733ec183fd83386598508705952ceccae61b62dc3fcb3183141306b9926c58b28ce96560c0b760d9d6256357d3f)
(br 92
(k 9 15 0x1632f459d5b2a413e59c7507f30a468469420ff234b33040ff2f59713b13b50c9f13f0bfae6316b7851a7e35e46b2e32e4b96e0ff2764587faea58d7b0458ed07f116d597527c27d3f08b1da4681fc9f0f32cc45982116304b70b758d5f33457c5bc852846245bace1525994308562d3f0a91daba83f8b711e28657cbc8b78ad96e3790a2be2be54aee0de23c42936b182857317314e598509437244a823c6f0feb18b38a156c62c12aaf91e50ced2445cc136234ba9da58d5f3344f432816e7389a5949e90a3342b624dcd2ce2ccb18bb8b34f40dec48479dec291a07f694af8468c323c30d6707f3062ed430f32cc95304db0d299719157c8f1892de182d28b7ac657d6716615f5dc57d3b2c6bc8d28caade1825bd912e65e45bd6350c59caf8af88d0b388f644a90db26c57cb758c1f4b397930aba84a87f09f28623c8d30430659cb30b357ca68a198958d3f69c0bd3fc798af9262866d9360db1864a95213f25427c479822bcb191a08d304b762cd904a97e08f5dcaf8bb8feb185cd3b2be1465aa7e27e2d4af91617e5787f95f17f09557cc58afadeb1823c8d2de5784ecaf8fa2542cd852e69f9b20fa0db2842558b2f21f5cd214e1)
(k 9 17 0x50cc1865ac6af94126a19d654c5b360af9425e829d5f2ec68cbf36c4d4bd99705e5632dd5f5dc1166584599a4fc364af3cc57c7085dce130c2ee5b95f33416e668c33cc083394394972ec28cc1076b06304bf1860b7182afac66d81162bcb196a7085f9ca0c29321a4db30450c2d55f0ed2a450caf98266afa4782de3497e19d12aac85992230c2c62b6548fa564cb2f409524427c598955642ccbf15f26cdb023567564cb3041d1695672be4ec7457732ad58c49430a757d3f2ea58c910951892a4694255972445bd436f43a232c5b8bb57c57d4d1af58c16e57ca715f26d791f457c57cd2963674cb97b029d5f26c5f84d8539822fcb762cb384da86ac9b218b09aba213f2dd5f2ee5e85e99617a618fa28660811a608c5b4a5b8c598357c2dc2dc9915e30d6716765c2c608d30cb1ace60af609b2f46089f14629c132b3860b06578c350d5903793e28c3049f8e72bc39ca715f13339cbf14330c913742d426cbb9631f40b360d5f09916a25447aee16ab38ce8955bc20cb4ab65f86c868d632a4cb3842ce598245971972046096e0cbaee598ad97e708bb8cd8b1aeecb943197304a90e50975d4b185f982bd85945a9662ca53829cb35dd5f334ff))))))
(br 160
(br 135
(k 8 15 0xa2b3231ab082c256c54b1a629721165e857c59d4d0ce9955d42cd8d0caaea45aa602055f5d45d5532ca76b321773b56131454cbd39c0b0a7e14a3cb1a5d42eaa9a9a62827662a9a5c8244c509a97226c790911729f85caea2ea4eca505cb3218a4095a062af23c9527685188512215f2056f1532de9b8488930851fcb91374fcbd36c10a9d8b38afaf259c932cacc8af17f2d25dc59cb48b3b0aa9847ac215239c59ca12e5ab08f3322bd831655bcc305853f4ec54cb79161b659c9f8c79160da76aca3065797e31a2f25bc3b5991b49a854ccc8b0a7ec68ccb3ac28a695e628bc8ad29a08d1352b5792dea282958d584cb38417957c384b4aa659c54d6f1614fc4dcaf23457c63430aacaea2d2564c2b165c8bba6e049af25bd8d0b31860a649aeaa997a26e4ec61577534d9)
(k 9 18 0xafaea2b4db31a15232ced15f3646e8c31a52b56530a634ba856a9a31a204a693530a4686157527e5e8ba9521ad332b297530a152c685495a3c85e8ad2142de2deba897b165e857ca95342f4a6b0a6c831a332baabe4d4790ed2d458ca932cb9031abc8adb0a6c91a30a62c7282ec5f8b93655f534568a19352be10a17e7296e6e9fe1352be5bcbf2ea0c5a6a459863942fc5485f95a31a2be58d4d18d2b45497235a35ab197a6d8c68c5b125d45d5632866c86bcb3b1257c635990ed1e41f45295939439e5bc3caee3bd7514d1832f2afac665aa60c5aea5644fd5f19d58cbd0bd159594565853942c457ca5172a68244a685eab25b8568e51222c45a8ba97a2c633aba94aaf8b1952768b185e8991752945bcc18bb14a50abe1425b8baa6a6e98e0b74fc56c62d8d2f4a68bf92f04986f36d3f31c31d9917729629ab395b23c5dcb9a6e1ab63d530db09f8b918e6d97a32c6344dc4589b95e5e9b22ee2eea59672c630aa695b0a90a51b4244bd31c17ab19594dc2a599315a50c69b20b759cb19a70b1b6a5498e2ea5345d56712f58d8b0b931a3759918d18f1595cd7529a9b831e5faea6645a46cd75332d58c7ac65fd536241ab54d8f18f56c664ba8baab217ab0aee33a2bc2f4cb0ad36c62832c6391663c18ea295e6eace9a8738469b6332658c71992c2332a98ccace33856cb0a5e5cc36e5faa6458535730b90adb1e5baca17f594b995b2ce584db4fc0a954c63b125956338513))
(br 153
(br 154
(k 8 13 0x2f22f2a28ff1455642e5752fa3aa64c25d7d1755e4acaa6061af2cc9a728a31c322352d7aeaa98b92fca988f13e0b92dcaf1fe31d590c75f5771950c35d466d77181195302baaa622260465afa50ca287285f98154d490bb98154d4b0bd3023d4658579835ccceab2b78644ceafa0c35f58b063aeec495918b2a6c298102bccb3ccbb8cd986b7873ae6ab82b2659e62fabb82bcb90bf1af32c60a8a738c30e717d2ea5f96f0ba98e28a1fccb1452fdaf54d67)
(br 166
(k 8 13 0x6055b0ff0625832dc1fe31d8334e61ac630234eb1aa6bf8c5879afa18b2fcbf96354d5719f13719b2e6a28ff56c322c597d55c2e4515735a42dd7505b9720bf2e45f4c59de16e4798619730cff312b181ce4f85f48b2fce118b6242cc658bf58c58cef1b35d5531630a9b16b49731852fe60537185152be8e0aea62b1e13e2a6bf86195e67c638739fe549493821fcc28ac873ad21bad28f22b217262ca2ad2728a28694ba9ca255592bc3fc478bf2e6b196e0ff5a41fc5f8a993e3fdab0e91661c1564a12bc2dc3165c857a8a54c7fb56bc85786acaf2a467563292be81667fad25e42fc17250af25f4659ce17358c255692dce5384384364af0d93943945799616e63b1217e172578579532ea2ea5bb8225439d8531577)
(k 9 16 0x5e45d4ff09f1893fd4b19b2963856f17d0cbad25d4ff0b71c26256f524047952be8c752d670b92de5f4384ad9feb187096f0619c2beaae1720ff334b18b19ba1ce5ccc35f42bc29c5da96b7a860c70bf0c712a5789f5dce118a3bc2bc284578b9384628be8cd3bc3148f26ec783798d0a292a6e8b98b99672fc31ac4adec18cd83f9da184e518f58c6097e31c4f85f98926eb784dd6f2bd772dc5bc59c9f19b2de6283c85f98a16ecb86e86297a57aee33e63c57a8609b16e6c8c70bd31e62b1279831ecb97751451433acc9a75dce10af17e9b83842e4479cad2823d8f2ce385975f430a384b926ec49430c78cd98f2fd370af2e4c539c1b21863347398d50c1b230d4319acb8674d91ce33461439d7d3940fecd9821825f96e12a394cc9c2bb8624c7aeead865cc31c206eb1e7396eb182844bb2e19d31c5f9c2b79feac85f8bb85fb1ed78b1afe27a17e5e9b217e32c3fcc739416f1dcca9af32c304c70bd36431e658c30cb06f30d6309f22c3759904399a19a598cb39430ab198e0c7ad26bd8d18f166166d7afa60b2e548394cd0cd2cc31e4f822c5f59927daf32c3fcb78cc93e638b79862f25f42b26056f18d5a433a88af25f48b09e8acafac49ca31e625632fce106cc8b152be8e69666bc5d53712e17a1b35fccbafa378618b19751bd6f0cb2fe3f82f58914a5d439c5e963564be97e62858c438bd5f4605590b789721d8f17527c55cc78971754dc933bd53)))
(br 118
(br 136
(br 99
(k 8 13 0x15255cac96509b09b4bc60d7f2dea984f84fcf32a461b2e25e3cd7b016624d6560c60d4d4fc0d6c193f25eb18acace2ce1e6b28c32c6b796e0c4ab26d85bcb75944fc9f0b91522c6c198616e394b18b7986bb85954b4bc1660a50f2c697d5e5990a53942fa4faee1ca22d6f14b58d5338420ca983c94eba9795bd5309b60c136b297720cdb0b2a7e17665d991795d45e45e5992eaa993e0d613129c7f2ce1834fcb791e2ea665791671c4f308308318b2f2b78db1bd6308f27e2942c4388a93ccb30750c116a3943cafa23c5e44c4b916326c4fc6055359c478294e52cc7f01e4b529c6345a972199634b194a7085d4b38e5294be8c097d31a5d4b11c45d4634baa7e172608c4ac6549260f258c59c9897224c5a8458e52b458c728729262d49512f1e624c2d56323c17665d633064d8499831971bcb32dd5f)
(k 9 15 0x16550c7082955f334234798e132c16e6682dd832fc2fcf319b12a6185485497e30c2a45399a2be609b632a0b7394ad1861990ad394db01a8d2154a93042cc4d8588a930658d5f054b5658c408c11caa199a15f2d460ca90a9334335633857d23c204be84f85904088b57c4f45e58d23422c22c4dabe5b8f211a204b56642fc2349f0fe13e548b397908d17aac94d2dc5643cd6550c3cc332b29592342a42a45cd656641f5751995f49f09f2ea5e85987d07911a4d827c7d2f45496eaf99a2b213e5bcb730c2b2136b29752441592dcc58acace488796946246257d2a4604bc9950955941e460afa14d2a49fb1a2ce0b3635592f2152ca85f5a54f431623c9b2c6204334b3595990b32f259c5eaeaaf85bc60aca5f45bc9e97915f1a963d6558d4336c23c6053f0db15229a58c519863c830c54b1e4bc32cd289331aaf9162ca56c13eaf97e5a9c25c86185e8bf05f88f3cc5dc70581181199635790a9534304ccafa4f99a72b56bc99933a332c6860860972335650bd18219a5c8d48cd2a57d1c129ac09b617d09f635ab16507f306be97958cb798132d5f05e4c143cbe81cac894e65d57057ccd63463d650b9b1abcb5621ec986d8c35bd4304096627c2b4cb0791965c823cbea1e13eb998631a5f416abc9812fa458c095f394bf38438460460426d9911eb298217a182cc8a95f41b436cab9822f454b1a1c21525f84d98232c8b15717a136608cb39457c4797d58d8917917d33a1962f259ac62f2d485996733ac0abe1363758b5d553))
(k 9 13 0xaf9525f45e85eaea0abafa5491e17d2e4810a5aea56c57d7d2cacc8302538f2304afaf26045cd7d1ab30c8b08b19529d750bcb322cad5824cb92ca6082e6ca9025e5752cd5308b0c15d42d4d49810815d46558d26accac21532a45b8c317d1572e4a993e0872cc618bd029d5f6649f19c50c50d531532f4c316cb706d2342dcf52aea193e2ae4eca923c5641dcb72e4c1027d8d2e4166afac29f817259abe50c6287a8a490a2b23b85c97a5b8a195f54c2245e94930d753343329d845aca534be9811e4930ad8f25b80eecc94e66855cb9093254548478b9153172499166184ec1ed653024f96f2faa98b79863024ed7322cbf0668bf6342c262aca9f9c217a3143c8618b394327cc105da7e314a98a9aea39829c304bd1862fc664c52eaa9afa0a754d6f08b26a0b14d4a19862dc3322c4792ec13e62d352866085d8c12a54505e98656430d770c354d373745dcc0826ea698abc85c9672e5532ae5bd3502a5533157d0b75942ee62d7d0c689331456af22a6c0abe28ca9965244b3314568489862fc26a4897231a5642dc5d8ad5942e55f0a9852aae628af9c2be82e5792b29a8f2cc8668b2893314314bd15a15a0ad244c52042441bcc52e41ce618b91653145b86297957c795d42be15a9aace1466281d44695939c9d89d8fe598af89b314a98a9b12664b3126af88a15f4f4312a998a36824d5f2a454c2f2a9abe55cb396f4d48f0bb96f2ae47a6e11e26cbe84daca1365e8b70bc97209b5e55318116f5e545085585350a3314653045ccb393715962c0b957c655655cd614fcdb))
(br 188
(br 97
(k 9 15 0xa911a2d4528da9162bcc684dcaf19454d8523445a6a3c9532a4de8b088b5f40a9675536647d3840f211a349b60d231d352b41532de2a69791657c8d05491a15257c578faa69b215f2b42769a84d439ca95f47d54c55cc68724ccafa5d5531b430a4d44d4348f22b6ccb1a2bc8d0a911608b57cbaa6a11e57a9a628368508f21a40ee3c96e5d41520d2468f26d857c390a215218a458d228a54c9b8f25299a2a61813148b0a115215b27caf8bf22cb918e2bcbd0c509b9532a59d0af95ad68314d91b60a936c499725e89b9532be14a4789b96e6685dc529521c22a6628da0a157ccd1772f44bd615f56319b0bb8bbb36ad823d5b2b467cc2a9a1f45bcbd2e450ca6b1629216a67c5ca865bc384668b917aabafa12e39c2f63bc66d353044d4bd19aad8a1ac62d256cb1a922b6a69fe0e13345d54d31c66c5bd731ce1165f8970c118d2fa2e6b999d2fa45b3258ce10e118e2fcef17a19d15a70a6a5a8c78459ce1cebe8c7ae625c384bf19c25e55cbbb9e58cb78ee8b9b9e7785ccef6cc58cba96f62466d971732fa9ab0aa9a2211a3343643347904998a458e73147081e5993346c8ba97a3386c8e11cf11614ed9b5616211a2b4e166463cc0aeac28668d91ce15a4996a10e2b4458a73055314d16f5243641c2cc8cd182beabe32a5bcc58beaeeab84583c9b633222c332be96a708459b20e1444234db33430a66982a982d4608d92341a4cd5848f1532ea2a64584d41e424d5309322db3049aa69791ac680b56ad351f57d0709165684597a049b1a46961304b908d0a993504593524cb53845b8db2b42b4c10509b6304548b733463466ac2a286643157554ca48a28c0aa6b98b2aee2eaa696f2c2316594be94d0db6cd574dd0f)
(br 69
(br 102
(k 8 17 0x1de4f92f1e62c421c6ac9f3842be798a2a760af93e708c784fabed984f96f1ed531530c71fc66cafade56d2f29413e2fc2fc4fabea985ecafade6ac25c59b2e32a44d5b4bc17e2ca762de23c658978cb1fc51857c7f31c57c9f3cc8104dd4957cad8a4ade1455958f15f5f457d4d0a6af659cb79492be26eada5e25e63c2e55f4ecb705ca7617e15b27d8f286a996f05faa656cb797b4bc2dc17ed585e8b115a2948117e23dab1fd5304d8c0aaea999f29c13ed585e94e0fe5b9722a629cb198e1635f45b9950bd6356f09f2de54d5b57d110c695b63c2faa9ade2a6b396316529abd9430be98d5bc31a58829c7087f35ec68d7afa535530a70811fd656ac2fd5b57cff)
(k 9 17 0x26eaf89795f21e08f63c4d440abe5385697e17e21e53afaa98a9ab61854dc548c29351815d5535341f5611351725145bcc782ca224f92f2be39c811fe4682854d1fe3697d0528936345f439d351f46149a854c54d814d4bea2aa684985f8ab95ebe8bea9a28c6d314102b794518a3fc31e31a88887a6a5f85494e2cd5316e152214b92b4e10b293b2be468ad95a2be2f6b386ad8f2bea9957534e501b48114ea98295532b69b97a15a5f4c10978ab85493b56c614294c51821fe5faa6c68584b51cab285f8b757c28c58cbf03fce12fd536b48d0afab625ec582055f27610297ac216e4bd6f0b1abe3cc58cafa5e9b821e5398a0feaf88797210f29c9b12f0de0de3f96627c6248897ea98a99fe5e8c58bda8a13e2941e6578b72342ccdaabe0d3b5acd8a9a6e5cc5d55f1f4b90850da1fe5148d2fc54cc5534d90978c7ac2ad94d0e52e658d7d13b13b5855700b9ab646b1a5cb325f4b1abe2b658c798b75bc35612625c2f5cf63c26c709af55c9f0ad9c24d43f83face5f818f2ce4b98a2ce9a83849aace3fb5632a32adbab60fe6dc4b86ccbeb56b4b2e9780de62b1e4440d597a378813157d0528b16545ea6a0ad2fc979c2b782f4cca626045bd6357d531670ad594798c7a9a2ce15a2b6cdb1e9d865c5aace9785a52f05fb1e4bd3508d385531630e11deab870acebe854cf325eb7a8a2c657c31a468ad18f26c356b396f4d473cd78c69af5bd5f54c33eaf97b53419f57cb392631ec996f2c6ad9fe65855c2ea3057327c79abe2de57cb71fe1455bcaf95b4bc5bc4bc1f45eade9a862b2e26c1f4e10beaae58d5f0ff2b5530a9879ae6b395715365c16edf99757c44d5b534c7))
(br 76
(k 9 16 0x7d14517e29431c7d6642fc2a47d58c31caf0c714a6081a4ff1b61c2658a528a3f93b28a0fea995f15f31c32cbb16e3e8329827282a42a5531534d47908a9ceb198abe84bca995228a36d991992c2c2854d1116e728ff047982395350b90db1fe2a69886d9721b6a29821720da2bcbf38430a609b20f2304305353158d23431456cdb04085d9b6cc8e119c10262ac61c25785c8a98a9ae6659ca09b1fe2dce531cad0a99022a44ecaf8c2aa6658af92f12f4dc7f95335a6c82dd3731654d6507fb123bcd28ab95339c32d5f286be85853b1b31de30a3faa657c1721fd15152be856cb926eb29b607f29cb78cb0b72be9b8598c28af877ade409961963faa607f1dea99723fc5bc5c8348b91bc2945c8fe3fcdb39436c14aaf8ff16e7298e08713ea98cb03f94a4c4c717d153154529fe608a59572c218e25e9b97d594af2f41b631c2be65826c3fb3e55cbd95a528658c760432d4503d2e4e515e2e615f1fe514579961665fb562be07a5c8b316e7283fc650da2bc54ca50fa639c20b74dc3fce528a6c854d350738fa634a93154d)
(br 83
(k 9 19 0x468e10a99c22a6b795f32c2ae4684789a8b963553087aa64dc2046d534087aa6738db1b4162548fabe839d532b4c50a18a52c257d3b13b17d524a296e2be63c598af94aa98ab8584b32e6af8afa6e51427c57c8f0fe5bc166479c23bd5336c57ca49fe6681726d86d99a19ace91a06393e36c79abe1964ed610ad0db335651fc2c4234669c2a281967091a27608f3858d31444436c7fa8617750d1157cab83f8afa223fd536346f56516516e3fc2a6a5a222a62a633ec69654455f674cd07f09f1c21c27f8708a936c2bea196e294cd0e706590233432c738fe6741fc7d54cab8afaca62afa0fe0fe6295a1c22a62fab299aa28f2cc82d2a687388159423d3b3140bf514b0a76708b28f30f35345153b3646386c9fe5782a6a68a98ad39cc5063abe15f204508c515231d532f415ab28102d49930c72842de899525eaa617aaf94d36c52ca69432de21e5fc1ad62cbd624a1aa610f2f42f4a68daaf9b218f594c185b89f0ff60cb99430ff18e5eabe1431432bee89b62c43145894a44553335750bd0613844686688d1025081964091a142668b20812343fc2155f2f4d91620b7162668444cd23436cad09331c790a996f32c6c8e68a9b0a02c9131545290218463b3a5e86ca9a0812f457ca1185294588da08f36c7f8468469b621d5f16e19f57d3b334530d919d1025e83855332c2ae4995f31c3fc5b99a1e8589652c206db3e2f46ca862864182c4cd17a234b357c66c0a56256f2fc738778df8875bd7316f65c39c39d9b5fc385370bd05eafa2ea66b56afaa62be15f31265dab54cbf85cd5f67c57d7b5347f0659ce36d4539403fb2e32aa64dc24c9a9652be6386283f93515226c62996be84995a05c87311e4f8a9a86888ff0ff039abe4f94a11150cb7334c1)
(k 9 14 0x13e17e17ecc963384126639ca32c2bcb18738b73945cca49c23e86398216216236816670a6a1c225e738da3c87394b286578408738da4bd6318262afa14a514b18af06b3065bd9d0e556ca297e708a29821021023bd5319915e3058d0b33fc3949a8b1514cb0f51c21c22e58d3148d0729262dc1022b6438a99ce1ece113e2dcbf1890a99ce408579c26285b98e1ce6095a0a98fa3120b7594af4dcd9062537364beac61fe1426397d394142639023042be4d5752c25f43947789354c638294813fc31cb7840aa629657c469feb184d81dc933fcc132cbd0f3185222514be93e1661764394a16f1cc5bcad91e50c525452dc204ff0508810bb2349f05990e27ce104f98e588469433fc15c46839102528c79852044f84f94a4459d15f18e27cb318e888a19fec684ed85111276c68ada8a5b83d58d2862dc284599c2d6820416e7093e2347f8bb8c74459d5943bc6294304f966708a514507750cb75f479664286a98528b115b2dd2f17b4442224f8799432dc444bd14aafaea0c710e708be8812f42f4a18979362343fce14443fc5ed2f27657c2a57d29409b57c5322628cb758ccd)))))
(br 97
(br 135
(k 9 13 0x1652ae26a5f56f1571815bd5317332e2a6b78cfabecc857cb997223c57cbe9655bc11e6156f54dab0b29774dcb4862ac22ae2d255cb0aee4795e11e4dc2ca55c4d56f1351c2315536f48b17d1692eea98c793561436cafabe5f4a69c213e1766d99a478c28c2ad22d254d7d17d584b96ac5cc1eaa9ade32e6a537384bd94359408f21d7d0875955f143585991e462c594a1169153594af97d0cd5848f1612dea283bc478b7594b09534dc5a4b097d15a5c982165514b08c1a8626ea682de6d9de1812ee62b123165dcc1862ade9a94354c54d5f5d43345992f2c21ab5ccbba8a26e55cb48385bf54c2a655c24d5f6fd9912f33236428450cd954d6f302af9732c2b29732d21cebeaa65141ac8f15f2ae54ca2aded59162c25dca28aca6e5782e4bd1350c52f49116a0a9959284ef18a3062bea998f50ccd0cd04b98a2b2a197a6caeaca85957d0beaaeb48a297d59c59497ade1b218f6fcb79c21652e6df96f315530dd1c214e6685f5351353bd450dd25454ca91b6254a698a2d42dca48db33453455ccd3848f13d062952a68b4b0a152be972316c795f604478b497351439c478a9926be84789358424cb905b9ba584514a997223d6f22dab0b38ceaaebe95f177177675650cd31eb08708cd4bc335450c52ce50c4f56117d54c54cb0a921371c2d498f5942cebe965135585451e41ba4a84aaa612ab092f1612cea2916cc84f8be8e10b73648f0a69572e6176bbaca585372bdb1)
(br 136
(k 8 15 0x32eac8b7a862b2ad8d585a8bf5bd7719b55c50c3856f1deb185fb162b2ba97d5bc5bd6915b594a494d14d3ca2ee3e8acafa23cc5ac60e75dcb7a867f819955d8517aac94d14d106152738972e6b18535c156c594bea865c89a85cd351731735bce16ac3d45cce16642a4c118f26a5bd751971c2b1838479173304b19de2de39d4354c5dc2c6b795370c55c33a41adecd85b92e33a306988b1adeb998e17d2d2a183fd43594364664cd1432f55902bd9b564b99752fa5a4254a1acab78c58c5afa2ee638b9adeab8508ceaea1c2479990a10fa5cab6ca8312a4ade2ae2a6b7ad22de5cd650b7afa336b38cd8c79c2b287f8a6afa0e7385535a454d731432e655c31eab9810e15a4b9aa614359423d5713131ea9ade45b56095292b28374ff5343855716f2ae6395e0b996f384335575f450cca8a1aee33ab9acacc8b29911435f45344b8bba927f8a494d31c38477aa62fab78b297d18e5bd7358db1)
(br 216
(k 7 14 0xb9aa60ef5cd65026236942be93b29225e49abe336346a28bea86c78beaaeb294d0379355bd530b7aa61ceabad21572ded5ac215365d7316f0b90b765c5348f26a11ebe8be9ce26a2fab794d605ab57c2e430239d5f18163d532e655c9322c5dcb4855d7731c5cca1863aaeb2863ac21660b7594be9351956f0708b72c25256f18f55c55d4d4dc2aebe96f0e15944dd6123caf)
(k 9 15 0x57c5c8b08b0a6a2be6d8b4b422bebe8be8b92be2fa12e6691ec788a2d262cbe97319f57d4d0979534dc5949babe2c22beb297d2b2d2b3225e25ebd95f2ae2a6564b299915f4dd6f15b13b316af9572de2de5a4b08a296f56c5a55705f88f62c98abec78a29732fa62d4d6ac8b15718f1494dcab94359462d59137534314a1ac228655c9b8be9595bc8f16f2ae6395e33a3742de9b99a26e568ce85e95931423cb995f0ef14e23d373344509b86ad8154cc536a26ec58ad53411ec784784795f63ccd1ba06963cbd0c597ad28af9534dc4dcad95a3522b4aca9ae68b295309750c4dd4d17726ead95f1f5750bb2fe19d5ccef17e5bc9784bc931de65cb785fabea982dcd914d3845bd5f0b72b43843856f5f41765bd7d15a534c509717e3bc2d55f3348f17f15b4bc2bcb7aee1263bd532be9b84a846822ce106f17e6c92a0fa54a9a15355c57c5b9b29e83b95a15b2de378bf2f4b958c56c5f470d8f26eb78b7ae625e2be2fd692be1c2334871955305497e3bc54d2f26aa286158f35a1969aade1532ae18aadb1e2b6af81bcbd1665f49aade5c8c28beb1e57ca4873a6a47b560a914922cad04584b98a284b912f2b631d6f1534dcbd0a9062d3554c628a92865eafa1372f454ca9153524cd5d42fa5cd53066b1e67d590cd30a2b5650c725e39c4bc9357c6345cc285372be668458b098a4693d56c18f2855b5bd990b30548d923456a8a2de639372bc23425c5492f17e6685495a0af99a2bebe8caa986d8af99a2debe8708cd4bc24c6daa69b85642c99a4f42be66b3216e19a77a922b41157d23c2945f47d1592341bc978ef2be50c5f97a2b4b958d95))))
(br 202
(br 90
(k 9 14 0xa217a5785796e26e1c4b11652a6ba9631532c2634153264e71532049a95a2ae15f20412f6accc9632055339d7d3142943e8ad394584b188d2de888c791a11aadaca0b34f55f0ff26aa9aa639c4f85ca223fc44cb726a5689a8af2c611ac698a2ae54c2a6205ab332628a9ac6be85dc24c97ac615b4bc5955f4fd3d09354cc698e708594a98584b492ac6854d9d5148d0ab95b2be54cb1b661652865ca222867f8b19452c25ba7a1e64bc56cff0af90250d53081584bd36408b54c54c54d65674b095b0e55148d06396e5147f95a0e71f41f44098abe8b185d52f18eb78b18ba902a9859ac2067284b19fe5e83fd651634bc58d530ceac6af840b322de57a7a6585b83cc810b123d5f15f4ec56ca293e0bf21c57c9f54c7f85156f2a6584afa5e35660d7d57c57d6f17d55c4bd6115f1371fe63c978c7aaed9aca070ae6a98daacaa28778e10b993e2caaf8b770462ab6cc8979452c212f3065b8f31fead9430b757c3bc528bd162a983fd5b0f357d115d456c28a438a54ec25e5bc50d5f22cb70cb90ea98ff58c2b618ec196e2925a46cd614bc7f8588f325e0732865b8b11e62f56512f16156c9f57c5853b4fccd)
(k 9 17 0x2345dcd916f3fc9d8584be98a50c4f4d91612865e86295217a314b339c2ae7993b06d99a4f42c2bb850c9f1e619a6dabe3f895070ae619a5cd5713b5fcbba8acc8ce152091314ad0a916f0e757ca182de54a2a33a42aa66d863cafaa65bccb0a9952638c4887abe12e43c7fa862ca54cacade6c97a2ca32eb79430cc8ff35aa18a957c50c10f63dab0db5bcef1492945f47f8a50a9162ceabea999aba82c24dcb29ab2eace98d0b9952be8afb2ea99ce628408ff09b9ce17e1028796f54cc52f454c2b411a2b4e755cbf0ff5bc32d5f08d1612a64898a708594b9843cbd54d8f18f14539c17ac7aa62c29daae1653cca9ade09563462cba8524a550c5997a4f55f3643ccaf87faa663811ea1abe1435bc54d5f21c1432a6d5abe9d8b79372dc57cff3348b0c704d9b632c5b95f15f31d310a918e4785da860beaa6514cb09331c7d0c4ade594b08cb89aade3bd530549351deceaae1531fc0db54c8107d31d9d57c3fc738ce9b6a197a02cb3a5f86c97a28a6591a16550c3fc6dab216660c2dc7fa86af82c5434ec21c7f8439c236c384a5286a999a7281b365d7557c3fc63466abe5d5830ccaca2bea4ae619d102afade0c70a18b33fccd57c5956f5a439c5cd5f55c57c9e8bd16533457cc55843060b7106c1b3622666cbf26e334db0bd19a7f850d8d3064f4ceabe33a1c29e8bd39d591591fe33ab08c54ed3f))
(k 9 18 0x157595371992d2604ba98d54cb08a595333a4bd7d04d58d1995f49f94e2c656c9f96e31a286be95e16f5942bd6112f4fc4ed572be0871feb798f54c22c4ec3148b2b422d3d56c5bd632fce10ad91e5f4509ca2f43fc25e57c9aade102b28a495f5f42f5611f43fd3107f9161263bc439ca3021fe5e94217a988408ef3d5531312e422cb084bd532045c98a1022c4988a1514cb08f05c9162627f9962625e857c73394c105dc39470b161c2b18f5594295610af0d493b1fed5aca2c26089da7e0ff38569634594cea8a468888ada6e5bca29832dc4995f08b3cc58ca19fe1fe4faca2ca5bc5bd4916558c5955f2c2978af9891633846cce515f304a1aa69e8798931631655dcad96e57c5d4ff2c214ea9943052a8612a3e9025e9b23063fc5dcf30628ba9de4996f2c62c67f89f54c2caa994b14b2a6c196113d58c2dd6f2b69780e14f511594ba8cc8e52ea1c2b1afa6355f31c1434ecaf9761764387f85cd4527c3d94e15f5243cd5b14550cb7062c7fb3a56d5f0afade56d2f1654ec3fcaf84397e15f29cad93ea99162762ca978b2abe29250d7d0f52be4dc5f4c090ea98286528b29434447f8704bba22afb3a079abe50c7f8e15958d0c5053b66a989f28614a0a64392f57d7d043aca5845244394357c56d372dc79664306ad822650c812dd650b757c13e778810bd2c5531652b633aaf8bbaa688aea2be15f1465b8bf4ec2dd2f16f54c54c8714b2b650cff58c60c63c5b8a19fe28679aca1115d4b48888b196e3fd6557c5953b4fccd))))))))
(br 135
(br 112
(br 87
(br 101
(k 7 13 0xc52ba2ba1866295914b2b29893a1592ad671831813143158715959d610bcafa2faae9332e415d4ccc1afa266b38b3ac26385199365cc1a7659c5fcb98c195d05593a99aceac8bba922ee4cca0a960cd18a55aca2ba14e4eaae0cd2babc86293a2b2b3ac2cc8b989785cd652ae9daf259c1932853b040946978fe2ba504cf1971166185089dae630ca70a093559c57419d4d5672ac14255ab22dd774cd45)
(k 9 17 0x18e29655ccf16715d48c24c1025a9cea184988160c5f4a695d4cc48cbf13f19733a2695926aae8b4ab24e85f8c55f465c675590c55a54d4cc504565331595745654d60d7712614d2c2c1a5e2ce9198e29a17b50c919770c5acec1aba282574584a50a114a22d5908b48c8d33c142ac8b524633ccd2ac1695358300d250a664eb2e2944ccc52ad7724615a18e14abb9435044bcc795722c5e46394e2ae2e6cb923306102bbaba678b915d13f13227eae8ac81acac87b2746e85587b535774ccc72dc20419e5398e668979232fc2ac9198f3bca31430cab1613acc8caa6e515731970c6b3233a19d28ca1515335dc1995cc675774cd7d0bf89989997911ea4aeebe85357351423c98ab217d61d4318112a286cb88f62d690c509db2e2764ab1604aa76c5b0e06b25462cc50954cd770a362d33284254c55dc61c60cc3b16a1862afa558c585dca165cc70508951331ac67850b2ebb89d99750d451ad17765c5cd594dc4d4c18c1aee47aba156185292306c085dd4d65caeaf628caca6e2fa1832b2318ac8f25ed375cc32e55a861375dc8f59463c1bc9a95929c66c1f2d9aca63cac9732ee33d4508f14309d5e465c8f24c31e4a8a929c67afa31e5653755c5642f632ebba9a55cac856a662b2ae86388f61d7d0b2a8655c2b42555d11e09527456a82acb3209aa661f2beab223c11ecb9831834cd5d62c5a45f41ac634bc97d23d356ac13a1ab604be9ba12256a6a9982fc234a115a9995d56463c479260dd22ccf515670b99872f2358ab91e1a33025dd573142744ec6b11ec596716731e12a538c797d61d4314314329c469595ec314cf1412b219963cc3a86c18a085388f55c5056718318f62d4308b0ef2744a8ca14e254274dd515ab584c3))
(br 159
(k 7 11 0x4ec39d652d4c52ac2ac668a32dc5f8574a31b314e31653ad2584b29462b64da5e113594524b2a5e0ed594ae9265595f31c5ccc589db062ba5645754d0c198eb2932173574b2b2a1720b9584c59b2142364a689d31c51a822c259cb98c1aba1b331d653b4db)
(br 195
(br 99
(k 9 15 0x5bc2ac498d38ae97d6fcb7a26a985cc44c5098124c6053354c1ea26a50aa6b79861daad8524c317929ac08c0aa6af8316cbabe584b38c6aa62f2b785cd135743126fd1356d2316f0b7ababb8146b7aca59c595735143d436c2ac898a35dd6517730291ab618136c658930f530d5f18d2ca4d431ab2b660ab4445b29c5a53305393eb9b162f20db73c24db3594508bcb3aa284f86dae628c55aee15d44c222ae9652ac2ac9f1651733165e55d30a1265cd8d30cf50518768cd665650e92ce2cac59796b4ce8669ad61428c76a6a146beb02a9857cf519f5cc54c518bc9862e699aee1835dcd998559435aafa622a6306b98d6ab657c9a8b295b615815347909996f14d5ccc312625e28c619562de6d8508d9a921367a8a4926af832ea4abe918b38c0abe1b5535652c25758317713e1425598b11614e89855855aee2ca8982d93e22d8d1332ca33a5958d05713e53936266142e388b30c2caa291324c36c16ce3bd613e498619de0ae4d84d8a7334a304889a8fa618db09f22c574935cd5319c2c254d1315331ac5828d532b657cf514502bacaa266cc8b1351de624a354c51428d77535730f52662ba56d1309b186918ad94624657c930519335dc8999612a11e5e42ac61a6a13630c9314a7aaa628a316146bb891849a6a89aa60a55dc98a9ab9b3a0c311624c558c5946a98a989357d11012698abe618db15f17b30d230bc93628a61aa62b608f56c5294624628cab052946b785185195699847986bb8a99351694bd135249d)
(br 102
(k 7 13 0x5b9b62462fc2447784e84eb1e5084d84889b19c399525384e8488e65b8338284671f418c8d0359422222dca71363c93e15f70cab8348f219c791422193e36c1ac4f8431b47cb5614215360d3b2de0d20d23c8a129c7323cc30b70479222a411a4784f93a348538575233bca130c284db28c0670f2889862763f85191e18f27ca716e11a5f9560ef13e468595311452a430c9f29c17756ca695613a13e29c55146be8be95d5847d14d4cccb)
(br 108
(k 8 13 0x4084c82741ccbf2baa993e039a824f9726d82825c9b64986d8274379b65c8b50992fc9b06d0fa11e09524c5849f1ce39818c10cb091e4f8ce468338a70508ce4f8a907311e14e0e650839952c0a6e13e25454972a684f83997e23cb7847972458185244f929a57471574a685d1bc9529c498499111f216f1ccdb23c23c8b063049886478318b391e3797708f5849f274c30db0306ae8de2ba27639a826d89306d89f574b095f137534c327462cb094d22cb70a71162ee4e8ae98d584cb)
(k 9 15 0x1530990c611e1847303997e0ed2ac7f2e40ce9d98f302498508bf1264d860cad8e63024993e2f2276a0847aba519b639c1da504db2dc254254a711a284a984a88d2e4534ab8a9977574574934dc1564a81f47305d514a705194e17cb90a326c7909f0538fa284730d62ac1cc931364e80be4984689d54c93284569ce0791ac4983c9724f82847d11a131534c68ca26a4e94e11a5f83e87a9331e4738999264d8ce09511c508bf0e727648c2a6508b924c54c515674cc3bd6f17c8b30c59c615412ae57c44c9d8c1aeeae8af89d95f5246742757955c2f29daba29ab3afa2be524ae9135bc2accf8beb6602dc7715642a9a12631e9d9770de2048d07727411cad5e4535310ce94d5e43758132a336ae942a29961262dc54c4992304089354ce715b0adaa6739610c286d39d5d0d9aa65f47795b0e7575652acc509a856b1e14923c9d54c274c6abe1352becbaae15ab284dcb711e16e4e88b16f48d5d15f30259cb2b1ea282bac207927d5303b5796043c8e61160792dc9513e4e855caf93a276594c08c09debc84f98159c8f05f58154d3724c11eb285f83c93e1656ac8f54c65d571530cb94260d3b0bf5dd5d0b918154c5749d26e49a221262ba2aebb86555d57c5256525457454d6f2ee55c126aeabe22209b1c44a9da63d653bc2ce55c8f16f5948b179153614445651572be11eb2b1a0f2302b281e56523c595453b45dc60c499da306cbaba4f84787d13a22cb73d41612748f15a26cbe8468ab18d23cbe84795a15f13cb093a3ea614bbaba77809359545634ae85748f136be8ab1b424c2e47315654855cb393a17955c31a56ace595452c22a6be95d22ce730cb5))))
(br 204
(br 99
(br 51
(k 8 15 0xbc8a0926c18a084cd35674a49835746cc4097d59414a6584087694a7a8ae8cd0a319ea0942acaee558ac95d17759450449ace282b79b611e16709f5cd592845649309996f2ce5ecf50a15cc5ed65165524172285592ba88aee6185dcacace918b394b2e65bc1dd614bc2467687a92365422c30dc35e4498bc8c360c386bc9595cc30629261b86ae8d984eb065954157c5bc57d792ca2be594b395d0811326cc4eaf213a23cb3ab22be5e4aeb168889b89d2ca31abc888aba508614bc83b57759c14a4db1614ebf9562ca5e4a32de2ee57cb397f2de619ea0c32b244d7f36664caf9261262d45383e86685188b274a130c5dd5d5cd53)
(k 9 17 0x1866e8575a50a53d43d4dd24418648abe0499dad2854d5d5e4574f517d1f4b512f1a548c6ed530cb186af85a8990cb2c4574a15e431a5bd5325e7a8da0775dc9794113e0ee4988b0f62ba5042655925e57c7d123093146268a50931a754d131972a661ae619728a08b30d590ca95d54c30d5925e89ae6508af8afaf22bebb8afade56c514caac2246aea922b65043b405d30c4fa669a8a0b06ae84d44d0b7a6a898b396f23c52aa6089956bb89f08f17f5dc5c9861562e5535642f661abe7a8bb95f065c478c35dd5d52462c5dd7908f5f5531c309b11eae8988bb8c328447b2e295594449d0899361b344c265832ac5184dd59173306b28a9afe14554cac96559caf859ced17957c65d7d604931652b20935cc6699d5e45cc5cd530db5dc5dc186518c5aa6b2a6e28abc85dcc1986306a98565375959d2beae84cd372f2c094204eaee2ce5bcb393ae095f09f186cbab2ae8274ed2ba2b2bbb1a2b2c298115311e57c565312cebe965026d7708b62d5308b57caeaf2888a981773b579302a985c985142ac85056709d5654530c1ed651531532de59c142a0b0605d4cd770b9886af8a991661aba1da15954ccb98357417b1ac9892a18b0b2a995b26c7b2ac54c6345dc7698d65d590a993abc85e57f19b1335ddc10c365c65d835742840da50b82b29467a8b095d2b617759c1eabba66ac8142aeaeeb28ada5e1732746695d57c33a2ee628a12be4e82dd5d1f54132c79))
(br 84
(k 9 15 0x39a15639c6d8cb26628657cb3986be82a66199a0cb67423c5cb1a4686d8a298633ced07398633455ccb5f5790ed15f6354108d19d226514615a913b1465594130c30cb744c4d8c30ee24c30ce733a44439cab33c36c6199a2ce374668bc91a2842765583f8cf5dcbe8fa65aba0b90b9574a09b60e757c55d7b2de59cae8a9957614575330791532ba59d110538c65089312f28a7389da82399862fa5740faad848c9a8faae83eabebc8898c30e61fd671452be9884984096e2823f8a7284cb27424c514a097d30c2a65097e36c28aa09960bf17d30c6192629c518cd0a12fc6daf2a9ae60a130c142a999e36c65ade28a19d6c4674ed5f4246bb830d3b5f40ba65476986186678619b61da5faa6bcaae1da2a6126be8bc8e763424ced30c66839cc3126678538c332d5f1732464ec30d5f1532821569193b44c15665b061b63348f09d9453066584ed772ac4cc33d7730d9704e83f8fa658c197f2ace7574670be824cd598559d5308993a17d5e45755c15a3b44a926af844d532be302beade17365cb395f197226b7aba618dd0c30888fa5c8810604c5acea995b2ba5599e12f2464ed5b1735144ec5f57955c5e44eabe27657d5d32c8b)
(k 9 16 0x13e28c5dc6595609f2445685649f08726eae97928408f36ca113e4e836c4dc9f1375642992f0db2b2a29420a12b24f93b2ac790a29420793bc9d0bf13e46996618444508a50509863c93e0ac9863c8a33bc13e3c99613e3bc3b8cb274a703c9562fc0c51e4ab0be98a529b62ba234c307d274ed063d535f429d5d09a93e1612758d1655f41b55d18f2f659c63d5322cab09f1164d8ae8408a1050cf5254102ae9423c9461ea2048b0f5045af2505670469ce525610c556c654bc97717944c1027ab16b28b395319f50c45aba0b298d3d58f1792ba738899261163b8f25599e0ee66828652c1eaaeaa62a6b786049315d48c146bbaa6ad9652acc53bc13619e518ce5f9532c2574ef0da1da4f85ca8a08f2ae778ae972888c792a13e0862548f3b4c6aca61413e76a8a09f7d460c6286295626c23c951b4c2aba7a83e95d08f1b4e715d13728a368a299a5085087a850a920f2284478da778c281e55d3d4a492a17d55c1b55d12a888488790791792ba614610b7104f527c1cc27c47aa63065241e5735845fc5cd972beae83984793e27663ca355c12a1cc8f03991e4face4983e454d7d0ad5149789e28a5746d39c9d0b08da31eb289daba31e55c4cd7f2e65bd530e70da0da7a8a157c08f5e4e718d1da574f51452845909b8a493a498498de079274aea6a30259ced0b992655cb28b29da2caaf95d3d42fab384999755c5ccbb9535745e4be8beaba3ca224f824d652c22ca32aabafa514f919c23c5c8591532fa594919971611672e6a996563c1cc604be9722755709d172af9262ca524ae8abace30223d534442f25249d19716f1975cc955742924ea5e51413531ec0a8a28a4e8b791e569421792fa5749d09d5842840da5f5532b5450ad2ac65c8f39c8b30cb5)))
(br 213
(k 9 15 0x2822f25f4a09b61b65b8136a6a8a5f4cb0e719e5a81c57d17d30255cb9046b3a31a2ca479da11e3b57d038aca5f49554c2e5610b90f53b54517d14d5e4b485f54d19cc2824c8d12a3b58d06730a634650ed04a8caa6a8a5489130c16528a27ca106d9424448f30c30ccb33428623cef12a19c4faa62fa3b449aae5841f4a930c1da5c9b616a678be99651815344cc52d45f88999606b2b4444ed0e75f4514a90c2aae14d59c28a67aae5485485f4b530ab3854ade23d53033d8d29a5497d57cb097261826ccf19612a1f4c31572de1bc4f91e5181572a661b1a468a9a9a6c9161460b99165f4c539d6f30a634635772fa3365f48f5bc5cca9926ab87a93529233a5257d57c1f2d88d697d5e455d850a1515671850e70c56159d19d254a4ac210e23c2a6c285e4a1524ef11127ccd18d2c2534222478478de4a8738b722c0930de2544323c9f36426ca494d09355c29c1e49b57c21d670a295a13321c57c2847929c738f62ee55ca9849abe4d8ce30a14539c508f64595261813e549723b4364b70b70932a4519860a30862ee57d6f30ccd36c5f45f4c315744c1fcb79415dc073b82a6840a5e4d5791792de509675145dd6132c9d)
(br 222
(k 9 17 0x62d5d2b2534b90254a130c5c85c99ea986782ba5e52318b54ccf2e42acc09132fc5742ba655735142f2918aea26b79960b918d514514cf59c65cb9aba31a2e45157d55c63c63433d7955c6356754c3b42dc67af22222846049515a438a992f26a7aade619520cf0bcb2e91812a679532845c986b395b1592e61861353d4bc942a98604bcaa691ade14d5a454cb9aca0c33b56f0ed59c3b4b7ab69798e0933b411eab91157426eae96906b5dc1ce2baae25e1265f5570932e6a991630607339c9359c29c55c790ef16e45ade61855cbbaf2574b39310b997922c24cc30a129d450ab11625e538539865056f32c17d3e40d2b49575242ee34aba29250850952618ae8c30629670c35e5971494cc525b35f42a4a732c2225bc60cb78d22de23ca130cdb3342ae5fc39d7318b59c60d7716712a03798d5cc9529c0952e48f27c431772ba99829c6f11eb7859d8b093266a996f22cc3060c8f30c5bd4115b2de5b9b631a564bb9966c80ab5fc675832f2aeaa62a665cbfad21d7674ab13e3163d844d8b2925e4c34ccc189999d0f55e55317d183266a9ad233a222998ceb0aacaee19d54c6585057725e7a94956c28c524ab25e2b25dd231b62bac58bb8b144c33aac94930c524898c2aeea9ade196574c28c30a99162f25a4282a995d614ab0c324cf559c56c2ee5196e0fa4c4c18ae942172b398631632e32d771790a3574ac8933b45dd3314e2b214d2b22eeaeb8265ca30bbaba999863c84cd8307d142a682baa62a658812a99b064f84f8db08330d772b62f230d2f44c2e4539332957331c9d)
(k 9 19 0x5e4b3a6a276498a095d1571bc504cb15d1964f9b62d254d732ae57c6594e27c18b5cca760c7387392616751417460c6757431e59d8d2baa9a66137534af82bec58ceaeaf617913354ce70de27c8b30c5746595f13730cb70b70e72c255854ca285cd532be9aaf213e0fa2842acc51b467424da925445aba15d126a98aeaaec2822c4ab3ab09865a85b84798515329a2c254d8d3e423c6d0a70e6548ac86925e4581cc38865185284a718507360cbb91e4a98605089f11e5c8c2839b065ba8209f09f1bcb916126e62cb757408f24c7330cdb19d2ba634cb36432c13b574a293332cb70731851967783c83b48894e339521b27c9861360d610cc336ccd050b1a2be266bb8a9ab6ae857c4cd7732c56d232a616e32ca995b44c29cc317f2be44c930a989983aaa6bbaba56cb38a9abe50b3a2ba2f661861b86183564bbb2e32a528294ed1866d8618caab2306ae92f2b6116a9a26b9830aac9863062ba565330a2a6a5645656908f59cc314556d7725e15963464cb9af22ee2fe5dcab5742ceacad2a985ecc312617b3425e4c35755f3d45dc25419d59cc35755918d1335dcbcaa68882eea6aba584ad8b9abe2f25dd53524c7)))))))
(br 115
(br 162
(k 8 14 0x5c82e4a9136cb943157505574d4ae95216a30d430a924599135186ba8548c322c16550ced13550450c7c9861355cc8b0c326a2b44daea5d85c95d14a2d45685c95d2a464cab18f50caf1790a9956116bca6a0ed2e4a93043e53511a3c8468b52e42625a9322844d4a50b92b45f4b113a0bcab626ab39691a1574f52a44ec778c7a6630e15a0b92b53311a2745aace366674bf8d9a9631eb98b0aeebca6a609960a51671672ecc33b459c598b98c33bc19c5e47913a15a9a9525c85c82cced2f25b8779861772ce5ccba9721532ced58bb9792ecc34d4c136c2845787493a2b6548c104eccb2a432cc1076ae6574999761772a49b186cb85cca119e1965484cc11a99b3ab98c3ac232e5fcbbaba5d85d4a13045cc1770c25297617660a66196ae8568a10911422746084595a5d98617613a0e645986574af59d350c797d2d25945745757d186b3976176ba818626d8f2ec2ce5dafa54d8750cdd)
(br 169
(k 9 15 0xb35d5852ccc68c690e3023984392610e458bbaba0f206d0ce499772ba5993662831a4d4ab21c4cc558314ab5e577304187614ba8bbb1a574c503898a4582647698a1da6348b18526d8118261815643822d4d1ab61422d8d30c1664e8b4916ca8af95d2d24d821cb33062666195b136bb98a54856dbd332bf9873060a560cb30d59872d4172558a53044e94e3562ac8b0ab14e4d827473022cb555c2d445abe1352d5876ac5f58330cc50990ed2e42f2d58c1041b5664d5b0c5172c18b32a460c398b30973049d023cc112e275ab30cdb14d0a56cc5744e826d872f4574b9182306619b66ca7631a18f5a456d99169634c3b0a60431ac399518d504608ad84eb1a204b55d429c2ac4096ab284584e8349852a45eb3a17a2824e84e94124d8d5e468c6ad9530e5e57d04f98f2fa2ba5998a18636c19c36d7931e4d8c39666c81b2c79732ce56cc50d9126619162fa5e4c11790c12ba3380ce6d9362ac304a7166c3829d8f1ab5cc63d6718f56c5291654b1214e574678c10509872ce29cc16ac304678c688b18261c6ac538459824e975187574c55e4302634ae98a17219d5d4c08c0af22f25ccc0afa62b565aa6a8985dd3526650c30c2749b36559)
(k 9 19 0x3046da76c6af2af8a095f5d45d46293b0d598657cc39523654d06293567c2ed770b98b983faf25db0e65c30e4eb064fd3b5742046d8c29b217a5746da7e0692ba598db05e9b26193a0db4d4c15644ec3d460c17662aee9daba060d7757454a82b38b38b3aee4c489a9604ccb532cf51831774cc31ab295d44cc505dc9d18289a76ad85d8ad0ed305591ad0991772ce56cab8469de57cc10b32d454b1a2b29e834220461abeba93b056d7726a4ed7904eab6a0b1a6282b6a0861aee1a15cc6842d4ed5e432c5b8b9902c2a7604e8a9685792ae5fc4ed734d44ecbba266295957430c504ad8c097713d30d5f2ae5a9590af96aae8315672ae564af1521da6099e1412a43b5572b656415262aba0b39765d4ed15a48830abc8b995b5753b08d5649d13b26a5d44d559304db2e5990c182e4c15dd4b05c8cb2d46086d85a9723057906097261865b0eaf85e4c3ace2be5ca9a0c350d650af9870b957422d5731419965d5d14361c314c385cb2e6ad5f05398650d572a450c57436c3564389714a2ba4098a5c8f222c30e50d5f0c3986332a1aae2d20d2618c2b2a0c361cb95749d2ec2ba60c6a5432e659450d57314af0c3061abea19829d8628b396a18aae852c6acb52ba15eab98a4785a89a8b5574b90ae97331430d6716a18aab93a16632c458b52ae60a2619e15a1366e8bd1725d89989988f30cc15657d05d4ed2e44e8274c330a6c830d993045786587695d2fa628ae9ba5e4bb0b932d730db1732ba629662e62ccae9b21662e6172599da6085f46357b17d57cb9976a18cc91a5a4608b935615d3149d2f22cd7b0caaca1995e58d1ab5f55f0e78bb274ccae62f2bf98660d3b0c313531a5f46ea76c08274658c5664314af0af2ccd5862b0630426a76ab218a1820b7274bb36c3157b1de2ccc35dc34a08b274c38b956cb70b73042d415926cc3045ab65b9b21665c8275793057b44d61)))
(br 119
(br 109
(k 8 13 0x26c23c574a0b323c9ab4ecb90bc9da314c30ed28a28a61b0207930d311734fc17723c5ccb93b428c275730c597a2e4c356413a618b94c41da08f282768992e4930c509f15f23c9d30c30c3b427cc32745753f5cd3b2ec274be9592620a110623c585795bc17755caf96123cbb30c214ab847847a222f4c30acaae5c8bb8a2823c9b634beaa60ab54d650bb5cc1acc34eced3042ec1fc28c2baee2a6674274a356c28cbb1652a6b791e13e2dc5d8d60bd172a98a30a32a64ec8f5e428c55c9f3146ac61c27447b565082344e8c515f2b46908f2245ccab95f284bb050aa62c2ac857ca11492ae478cb5dd6f30ccd)
(k 9 16 0x5641465cce9056465906c995648d77131196af83b4ad8932b24daa6638c30a7286029d612b2c7a861751cc5645647d16aa18a19020e60c6a19daaf93327c2e66cc73027460abea1a7616a3b5772665b81fc182c59871874c4a70a765c31d5b06b11e76a464cc9b19516e2d45655d1da16e1592dced15b2462bcb55dc1da4f8c754ca30418bb8e65b82763e8b9ab25b85c94527d5d26665891823d6f0285755bc2ec51a6ec7aca31a1767a95723c1da2dc9d63458ade0c12f57d2c21ea2745098eaf855c9d182292c38a10bc9da18214e2d2998c2b563cb1635aca814ebab163167691e7a8654629ea2858154c14957cab8218a30c29816ac6905d5ab48ca154c578d608d2caa682f57d1823b55f0ed55cbb0d5abe575970c132e30e304baabe31ea98c2a46b7aee2e6356bb97f0b2a8a1971695ec9d5758b1ab13a2f62ed695f417b1ac6ac5794e2ec9d5842be4e8348bb5f411257ac2398182afafa19f57d6117d65cc58448ca88d3b55723c63c3c88f019c6917a539daa9a7608908966423cc118f19d6649d3d45bccb15e614274ba88f16f18154d332f42f411e65c9d15e38b2a2de5ec31a4eb2a1534cd753325085d99717515e47813a539ea32c578f22ae2f4910a9aea17765c691535145cc5d59d31ca15755930ccd))
(br 116
(k 8 15 0x1522e47d0a695e152a286c85dca195e5c82ad772ed595742a6548c105c976ac9da05daeaac8a595918350cbb95e15218f2ee5495ea2a8215d28289945098af616a4c4aca462269783b57b33ca993612f1b20ed565810275595cd772e4282998c181ec2f4ab5dcbda66ac95e0b54bc2bac18b29975053f18325e504c3ab69198319556ca695919b5757b15d2820b9ab24ea663042755b5dd13149057973565334c4b70a685aaa62a6ad9411535746c8ad95d2ca5ea2615d2826792f2bc13a5e9315dcc509b09b4c55f31c172678ae931276bd97e2ca13a2a53b28a2eeac82a53b57c2749f95b18309d5dd5928a30e0bb5dcad9832753b06caa6594674a695d4ec584a531463c9dabea082f4ab9722ca2ca2ca564b73045dca906656523c54ca91762ba5c89d57d3b3b4db)
(br 118
(br 109
(k 8 12 0xbb594c08a99655f4a697514d054a9213a889661364089b444478b33025ccab972081152235112e629ab298aaf84785698e28c11a568b72ec5dccd0499864d8b386096623c304af93617655c5d5814d4222478b32dcb95645941862a661d8124c3366198b55c5e5494d54504898a11a30c60c55aca60b065ccbe95b2f2514a69572a459454cc52e618a2a6ab866acabcb6635a5dc618bc897302a9826c4891eb2860553179172ae8ca8bbb56be9523322cd531535842ccb963418654dab5f4356598b759454d5b33425c5dd7d0c158418a28230c8708f2358d17d1fc5ccbcaba5c976af84886e8ad2745142f45f8c354c30c9d2a41e41e48d15f187574a908f274b9177161302a98c0aae2f2af8af973564c14d53b)
(k 9 17 0x16e28a2dc7d18a518af8bd136514564ae8ae8932925cd3518159c1c42f67a936af8b71e42dca18ac9452865849d18b1435142223193a4f8bd0acb166381354cccc93e2f559135126a2ace609862fc2dc5dca916116115f31d5926e26aa2862c9b0ac93a5b862c9d2ea9a856ace13aa18c51e4274a29620695144e9826197604e9772ccb702ca5587b5ec28c3c96ebb92f15b48ca99361772cc5dc91b2e57ca90489772dc1467a93e2ee1ea40956628a18b711213e13e2ee55d3713a2ca564c75ec09d2ecbd18eaf85d8bd50c9b0478af8f2304639ea0c757c6911150c1f454c6384191eaf85646750cbd29c1561592765b93abd8348bd57c13aaf97b1824682349d0672ac29cb793323d432cc2444f87931425c338871111ea638a9854d8d2ba7a863b02514a71791775745fd5f2a64d825d5329a574c52a4c312315615261855ca94ecbf3345ec3c859abe16636630ca99362dd750b30f228c44575314608638a998a2e41662ac65c529025a8c731d7b30c558618c7314790ab18e4884085dc9a98e3c94615f26a3c9760628f21362cc8159457c65c81574cd66416622d650bb1162d4b90b954c9bb561661972eeb78a52d49b81c4b50cd136408a1922558408a18c52d44d84d8f2286458a18b718a26c912e4314244b309b30c5b98e13e18a6388128c1724d87928618eaf976ba831c9aaf217954cab0af97756c316c4aa6ba831450c9b2ee558bd594c13d42ac3323c8bd31c0f26394a11a2545988b18e5c850c54c5198e4d82b4c70ab26cc3046a6a5c98218e2ac2ccb705d972af85ea8666ab21522ce16a0f266b1e304634b79ab051902ba8c154caca8607d31c534bb9412a4116549662b655c9b0b519a304aca86cb8638608810c11361826198e5684f84088b2ec598c72e4134b50931363025ccc32a535514cf))
(br 122
(k 9 20 0x276a284998e18e5d85396ec385d4459762bc54c54d351520f6af82a47d1165b98e2de26a2dd4532d5d0bd87d26c2b26383057309d57545063982a9a6a26e15d5ec2b2bd98e4d8645451452a62755905bd5331d5d4d4a10a109b96f5749d2dc31e1ed63cbb96f18e9aab25d4565651371994d45dc60cb797b4d49d04a942264b757463cbb96502ed772de9aab2a2831d3554d8b03e44a9762849d09d1871992b29a8c38e23c85095d5d4c717b17b274a9982af8639871822ba0f22bc63c8b15d274604c15145156f2a615e27454d8718930a38824d45304c74d413e4e9452356715d15d5144eca295f5a45cd6515928aba8b285749d564afb3224633eaf9832cab795350cc318d29a27c54852936634baabe524ae84d88d5642a46249d09d315530a91cc26c628a94dc574ac8ba83393304491a2193a13a458529371cd8b05649d18c18c730c398d1cc5d49d13322ca554c9f0468ae8ce1cc9f08d2543048b0a506729ca92e42cabd86355f12357418565cae93a5d55962c136458951852342ae57c9d2a4b908b0c6a4657c9793a286609595bc9709b0afaa64985d49b294126c2852aae1f2a686154d1b422d5d3141cc5c8a550c5d457c608bbaea4d9435648f0acaa617b5657704daea2f64e838982af84e952639860ae8a1ab2c588f30c5c82a4294c530c49a6e5785982be9f966ae88b09baca5bc5bc5a4a493a31cba8c157c2de304f956462c9b96f18722c57aba6196e09357c594ba89b8b722c2dcaf18218e479862ca5644784796e31d6f09f05d047b0e469865c9761161026145658d27a53422c26caf574b909b08b2dd371430ba9724d84d916a985b8c10619363895f31ccf0a50a548c0b35dc9d2dc6782cc9d12f22cc309313e2dcc732cd9)
(k 8 17 0x5b99530a2f64d8bdb1a4e8bb9822eebab1616eb782749b54c19550c9d584c30ac98618654861af62ca09327445aa6628b089d2dd130ac985062b1ab08c6aa6534c34ec16e8989a97d5145348998a13a5345345349d2fa54826c5093a4f42744795a60829a6293a2dcaf9b2618564b70d92b65942c257d8d4eca68a98b0a766198aa09b60812d45384e81cc4785388f2747157c534274db2a416f29a585772b26c96e0fa11e25c1a47936cc52866199a28a6546199e1962ce13aab84e98926aa9827c5b9b22ec57aee03356155cb493a19aa9a76564c30286b093a0f2a9a765382bc9d8db061c57b020e6ba94219d584ba8b3afa5bc9d30d3516f2dc62cbe975024d614d4be95361d4351467415e15ebe94d5141b29b857a6a01acaf1b2ce8a12dc9d0d95ec4d86c850a8aa1ab2619534ccdd)))))))
(br 138
(br 112
(br 153
(k 9 14 0x565171175bc2b23d95e24c5589f057857ab22faab8ac96e15e4f94615e18b2bcb9a9a2e61a529ab989e94a57ab255aee2fe1262225597e09d2ad6f54c58c564cd0c0aa627cbf18e2dcef1590ad9672ac2a45585789e9caacafa15917e5597f0ab2a459c6655927d451871592ad6f5dc04eacebe85cc7b09f6cd575dc06acaf27d7d59c4d452aeea28b9945565171b317951424d691455f44d4ab5bcc781fce521c21c1ca529565f8c387927d7704f89b61d810be93d394275995641265fac6a999617d14a11a284ab2fc5885596e2cc1662a64597e2fa54cab2d454cd909a9022749b8b38315670c55dd592acaf39c2f2ad9452d212a18b32e4a95e18f5ccc6b32ac84a97755c27450d6319d5142bcabaee1772bc25463b3212a4eab2be84f96908b066b1abc9694442ae58cef2fe32eb7afa1160cd2fa4597e3bc16a4593e0831ce2ac9b8c0b0e5a8cec78ccab2a98c38514bb8791cca914612a334624a958c1722ad8f22c4e85ccb1a8a1772b2c59561625dd7d26e5782bd7731d4d05dc63b3abe95317d09d5e56f0a69ad274c6ab618e0c789d374af5cd594d4c3)
(br 99
(br 195
(k 8 13 0xad9932be6d845c29a56d812ac7309927e24cdb1792c256ca6aeec18a691716529a29a539772ac534db5cc27c6745f5814d4d99775cc5f5650294a732ec5a220bf62c8b2ac2fc7795f11e4983f86715f24c2189d1812ee62c4794e6daa61771bf2de53aa60991795bd530a7594db16e09f95622d614bd1319b1656cc2be5b94d14d5958314513d57c2bd612ca5352f16528a8b88998b54c594a6897aa657c4994e598c186692213e26ac09131f42841bc509b2478399260de2b62b6ab837ae650847a222b64993a09912a19a478e65783161a46cb2e24c5358157cb996f11154c57d5b22cc3)
(k 9 14 0x1565cd532c2b7860ca1332af8302cd93a2bc5cd7718157d5709d15e037aae57c4793a2bc4dc222a99592be4eade6185cd2f3069fb461022d41ca093395571736657d27e3e8578b29532ccbeaa6594ac867aae1526d86da7e13f2cd5f29ccd1352b62deac85dc6dadea98bb85396f54d57173166af93a2b22caad8cc857ca10a167428573274274458fab784d454cbbb0a4eaae2ae334af30d950b9a9655c2b259ade17d54c32eb9965196a582cca557c5cc2cac9aa62a6b795f22d990ac9735bc5654b0a72ee14630d6f54c604b9abe1062de5189308f30d572745bcb09590c99460a528d9b186ab8ac8cdb1618328d7752c5645f5575ccaf0a713a14a1534f499083274cb14b24c52c9b0b096560419ab28b7aae2faa99615dc13a4aab2519ca8b8d689a8cd2966356114525eb3822250a96b28b299d57c5ccb28b9850acacc84e9ca0ce93a9a861867577275115bc2cade98d09d6759354c2be668ce9772747282752f2be5dd730a15955b0b9b2a2e6366a9b3a634c496509d57d570728ccae62de88aa65945cc32cb9888acecc845aca16545caf18b0cb156595771775cce552c13aa98a99ca2262a652aeeab8294599caafafa2ae1522a636c61aae5ecc093a2ae57889829ccf2bebd8af8a99b6ab836d575dce553579))
(br 87
(k 8 14 0x17d2c25645f5630ac94207b2848133455cbf45c61cb989aaf22f2b1b2ea282749907b3068bafa22eb085e5450c9a8a2e6ab95945c5bade2c25bc274598abae68b93b29ccb017952d7314b28ccb2645a95614b2d4584a58498be98ab196673858c4f5610a5a8a55d7d13d2e44f4146668c1a7a166be902b78c594516328d3745c558528b284d8a29668b99a25e45c8d1720cd11aa59432ac29c5cd452aea6af214213502d8f6be83688d594812cc5596a67813abeab217d197564ab04aab2b49635bc62cbc8c78378b72541b4ccac6b282558b2c65cd595145bc3753516f50c58c66cb192a2c6cfab2b08c5a9a29a5145956f0b1a8ab0b0e04aac20a329cc589363c9d0ceb36b78534a904c8a1375350b9b2e1ccc092a0da2a49a93aa28498a28c2afa7385384a926c384997e478cd828d6563d3755cc3)
(k 9 16 0x1b23bca99b25f55f65c2be7785a84a8b5604bf24c63d5b05093a364be8af952b785bc571452a463d5b334c314e0af97d2d416a2759713556c8f152618226c3aa6514ad97e738a28c78bf54c6696f0ef2de1262e4bf394cb0b90a909513d2d4b90b1afa5348f08f334c333c05099a679660bc98736ccd166538408ef177126226598bc97d58ccf2d40ab2cca718527429ca932c1454bc27c3352f5e45651732c55823c9796632ce70615632fa26c3642a6b1ace1452a666a5e08f62d5f5e432cb18b19b2b796616f62cab33c8b52c0bf39cab09d30e5983f85997329c29c33565654db4fc6b419e4585f986a9943143584186458db2f2ad82f24597d54c17d6148b594acb7a32a19e156116bc99a3362f219ac7ae661aa619aad865ac214e15661ab2cc830cb914d2a64793b18d1795f47917908f3342fcb993730dbd55c26a55c2e6a98beaae5089330c6693a1352faa982fc6bd770992ad535e45dd5b2b219e19e534ceaf2ab8ac8a989d11e13a5caae8b8bc9175ece500b2b32be96a678459b209795322c1a4a7199444cf3342742ac679ca658538cd36d790b30595991cabb8bba8a19a4d99e2ee274a29968ba961532225f4cf16e13a25e50c4ed973342fe5bd530cb5dd7d5e419a978b50b52fda309796f68c2ca9797719754d3717725e68d7304a9b25bcbc8cb08f2f24997e0cd1743e8cb9522344eb2a6182dc6293a0952d46d8c51de2dc4dcc30bc9ca5fafa2e628a9b8ce9451dea58bea8666a2eb18ca8db4fca3))))
(br 119
(br 102
(k 9 15 0xafa8652cc78b2aae0a359429cdb186b792f0afa96be817463c8128c61ccb0a318e618539b6a982dcc785bafa51a2e0c7b0e47986b2863d8b2faa68d98b731e5342d461afa97818c594b71172f432a5a99e16e4dcc32ed5f08b99e65c65851986a985f45195759429a5198654cdb58c2ae5cc812c615e55cb1b1e28658c58c3cd872dc28c678579862d261d631e6c7aca0b1a2e22e6098714eb29b604585dac640aca97858c6189763c52c619b6a98b98d6ac655c162b1850aa65cc810cb15e5ccab836c8f2e6a98ab95365ca902059d665655f5450bb0a319e29650cbd2ae518cf0bd19e5da2ebe85d86587909f2bd7d2d43cc27cbb08f14306358cbb02c59713e5195e8b9020af2d4b70a70678a72c65bd1728c13ab18ab94629cbb36c58c9b8524b0b0e5cc2f6b2a6e11e30e3b8c58c28eeab8bd36c55cc38ab97abe8a496e5d8b78b1afa5784e85b95e63986bb863c9f09f09f2bcf316e0cf0bd36d9529c4cc8b0b7aae2eec78bbb0217752c52cbfac65bccb85e8db62c2e58559414e6d89f196b98678cb54d170c7047982ab8cb060b0a224af0830a2b025f86149d1995157306931caf94211e274bd30d59)
(k 9 14 0x2664bccb16e1766785f4c10be9768b9b61d226e3e8b901cd5339d3302caad9b633ca330455c658e7182458af8af8db08f3157d1772be2ae67a6e25e5f5611730db4dc24d5f2e4bb30c1ce534c32bc394182176b185d9466d8cb0bb146728558ab99657a2e0e731463a662c27397d55d7304eaaecf8678b09ceb18cf9565d82f5632ae0e95ccc128c998584e71565bcaf04aa9a2745e98e61ab2099aa616f19355d171866d9820fa0bc972469821565a99e2965bc25ea5836ab2be8b7aae57c186be8c69962f2608a354c2966d93a62854c7d15f2b29e89d31c2a69e8c70b71564e9ca2a62de4cc1425398e7283055318e18e618a98bcafab18b933c2de8b8a71866d97a98826c5c89e88b30cbc89a95a6781865095a26a5648d13a658c095914b176bb987061aee54d790ad594db0db0e71964e8b55f4055aee3ccb526654cc718f1872b25f4608ab91624cc70b1afa5dc2b56529a564bb16f2bcc3056ac61352b5871822a4db3a545))
(br 116
(k 9 19 0x4eca296e09896313b55d7d39cc517613b314bf08996e5f41445b95e2ca4d4ab03ea6a57c931311350c526a3ea262be4e962638ab83e9b205c94d1f4cf0a699e528ad2bc60855cc544c13e13e7992f1652dd1314d14525e9a95e16e4d95f31c17267ac62ae2ed3b044d7d1446296abc827cc705953b2ec2ed5b2dc6281a49f2c217f56cc74d429a5d92e50c2ed5f09a92f2eca99430c757c8b063a9a4dc639492dc468c7a86b280b72ed655156109f14563c2845b98ead829263a62af85084f8ccabe5dab219e31ca35ec584a189daca5785ed6517350c3646394354c514514af2b628aa4a6a57c2dc608c71b2acade09dabe5d8a915f1ba31e678515532be5349d9b2458cd83988f4d4116b098a2a49b95e26a63828a6ea6a26c5488d3043043158f15e15e9a85f89d93e2bca914d25c15e5942c2c7a6a5354503e93e5c93715f23cbb0be9974d4af98ec3aae17715256862afa1491f44f4a90bb0bb2a4ad0d92359509518a2e6a18a29525782fa5a9160b717e14a2dc49a5e4b9b217e518af97626e694cb9432bc2be6084797628cdb0bf25e28a57952d18608b50a698a50caf06096e6d8978af097534be95215b63c65d5f0c795f3656f22c25ea2897a6e2e447823cb957cbb61d6330c57c13a63a922bc59463cc355c28c57a7609736c518be8a69726785f8cf1571b2534be8a925c364a30d92d44dc3148f2bcc358c2ac23cb78cf28c254c30b2ac65bc738cf1572be5ec2dc55d355bcc30b352cc102e65585597d65ccf52cab85856330c65c61ade57865c9a9462dc5985dcaf2ac55c9b17b26a6198eaca2e1ba314564b715306f364534af0a10bba8a5ccb795e3655911e61863c5588f564bb0c329a5649a97e15963c5f822d5926a578ac93551430c5f93554ce70bb8ad96ea695305bcc315ebba6a1562ee2dcaf13530c3025b9355bd5931d33)
(br 121
(k 8 14 0x4584bd4b1314ccc109995754c52c5e8a955ca58a5957564af1593057d195584c519d1872f42a455cb798a2de5c898abe5384d428cc516e18a3f8be9524e8d698728a468bd304db0618b56542e4a2af2678a98b0a26132a293313b1561674d45ba8a0e716eb39432ac50c62aee13e4e96f565332bc2b2af9450bd5bc5bca2a6613a31418abba662ee55c55a860b75158709aab2514a1ade579866e833cb79162bc09d27c57ab29997916a668638518c730c5bcb095e0af204b516f0b717731ec58a698e2eaa98baade9984cc2bd572be186b793f2f45bc6199acaab22ae05cb422dd6558427eb298e2b65956f2ee0bcb2e36d6f31ea9817ab7b2aaca260c786f2bc32e4f8b2854af2afaa6ab93f4ec0c7a8667aae286b78b704ccc31ad14a658b35ec638b761c50cc1025565095565431432a4af514d9)
(br 115
(k 9 15 0xb558c26a6295916355cbb11e17e1b61975fcafac64baa617d2ecab15708b859a666282f49a85cd7d315332ac2fa55c55d9531a62ac2ac95e1632d445845b0e16a67c19754cbe8b55fc584bea5eb192e1532fa2d4970bf061cbc97ea998a45863cbd047b1e5a8bf0a997d314c129d5714b30e08f2f49baae584af17d0c10c518f17d314c12ad5929a99a262e659ca5858d2f010e3698932e2f4af2ad3318262ab257d7d0a599e1791ab33257d7d2ae3560de39ac66296a33a6346145697d31436d5f30463c2ee4395632d3354d310534c515909b54caf8af36425ea99372a4364c103155313a4b97d2d5630ac91630419e458bd0c512e6c89a9822be19e45952a98afa6e26a2a4af0b503683991657833d632a4c505295260afaab8bb82f49aaae0bd2bd595f455d370d954c2bcac85f4af58cbb8a99b2304468b723d330af18a2ae678ada5e2b255831e57c9d58c58d4d2b2be82bd59584bb30c5f44cc23d9d1790ab034956bc88f2b58d2fa16161c5a9791864ea6a0a511322c5da6a2fa548529562cc22c67986bd8b70409421165382954d0a70a52cc7d27a0a6986bdb1a548a68524a5152204acaf62bc9b0c394d58c15ea6a665b9b20a918660826d7b15930c5b9762662a4af0bb04face998c3859d594ccaf0bb14222c22caf30d3537545)
(k 9 13 0x1775bc5785dcc4aae9d8a5a5e27617a5342955945c26c992e42bc0af31ebbab2998bd9355bcab1171594d56111114a1312fc44c529521594ccc796f2ad89021c55ade4eca32ae5653554c584578bcac615b262b785c859caf2ad594ccb70ab2fe14e2bcacaee1724c4558bb9595ed1714d0bb96f4cd592dc1495bc9789b2ac16f2ac79c9361c61cb7af2a9845d5916e5789788bab22dcab9729a8294b70b72cc24c2ccb726d5f31c14a1fd8709b26a26a5e4c744c2dc5181a49d2f22f47f2e44fc5d9130ab94a17a2a452a6226a89af21852f45694d13b61cb90b98c75e4598a99772b25954333450c44cb92fa146a9a7631e57ccd55c262564a35bc2be4d93531c57c50d592769fb2a538b789b0afaae4c47f17616e51ab2146a197215f286ac94a1721722dca3136b185d85faae9d8ab84789718e0b92ed6357c31ca18fe66a2e6d8594cd0bd18e32e50ccd098aae4daa615f1366384d4a1ade262ab95928c52c638a315309b31d1319abc8af29c5f42ad8b2ae58cb78c7055a9615928d7b08f0c7aca5595950c26ca994311e5ed63334564ab8abaa631d3145ccf))))))
(br 114
(br 99
(br 133
(br 102
(k 8 15 0x14a8b90258cc38af27e55c999024d8970cf15e458578bb97a1c43c84e8a304093a1e4ab32c1564095a16e25cb91f41c457c659361461535945f4a997755c9b2f4588998b29575dc2e699ac615e4595a1461da4b8518fa5caf20528f22a6708529622eeafaf253858c9993616326c398779da1de9990a10a5c82ac9d12e26c7d15917a08533cafaae53816c919362acaf62c57457ccb2ca2bc2dc5892e598ab9531532cabe8678af294af82bcab16333c33a678ab5641c48997a09615e40868481081564be99e173564b29563eaba062d6f5156519d1875156308104bade2bd130cf28c2c62994aab85bcbe9732c6408b79b6ae85f4811622ac136bf855ade52aa6051ade9b8c592e15eb98b783fae654cab56460cb98528b11b6b1abe8b857cacafa30a5e4a50a536ca715708114abe845858cb12042bca5156a68c297d14a2ad530b794a2ad594cca1)
(br 137
(br 188
(k 7 11 0x2de5cd530dace9420dac494a17229424cb538458aae142172bfaca0af55c2c454ca15bd4902bcb78c389745d7d17f595570ab865ade2feb18fe23c67aa60cf26c478b7942ad97a1451f41f4e1081093384b51451bd0ab6847d16a678c10285a11f4990ce8ab68420438b7a19e5082ca50b5226c692f55d1331770a55fc0a114e378932c4af55d4d)
(k 9 16 0xb2aba30255c61cd1aca9e8b295d2c6a48ca97730ead8bb97d097afab195d6445645bd572b61735144f4b2ab617f2dedeab2508bd9335345dc4e8b28b7aae478c297aae8bb96f2b61a1574ab8c0ab232a56456430ecb95b6855d5bc5cc56581514a11f5c116f2c622eab823d6f2a655c3024c96561c2de2aebf97316561c11c65af68b8de16561c61d731532b2b791617a274568b1870aca9e96a5085256f16f17f58c2acb7ab250a660b9afaac8a2aca54c2fab9aae18954cacafe2a62eeaba7a0b296f2a6d1afa2facaa923eb5e16a3042944bce10af3045894e0a520454ca72f413f2049b1c24e85288505f2042482ad932fa2de9986f1a42acb10a522cad0bbaba15d67d570c1aba9f88b95d58c9984b86f5bc8f0a50ac94a6585595a2ba6789308b2f4be82f8a993508bae65dd5905f654c494a0be124bd26405b2f4529366c80beafe3796f32ca508f2d44bca73847d14d13d5645a85654d4cc2ac685450b538434aba1b60d25884cc3f8d226c2ba349c25593a0a5514514810528811328bab214a0fe29447a2e0db514991a4ad08115d1652042ae8bafa3497a28a54ca48e29351c1564c48ac95637a5eade4fc4dccf28ad0aba28a4d581040893684918c9ab2b28b996f2ca1531ccbbac614aacafa3e942ce861c5353f16327e979262bc24c8f047a66518ae8bd25e4fc5796512655ca71652b22f41762faae2bc4795a09355c36c2ad450af61d6516330ea98be89e97f2de8b8b7a66ac8c097b2662f6b2a9a17a0de5582ac7d14e678aca7e24c674b795723c28c2de5ccab1bc4c95eae942c58b295327e16f08b54d8726417d5bd532d4284348990cf18b0e199e50ade3789316f16564c9f956ae82ad594ccb3))
(br 112
(br 197
(k 8 12 0x5c8b1ac637aaeaf8ab95f3bc16355d5f23c30e7788f14d352afb02172172778a75cc55cafa7e49814a53a9a37e6a4b913a5748514d15d2cc2cc8f05b26cd904e8b51322ee479362465c89f88f2e6538498274752fa37966578594b52ae4cc4cc2cc214ab11e24c6f0932d55d0b30ab936be8ae9463425f4ab15d27e57c931c332e5f59d1f40de0de204af4cc5944ccb295f5e458cb9a82368a7534574ab97d14e519022cc10ab99812ac6d8b19264e8ac8a9aca57c2bd63049a2e61c99aae2f658d814f4a1)
(k 9 16 0x32ca55f49e815eb98b9b0aae94d15730a594b9afa508ab8cbafa16f704d7aca4782bab297b4fc2feaeade2deb9867d7357cb30558a564cad8cfae657c2fa528af55c2ad6f1172fa2ae5cd5d266386b7942ce8535790ce9da6cc2846cd8753457cb7afa39823c598a15f42be55d7d67423c598a14f46bc768af9a75e54d67c4f411eabafa142ac8bca9a57864c5f52355c9b9831595fc4dc55aa657c9f856d9d13f2cc2cd5f0d4a9abc89e8b2afa50b0e4db022ca2e61734bcb35ec9985cd592cac98c3ab60a1126c3aa62a62fabc84785395e5197355c32c2b2ae97d2844784e8cf9da142be966b7a8a2de2bd874dcc38fa23c4dd831425f4ae8ed68d6f2ae2de1dec3aa651855829d9d1791f45f46d855ab2508768a723ca364cb982d4a12f21361363e88f142be86b4ab57523061ca12bac1850a4654cc98c9ae607d2d430e5bc7d2941022688b94a50b3a1536743c8a6b0232652832d535bd7911e398b495d02ac52942ac95e2ba14aabaf233a5245f5795bd330ae9b316f54cb98e630e54ca305955f3b4508b295f61caeaf62e60a5564af4cc2faa9899ab22acb9b2659aee1962fa2949b08f2e4c281df295575f47d0b5574604be8c39334f45cd5d0b9aba2be36af250855c9b0b53b45c828d3d157292528658499721265aafa3e8d19610b5524c28b297d5e48f14d30a08f2d4bcafa39a52455d791f461c99a7a50b5e1da1bc32c26c49afa3e85295e15f294950af0de4e84796211e0ee2faaf82c8cfafa4989195e4d96a14d15d274af27a1f423cb513d294a167563))
(k 9 15 0xbe8d397d5944cd3d0efaae2fa5ccad2ca30a5cc54cafaca2ae57d7d2f461cbe8b2abe1de5fc5f55f55c57d733b5790c2815f2957d55cb28fa2ca1bc8f13d2fa2faa6942ee85e4ca9232eeab84f5575942854d076acaa0b4ad782beb28b2a9a29ac08caaae0af926ab8bd302be8be8b2a7a50461d4d285a51c317d57c70d8115f594535236242ec29aaf8ef24d7362c1364e96f2fa3e87f0a09460be2829f96e4a8518d25084cc812b419eae98224c274568a12642de4fca0851a6622ca11325582e6509631468b807d28c59aee1669b8be8a155c6f17319655856ade998b9a825282948f16e08f1428b814252a2e3e85ba66be865d63266a68999654f4116132658998a323c2dc4caca2ae23caf97324daf1652be06f24c70c5291eab97362c32c5bc9f895594b33b4b95642e62e6a985baca5dcef18b2c22cab9a5e2e62e69788f58c126478d7ac6ab864d573025942fa598a15cd6f15714115a67467476ab235ea98524ed0ed35a56854c9995aceaee19652428d575f56f16f4bc5bc674979962de5088f58c2a6282b796655c504a32c66794a0cb2babb8ae8b2af62f6cf86bc55aee99899b0e518ae83785295a23c574a128c284285332ad6f0cf55c65c142528991cd7315724c1cc518398284b728c5f4bc94ac3839ae607d2e49358c5ec33d6f0995ccb32bc2fa33c9b89baeec99332a612eb1832649ab628457849aa655c2ca5b8af58d8726d45))))
(br 112
(br 137
(k 9 15 0xcd8bcaa656c5bd592c22ee5642b27faa62c5850adb0a978ad8c38b7b0216f605852d2a9b5a1855e40ae329425258514223c599322de1fc8b93304caa65292a29655ca996a0bf142458b28a99492ae5093258853853ade1024a84c8fe2de558aebb88f0459425882856f2c62eea995711e3493a091aee65957292196b78ae2de558ff19ea98559531fe33d6512629219e524a117754cab8d23eafa15614a2c450a2e1172c5651174cc2c4bb8a59872dea981f4a1594a73343125a4ff0cf1fe5ec36d5715722c3fd335e54d12f2a62c62ee5bd5b1614bc3fc6daca34e12651aa62ca58432eb7aa655ca761c3265ed77051851996b7aa617d1773fd650935a454c509650a15f56f52c07569462c932fc28d7f0db5bd5745c5dca683fd77565334f41421b65c8ea142678508b924c33cb51322ac66826cff0a736c2d4cf15619eb98284db0b7aee5585c9fe16a2accf59445048cb31f41666c92a12355cb905c8a720422e1f4812841bc5399e1722142e47d1424983e932b285f84c8a33fc61c6f09b1462de4ca460952e44e89b36c284cf5dc0fa16f524b2aee5089916f274ab15c2541364e84e92a558678ff1632ce142b7a465989188bae61b6b284c9fe17d594932e469055ade0ae2642fc930a117e558cf28c6a5590cf312146c386bd5965d630bf1bf5bc67ae60db5bd5754d5d)
(br 136
(k 9 14 0x55933099afa4a815615d7d099afa2a6c2966369320992cc4989b0cb867867aeea59532cc2a636956be96a1662a63c8952cc5596a12a4088519916f594a98c495356449aa62a6459650d211655b160572dd7728454c2544789b3b4995745285985f8a70b39322ceae9332cc951532662a6ae82ac3f8a99264c8bca66369422f218154c205776745e5852954d08116f2ac14640a2e15699854d17133534a502dec2aa65294e0ab534b290a66860c53997604998bb98b2a629d691331532ee328afb9a1331359d5e41e454c26d7714ece87106ccbd8f2358999664a85e46b2ce3284cc690b554ca10691591ec8f5f42aebbb2a2ae52461d5329a2ee2965dd67026b3aaf8b395f535794d43162cc50af21b2bb8d08bbb125e42accc98954dcd0bbb4265ca482ad53284b38a49532cc95095133306598a10ff069624306b1aa6e185e4c1aee316a99636b4336624a997715f1fe54d8b2cc5dca98a9b8650b2e2be54cbb96f23d9d5749d)
(k 9 16 0xa989a2ee4e9722dc2fc9b1811420835dd7926410650850a665784e8a129c1ec5f4b09592f2c18bb9794cc5cd532942fc4d87d0cea6eb284e81f4a717eceae619eab833c5b15e4783e88f58c1fe4d49d67476aee594312abafa2aeae858d971fea9af22ae5641da5caca54d3105bca99feb28c08c097759455cbca8a32ea9afa1774dc4eab21973344eac611e2645dcc18de30654ccf57428aae9592dca128c5ccab86f1630a0ac65958705fac6b985faa655ca30beb0255cc3abe498bb841820ccb28d6f08f2d258430253abe5bc23c50acaa58498a355c624a08508a55dcb296f5cc23c4d8594ed2fa2745183d94a49833cb7aee2baa0866aca50ac66d8684605891815dc54d854f416f6055319d58c6055f0a1166a49575f458c55d7d3162c660c62d5f2b6c0a9a19b19d2fac493a17d2ae56c7b294294b989d54c60456caf93a2ce1895ecc3abe528a9aaea6861d532b659cab89d1572a6be9420abafa3699d0478d24e9620a52eebe97308f1855dd5715b2a6c08e68c0a9ace932bc8b98bb8bbaf2a48b38ab09329255cb11722a625eb196f16f5dd3d32ac08c08c08ceabec397b2ce181675631973025e5731812c6aba9a1462fc4d8b78b1abe32e1575e56f5dccb15f2e659cab9260991532945ecb157d495f4ed0cb30a2dea996917955c5dc66ab22a657c33aafad29e854ca1163142c5828d7955c284a9ae616f23caf1772be5bc5bd7932d7d45c136be85f54b24cad855849a9656d3d057c9d67457cb1a7a5a4142bb9535f5491672c657859ae62f22f2beaae5a8b79ad2b60518a15bc67d5b5dcbd83e8a112a2d5630e19964186f0d25992a26cd90693345a8348adaee386a994226b3a0a993a56d771e457d491490af5dc8f1535cc5bc5784796f5dd5757523)))
(br 154
(k 9 14 0x1732e4156cb8cea9655cb784d8b72e5170a0a2e266a694a09d2f25e95d04bcbb2f4a98fa2a6ca8b3891abe584ad94d29432e1425d97aac858af261ca10ca942a985d95359cb085dca132aac8afa9ac08bc8142adaee5e5870c3aee1875dd790a530e58abea485f44c9790ba966528b38b3605531535346045d8534be84c8d2c3966af95d444ff052caf0af5bd9d302146aba8a1332f2b38509752c25e55b29a1cd17f5f4d496161c6543e9815e55319515b04e9422f55322eb7866d670ce97aad97708b1775f45eaa62cea6af219b59ca48b78539662de458b3ae65f5490a5444c085eae6bcaa61792f417aa99776746fd7356d870b7ab6156156ac94d5dc565174cc7f0a10cdb3a33a4c8bd1a40d25e9115dc2f48885e9115bd53036d6f54c5dcab0932ee2dea98d22a667ae6ae99d2c54d2fab38a5aee54c8b86b45cd7d07d11727456d77675795bc162d697d17aa98a9ac24595b5f4692f44797a5dc54ca11f413aa99ba1baad8b326587052b3a2f42b6978fa5a8b99770b7ae6a98c995b2f60cd956349775bc28abc99717a5bd536755d15d2b22b61322b255ade7f817eb996f2ac524ff5dc2eead94d2c53311c5dc5dc3487f87faee33a574692f4bf8cf56c2b6c382f4c094961cd3af230ecb83fd875dd5326d13)
(br 119
(k 8 14 0x24cb18ab2a613633a538950d65184e941132564ca9420abaee4d9592ca54ca6a6205089928cb19fe24caf024c8f32e4d8b789328c2644985eaf23b58105bab6b985187d13632e4d97a2de65ca359430eb28b2ac6498a69420ad1f45e4a15242d4458508a32645e437ec3a965bcab1952c654caf926c09fe09358caf16909b57c5dc24d8758c2eeb18b1b0e326126c3aa6b2876ade0bd5dcaf835ec3aa6b282e55f535794c423d5948c2dc5e86789713a2ee4d8b13b4cd)
(br 91
(k 8 17 0x306162af92322e4bc4cc76aee16f14653430665d4d16f2beae8b7ab691ac65c8274604b98b32e5891170b1a2e57aca1ba26658c7d15a23c9f8b950428c558b95dc5fc6793f2be4d8c4977175504a50b915d172bb85caca2661dabb8bdaca3c99aac85940f235a225681cc9e94d294ac87d2840e64c86791610661d332cc57c5993f26c0e62be4d9762b29f9262de2de59cadb2660c505332ac5042755909796f3124b99705b0b924d8719720d632ee1329f94603dab62ec56d81594594b30bb2c55f25e5dc6042cd5d59d7b06c98157c2c54914d5940fac48654b559407d594c4936398b295622c59493162adb0e3021c4bc8ac966b785e80fa509762cc990a345cbc85d8609665255d58d233fc30abb93d08bab2b2876a7e16558c9192f0cd1daafa920ed18745d5f0ed59c5ec60c2c5653b56317f4cd4d4c40a128d7b16f4cc2bc65cd958d45)
(br 77
(k 9 19 0xab83b4a697d6045e45d99755c24c45cbd09336d6558c2e44087b0a10f611758d5329458c418674a99021ed232f4cd15b2a614e45d830c08f2302504a11532825292622e126d1820565126bc9412ec126b285dd491421425f4bd14b24cb2a46c385dc992cc2cd3f3fc05ea7a918b30db22eb1aee1872f26054d54c2c65e848c49b2ac38c198127e6daca0a52ca458595793062ca2f5632ee7699e9885dc26452849b16afac617e17a5e56316516355c8f0bd09d17ab19428b88b85099e57858d1705aa4652855c7503a972498a694a594ed08b9b616557d532f42849f95615a29414d58c55d5345ca133d310519332f4678ab0bd15630633cad983346af97f24cc38ed1532cabca962cac98a99592ee9989a1812843e9321592caa595b2be2be296564ae8bcab69193214b1a4cf0ad8beabe4c9265d8c1a7e061d4930291abe33a5e55b294ff0ac8ad97a302559fe156678ab8509b62fe5585f94a22e4c8c385e8ac932a59fe1329f845ca133c571231592b67f8db19e2c626652d592ba55d171a42963fd870ff56c61d7f0bd1b69f9575942fa2622cc5d4ce85eacabc9fe2b6bfb0e17eb18bb97f33c17a294bf55d5344d890bc8ed165574ac95766c3b55f30614a336ac8a684cab22b2aea2215b19e30ec1a262cc76aca7f8678f62ac16a312bc8ab9792fc5715b0fe5e8509322ac5785dd5b0d93022f55f2b21762f46755b57452c5e45e4a156c55aca7f8988bd0acabe55d5d062cbd57c4c5573b4cf48c2d228a44ccf52cae95918157c19e2f58958c66c48ccf55c185316ac93144428aae8cb8a553460d5f2c258d9d14b2c657cc1b0224658c89aaebb8568a595748c52d8317f58c3fc246a595744c989632b25e8af9322ad6545d7b)
(k 8 12 0xdb12622e32c32ed78a124c2bad793d1d26d82f476aca57424cb997636d575f57958c2f2564a5162598768539b61da498bd0bcac627a534bb15336ca5093123166528fa29a126768db1cd310ed0b114a1726da2e29c0f62c56322c2f4cb1230a133cb33340bd284748661eca6b022c4142bb97a142142c4a921632c459cbd595230a107d58c58cc0972498a705956324c33d491792c4524525792941a41e4bc94a2fa58a2259828250ac654cdb3fc049b025089915a7f8a716315a29ccb0ed069050b024c84fccd17d604b13fc182c09265984f47686799a598668a736d310a49112cc66859a6213d4c4cb29471)))))))
(br 103
(br 93
(k 9 16 0x21650858d6f45c5bc24650ca145cab083156585411412ae9b8b290b091a6e2ae478ab1631594dc478ab22c2ad775742c6918bb8b793758ca31560af2ac63c2fabca96bb96350d1709b09b11a478ab3b4cd16f15b58cb08ce94b2fa56d7906252316f42c4d57717d2ee4dc91af63eaba2c2033565534b19615ed3702850b0a14dd595bc5ec9b88f26aa582954b0c7942858a92ad1744c22eac81daaca865cca5b162ae2c68b8ab15f5e4594439dab7a621631952fa9a885aca898be94a2f255cb19162dea08ed0b7a6a05b9b257aee2ae4d9135745e455cb789aa964dcaf10b28c4d8595791795f41b33326754b5e57705595e15e26d5763d4302bd3726a3d858458a162a42ad355bc302a697d2caa5a261de2bc5659711a4dcbb89b962508e7073aee568ab9370a139c9b057a86a58bd97e40850c8594a14215a528fa1422fccd1570e731e859362b8b795723d6345d45089a6e59caf857b061165747696629259caf95d2b20a1136af9676242ba1169b95f73c57c9b594116ad962918af856d652be5a84685797b594c483e95f5dd5d08d152768508509651625b8a91373bc1ec594ef14d2a4bf45d630be94211a56829a5f59f48c8b1653b42b45a4a926a3bc4d826c41af21263bcc2ac6564b0b3e0ad5ec468508af4d56745d4b1591594d4ae9790a905596a9a95d44c45c5257929621ca318f60c5f4ae8c49de65d6315b189296bc9592ba91817d48ca15e476854abaaf82a49a95f574b35bc222594ad0ad1261422b4b715d2a4285892beb18b3504ff)
(br 87
(br 127
(k 8 15 0x44c22ea695d48c59417732e3189b32ec7aca8b9560b563cb3a46246bc85e4ab574574b350c09b45cbc891abab2848d172baa69614dc50c64c8314108a5e4ab0d7a6a898b31590b32caa1a46b78a189b851906146a294345c48cb29775e41ba519890e95dd5d0a916a286b28b2af25dcb30b326e146418935056309191626c5a459c336cf9bf26d13143063106bb8bc96f234ab0c193612a26ce117711a2ee4daf62ca58c2ee4d8a15e54328d17028a3da2624ca1a2e538519435054b)
(k 9 17 0xae8ae8234b52cc5748b941284e116306f2c25745cd6f06f55d0b51406f42d6f29614545ca68a2b2a246aeaf68982de51a2e10b28458cd9574a5891aaeac829289885969565931430b9a165a55922c21622e9aa26116b994351464cb50b10e90fa34822d5d15d50c2bab2935514a085cd1728222d592841452b2859424a842d1710b5748928c142519730c9a8a17359d5945c142709172629184c4a28bbab22ee2caa2831234afaacb1e8ba862622caa289ba9abc8b55ec2843342f650850a6a50d59051af626c5e535286a2a2e2d45154152cab02b463d1751444d952ee2ca5f491977575371172bab0959020ca2a2e28abc95630689ace18f62c16545cab5645f428d615dc63d4550c284c788b17b2e6584a31361775e43a4c7ac259c5041bd456bc91bbe1735158b11308bb2e16a32e8b9c22babd9469bac61352d4bb85eca32b22ca50c5f426ccd5dcab16559cbe8b2af262d131592cac98b2a8632eb1a8a136b0a2e2260e128caca6e2b250d6129c5154152c564ca8bc9631791795cc8b1962f24d893143216518bca6ea2851b161622fa3169e94a2f45a95d19ab0aae05cd0b564a296345c4f4be96a1635dc9aaf25041792ba29ce150c50c85ac62c6a2b5a11632ca58558acae642c8309aa8a5dc988156aea1645cb9ab25185190b10b63d6310b14114ebba86cb852d652b211a142a297d2f20d95655d42c548675590b5142ae94b4d5135bc81))
(br 81
(br 183
(k 9 15 0xa98cbaf23b42ee50cbd8bb91165d5d1da29c142558508aca6e2ad770a1216b1a2e6682a698af22162b255c5e5535dc65d6326a8b8a29da504a510b10b51453ab2aea6e5e4a08ed28ac58888ae9412845e4a08ed1115758b14132cab13710229c2041bd4513528aae942438859590bdac25e59b17e1594dc85b0635e205530ed28aa18ab5dc15ca188590219d27a508508a2a2e3b4515412b4598cb1775759758c1171855058f18f5e4ae9425242d4d90349652eec7a222a6b495d2c254d492c257485b06bb89197767c67c4b0a5b122ba918cea1650d63037a1648d8b6ac45c5f57917757448ced316ab91e70850cbd2ba2ba6c8aeaca2a62cc52d653b454d8f14319754c1816ad5331e5095d14b365790749b20fa4c4bd16528465c70ccbb3ab189194b6ac2a65eaf20a151420d5963d170b2a82564ae887050daf20ca5ac62fa57579444ff0ff020d5365ce13122cabd8a9a6a1452fa102658d91352f553145594b085eab65a84dc285532c62a4a28c7ab2cb8a9963296c483055915928454cc78cb17abea1628a584acaf62b29aa2e18954cbe8284c48bd54cb5050afa39a5f4bd4d45f43849a97d0d96255329d79088aee312a98cb98919b1892fc66d9726e2ad773845dc19d70ca15646252342c33a3e91119d35665846ae69a8ac9232ca42c2045f5375dd7b57513)
(br 165
(k 8 15 0x2ac7f9772ae226514222568c0945284ff03895a284e111a2ae5147f9773b454c559451892ee514beafe4dc5dd9f15355c7d5e415355d7922c2a62ca54d775e4a71591fe0ab28acb83894d1ab5e57719c65d6317717d1852c25e42857d58ce11792c665d4517b30a2a6b99610dfb3a3045594514ebca261c262477af2bb8bbb0a2eec189b9795ec5ed613fc5dca987fb061de62460d9758c9b6dc18517b5e4ff5a45a5452e62fab08b0ac6cf8cd85f56167c23c5e5455dd5745c1115dcff2b251541)
(k 9 16 0x54c5e4ff0b522e22e5053705888345c769413fd970b542c3fd430a99532ee37a16694a1902042dab5dc45b5e246d391e04da2e91b2e1ab1bc2ca565230b35dc41b2e7f8574a9b4e50464d7907fa8256430a6b4ca9fea98a9a46cb87f91116e3bc514778a52d40f6cb8b5385771590b5384a0b4a9b8fe070afa6657711710b54d8f32e123183694e10bcaa619ac1b2e9b825e479c2b081062ee63c6f42c8f51456445d4517931ea98234bb9c2126a288b99a778b295d28217a63d1705f4e114abb98f1bd0b1372c2d29022ca31ea09770fa2ca386ce85bb1e33a2dd772f2c4820c2855345c45c54ca948c3b45bb06106c7b2e2822fec486bda55dc5dd791b91662c59738432e8b8b534e234c4856a822c42fd773bcff6dc63cb09452822c25148b18f2ee504ff04194317e7f850a8a8bb3e0ad42c1975f4d79422ee106bea8670850d172942fa50cbcac62a61dabeaee62c70a16ae9792842c445cad056942708d215a3e88708b0695f4a551450c65d534c4811952ba33a539454dc4dc28a7788ba161f4ae8ed20428a50a862ba5e476b2e6685e416d1717e4d82855d02495a7685f4a295a8b8a71632ee2c68b95d02e95abc95218f58c2a685aee246cf8ce9451dac596a06f2b4235952c4e1063cc5af25dd534c4286ae9791da2868b99a47aae18f286205770a12c248c9b9360a119155d1717717d574bc9831b91b28b9574dc2ee4bc812b2b08ac8bb850a2e35eaba8a4dc57045d4d6b42c58f3123062fe8b98f59448cf18fe35e1ab4dc7f5dc11691b3e7fac6bd8ab)))
(k 7 13 0x2fa4f4a6a1614d5e4a197b2fa4d855a962c60bf296548b520455c2c65aa162cc8f0a2af25bcab384366ab98b32e52c3faf24d85e49b58c2c6294815bca287695698829c5eca12ac595450ab2f2598588a514e28a5085093717d23c28460aba91aae6682c59f22e33e246b38bcade558933fc8b))))
(br 109
(br 93
(k 9 15 0x2f20a2a6a47817a5348f5e50b10e16f4d4a28fe898142b7817aad94d2858715a9a8be97732aaf9fe26a50c1fd0b2e42be7f8872ee58cac9450ad29a5ca8207f26a21c2863f972514991fe3355d1451451673162b2bbaae07f16514539d4311e11eaba16b182caaf8fe9d97207f2e5310b3334ed05699a28458ca18a12e42ce9d9672e44a8a12fa5855710b58c2fab193119aaf8898b1a162e44c489b120b958d5f5bc7f02faa2ade1772855742c9a89a90b1571fc50d450a926a8985494315709d2855f58cb90b92de2aeafa622de262ab9451724383f8b18b1b1ea18b73348f163262131226c48364d397d2ba5c94558ca909d9572e4a2a6a5f83f94b06447f2856330617e1fca0819c5a58723c58cb790e0d22e47f624a9049abe52c60d67057c7f2845cade9a9fe8b8285770ac8be5c94515f4c457c9fa762ba2de9a866abe2ccff16f21657ca50ab90621618d73166438a690b09fa1621647aae16f5153544ca7)
(k 9 17 0x17a17a19abcad214e6c86c9827f853a625143b453829d5f33414a3354351415f29c608bf3564d8af99a2953b06ad6f6242f48f17e89aae2a6bf98f1172fc9b0d95bc22e4da621da5285e9693fc5e41265f8508fe22e5e9fe14145ca5055d533b43b56f4c55f0b297a2b45989b14aa18af85949b1652cced3345845bd3107f334a296e0cd226b786f0c117a47876abe85ac64b861c59417253aee2f21c26256560d17132504ff2fe10b08b99a0bca2e1bca11d25c89a9892a69d8c4a623f8284988fe53afe2622161bc1028589b2c2246cf9da14542ca72e42a69897a1c26691eab842c498668106c797a31eab972768c18a0a161da608de478c182e46f01dd732465ca2e3f81d2c39721721412e4a11bd0b5fc5e422e608b962431e49a867fac614b1772dcb91fe14e1791fccb11e2cc2ccb70bbaba2b4b29720fe2b25757927a6157708752cb914e2ba5984e8590b9142bb96ec49c22ca5743845c9da264a0a8637a57410e5c8b313a2dc569c21792854508b97a142c09fe0ad384a28ff295350b31570e15044c84795a2f423c658a1aae769721da0a63b45f0bd23c4c94a0bb9433b47f3350b5bca31132761fe4ecb286756144c33458450cff08597a2b4b95946253b0ff1731fd5f654a7089aca57c15666ab219a9d826cc10cd2cc50cc497a7f81fc5397e70860c5bc7f2c27089b2e55d16119f5641465cb160379465cac64c455ca69653349d9da1720d93858b0a35649d8ff5053f))
(br 119
(br 112
(k 8 15 0x871620ff5947b2845948d0c291aaca2e2dca309b04089ba2e575451591975f4aea66508ac94e8595e1561534cc2668bac635656c54c91ade2c6abb86514a69532b6508b1953594b78a9a22d68508b79571ed810ed2ac54c45d5711711a594a086f5fcc79873fc1fcc3aa61425cac6499461565753f2fc1425bd4b04ea2e22c4c84bc859720fe21d531f458c9302463eadebb9565185649d156514af05659d5f458c5bd592a650a661872ae4996f2669882e4ab96328a458b1977054cb948c8722e24c2de58cad0be8fa5ca1621667c27448c7f5dcab28c24645ca0ade1fc2650b1565788584daa658d335e4cb)
(k 9 15 0x3f95e2662661632048b2c42762bc8b08b4cc2bc9f8c3a8a4d96e1622dca742c08108b0fa5c95e1024296e05bac68584687b2865745f557081302a9865c7b564564b745cbd01428b8b71fe29a9195e45845c5b916998ed0b71fe53962518b293b1572860c6b197716357c26ced1653fc9d9621632bc9d96e13613b14e2c8b29772b23e8b98f2102a196e10257c50d170beac6998ed2c50b15d028d4b58c58d5717d50d1708929c9997a5d8ab9532e615717652c39d332e5590439232de42ca312ebf8b72e56317f1732e53b0b1a8a2fa574ab2bc564a985ba8a2ac1772dd452bd9d0a30b92a625cbd16e4cc48d5d028ced1764084e8812dd9d33445c76854cbd16e0bd48cbe92e39c4c89190e2fa498b71f4b915eb1854c5c97f1530bd20c49aae4b8498be96158cbb1635ec57a761362e42e4e714b2ac568334bb1632e42a454c4397273825cb18e72e44e8b524c2bc28d4b2ac7d1872c65bcbb8594b18fa5796ea2af22a65ec54cb189996ea28ab05d9264cc52cab16e1855f42aec2aba2ba7047d5644ccbd276133534be8bd1322ba918b758cb909d9595f433a55ade16f2ac998519332c65cd0b514af05da2e4cccd2844f41fc4995754c54d451534cc558af97716e29691832ac097aa98bb9532ad6f4c4cb))
(br 115
(k 9 14 0xa695b2a6574b3a664fc5742babba9a2f2ad85088b56418717963d532c245aae8985a84dcaf1532d454c8b4ccb30a2a5e1c24c55f09d8de1592fa898fe113274a291632e2f23f810270a265f845abea9aae15f52c4d95f2264db2e42d5315f15f54c5e57d2e442d6112f5149758c5845ecb92ae1420a107d5e4b95f4b0ac60b197b57c2847f2ce5cab2216a29312ec15917d384ab17d1594d4b901cdcf26abbaa631e2f638577514bf4cccb0459332ae152598a58b326c1591c2ab824d536248b2fc2a4142468ab9450bd26e2e5653064d84dab2bd95e8982c22ccaf2f45345e97209b083284af1592c69f96e85842c2348593d2042845f91abb8a1a96a295e15d1f4ff0bc9fe58cac8b1a8a4d84d84d97a4f426d5d17e2cd6115d0a515d2a4a18ba07f24c7d1594f4b92ecd91452662c203d9525f8bd8fea284d4bda8a26ab08bda6e579760bb5149984cd671675643e8305592845cd3b2bc5ec5645ba667f9561534ecb185782ecaf17e8bab25149b0ab0498ab2bd67099956508ae93709aa665597a15728a52d872ba4cccb17e898bd9452763fc5f49d97a28a28a5f45f5772c258c17d284574892ac30561089275592bcbb50cdd)
(br 101
(br 162
(k 9 14 0x2942c252a5e07f24c9d852a5e5482bd7b2a619d21c13243946b7821d5363c187584585955bc2ed674bd350ae85dd3359caf0548de0bf3b48d2ba56446857b1e998579521592bca32ac584ac96708d2eeb7815ebeace565332957b017eab94e5185ecbf1795dd330998cba9643843916b785f4ac8a5326b3865d652ba2cabc9590ae97d2b299ace5095e7082debbab25e410eb797757464c5dac252c28d5705da2617e99ace09d59c33ab08bc94217707b1cd3313ab394a0fa1675dd3318f2de65ca12acaf4d5170d995e2ec4cd6f2dc66c44cab11317945c5e56325d7333a294294731465594226a598575352a6bc852ac2438cd9330e110621c0fa509931ad4ccab1fc5daee10e44c5289717d58cbb8568990a13845dcb297207521ca528c6f07f12e11a294bb2dc644b996917d575774cc07d4ed871420a128c575335dd7b1d716e35e709422dc2d4c394a039b5e528b75e57758c30e508c39735e429a1bc9903e8de52b5eab8b08872ee558558de33a5644d5791492f2be94a10e5b8fa2ca342a08ae941322ac9351590e62aca52856f037ade06f30e3996f5dcb32bc14a4b8179204e114a2dca10b70bb23427a378b79572c63194a3e8519332ac2c25296657b1e1612cabd830eb097614aceac619d322b18595635cca1028d612e62ec50850ac6ceade30e2de2f62ed875ccb34bd0b)
(br 183
(k 9 16 0x31217a3f82b45eaf22f2bea1615f364b701f421cb33b4b9051a160ce91acb8604a142caf2ac374ce85797d42c6f44cd9d234a50ce8aeace284af02eecb95657a665bab20af1974ccae8a50873b50b13315e5b82ac54d1742c538439573b442c2a6859569988593314b45d7b17b2665baee2ee2dc564872962e648d5757c1da5e50b085af2af885a662dd633342848584bca712f2463fb3e14b0b92965652322c1892e5232a606f2e50b15d07d3b4ab28c42d3321c14b21c858ab4cc52c1bc1724ca463f8bf19b21654c5c876856d792e52329629654cb321c2ca48c7f0a994b48d7915d2822fca12aca35dc296d685594b65c59cb296127a09d45d576042ad592bc2161bca98bf0b917e5752312332e42c8728c574bc9412bc5dca9a66b19c22ca13d57cbd15f294624528a991761455d952ca708708c4aee558b1862533564b718130a2eeb2af69882ad2325e0a5624574c497a14b65cab54c05eaf217260499156a982751756454c6c4ac97aae94633a52c6545e81f4a32ad53195574b514b1592ad334d410e2647f2fa5589911a378be89d11ace97d4cd5917d5a42fabcac6146565652c20bd33a5a855af2a485099d2ca142ca8ceaf2ab825c7f08719a1f42f94626a55870d9d5655d42c5643369a88d2168b885b06216bb92f5ec1463792f30e25e11abc97e15a15a2746925e4389995610e1791593124d55d48c978aea1613a2eeae86f2aca31774cc7f38513)
(k 9 18 0x12f09daf6296504aeab259caf059cbf5645dd3105290b2ee2ee1bab98b98fa1c2b3b2eac95e9981c2b3a96594312a593b1754bcb294158c3344cd3d1673b5590918c4a76b19335742942d54b08596ab1858c409763fabe0ed564bc8614e11794ecafaba1c257d65216ab9722164d416720452899564af0b197926c30eaf8bcac65282e65baf61792dd632bc624bc850a1614a5e57755d3b0b717711725ebd9522aeaf850a166689985095e1332bc690af166858a5abe708a58bfaee216af92f15d2c6cf98719130aab942059a66ac8c8aaec78a5a5e17355cb194b57c25c5cc7f15e4bc7d74c56456533163266ae8b1abe0bd6244d47d2ca0fe25c57a160fabbaaed78c389995f5342168996313b07f2be8596518930a509360bd1c23f8d297e09958cb9abebbaae2ca2fe8997752d7909995e2665ecbf25e1c2af84d52325e57cbb8fe2665bace5c810b565732ba2b2a595e1832bd671690cba9a15ea5aee09aae689aba2e615ec7863d9d07f10b2bca1166bb967565332ad7d09d876ab22ce4bd135ec1fc5cd5f0519c214635ebda7642cafaf217e4ed6755c25ebd966055cac93b42ca516e2ac7d052aaebc967089af214a22e5e4aea762ac7d0a52ccacaf657870a9617f28217d6bcc38fa15ec7a164bd6358432e2ee0b509965d2321ca305757965c3b452a1637afe1ab25d2f1ab3065f87683f9261724c4b48cd16a5e85d4b530e6542d5792955f0538b283e8e167448c7682b523385792623fafe13129c58c9890eaf83d8c0829c8b08b24d1314ac49352be5f84d849abe2263f8ac85e99d44d9726a13b57d0b25d5705e51325c538c088713125d5f0a72c64c52f52c19a312294bf5dc1bc5fac605297ec4a620e12fd8f4cd53)))
(k 9 15 0x37eae9170b3abac188994e08b48c2ba274c797962454c575112929a8a4af65182f4469462d42755d1772a64d57944c1427087095e59ade0898c79c2acade364e115e6c9c2888af57415d2bd4d2aca0855a8a5bc44cb78aeb120e144c47ad24d5490479461c289889956acaee1c22b25dc5357944d5b028c529c2c493554d330a98a32f4588a5045d832663b4234a494a518b35ec0d2aca504c4a2e5196e29a56448cd78a09330b5674a118f0a14cc31e49b120c4b3a5751760cb78c6142624b707b0378371adab0a160d7b28c3b43796f15e126459332cce12beb1826d4d1412f229c9eabe2be29c534a12344ecb785745154d2357b09e942af85ec44aba53415e23d5d23448d5f26c991771771794ec28d652b2538b2abe2ba61c575231235dc5742ee57a66ac844891847b123eaca2460fab2abe4d97a056d8722c5a89902baa4b0e56d2315d4fc7d2664d89f8e920c16f45d3d05ed17234a0933534a113715d61caf94e5b82ee998831e44cc1e48513311e1f4812b412e13b5e429a8baca2c62b2998a68af45d852840b2458ed2fc5e43b4bf29232828517224594ae8fa112284a75ec8d0a114e21c2f45091a0a11fc5394a1da45cb10a72dd5f334bb)))))))
(br 108
(br 159
(k 9 16 0x654b08b7844cf34dc444598e71025caca176af8b0a760af15f2caca9e628c594bb3fc3161b639d59654095565953fc9d83367f8708b9957624db6551329c39a584bd1bac099559436cf529a11131e2c297a262c25b8e72d436c584af9651af316a698e13a5a9c21729d80b75955b2c25a94d2be7f836ce125e39c142b29613fca6870abe3163fd3b29d870a19fe34e3fc85ac631256cb39631372c6c496e2ecff0b736c60c31cff3841b6bf96f42d13059cff19acf8176739fe5bd950e71feb18b18ff38412e7a8e1070926638ff62d5f060cff67c2e47fac60c19ea58d0b1fec5a9a2be0b1983254518b78fe709b634e5bc578b7b06798c48a316526caf85785bc9baca5b9e61462e457ca736c5d9fe0de2be66cc8ade4dc4dcf3062ca32c65b8b313724c28cc593e3cc5bcc58d48d4b1661495384c742c0fa5c8c9a6e73ab22ce32e57c1e6578bb0f32dd673fcb98624db62cb0a76ae87986d859cad9e62b65b86349d36cc744cb185c85ba2617244cc72de2deca98b18b4ec33aad9673fc36d6362459c9b96f15e2ec59c2e456d5902995e2d2ad9fe5bcf32c662cb70b38ad95d18d2ba6289b97a898a69fe7989b0ff31658c574b98ae89360c2755b0bab065756331a8996e63b2e1e65642e5630ff3169dabe09d31c2ce63aba2cc574b70c68ad983574c736ce115f26e09736c5d8bf16631a6153b5847081466d8bb4dcf517f17f584aeab215d60cafb161765842dcb09b6b1816e7ab16384564af5bc56c614a695d384674aeab20c59856757518b5340a1314a30932bc2bc898b798362cb70b731659aba7a8644baa9a62c7085099d0f562d5d58cc742d41)
(br 177
(br 115
(k 8 15 0x628cbaa62ba65cc30a9b1e478cb88f514ae9661865489b0b32dc30c17ac78b72cc8f2e412617a5c96609d27a548bd2b661a5e2a630d5f08b1b630cff0c50ad97e4585f8cf30d5706286da262be8592e14a678bf1363f81723065e59f23c25d2f19e598db52c5142ccb91860b72b221670a8a159514c317254cbf06eb1e61cbb8c317e7fa662f26acae8315172ea575830bd15961433ed0aba858bda7a22631e5b8c30bb95931e998932fc63c9b08116e574ac91e1416b4458a919f5750b5146b4c2859aba4f42a40fa59abaa29720c514a18a889860a96242b26e96e15d504c19593149309305ea82c195d26c504a29652b21595dd5d27a59a6e1973128985f8c318f3a4509167f95e11a3749e8b90204af4ec5caba03e88d2a42a46283e8feae86a4a94f4b969c63c2a4409590dd2957b2862b2152a68bcaba17ec7a16a28678574b91fc4445295918a2dcaf0c52f62dd2f0b957d3707d3fcbb)
(br 112
(br 99
(k 9 14 0x19d1ad584bc95916521657c5945e4b29428b8aca661426199a06f5fc7f8bf1ad0d6932c498107d594a4b0e13a2e441833c57b2e604a115f23cc30a55054d07f8cf54c14a5084097e23c54cac8ac9b64e84e8ff19d19ab7aee8b8d69322eea682ee5793a33cb788f08314266986c28cb86c4b31b432a5098b0d694930a379664e87d18759c2548f0c08d2b5a13ac296561c284604a530aca9321812b2bb8c32a699a7a183674bc848c9d172af8de1727f8cf04aa462e4bf142c481bca342c26c1363595e3163163e972246b385b9231af24667891ade16e2f234ecea46af96614616659c9508b334bf19d16f2b659cbca462dc5dc6745bc5748c48d530af42c4d285ad0c51bd2cc4dd8521626e33ab995f2ce618c18af8a31ec6190b68457cd09260f660c6196e2ca62420cc32a6888ff65c306ac8db09b1261265c84dd170de48cb333c3129185c9b61468585999eb78658499652e4ff0919665e412651881314204498859165097e2ee5ba260cf56460c931861776950b18b2b2af835e4eb3a13aaf8a6a92594db15f15e5b85e55f2ce61d1123d5d)
(k 9 16 0x8f30c11ea69722fc2fcaf9960b3145334264a09961b65c8b51fc2ca614b328205999a3faf267a961260c64a8bc9872bac18c1af65bc2e4509836dcd39972ae63c4458716f4dc8f063063234a693d08f334bf30c0de598ae98a0de30c312b78cd45c8f1872de1fcb715d3fcdb07d10b0c4ade918888bba46a98378814bc1523e8a13fc7f05142deae9025091a334bf32c17e30a50a2e0ae2ca4096a30c2d422c48d792825f85a99a30c8d024640b2a5aa7a5345bc564b29533129b84d8c1ac24084083fa6e2de5149bb2ebbaba1960b25f80dc66a2e2d4a13fc17e4a82fc951172a48d1661663e84a95d2d422d3d29a16a32e8b88b1866691e6794618618645c3024aab22dca997e1467fa661161423182de5849b885b2eae859a2e2ba5a9021427f84a88d2e4cf0b92dc2545749e8cd4dc32806f62cb79371c4951370a362ca285326e4a8b78d63794220c0f6c59452de5993a17e25e9b8acade478c0859b5a5745748f27ab0986065d5d264a5ace29252d79282296594ae8a5a7ab78ae9722922babca8a1665e4619411235756132caf))
(br 122
(k 9 15 0x4694d28208d08d1fc9511e4c818a57d232164f4a510b51426553054c0faaeb124c95257cff32c12327a4082142c9161231f4b795e7f848c9eade5c8d79671655e459cbca8257459a8a6596e04ea822b2c18a0a5e282bb96e54c5945d54129a062caf1bd4d0a6b5aa094a18b5fd5d42cc714519a0a1946408102ca88b6748d048ca32053d2d43121376249b48c2deaca162ca42d8310b1455cc9baee136a985a8c7166afaba1ba574204af18e0b7575890af29a3165bcafaba18e5285097285a82678bc94d0cb18a4e8428a30b790b31442caf98e085ade4e95f2dc624628c5a165bc4794637847976ae85095d14a16f574c5062aba2cc6d14d18a28a5d91a05196e378c72754136c1724bc97b1657c9d32e57d6f1bc1bcaea6e16e25462c509527f87f8c56e465c5c9364b82f254a5e16e7f82dcff65c1ba5758918ab79461466785b87f952314534aeb165bcaf0b715212a2a45b9fe12a4d8c509b2e4bb0af9422babc88f0a12740de578c72be13a978cf0c712a5748f62c1596749d09d3342be4784b88f564918af9230c75649d5756f016e978cf12f2be47b16a697234e5dc5bcaf1ad63c12e31a5e2b21bc6399e2ee6b4a695d23d4542cc3)
(br 124
(k 7 12 0x9eade2c2669020c49ba4f51319aa9816916f5648d67466a16a288b88b8ae050a8a468a68b345c810812d4cf05ed17334504910a2a824d8af2fc44c5289e94d28a4c8cd36c2849e8dd06e97710b5849d10b13aa285ba6e57807d0c64eafe518ca84eade42c970a6b161cc9b95e3781369e95326e4babe19d42c2758913757c5358b16128cb78b0b2a4e9372a6c081b632aac93a858c65f85645733cc3)
(k 9 16 0x2643061f45095e0af4cd8b1463164b98615d28ccf19618e0c7282cb946282574bd9965482eaa08ce8cb574a90ae8aeb3a5494614a61b1215e09d1f45749931c146a48d396f31e359160a31f4a90b29465e825d5d26628c2745298632ea08b22ba0d2aca146bbaba3e9416bc2bc1f4a30a0946638c391630d8b1411595745e8ae94131c614294c730d670a914915263851b0a5096e0b709d284c357c32e4b8ae99e15f22c5496ea181a45baf60fa1652ee5b8a92f4bb12f1a51baa093d0bfa2e4bd4d02e5653fc5058309d5dd5d1131262820a32e48112f1fe3e96e1463fc3e9520b745c7f97725e5785b9365e813a598932e55f31c2dcaf94a1a15942b2b9a1654caf854a6e2950b5147f8b92ec1525759721650ca305096e638858c789bb0642cb728657a820af1728591610b32e2e430a5c9165e828ab29531f55d5e422c5185ec4dcaf28c8d16107d31c5c89b8639465796e1fe2e5430b90832bd0b45ccf08d0b92f42e54d05b94a2865c88d1432a4d98234b93141065ca160a125c24c2a4b916e63abe8b9b616a18e22c7d08b29a4f4a5052820cff65c8b2341f42ba6754127a12e246678af535972a43fc33c5493d0a95352307f8c64686154d14d2a44d94a0a33fc4b8bb25e2bc6396e15d3fc5fab2bd9ad3226544d85eb46374ba85caba4b85085e93629a574a916e6385e8b71525dabe17e2bc6748f08f1baba85848f6142fc57aba172a698a0973fcb0a8608b12e0bf2a54d30a0fa2f5ad2e4ae84b8bf05faee282ba95d5842baa0ade2deaf91e0a91592554d5150b30ce9)))))
(br 195
(br 127
(br 112
(k 7 13 0x91815d1f4cb0cb2e56f16e08d1796256f2c25342f2b7aba5f9461851612ce578b38c09131fc5bcaf2a453996172172519b6a58534a34cc24c24d1305094e24ccb0a126c2e4538a10a732c29c3e93326c9d059d2332c4995e09b1ac4e8b795329a5942746f1f45094613231a528a99464e8a51361962c87d12a2e4538bc942918508a324c614c68c6ace5a4b08c4ab60bf54d5d15d2b654d6509d5051322cc7)
(k 9 15 0x1fcf326628c56cc30539e62cabc8cb0a7594f316730cb4a9a2cea2961033513594ce94d2d2a495e2b618d59d4d28a5a42b64f9b1594535491ce5d8658cd98648c276cb9e62265389db062ed5d05e9d237ebc8bb0e75a4b095b2ee13b2f25dd5d0c72baa9b1207453b2965e95e1162f4499761862f4bd98e0ca97abd8a998ecbaca07d050aca1425e55b27c234a494d09f132ae94b22c1f42b6b294b2f4e92ec14e2ed7b2bc54c3a55b31d2326c2942852359cbb1ce5dc17630d672eea294b14d524176918738739452ee5da9aad844cca99b13b60cbb95e17727c6197627673aba24644d792ea654ce848d814f55b1baba89eace654ce98d0bd33abcaa61535d5490a483398e1794ecaf0af59d1311e39c0fa7a8bda76276b3976ae85d932294619831e6b39532d22ce31d5d535890c186354d2ec63ace524b786196f29a60c1e639d7b4ed5d0738918fe23cbb19624663ab605b31c16ccb1462de45aa6cb95215d18156d6509d50456d4d15d60c2f22d8c35dc2f44f43d55d29ab397713b2821d291ab65d93308b0cb1862465048b59c4f4e9282ad8ada9a5a4ae82852309311689ace5d93312325e5056f65c1a95bcbb937276ae82ed6753409f3d4bb01f4f52ec8b08991663ab6c4823440aca048d672ed3b1ad30ac59770e71852ed6553414eb2a92584176b3889889976136918f31469daba2261d29184f9864cc5946552322c32a5dd2331d5b5ecb70294c0926658db02dc7360c498284991d20b53a46587a9425b82dca929d232ec0618a696522c9b142919764b854c7f0cb48c24c3f85094e22cf309d14e19cc30db19622c4c84a8459426185094e3885c859c8b32c5096e0ad986458b71422949b31d5f))
(br 112
(br 99
(k 9 15 0x9184a8369422dcb3a9a2165284bc9509530c528c096714a91a7a047a2e4099a1322dc1f43f99615e23c9309311e618b7a1657c1fd5325e4081463aa466189796f2be5b88988f24ca106d8fe2cc1aca30c329c48c5b88126c4f8af8a124c524c295d23c511170a736c2ee2cd232dc4d84c97324c4f84f8af1368582952f16e2bc4988f09922e4f9462d84782ba57b0625e918db0c5142859461615dcae85b9235bc505671773066cd5f2cc2ceae8c093718129c911776145747d11e618c498318b534af9263793a2c22c259d45185246ab84f850b1a16628c538c33343354554c16652461ade55cb09674f442c2855724660cbb85f891942a99675340a32046d99a30c4453d0d99023eaca1832cc62d2314d35a1a95350b54c0dea69260e623cc30d68b318635a91b16c68ce8c5b1a65462d8170c2cd7b57c594c18932ee54c62d5f08f06f2ee898a336c5dc6b489aa630d1118b16f226bb95f48d5d19c574b7844ca5aca2ca42d6f45c27c4784f95d2fd53061aca59c5bd5314e2ca85a5e1572bc4cc5188594a4f8858af24c5b8c325ea682a69eade2d2584a4a5e2a6ae857a9a9184985bd2f48c35aa68a6aa6c0847854d4d604c357c8b)
(k 8 15 0x2ba9b84eb2e15d1bd452c2050a16a2996166738575111452ee65832d5d48c28a65a1627a1bcb081fd7715e65d2322e2ba28a57a160fa0fa27491574c6891b2e13a859432542548d0950de4448f09d02ca2225e3791e4598618635a11e4eaee07f5dc8594351411e4e8cd6045dd8b36ca35bc48c2a66d82e4cb15d3149f09dafe5388b91e2465794639c63c29d7f09b9451972550b09d29c4dc932c257818c4d8cd286c794d15e57c8f30c24c24c8898627a8b8444c32bc6d97e023d8f27caf98629c5c8a98a295329a6197e1ce578c78c0abe514cb22d5705c88b96611e2cc4d93a3347f13e18a3341fc9d29c2463f8458c085bd2344c7f54c27cb79722bc4f489ac215ea29960af2cce752c1812fd53059c9f54d450cb1ad2746693d5a42f2618a298b5a42bce753533))
(br 137
(k 8 15 0x3ccc191713b39cbf8bc95d54c1bd6f1531862ecb3a5e27a4dc56ca4ade1ba2de9eaa60a554c59cc715352c2fea993755d8d091aae5dcbf2fe52c6397754cba96904797231d5b26c5dc5fd53063a46b7abac482bd650a0aceb08bba921832bcbfaba18ead856d414ccb717714b63c798db4dc0f322cbd31d652ea2eeb48c594b59c5956f0c711e2fc5dd6f56c3562fc8b32e1962de23cc317e51865a960d99165e82f46f65cc754c594bb89d9412eec58bfaa60c76256f574c516f06dade31e2ec8d1735754516f2ba5dd610cb0a51e663aa616f17e63ab63165fc2bc15ed0bde75c39db35944dd890a354cbb98f55d0b0515bf1860af42d7f09b95e5b8514af1b32e4e7594c1839d450d0aca2dc1e6668dd5a414aa2aae5241bf62cf31bf39d5d2bd3b2ee0d9aca9bb1e05d8f308139d652c215e176b2acea2a5e31e55c28a5793339c888b72fc4bc2bcae8bd12f15e618979e6b297731d7b)
(k 9 15 0x28cc30cb2bc5f8619762661435bcc32dc23c2cc518b795e23cb508f30c30cc717529a999e60a330c539b63162bed6981176294639ba1ce1972947385285f9ce618db2a40c32ed672dc136738738bbad256ca99521662bc5292a16f2b6b29536b439c2cd6f5742bcc685489517e2ae57a9a0c32ecb78af574e90534a130c5d89b133176598bf07d2ae5945a54d2bcf942c31e0408c32bd7739d1750d451690f30c365d5d2ca0b739c575ad32e29545052893116618a31b619730c6d8e717ea9842cf32bc0c595e15ebc9e635e3e4cb1ce85a8aab87382e6738f953424c5b8db574668dd514216a2b1623cbb4ec30c1fc1fca1ade1952eea993e15b30cae96e518ad8c0aae4b82ccc59e62be264db52c2ae2bac495b2ca4f97734e0b95dc5bade5d89b8bb976296b795e08128a5789314a15e4ccaf8af62ca2891adecb8a29572be1725154d60457cab94a6185bc2cc8131e24d4514a146a99960ad94128c146a2acab796e28a2de5045bcc302fadeae9466d82bd3715751451428ac78db4dd650db5bc3355f09f13724c514db574bb05fc30a3795eaba9a5bc5e55b04a96f30d6508b13ea9862d5315b28a62d4d50470430c504a567430d7912619a5058b57c36c1bc6d98609a1165d93e2fe17662cc19775bcb7574c742cf5))))
(br 186
(br 153
(k 8 13 0xce866a16c797f0639ea62aa62fe3fd4b10b5bc186a28c72a6625670658e717e31d7716e2eec4ab62a6ae85fc7aaba0a90b76755d2867f96f05ba26b3862cf554c0dd59ca9216a2a821fe2e65dd0b0af3147f8c519631c39cbf704810e709b0cdb1ebb98618ab79f213e14a2164f89b8c7b0a5b9e62de136619f266813e31dc13143fcb70b793a54cf92866e873aa65ccb795b22c33a4e9f22e60ff65d6f2b65b839d3731e5dc5b8bb9fec282dcff0f34dc316675772f6c793650cbd0ff26e54c65c65cc533a33e8585796ebb8cb90b16e0c342d9d5bc1774dd970f5352c58cdb0a10b5dcb799b674314a1b5e33e5bd733055d56431463862d5d1f21776cd855645dcf50548d26ccff0a917742d450c556d4d)
(k 9 17 0x16e42c8b8d083cd97216bbaba2fec18bbac29b8595131ea65ca28a0af2b38978c1b121415fc5fa16a9845ab625e4dc44d171235740aeb3e25d3727c4dccf25e618bb95922e575610bca9a334ae8ac9ce5c81423a5a35342ce4f8e9574574e709195f3a4bd3fc1025952f1795344dd490ff1652eea2ace1fe2465353757448c48cff50c2f4ae98f564af15f28a25e7a83745cc529ea97854ace19556d772b21fe294acabe618bb95f2b25388985b9ea17759cff17757cacaba1d28b98ebd86584b8a911e618a099e1653fc30d593161e648d772dc2b6564a493a0a93cc6d87a96eae86298b2f4504574c5375892f5655142d55b0db32aa9979145504205590b517930caca4616e30cac89baee336899235742caa283e4c35658b42c28c798c30c5a8a31a22e66ab252433cbb8cd9e6ae8a497a858ae9520a51171865759717722e5eab26283e43e59718b2f4b9ab225ea4b125795f0ac9232dc3fd410ae952bb85e8b715d3747ab1215d5943d4acb12504c505caba07f29c528a916e1ba509fe5dc1427f99a3d55f141159574bc8ac94162c50413a4798613a684c583058b5655d3d50b31c246282578db3d428c61aee2ba2bcff50c504b29590c319556d230b71bac48ac8db2822b66195d3143fc7045e95d1f2acabe19a56418aacaba2f50b0f528aa1976b787384bd8b2de0c08e72f4d6abe62c549430af967535893fc18d6255344ca2af215f3fc62c5dd8917f315131ea515410bd06399e19eb7a2629a50d450a199e6682f5430cb374ff031cdb3fd5f45d4b))
(br 96
(br 153
(k 7 13 0x15327a57463c2ba85aeea284786e92a1360de9363297a186bba1631c5b88593e2fc2d25b9fe4e84e85dcff5ec629bac28a18a187faf61372350b3a427c2de18ebba16619ea2ce16f30c578b91fecb9e62ee33ed38c308d2bc6245dcaf4dca98ff39d5d16f1a916f316c898518ebd8738f318ec48618af11ea189b4f559)
(k 9 16 0x1ad0e723513045a2614e4eca50f326cbd16f29654c17aa58c757cff06d3d417a7f8f55942e455d3b04daa6584bd0ff11a3d49913ac294502f56f54c9d8b78b798952caba2630a5c93b1eabc87fac2c683fcbd5943d53d179514b517b1770e95ed5b19717f0e90e96356f5ec63ab254c564bdabe176a1857c6f0e92864f8a295e23d570c72865145148d1770bd4ec50d532ca1eaafaae2ae614a19532be5156f5e4c307f9ba31ca98bb93b2b2ab8564c552c4dcb78c715f0e95ecc309d15e7c8a990b55c31d7b10b17ab7ab252d1315304511a255592e426e172b7ab20c328d5318ebb8a184eaf662c5c9534ec2eca595f1852dca19fec6846839c8d2bc26e579ba15355d3b1592e40cb3757b2967faca1612f631c2dd6f30c564a195e2e53d08589d0c350c5b9f22f66ea8a8b8ac9890b28ff2eeb396e42c18a235591fe18633c1364f9fe7a830d652ee11aac8ff51459cb28b3a7628645923196246798bb59cff0b3a8abb8cb833cb91feb38d78ff5dd8b03fcbb9321ce5dda14ecc1ac22469b95e13e26c2cc48c9f06b30cb72161eaaf98ebd8a98a19fe2163fc61aee074a26bd83ccb765c70d5f18a0e930c44cc70f32bd0b176ac82bd0b51457c30d2304e84b98e11e67a163155915f3fc3cc5d8c32642ec858459862b225cc72dcf55bc4442bd230b9684a986d95f05eda12e46857758436c8f0db54d3b09d9b611e618af98e2de44c578b793718ecb9e61e613aa189b11a5c8618bfa6e73ab21a532216f6450b5642deac8db66c2ceacb421a50e76857b4eca9839da15dd450cb0bb30c48cbb8658c757da105789f11e26caf9862de6584c97621623c4f9531e663ab22461422e55933cf555d5d))
(br 87
(br 183
(k 9 15 0xb29e645cc525e2ba2ba54aee1fe0f972c6758f336ac8e4a821373e5452ee4bcb7061aca2ba9182dc999950c3274f92baac8978bc95d1592ae61a467a848d5d0b7504575592967fb122cacd9fe1fe565171173365cd5930d8f05dab2605831652c25252f0619962ed770ab9f22ba33c564c33d5231572962ca3fcc1aba31ea285bab229297891aee798c49770f31ea52d6529256448c7a8ca8998c32dd594f42926e8679f23cc5ba8a2c22dca5b5af085b8b2aae5246543367f8b731eb2977515ab5ec2ba888cbab21bc30c30c5088345c284b731c284ff1730a70c7102509466780956255d28c13a4f4c36052309998a2b2b98b993359c5758304194b514a11863021855e54b2ba5652332c13a2d452a7a5e4b094b09e94a14a678bb8b2a9666865ab22ca294ac86d27a48cc70c18de17365d59246aea2e09eb0223d5930cb33842967985da46a185dd570f90ac9428b8b0a5e1864bc2045dc799f2ac9ad2824e8266ce8c3564bc846ad2186b099aa28ac8709022dc514ce88f0cf15930d13176468a49416b5651652f455c48d6509d12a1763e430d972355916150c254564469f2a2b1a1ad2caa28679410618f3514b70c5a8a37b420cb65c5b8c3173226678898c33a45ccc19a319731dbd1731bd65cf318d2ed5919b19b2dc32668d3756577067a262ed235750b)
(br 165
(k 8 15 0x18b1855645642b279b162ca66879a9a2c29e9722b229a334b91cc614534f31964e87391e2c25641775e4cf595370bfa9a1174f5770c2b3aac8bb8bbaf64dd653fc2b263937050aca7f8ac9651772caacb9ac58bc9fe5e82f27f825e8bb9ac5aca668b2b5a05e4cd5dd6526e2cac59571772cab3b3a0bd9fe60466aca3165ed59159286c1ac21672ca2ca59cff45cb0a7a0f52b2638c48b38b4a66bd9fe2b29ba9af08bc9411792d20f9266658bb146bd82ce658d08cb5a4c6aee5942cd591262ee519c21591ce598bd976a1a2ea28bf9770bc9e629a5dd671411692e43856733d8b05e8ff2e42e4e159435ec19572e61febba6e2fe5cc1c259aee534b2a8a585ab)
(br 153
(k 8 13 0x2042ecff18e28a3fc1bc7f9c214539d0b16e1a57442fd8b4455d5dc19b4dcbb9455757315d55c32c619110dd1c231e5b83cd8b2eeae8c7505671732ae35e2fc19d5ccbb93ac28b997731d8b0e71861860c327466a1618a738b7615370c98b75dcc29fe0cbb3a738bb85dd0b67d7309d1e6c58b91671af26ebb98e09b1c2bb97b3fd5d1730cd1ba39c3749eaf6c7845d7b59c59d811910cb166604e12862ba1dc9d19a4e8cd1ceb486591a1f21ceaeb7ace98119d6450b5dd45564063ab2b498118b5e55719110b0b61bc30cbf62c30c2950b15d39c5ba6e030d972a4674b7574708acaf619a2dd693fd77159067d594dc302aca8a858a28c72dc13a31d9d1775158b5cd4d)
(k 9 16 0x1690bba2e0aca16bb923574b0a6e3065943fd5d25e514918a2af2b38cb99516563c31d490cba8a31d4d0c598d56422eacac20bd3fcacaca16930c7fa9a22e1860fa7c83e9793cccd07cab2c6839d175343e4a48a9375454ec31aac8cb8b906198b25439d9d63d6505ea2eb08205652b2a2a8617639ca287f8c7316cb97f0d68e75842dd455dd5d063a9a5e43569d86752362d5d15d15d3cc5d8ae94d30cff0cd87f8e73369d959575450e735667cc317e2ec514cb1cc1ce5d8a299640860ca29864e86597218618691b160898de658bf1862ecff45d670a28b71fea683d54d2ee918bc87098b1ea61873d8b574111534c322e68d77085aba68c3fcae98611abc8b985750b366898c32dd4514513d0cdb5eae8bd19a898d1aeea4aca18607d45cbba8a5e4aeac29baf622e48c6190b1655e418e858ac8f317666c97024c5749db2e16a859e637b5e15d564bbae609330cbf62c594d083cd3b48c5958f0cd5dc14630a634aea469d98a30a1233e58d0e7186bdab209d97673a860e74ec4ec3e55963432aacb3a276ae87c99a858ac88f2ca0e730c91b0a4f439d5d38561042d5957491842d5933c165574a6a160a3314574ac9429181c2226cb8bb68d651655ed8f30c5947094d5e5370c8af65cc565a3085ab2ae8b9a9a1a1575650acababb8cd8cd2162a4564564811af2b2584c59f214630ce119d63c63af60e128651850cbb39c294c35dd1718f079902669650739171a52ca85b42ae8d78a495d39cb9aee13735e5cd0b5357951557))))
(br 78
(br 213
(k 8 17 0x2ee1865055b177514314214e10cb1b68585c9433fd5312321650ca0ac206f3cc3fcb719618328242ce10ff624db06f2462fc479862f611a898619c22468586d91e186cbaeeae82f425cc557428a51a2e0b98ce5285a4cdb1e4796f23ca996f13b29a37852a465cca312318f23c2767a93e5bc970c59ea27645abe6184ec7a91325c65c4794653830c63d9727c30d6f2be79854d130c3514e715f14d5148997732c44c4ece728a5faae07f13e708930af83f9c2bc81771fd6f2be70a2e6d9130b902263faf2624a907f57c539962d4ff03fd8d226614a2af27985c91339d4b044470aba9e96929255c5755b07fab618932ebb87f9ea1fe70abaa0839c85aee2f2ad8bf97757432c504c317eb3a8a0b4a16a285ccc31ce70830d770c356cff5341867f87090b63c42cbf54d33)
(br 222
(k 9 19 0x45d730bbafeae8a08bb97f57485aa62a61725fd5d59c11697ab61b61e66245996e2ee56ca998a0f657432d130810cb1ec831232ba11e2e637a2e599410c596620c2a697a26459c21c245c30a7aa82858a4870aa62baac847a160de0de5089796e2a62dc710a1246859166187c8ae9ea3fc56448cc30ceaba514a4861ab6bb83f8ff54ca089b9851490db5746f0d7aee62c7f8b76b55d123614a498e35a3e58d624e11411951855e5530c322e1865bab218aae80de15d1bc9530c4094e2cc1bcb70ff2ee48ca994131ce165c5645151704aab2a08a0b0a0c75641bcdb06f186918bf16eaea162baa1946b78898284adb86116116a2845a6e32e18a4b8b997f42dc317f1cc9f18f32e56c858b49f215b2f2c79972164597723c63ca295326e17963c6f09b891b2e6294316942c9f28c1bcac818f384a31bca711e5dd6f30c28c12a3788f09b11e4b98618a25c28c8f45c314c98c318906f063284479c250ca329cdb0a98a29464f84b8708feb79961b63cc5bd230898de8589195d0a31bd7710b22633654cc490b5bd1705081bca35fce11530c4aba70485997564bb8a95bcc331c62415239d8930cbf55c38432e6947cab2654c89495dc444acb022220c327c674bf2ce1861a15dd975bd592fe222c582b65baee7faba063da71774dcc51773fc2ee9ba16acb0a2ae222ae8ae819b3855d5bd9d0bbb0ad98bb9feac8aeab6c483856f0c7196bb863c63c5faee0e1186ceadeaca16a287085b8c8aba1895bc322b7abace8b7ae62e6c2ab22baa18b78c72eeb3b06061a16b998510b16f50c39c674e15ccbb85bd772dd5d0e159c0ff574b796e6155b504294708f319639c618ff17ea986198f0c317967c31470aee4f8284e10709731bc4b98632d7f17e16e384ff53533)
(k 9 18 0x44c2f42949922e29cdb042d5f67c42c9f15b5fc57d6f0a70a75fc6055f16930a5850b19d21615f5755928ab795b70cc304f96f06f13ec785656f19542d5f30d7b16f15327caf9962be21645cad99716142c8f2464dc56c9763c54c21647ab2b7825c9557cc312329c13e618af8cb5bc539e618f44c57cc339c8b0a29862e44d9130bd9ce24c51457d6f0c524cad9864597e0e154c799230a717922c61abe22630d1715d2be2be23cc30c35fd0b061942bb8798b312f44c22e54c3066d9fe4182cd771953fd230e117736d1311342c5047f8aea26798b612f11e708b72be42cc31410f56243cc3fcc357c44c4bc4bc6f18157cc31133fce102f88f30d0b22d6f03785b8d69c2918bba16ae8d69323061661862cd0b5645652316f3fd970ff06f24657c7f9865e58109b1950fa619792940e16055f1061c2918cb45c25e378ff1e625e5b8ac97722e858159254e12fe378ad9fe4bcc344d7b15308596e33a9189197729c29d535741fe2dc4faba42c979160859232a670aba3fc991535e43fc5dc36cff25e8983d489afe5bd0b5045747f9590bc9fe42d530b799636c59aee8bb26638314a707f13e13ea285dc509fec29961964b8bc9e617744c2e4db39c25e57cb78cb45cb352c26e7f94518f15355c54c39ade66c11e459061572f247a6e14a22d7316f1372de1f2ab91e5cc7f862d7327c6730c2ba8984f84fb662a6ceab2186a285b9fe73830c18637a1621645d1303853730c7989ba16bbade22e186bb8aea1627d7f0619522dc20c9b3fcc70acade5dc27d452a6658bd8e90bb9595ec44c7fb3a2e65dca9967514e72fd33)))
(br 222
(k 9 19 0x216b9aba2e6b28bc95d59c42d5b0b719e16e61891859514a12fcff04297e678c69662e40a554ccb172cb87f96e1720fa4798670830d9712f56c65d53314246186ca9172f2a99410e156c3e470ab21ea18644cf31c2aeb122b244c0b72ba9b9e611a3792330d0b0595233fd430aca262f2528ac83e99714a7f96e06d1590b348c950b3159654a54f4614615952ca564cd0a32262cc6188b9420c344d23574e11230c0a46708ae8ae986ac8b718d2945ea166387a94112310b44d65067b1e2945ba8a1f2ac87a9fe5dade15331cb78c79e6246678a99ce226604594a698b27634863d5329a4ec950cbaa62b2b784796f0b79c25faca29ab9b4615323c4f45e972216384c71652a6c5b2a2dea29860b2b0aac8a699b5142fc67aa626e5a4b3b120899c2918284c318a62470ab2b789db16ae885861b1654c10b5cce13166394545c3d46cd4514d1eac499531e26e62c5754559409b3846ccc360411e618e717e89833ce162c65c70a8aa9832d9f31e28a5fa76bcaae2d259cb790b13d32e42c2ba85b220c34dc6454510b5bc3758f5cc1c21e6aeadec485c85c8c75cc7fb0a18f615811130bf31e61aceac854d692e60bf42cb78e1286316a9aba16ead8a2acea0826e5fae662c5cd8f181316ab95b53533)
(k 8 15 0x29a5849788b98f29aa293b26e0c30e948d5b2ba59cff0b28e73fc9b8b957c2162ec5fa26226a2867b3e2462ed8b0bf06f216216cd91e27a5c8504f52ecc3153067aa6cb827a5f9c2b287a9795745d8515655ec5743785b9e62a66eb12186a195f3fd6f18d2261761fe65b461963848986796f3fc5d8899ce8b8c6857cbd17231a57cb3b3ea69962ecff0bd6041962cce13345bcf516f0cb3fd130c69c2a2af2a583fd530ff2f2ad8a9ad25cc62ca9ace998678618c7aa62f2b2a8a28acf863ca98c7a8a57cc31ce9d85ccc32be2fc67b160799963f81bd8f18f39c8f0c31b139c498c792327631e62d65384bf44d57)))))))))
(br 119
(k 9 15 0xc3858d7d18113eba9da2d258c36665afa408c585fac62de58cba946c7865d531af58c2ec604284bb4dc68d7d18f62c2844195e2ec61a6e5f4c5b2e31d730c32e635e6585797618613730d9763c182674af2dc2eae08b76056f5640c162c27d732de58d5906196309b27d595f55705d8c363c5e8c6b029b8c0b5eb7813661a6eb18c2aae2de5ecc2975196a58ba9a3296b982bcc330ec7828d432f5630c885eb2eacade34632cb18c35cc58ca1ad25242ec65866d6f5a54b1495742e6ac84dac617e61cc355d7d07318727c62cc307692e4d8a716330255cc38c39865f85bd592fa16f3fcbeb5a1813fc769595d46056311e65ca354d170d982bcb758cb4b0e62c2dc9b9815ec15eb18f50b76057f0b719f18b5d4c0ab261cb18beafeb98c597d17d2e6ac98118b61cb1aae1fe5642b2a598718758caf061cc358c58caf63c30e2c651aa6a485d5532b2658ac9631635f5570b71372bcb198b15930d7345d4d)
(k 9 17 0x26ebb8a489babaa6888ab213a62cf91f45656704f8bf2d21feae87fac615e58c62cff2dd4d0c58f931e5bab21561fe578579e632c27cbf11111162cb396e31d775ec2bc30c2bc56c9f2ba5f4ac8fabd8a126c1427f8638cb45ca903e4c2afa31cb1a9a574234798c317e13a3049f564c51452ea15d11158cff5f43cc3ccc7956197574ff5654319754c292b78b7a9628a28a65ace13e2bc5f8c398eab8274c318eb189f2de32c558b70aea22618a49fe4e830c9d17d55cadb0e18e18e5f8ff58c1461465f8a297d32d1716e2ac55d0b1971fe4455d04e937444c32bd7707fa925f45f54b2c6c185e4aea2217f444528aeade6598f1b32ee58c638a48b3b0e58d7f1975bd7d0b19467f863c8b3025f4142be95d58cbf0ae85fad260465d7d444c354c2ac2850b1532166581a45683f9964e855cc322c5b88584093a638858c32ee2ee63b0e4f845855c8b30cb197e1560ce9026397d42c30e5f4b9b3e4dcc32bc30e408bf3fd4d0575770ad13a61ade13a4f850ac603c96f5749d2c6658559fe0beaba4597e17d145574cb0674811975750b0ae8f62dc28d0b156bb8628bb9424f98e145574574ab30c0f2619f257ab27084442fc58c658bf45d570cb1563cc61acebe817e30d5b29218631d635dd7516360c2922eeab98e2ee314cb17f2de2eebe98b44445d83574186186ae8ae9960c5574c70c72862dcbd27c18ebb8574cb42c61ade18e30c55d5d23c7f85ccab8e118aae97eac818a45897085aee27c7f32c136858ab0ba9365dc274baafe4f88f0559c212e858c55bc7f98e1c22ea5f4c530c38442d5d163196be8c58cb5d46297ea988588b90b1566382a64d9570c3936bf98e18e628488b715d314c31662922fa4095d32c9f0ab9773148f1fe2b2604b18e10cb42cbf534ed)))))))))))
(vacT 156))))
(vacT 131))
(vacT 130)))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro c hl hr h0 e129 e130 e131 e141 e144 e156 hne hav
  exact useF (by decide) closedS (by simp [e129, e130, e131, e141, e144, e156]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
