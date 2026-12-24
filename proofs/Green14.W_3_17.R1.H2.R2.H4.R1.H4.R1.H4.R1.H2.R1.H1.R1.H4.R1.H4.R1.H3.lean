import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H4.R1.H4.R1.H3`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3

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
theorem closedS : ClosedP 4 [(129, true), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false)] (rootF 4) :=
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
(vacF 134)
(brp 158
(vacF 158)
(brp 162
(vacF 162)
(brp 126
(vacF 126)
(up (br 118
(br 170
(br 156
(br 95
(br 172
(k 8 13 0x7285e97518d23ec38ca91f5cccf2fe196d5ace6ec6ec13a65b2ea9861b46186cd82a6d585db0ece9a11876957317d322196bdac616a294678e08da25461c376dcb56b3b1a34ac897534472ad6bb83685392a1631b41b4a70d2ac65d4c13443456d05c94612e0c2529e20cd8da5ac8f146578b52f412a678891822f4d35a468cb98b9aa61751c472af62ea394394c1664eb0e702dd6b654a9ae63426b466cb5a3e33a6948fb32276d18af95326d871992a6bd86ec61ccbaead6865d7b694d0843d8734ace8cf84eaf658cd2b22bb82f49d5fd5b)
(br 182
(k 9 14 0xd29ab15f664ba8b9845d8b37666c5d45aac6c48b397f4ed690e72c61d658cc5abe2e633d170b999e316316549822be759634bc5ecc6837982336b48eb4edaf0b516e30d9f2ea5746093e30c224d50ba93e52b320a9664cf05a99e30d675ac738dd84db5a13ac8a762ea274d28b557d5b0a518a2ea2ea5295217932c6aaba0ea31c664a515d3541d2204a5315a508d2349f68c34c9b09f31c628639aaae8a50871ce27c469526086646715ec68449b515f694c6995057baa408c6860b3ee08cf9672be5fc40b5a0cb22c6997a11e5d4699525a8bd22243c2e47508d11e15ea094a688294d128c1ce294d13041365e9d218209f43c8f31a31c2f4b534c0d24397d19f5042bebe98617231cab8a527c65c65ccfab65fc4cc618b518eaf863ac655dbf0870592345d4cfa8210e61861abe175504c70c36356732c1950b9b72cc8a51647918235a1862ce43ca56648913314a18e2955f15f30c164af344d527523028d8714a314548f23a21173447194a35a3caea152698548d517a2f2628a52bc17a204c53c435a549790d16244bc468adb5ad28388d134a152d6aea1121d655c6390e1c435ac48832be2bcd291a5e462aba608ba9ad1a50876e4d6865aba5782255d34c294519521a65e84f9825a84483a84497217a5a9960cb2d4c70cb1461964b9a204d91268844aba6a857cb39960a31aaae97b62c32c6a8a30a35ecaf15d1676b57548c35a4ecd12f659ce08c597f574c10830bd2ea408e91aa12f724634e4ace15ec888797f07f45d75344a527577)
(br 92
(k 9 17 0x6246c4bcaa605a99ec499b6bc16a67b423165d45747059f2c65d459d7362432e70567644bea4617926eba9d606a8d796a12a54916678c59bb3365d4b5ad22bc4eb1a1caab9751d22dc5ead657c35ec497d30456cc593b0aeab6b59636842c68b93b5a41824f8c316e758458ae8a0979157624d11d22767393a2ce5f457cb5843ace5ccbc97d32ce518926e6a832d892be5f46a9823162a45eaea91b461231891d42d44e8558bea985587557c55c1955b2c63165ccb1abe54c8b0e52dccb04e8e548c48ca50e73ac294c106d182b49a22c65ccba8af9631235d4bdb7e2461b47516e5a45a53b35430d7d26c196918ad865a46ba823d231d232cadac616b19658c5d59d15d55cb9a4625c344a52741b45744c88701ac631b49f1d4344a508713e54982638b197d1572ba16e0c12dcbeabacf84f85bad2bd8744872b6b3ad62d62dcb18608eb2b6bd9672e6afa3e1d214627697b0e09d16a34a344c119438ca72821325e8aeaae13a30456cb598e74838c618ab2a4b773c19c6786898228c2944a96e31c74827697b5e21e7495716e6a8ab8b738c970c112f7544eca31a535433c558559827197d66c0a356cb5851b762ac5daea1a2354af06d2ea11aae8a93044bcbf8b758c24c5d8c318e4eace2ba37e59c5b93a15d1e5750bd18eb185595e15e274b50d12ae6099614116730c5589f32c9786255717432c558c319c1a417cb3b2212621daf28255c9d9aa0fe55cb739577)
(br 82
(br 116
(k 4 6 0x1aa4e8d548d990cb2d4368c1)
(br 202
(k 6 9 0x4e8a913b182688b1848c9d34454b220b9b3ed1b4a67c3c57b17d19b38db755c2dc5dd7b29ce508b93a14e72aa62ee5cc5a5530a758cab85cce52c6635a34bc2e613b56c9d2fadc92f1b963599)
(br 232
(k 8 13 0x48d6766c59cb18664abb4297832d670b3b3667b5e56c5ccba82a59919e32d6710f27d2362466c4bc38da15e45ec63b2225e684b9b321ca58c2ea87b32332638950c738d891750cb2745d4b989d6858d54c1b454856c9d34a688b99ca5d416eba8e52f45d599013a1ad2334467a1e2dcd0b1a09193ac886858939456d75091aeacc8186688a909d2f45786789d66523635675ac065b9e6893a167152e795e17ad596332dbb39e2bd9119162c182cf963356c4865b1aea8376b397f32e5eaea0d1275a515710f2ce2eaea9a270438c6a87196714e6595716e728c69751962dcbd77439461c729536449782758d3561cabdace19f59c619cb18b196344718e554d7567577)
(k 9 15 0x19f2fe19f5ed5f17f66cc5923332304bb85acb71c672b3e16a665232757b33267ce50e52f6665af0eab3ebbace15b2eeb3ac6c485ac2741c4e559d891675fda102dda304eb3eb38b3ac6c48b1afe0a97545a83556716b2dce50619a2354ad93abd85a8b18cb16e7282dce5694196bd95e2757764418654dbf19f66c56ccfb1233ed08d186c56336ec8aee13a58ccca5ebc830c9d067952ea8388388b591ea0823d2330c979cabe86ad771ab0af98654c2ced5aee624d12742a4b58af0cb275996343babb85a8c175426654c3aca70a75eddd0c35f425e54daf62448d413942fa2dd412a4312878754be9ca91828d232a4c6b320ea1346883449d1ca388624b513a4481c4e509197732c6893a2c833d99372308678e32a4bd5d4624bc8ab9520b76249d19b0e362432c5baee2f2d09ca24617a38d5f1dd5ac38ada85fd9b6e43942f4e36257b1a11793166d4e354d7509baea57c5dd891371756ed5367416b705cf2ee0e32f41b44e9a2ba8af6345d42a6c396b5a4bb9631753122eebc96368d2f1b92ea0a0b726357566c6c4635b95dc39e5d5776744bca98c32c65042a58d68461c5dc5dd375d45d5635a4304305d519f0cb18223dbb18b55c6ed873943949baea19d3946893a1565dc65d2358d8959df9))))
(k 7 12 0xcf9826b44086a92a1822e628c21cc1274d10609a12ee56c8d0d52542766a93a728628ab9ca6786382e9ca2ba6a83c92a1573949d2242ae2dce531a54856cb719e2bc44825c9b15e3c8b72246986fc8955c748abab61c12545dc9d9123a5232741641e49526448c28ccf2ba628bb93314632e758bf97d31cb98e093b6ec748468eb394c1016ebdaae2ae608d339434d8d2a469)))))
(br 113
(br 151
(k 8 13 0x1222a4578b95a414a5b85295e08311e2bca50bd2dccf05197a6585e98e7885b93629c2dda32946384c8a55dc1365d4a51f4ca85cca30bb26431ca939cc116905bb265a4d10c99691695e5732ce609f60af3ec758b39532ec31c3ecc11672bc6844d860ad25d85daee33d7305197a14a578bb97606f189694a706f2bc5ccbb9535e414a3322a9762a44589b06f2be26c6321cc10a71462a4608b395e67b1687832ca711b31c304af16733c5cd5315f1a35dcb4840ada0c126d7304dae6e08304911c2d6b4a11b5a432c46cc7294758af9530a52a6b98c5ace678b617733c5e8c15e43540d6bb824452a3632d6911263829cbd15e336639821676e4639770916bccf58cb5)
(k 9 16 0x1872b64ec16a9d85aad216aada366645e5531890cf2b6bb82acef15b15b2eea9a1e2a6678b62a6bc81dea985babe2e643c5586a8b7504cf2e4624af9531530cf146a09a231250443d5331c33c518ab0f62dd771aa5285c8c70cf2a422e478b72d4e125439c50cb1b662ac5dc6acaeab667878b362e6332ad8ada36af8afa2e43aea0b92823553b0bf8ef0b52bc67a76cd86aabe0b538443c3794a2e463aa61a633c578972e4b69aa2366387295d2da608559962c64dcb75dc5a42645b85592ebb8578b196e5282e497156156579aa09716ebb9a62a663854d632760b72d46f18e11ec681ed6316ebb99e4a85d4c3aa617530e67a2e4ec46c87aee518879690d522ebb846d772dccd8658d511b16ebb823cc716e5dd5b13321e31c5756d3055f0ab14e1aa5b8c69772bd3b15f0914eccf21d670cf1932762d4d517b2e661d531bb1695fc2645eb267384b8a51762d419e5a8e72f42ce6795e0e526460956bb867873977694694a505b1ce2b62eed2a1e2ac694b52f4a30a98d55d4d286a8c13942f6294759cabb8a985f4cf5dcd696a3c8d68579ce5dc5c8634bab326a82249117719e7890f1772ac28c2acc111e7397a02a922bb8b983362adc169577077aeeba9820652ea609aa688cf8cf1d67290e19e0c745c3d846cf10a32d4cf1a60b533c6996e14655aee2762ac28ccf05a99e3db3621e21e638ef19ea98489771ca5d4c69aa4aab20b933239c665530ac96a294bd15f574c10ae85297a5a8304c70c125c528b757c5ec5da1e0d52ce43c6989724c738b72bd7715309b39c2eaa998e336578b727615343c1824b9ce2dd7756ce9))
(br 185
(br 151
(k 7 13 0x344618af13629c7988d98e0e51a2538665b93267d831cc7843cd1665931aa4d8ac8e532c336538b705e96a658bb6bcc118d1af2d59b665b92ce54c384cab423cc59cd798e21e3c45ab1a2d616b43d9964ca71de67831c2f49b19e16d2f42f5670817045f45f595394cb2d430c679671967890f5dc16b336678459a253854c6894e8d8344a72ec1e2688e726c3041362ed8f344635673ec2042e4b68bd2d43ecd132d69)
(br 116
(k 7 14 0x18a708684912e42dc2d6539c2918ad93e2eaa9843da509b2d57731c31cc31aa12e56cd325417691830c4f827c9b2ed233141ce578e88694915649f3040d2976919222242bc9d35448c176af996196578ad96e13e6086098652b322da3845dd9510f2ce21e16a60b2a385a110f10f5dccd86550f5ad5b57413a5b4ac8cc84dab24498e13e2464b8af96a6585649b0b532c27ca5304bd)
(br 172
(k 8 13 0x2ea67857c9b1a53155b1d61ce2f6cdb2609d2e47795b2ee1564493a19e5f4b532c65aee57ccd9531ce4d86589b28cbd0891220b2528628a70871126586998f0ef32c9b1465ebaa0a717a678d51b46e439c19ebeb36c9864d9f16a68da109b3ac6accb8ed9a31d6326d2987674d0aee7286a8c32b639c61c54ccdab6336d286755363c4e9461ce63c18651a1e758af98f64c35457d5b1ce18639d93336438c98b390f326e49693aa16e43da55dcd11992be3cc744744cf27c57c61867468ad23acf30c79957b4cf1a12b6e697d66c31eb4834cef56c63ccf54c1c15a5a50a52b624433cb49a6ca85acb72be66c528e6b4233d9935419327464c87b4a754186cf9cace8705a53aad097d5dc95)
(k 9 16 0xd514e35e156c7996282688d286a831c9998d68487ba2123755892d2c79a32e46e46e55f0d7abe65cea9b76242ac28632c798b76e43cd996bc3aaccb2616e32d6963d6d189186186888539e615f1dc504b917a658a09a270831e8f8ef21e678f619e4c8b72e42e4a09a22822b6395d10538b723e2d687ba26794a34c14ae8872b126a82bd2311f2ac5a84f94106794ea996e15b2d25bb1218e54c54c5a94e62511384950ea8d10f6246a08a70d12f4b919917a2d663c43d53344a5072db92d2c7831eccb72326689c95ac156c7b12b686785384e92acc8628b51a12755d0b914e548bd141344e128c31c19e7056b0f36245d5b321c6ec6ed9d31215ec6aee31a19f684366eab12bab1e31e664c482d653b426346599e14e0c69a2b5868a3677855ca70a728ccf0bd0b517a43831cc5aba3c996918b599d19633ac5867b1211b3446784a9a623665b1abb8cd8b58d148c10e3323c99e19933cc4b5e65831ccf196635a10a70e794ec6aee15e684fb0c69a22d65dccf47ca51b11a318e1de6591f18b5dda10af63439432c5d4ef31e9197762408b3cc639770b5634a70b58ab6851f0ce8f26599e5cba21a610e558fb07b1692ac13a6181ecef2ac6994e16a2accf0cf2dd110bb1560f231c2f63d8973bca716a1775a51f3cc5d452843ca71993bd232ee30e29ccf28c14e6383f8bb9de4b8c7ad22942ee2747f12357c5dca521c3bca302d2ae98a2944e8f233abb8a32bc2442947933ccb38567))))
(br 104
(br 151
(k 5 9 0xf1236c98cb0cb33c32d69078996bbace21e32d7f1de0c30b73055f0b759c2ce5d5b95a45a56b0bb3acfb)
(br 172
(k 8 13 0x39c1368793361c5b58d0c318254d750baa8659cb599e19f50c67caf9f6332b38ccb2ebd8c7865abe39c4a8a35fc18d30cc9ad65b423eccaf621e64d753ac1562dcc9a86326b39970dfa3643c50d9f19354c50d876745eccf86e58f7549bb5a694dcb2623e5b8d31372d687aea2757537659c59dcf09746c4dcef15e3768dace12e5b8b396b43dd10b73263563766751b59c9b90f6e410f7448932e69b1a37e2864dc65b263aa64cb188db1ab388d96e2d687847c8921e69b22bb8528ab14611221cc108f06128c608578c139cbd0d2b82b6887887982087304ab11a538754538bd2944a9e2182698c3995046d777546b5ed64434c8db1a187236ce9b936af89a52456909310f33c5b85b8c399e31d5319706992a2dd872f65fcc31ce21e1862dcce85b9a64aaee2ee0af30c5d8d316ec38b597566487067aee30c33c5dd5343c5d4d293b3ec19743d772fe664e728d5b)
(br 179
(k 9 17 0x3a233c56c43d775d42da31a52a46cc8bb8bb9de8d854c919891233041558d244708ad94a1826246255b2ea6786798d2ea2dd93070aea2ea528c691f46d771c40915dc5c8bb8bba1eb69822a65dca507d986ad857837afe14e878df8dc9915dca988d8af332c49de9193a12e196528b496d3042d6c98e133c6e41f431c911c232252b32918ce8c89b95d57763c2f43ec5496e0baa3e634cf28c33caf0b73cc31ac98548e548c6755b19d5dcc316331a0da2a57523663863d99574665ad0a30dec4a460b76246c4cc986ad861d5d31267846c2dcd3574236e8b3abb86385513a5dd912d211219ee885b8c32958d24414af29772d23e8ce8618c71debb85b87d986ad8755ad33a15e31d8948c63c5596333c705068bd5a4b91c104b9231562a48f16e13a51b322b6c498d17531252854ad27092a1824ec3163ed5f07d94a182b686350f33d6b336c9862423e33d895d5630cb19e11a354cd9e6c593b5a42dc5accf16b30c9d87db36ad863c332c7b5a18b6659b5b4c68658a719e19658c729720de33c778779e660832d3315b43cb495e2b63ec15e44996638638af28c18e2edcf0a566457b1ac482f5d12da0cb6dc998cf21e2bd892be61a4611f2ac2aca70a71ac9d8bb2b610f5ac5acd316b2ac31a559e62ea519de1de31c4b9752c634c1a6c689d2bc728488ba9465a4c10913c4cb5dc87)
(k 8 13 0x14a13b5ec9d087863862c7d97f6e58d48cc9ad616d5accdab6cc89d8bbaa61de33c8fad617767d5b13b5fd1b15b2d23a2bb8bbb2ac382ee8f8fb5ac16d6656b64c5a4bb9931772dc73a86286a988f97717733c618b69ce2dacd8ccaa6ad854c9710f7545e99d64c5acc4ab652854c43cc3294eb0e15a43a22f42b6e8b3a52aee14133a2f4a51f457cbb823e2ac418da678ceaeea08bd2e4950b1833d635a589047d6958cc9b1e0fb68c1aac78d35a443ceb19eb586bd1f57c30c7386656d57d5b15b025dbf47c658b72ac738744a51965b4f116934c56c47d6b43d7721d75))))
(br 203
(br 77
(k 7 12 0x1b4cc8c718a32c2fabd8394b914ae88e53aa6b5435dc48c47d771964a98eea97b0cb5a58f58c39ca308784ab1228d2356d750a99d62bd7d67d4318d54cb190f5dc619171cedf86191654c87ad21635dc7393b17b54d931771ceadab216a2ba54cbb846b32608970a31993045a8ba9632e5230609de0b548ccb2f432ca51d51862bc31d0f276063a1ebb9ce564a9ab674816aa997732d2f)
(k 9 19 0xb532c618c50b518a12e2acb90ef30425c778a730c47c618708e517a304a705398232c619ca3126096931a5c85597a7790e08730421d6934c38462831a779726a83d9a61772946095b0c11e435a574875a4cb2bc3bc634bb91f15e65946b387595b0b234a634628da1461562fa2eec690e6597a2ee1d6be9caac81725785a4b92acd50af2d2708d317a4a830c65aee04ba3665ad23ac29c79982978254b517a1225786593a1593146d0664af32ca50ae9962babb9827489b9430c756c09134ca702d8479561723d94e2d68f99e0af29c0b61eca723e6790eb385e86a9720c31a6539caac832a5a99e1ce6a94616b27667a5e11b195143564a7106678d51a64a8354c316731c608ac9a67d8638af17a11e18e7d98621e2bc538c334c09d66430cbd2ba46cc7304e90590cf394274728b914a2bd6716d1a12e55d18d2ee0574d194163cb558cad869847cab58c2ad6b2b6dfaea2465ac5657764c0bd2bab483fa46c78618f32d68f82d49133c63c3f85399ed782da5a8a52044cce52bd6721c2d4ae88f8b3b228d85b4b52baba85b4c1664a30bd18f1172948f097246bf86093e2ee579d21a10835a4b52ee08d96a635672eed78fb1532ee4ba5e659121870c715e664953542bccc99616a3946a86198a1c2638d304499931ab59331ad196a1832c9f15ead90e15d5ac5accb1ce1de35a65aee123336638d29d55dd5b28d7506195e3142bcd50b59c254cbb98e18a254439a61bf2bc275770ad95e43996b3828d5d0c11861a631c6195e448bb92e18a0a3314a706597528cb90698c7254b519930523057996529d22a639c254d5095314cc87498212a29c8f8e7332618cb16911256c609a62ee34ccc8658c129ce55642bc11b635690cda36bb9961e6608b39871ce3ecc34bc77))
(k 9 21 0x394d518e2f46b5d11a637275434c2be658d32f432cb963c2665c9ca23e57ce885caee05eb1eb18dfaee57d6d6b416d6255f0e8b5abb8c4b36ad83566bccf9bf56ccd98f5b4b1b324384a81223157f2ec5a831c952e52307db3260813a918c15b4bd3a41b95dd5b28654c54c3bd773a4a30c796313b5fd690b49a639cba873afead8df8cd9a363c6fc50d8f6742c6dfafe33654d8d15b43c50c68d635f5770cb3ad590658c11d6c5835a5a9963ad7f1de97861cd518632c50cc78a32c654c39c624bf869a1e91887aa6adaea0ba98e6a8eb0e530c6992a18e39c2b66a85dd5b34c6588f90f30c7b030c7918e5dcd5196528cc8bb9ca2fe658c78bd34cc10e73ad590c79826bc3057f1630b1afe65a46196bb8bf8bb8cc97f48c9f1531ce878af56ce90cb4bc14a6a8b384792f0b6ace439590cf21d672b2254d314a07b23e6795e2b2728a19d65a88782acbdb263ac2957739459cd330c0b559ccf2f45644381f457ace2ea276b390e67811f2eeae922b38c9ab26985a94619e9798209507b0c12accf59c2555925e28cc729c28c2eeac8609aa4bc739860a5087ab65fcc7adaba8738a9b2643d5925e63843c8f88fb1eac9a64d8a18fb17556c5192f02f55950cb38d78ab21e5642d4458ab59d1f02ea3cace5a91f1672aca733c2ac704a312a23e678b3aba6a827c9798639ce52e421c6a8c11861aa654654c11991375dc5e88daceac8b3ada2f65dc5797f56cc73a42eeb583bab66bc2acd7ac631e5fcb49931535ec5a5630d356c3957756431e6bcad91e31e4f891afe2ee579d21775d48f97f0ba96a409462d63ecb497f2ee3165a4b197720d2f07d94e16a27410e5a94e3f8bf84888d0f2c7848c8b96a2d8f10a72ac244d323c2d65dcab1e68f8608c59691ad624b698d0b95d4b51466785c8ae98235a35a19eb6956172336b6aba5a86384095d2d4528b948c266439593945b4ac88734caf59ccb225bb))))))
(br 174
(br 102
(br 141
(k 7 12 0x65dbb5dcc386751f32ec6847ccbb4231c679b15cc312dd8638579123455b0af2b6cb8579c62b6053b1244b765dcb530e5ecaf8bdaea7199e13a5e429c7199260a8e13a057aeea384dafedd867ae69188f8e30c313e2dccb044b7628438c6ecb985a912509aa22611eab8bdac6cd95f38c2dad0ae6ba99e08f8b793edd8ba32e748e30d7b3a3a5734c45d4dd865b1691a820609c648caf18b0a75ec919de177182354e333d3b)
(br 116
(k 7 13 0x17117e34c578cb17357c61b62a0871a8e17e9d84cd7f08d0b762461aae5ecbb89f0369a62a85f98a6087845ada5292bb93b68422423c0f6879366389b89b34c6588b97f10f1462d4c715e718698af1de1de4f8cb1860b62d651d0f26e63b2e1775257304e8c4aea8b844ad630c186bba924dc224b5a7618a13699977304bf56c684cb861ae619754cbb97e3cc13ecd8c32ee2d669aae2e23ccb584ddb12e2bb8c35fd31)
(br 121
(k 6 10 0x2a65ac3057b16b33c27ceb47c5acef133060a66b48eb32c3acba851d2326e1d68fb761de27c0b754d1f6ec47c9d3049b17509f13614277a463ac31432d9d18298848d75525730b70ef48cd1)
(br 106
(k 9 14 0x56c66c62d492b629232d635dc2fc27c658ef16d2c66acad8b6982146cc97ea4a46030c65b76c497348c62491abe18e13a91ab6998778dd93613613e2d48932c30c658af18ead8559c6a387196d5ec34ccb224744b88c1694694d88c11ad089695bb32ec484dd7b09b4cc1492fc2fcb7225776bc6c460b42112147174a112a07b22438c8f12abd99e0c1624b89a10bf1922925ab6216a54ca39a6312b6887b32ad82848f09f2b62b6639360f22242249f32c224a49a1332266c48325532de58c6ed6750411edd97f4dcbf065b1e5057348d751332e662c9d97b1491c66ec6085b86097ec5973276bb8504bf1c65cc9d99e3324ed690e332a2e28b99b031ca497e8bb12362362362cea92bb93b56c13e9b86ec9f07931c9b1731121495fc8f18e6582758932a1c92754917b5049d8c495f4dcbf48d5704799e34c638d18c765c09f30c8919715667a3e2f67781775048909f4cdbb32c2e4634a10892ee31e91a8228231a504778c748ccb5cc48cb485dd8b56c192918b914219e448634d289f2242259d1921865084f86d33d77504608d29b118e0791e16349d0c931d232d2305332fd6b)
(k 9 16 0x1de9d9475dc51cbda3e282316b3848dcf4cc675a123ea08a0b162bc62c4182bd236253318b14114162d9d19d4cc48c67d33624bf28edd86ed8f2ce266cf84c4c5b3e3bc68498b1e2ce63d336c44cd5f5cc47cc118b123684bb8638eb6742fc638af4cca38c13442fc34d47282cb8d78619630b55042d469a8ebb82d5772e63d8448a10c313e5f9d6044ade47cb5044a2e5fab61ad282c78638a0aee5ccbf0c7055b7e5f8638bf17762daf09f07f2fd9f2e62ce13eb9b1edd813ead8a998f5cc5d26d235d40b993e2d255b1e0c6b129185f9d63049d4cc9885dc4d99948caf8274c12ad475fccb0af84e844a928b8af88930cbf16a1a259c362c69771335fdbb1491ca275730728cc95f2664e97ec4a46246524a39a60b593e5f85a8bf0f6bb85fab635e31e14e2fc4fafedd8bb9362fab9a46ba85dc7597e2241e4504bb8bf09f282cc8d36ec316d886c5bb34c891773445057317432c3626d465aee684890893ac2fcb999eba83ac225772d233cbf624b70c908f0cb0dd99630c9b9364f8cf48c5dc918cb09b2243764d93e2eeb99a610e0ca4cd1717357c5ed3b0b727627caf84faf2bb97e0dd91a3764f88d48c4f93327657c9d13b13e24d772fc3769194e065041234bf1864d84d9a213648d731bc5dc525892d651d1f30557)))))
(br 72
(k 9 15 0x1de31d232be19e3bd3b26e246142b585dc91ad6ce96d50418e998518af28d33344718a09124dd8907793748c31d5b18b5dcb4afe6a8342689730dfa46c284195f15e448518449aa67ad60b56343bc5785ad73376c68b598e18621cd148d3332c11e639172be0d11c6aba6e5ac33c68a766083bd971970d35dca71b11de0d329d7761417a698d0982718719871a6b4a221a60b52bce31851a277a3626646c29c6186ab623121b163c972f2a39375dc16a718cb04fb2e0da7d8ef0af91a71a8e1c69d937304362c289d23c4f8e71825a873b62578c4a1edd85a8b911230470a761a626c3bd851c6d082dc61a8e31460b320af18e5fd8933654c43d6b4cc28e738a399f38c51cc4b0a5cd790e34dd5b06511a2a65a8b196b23608f54ccb0cfaa66985a986d083298236213eb998a0d35ad994c4e90e507b354608d30ab2ee34ccb0c316b33c55c33d1b1773554117f4dc2ee65b121062d257a8e1693546087d996999122ee4cc26e16e2bd473542664dcd530c4cccb5fc1866a84499e2bcab2be4cc7d9961569882bcaf99619667a8217751cd35ac6846c45795f51d11065aee196186628af16e3a269a8e1121aaa099e2a632c54ccf4c51b614236678b598a1b15ad8f0cb15f46c678bb9aaa08af95718d1d630d6b4cc33c2d665a663a4e15cc16e6985785e54734ce91332ae17755d5f15e658659472be31e57a2228e1365dcc126ebf8a0a360b91372dc892b614723cc115e6a8cd97734630e5dca095f46ccf38d13)
(br 114
(k 8 16 0x384384112709964e85b8e311116e7097a0d52e4b505d30416e6183c9aa16ea08a489b8ef55ce1254918d513a2d4888f2344448c111b1963541de9d9376c45ec3c8cb2dc355413125c865860986445311232222dc9895e09932c448448d531218932d232e422432cb92d416eb591b222988524b52624ccc121c29c4cc3c99655c4448f16e70ace2661a11325aaae18a8d85aa2215e0af38cc119e6a86a8c30c155c354e32361c61829989732cb90698a3b0a5cccb38415660873aae1b12d51b0c117a13654cb54453144c30409f104c1196ab84b9230b59573048d13a12a182274411e410410557224d50790893441126aa762d4224c144422430c4f848d8950426cc132c22427d5712a2ae5c537276504d503549525c3ac9d1825b9721672f4ce88f9822ee30c60860ace2e25ac8f55c0c159d6b2dc32ca98b717a305114c4bf)
(br 96
(k 9 17 0xf362462557524651491745242fc32b124e8328f20bf1748909b8ca2764dd571570ab8ca51a921361b1524654cc8d16b2ae4cc26eb48c726610e51834523177224af59c1c6bb8a4a3e898ea1362c64dc9991a62821c9b96352455cb5a661774453b08da7655c65857af62926385fa66b38a3845cbf55c26d331574dd1313301ecd51c955d490654cc9d2761a232c5090e51865827cc509b32c8d1332244e9d2348ab8578b54ec524c3043aae9b93304d93a0cb28c5a8af2342bc47912748224b592316a2926590e3a59f0658524b534c67b7638d131546244d865b1e624895d456d9715b09b2ee89b0a34415e4d8c71135dce30b519b2b648d7521c1c6519d24ec15e8896b1365f85a836b4255c5196959c5d432c63c1ed7544c5f9365ac26c2745f42258921cbf55c1864d89d3a43a4f30b3aea63a660d515f2ee89afe1aa225750551c63626745d471b122ea59da1225571d29b9723165ec5dcf311339ccd963177336b386256748c2ae89abe056d2332c33c65a262267db762ee56d9704d8b52ee8997b38c26c2bce31af65ce951c2d422448ca30e32d4bdace9d8342ab9795dc58caba460bb9872f2dda222ae59cbdb3a9d82e64faae1d69189198e4ec4ecbf96aaf9532d65f8344c70cb13659c63cd0ae6ba8af867d892feab8a98355bb625752d65f85a4af8c326cb585b9ce0d526cbf44d335b41952fab39534448d8bb8cdaceab83cc8dace55ca994618f55c6c42fc34c9f19688aee5fc33d1b44c3326c465d715fc3151b13318a1c6bb98f55ce90e90bf2ee899675ad31)
(br 90
(k 9 17 0xd0861aee748684894443a448c32dc91128897f5243a4e4b122ceb485f838d8f0cb33c796b4d29a17254119751c1e4cbaf235aa4aea14226628250b92c48d0817e5789b48c679422922ea18b2fd23684149684a133c79354784e48bab42079684bc989276ad9d202fca15aca48f2336266d08a0b4a2ee282136c7b426aaea14968431ed0aeaab8704d09aa8d84ec4cc285771e5a13a43a41d2d6bc2c49122664ed695b42fca394112307b2822248715617e618a099eba84cc44aea5fcc483c95e1a117548c684cf1e430a30b120af2c6c4afe5a4a13540e3196d086ab9207928e65b62baaae0af1945d5730cb26cf314719e0af51ce306aa8238c0e35048933d752ce4ed1b1470b5a664eda11a17846b571312276d88188a39376c4973a414e6782ea658cf56c33d1351c2e26a97e889723423cc29d8511314e8884ed85061b0a4b9d21d24446c5851dc5d456c25da1097614e938c34c3cd675a4e10698e226417eb5834d6715e2fc26d576c43426c56b264bf99617d0cb58c362bbb368986ec2fc579965fd7759c09b31a65a26a9a220a98448e333d136c48889946c11246cb5b422d62d646c13e30a5baa62fd11684790d30bf30ab5859cb59a632c54cbf4442e6a9a360caa92bb96b5fdc917708d18d0cb6155331e888af2fe17e34d6b15346db13a531)
(k 9 16 0x1aa32da12e6284342509aa26608948cd52fd7506a9128986a95b3a4ca80ab31ccb2245cca3226112749c20d55b422428ce10e126ed0aea688658e94c4354688c29ad384384c2b8a2e422438463ab613622468aea2b648c758749725fbc20e9785950aba9224652432d9d5d46ecba8caa925f86a91b292c29417445ac8d9891aae08cea620999975b45c9312fcbaae2308ce8e9044b422664ec25c26c2dccb224282524892fd771c1342342ba857ace91ada091aea99848dd1157685491a4d50a1074575226d0941674888d08cb3a4649721321d2444b94c42e63a2c2af22245dc4cd6b38a30e3a489b3a2768883a489266bab42708f22ae3a4688ba86a9d21d24ecbf1a2b6865d472e46243a4b96142926a855cd55b44dc2fd490a49aab68889371111863554914918b504c48d55b4d159c59c659722fe614b9862ca49895b4bf5d5230d105d4c91a2b69962ea5c9d617215732c17e2e4cb44d9d15317219d54cc93a5317245242dc6586a96b044ad6748a3b120d151d751471175d4b5996ad82ae68ace35413e30d333122662beab96b0e8a66ba93b354bf1892ea14230c4d9aa518b39e691ada22656c48c142ba8d1614f30ce9732829198515b30a28d891850505731dc2ce63912918eb5d42ea75a266584b8ad89b98e449d27083cd9d06597eab8a996b1532f4e94c599))))))
(br 180
(br 96
(br 102
(k 9 15 0x5cc26eba857a863549b1432ae326ba8bf8b9a86d6aee0c79962bc77b2e5ccf30458875ccd3156284871dc6493727c27cbf0bf26e58c2fdbb0f35cd7b0999372fc79a4638c09a3c8918fa0ab5ec55d232942fc5d26c234316a196b34c5f91254823e22c478cb93e5085ec4fae648ca71941949189993e50c3bd2f26c48c6984cc652accb06494e18618623e678d32843166ed5725e4d8af0d332c6522421eab864a5e32ce32f431263dc730e1ad61cc7ab2336bb82fc870a997e649370a997e3cd8b0af14e2de6789b9c625e55cbf2245e48f85e8648ca44879a6ec3bfe1371436b4b88bf2664faea286439362764bdb914347c59c4f99b5dc26cf306b49b17e4f84f97a136b8aea0f3316458ba9364ec890dda865d426d2f1e6c3ba63fa112625c1089276d689b93b2fd631750cb88933c71a861c158d6b1633cd7b0f326e2b665c9b15b17f4ddbb13309b2e29baea14e2ea77ae62ae5d455d772fc2fc9bac6918da17e2661a6a3aae5ac892760d2a184ec894bc871435e43ccbcaf611f2ac468d317e6585793b25eb18619531e69b8a389d94721c55d3717f58c5dd6b48cd1)
(br 186
(k 8 15 0x1965a8fb21e4d94613631e65a660b551ce30e32665e8bf08717e6884f8c296a97828c71ae21a25ea8619630ad79571c66ec2e6c79a519731eb897915219f26c798c761443a8e266688718a91a2a19720dfa463cc3126fdcd08975438ca90978cb5cdad0ab3458f18f192a9a6637665c6e58f0df92f1db37638d9b6e46ed896646ec674dcb1e5482f23e8892f4725a519217add83a8c91c6314a96b428cbc8b995b21cd151d6d1711c634435421cd118f1e6c291217a5ec6186a8e354c4f8f324652a6e32665cdd8d68d12e632cbd1f93458f0cd9bf694695b96145ccef99731e2e663c456645dcdf98f21c17accb76a38bf99758c5c47785e97151cc91850cb2f4689994bc30a3d82e6e9b1e31edf9a3079b1ecb8876641de32d8f2f4664136cca1e2f5bb4cc2e2bb8c2aa62a6c79994dd59)
(br 90
(k 8 14 0x1369784ec63a5e3ccb9021cb1b3654cc4995724a517f10e34c9d92f2662229bab2222222ac85fad64bd310b5a2623e31593444798e6afe5ad590b5a625f810e6389b4c52f0ac8f22341e49b072528978f311b31cb91142944dd3117311b2e4336ab91b4c421c9b94ab3865c23d9f31ec991f0e32d65385ac658bf21c4d9a623e65d431b526ebfab2b888984d8f318e23e26d132e42e5670b92765f8978aa1ce1125cca70c3053912438cd9366986a8c996b34d855640bf2ce698e361467cb3ae2988da2da4c438c6b511053912222658e3057a224db762f661c4457750c39c65afe18eb5ab21421bc44829ccb18e4d85649b1225dce34bcbd)
(k 9 16 0x3262f26652f2ce04f9bf0fa345b939accab22b2e085ad951c1332979672a432e345370ccab26558f08f99719d26d593243446646889b564b9b3e23e26d135c43cc6753b0c49995b44f8cb4bc2f465d710b18456252f4c4172b885c91f2ee2244d952898674bd19d1a164d710c9b42664d15641729996d2761ad21d3106ecb9996196c288a2a455ce319e89826ec4aae2ae9897e0659a25c8688cb5b432d310a108a39a5e18511b665bb31e1a2c98615111bb46d7b1a150c6b4dd9851a150c798dda3644ab21ebaa26e44c4f84fa5e2fc19426c9109d99e5385f8c29222c617e688c929c2244d8d12f44ecdd91b19b50c2259319b26cd374c64a862864398f26e3aa4dda11972866ecc7b5a326da8c98f32fe46cb592f61463d3327c236d68a1ac6bdab21aa33c71899b1e1aa39c46cd092229d591475e4286acac61234ed6704489f3ec638e74bc18e9997e2265645c5571e69b97209b1bb64c36ab8b2e44cd3027d5934d852ce11e59cab91b38c11271a5e2d65f8558978c539c38d6317e13e6988d992d6a6236807daf6dd97751d1b0dfaf633abba8614327627651c8946c2e6a193e19f51cb79963cd9317b2e64ec9b865ac6888a19775ac1f626d9b2d60bb9c644a7635aa18648fb32d2f0b90b8a76889572d64bc9897e0d8972a393116b0a3afed697b31ee085dd733462364d93717f50d7117315e09f3149b16b47c1e5a326ecc8738528b90c51964da8e47d8544da5))))
(br 102
(br 106
(k 8 14 0x3c427ccf2462245ec9195e112644bd85f9921129b8778e363c67b0e30e15e224a15c45ec5ec34b4a0b76948908916a294224610fab8aea0cf5ec26c4ecbf2242fe9b89b48d6305b9121c6136246c697e17526c26d131c6a384da5e4ab3219630c57857996a394207728428450cd35cc5cae2172284cc9c6123664bf07b00fe50aea2bd47122cc93630e18b2fc4d8e306596e28547664891890a3b762dcd0b4a4a834cc39632342359917112358c25edd85f96e685996940a1224cb15726c978bf5b5e913709b95e4a84497b246b19870af665c11641764f84d9562fc1c65585597e13b5fc2fd2f26d6314314334c648b92bc684d69891bb09b38dc50ca09f1362adad24450cd361c2e439ac3912b88448b933a1af38a5c8b511234dad5d46d)
(k 9 15 0x1e661c61d2f1a607791f51ccb11f50c9790e0c6b0e978f314732c69b1e30e37679a6e1e64dc978798cb16e16e8fa86b18224b70af4bc51c5785ad4708750cd332c2dc448758894bd8701ed634bc2864dd633cc16e9b92f66451c2245c4a12bcb18b532c3ac3ac5da5e0af47c779e6c3847cf30cfa8e21cc7963286659a6c489225e2fc1d697b0e1722a4f30bf15665851ccb34c4bccc8cc9e6332344b708d32c32c5b9a62a8cc8c3b1e3329b8a19a6628a38d68ceaa64ec234a9a6e7984699b55c324878bf4bc146bb8f30cf1de3cd4361c3cc3ccc717e2e65b8a1996b182ad1f1de14e28e4f99650c28613e65ae62fc6896e69b6202ad47664699960dd946c396316332d4308f10e63c2dd631962c6cca5ec48ba05589f45c5c431eb6b5a918c318f54ccb09b0c79c631e6596a2fd2f0b732459cdd89b1a27985ccad96e0bd2d4558cb97f48ccc9a63a8b52245eb4a5eccdb2e17a91912dd826d9909b2f5730ef38d8f0e3136bc8789a2658799921c62d6b98cb4bd471172f62ee2f668ccdab2625d50f125e688685791a63255319b05aa3e33dbb2c61772f45ab4a15e2dc799920bd2d42dcc915634c34c5587b3cc95163315ad0e31cd2ee27cc499b6957150c23ebb9530bb09f62cf34dd75))
(br 120
(k 8 15 0x16a2366584c56725e5e8d10c69a252832c8135a10e5e8c516e3245a8c52545e8a15645b47d08714617b324688b50eb2f55950c3cd370bd9a252aea038d875dc63a5e3cc658658f334c13e224d31a228e4bccb46c31421c5096a0c719234c9516aac8890d6ab23e85a83e8a10c71a64aab234465868912a19375d44906d13112234c4c51b0890699365e84d98a25e548548b7344658aace8325596342369896a11b1a626cb697a2d42f4cb0913458905e99631412a64ab234417a648d11a61a63256d1962b26382855933d430b74dd75174734d6846c2957528c294bf3445a816a7d82d4b744ca50af2c65b4bf7e425446cd1032244caf16e2fc951a5ad09566434462495332c68c296aca8c681a4a53441b45298a16e0da46c9126c1a4bf0c517b236245a502cb4acc8a19a61a6ba92a0ba8d35c5a517317526c5fb3212ac6985284284b5564d5)
(br 84
(k 9 16 0x4dc9790e25e4ab120cf59c698ba1c631d372764bc69ace44c4ecbf11317eb585ad9d312ab83ec5aa5e34d4323c14a18631c648aa978c491318f3123165cc5faee1924da5e3cd8728c6341a22fd873322866987994358d890a712f34432468b0e31a5f8708898aa69844d433622fd6316a2e96e0b734467869a260b69a689a8e59c192cea7616a97a3619e51c688a3067a865b851ccf3cc35a615791a258d2f2664dc14638c5cccf1a2a18d68a3b1219e2dd7714754d1b0c937650cf30bca8e17351cc94bc18e3252f0c92dc79a66b6831c4bcb538c5f94a28e23c1a22f463946a18c7847c63aa62c6c4a861c63457701ec95325331574dcb70d30d32fe4dd850b398e30d970c928eb9864937344f3385750d316d2fc46c2fccf1c62bc21c5f9a6dd88997516a22613e2da6797f5d444c71b0e2bdbb51c59c698898779131c6ba8d351d8f0635bb61c8d863aea97816a34ca71c618667ace26d631872262d435ab186796a9784d9a6a1863434cb5654ba82b643aea44c2ee31d7525434c3b96a708bf4dd11)
(k 9 17 0x16e34c978c29966544ec518b71634bce1163062c4d91eb1a5e3cc58ccb05f99ec3865865a8e28e9788999e8d8e098f35a6144c56717e69b1219e50c38d2f0b98e328e67a361476142fc810bf5c45c55732c39c2dce31431857c4cf0af1367c43c8a10890d68f22854729ccb0b899b50c33ea19e60af51ccb26e69ab2026c8732c978b734a448a12f436a5c4c91712240a31e66487199eea8cb2e45e8aa0e318f2242251f18f2c6978bf32ca50478ee17a71838c38cb717728dd517a23e7992a28ec29c21422fc6ec8913363c25e31e4bd7309799623c33ca338c5f90217a4cc325471b932219699b1e44baa10e2bc4bc2f4cb34a4485e9921e450cb96b56d5d408926c6b4268bab725c85c94a368b58c7aa60f20f29784bd1b2e43e24489b28ec78f331a6e4b904d8a551c9b942ba8448dca2648bf20f211b2c69792225e50b2a2fe7c42bcf8a360a151cd3565850a117e2e446d9519f2de5fcd2ab2b896d3542244d8b3ae2175224c28bd0a39962fc810baae23c94a18a25ec28bd1672549105f91629c614d317a18534c5e93609b26e51d852bc0cb18e29d4726ec2867c8f2de147614af17e698a189d94321c21c9b14763c10e69a6e2fd710cf2542fc50c5f99e2c66597a44853832c63a8e4dc26c9b94734d8518f17369434d4326eb88b192a3c834d470af4dc34c26c679062bcbd18a19e26c952455918715b22659cd304d9a66382bd1333c31c34c5793618eb19961a65fa6218a2546b57317a15e33c69859cc72c619e4c4d315e5384a8913158538511)))))
(br 120
(br 186
(br 102
(k 8 15 0x3544bce316e23e798c705f94225426c4a8a135428cd11c61ca47d89524c5b1246d7111b31632db1050ae2345a50b8949154394b8b4ace8f09b1322684e8b1a17169438c7b0e5625ad021edaba2a49a11a26b56d225770bd0c4aee3154911f14732c524c31c62925faf62f638d0f0979362f63d8bd9866840c35249b5dc65832d4927d573041992251f11b18d17b07b224b75cc5cca3182538978bd84496a2841025a91e28d1b157304e30b71aa2eea497e6784789f14617731251d572dc23e5dc4daae608cc85089d524d51630b5146718c71a62dd430a9a9213ea38c30f6658ab8d51829bab614216a7189b97e16a644c492a28616e9b9415ec1c62254712a4dd9904a8f35ec4f8cb16a225ad1531c62fccbae219b55c1e64bc9b32e38cb9ba61822dc79af60aa5a84389d32d4912f08930421ccb344eb)
(k 9 16 0x1822e62841045cc7129c448bf33c2ce5398e15231c5e8a192f304e309512f21c2dcbf05faae518cf1d666d4314746c26c63a5e16e79ba6146608614bb96e1365f8c1147286504b39462ce79af60aa0d29b94725ec89a228219e30ca107912a30aa497131430c1e4c722423e2eead96e4d8184950c722450ca48e626ec89a225e0c36156b043cb39f6a085ed4955d7726e5f9aa0fb322282bd96e2f6608af11b13625e6898612f344bf14728646c182538af4bc304a985aa5e5b8bf38c34426d2f0bb95338c97a8663879879af64bc344336b19c61462ee718bd94ea3a3625ec58dd94159c46d5b04795615653823cbc8de71853906a18bb92f2825f99e16e17b1f4d10d11c4344890b70e21771c4c717b3454909b1a233c2923c96e4a8ab8bba822a65057b09b4dcad97e19e30c30d37136089524bf284d5794a50eb0bd9aa182658eb54c54d930d51960d52941aa52b3a356c486ab5ae881aae8b3a634d6b92bb8cd8518f31a238c5cce5996758e48cd8ddb22e88e334a6b45ac71b12bb851828d9962414a68af21c63aa14a68946c8ab6a38354224cb39208932dd15dc08921cb511b2f4528bf0a5354cf064996189224b514a75a8205f9965e8659c6345a105299e312a49ad3420cb15e31c5baee16ead8a50e73ac9b1931d61d633da15cc146679a20bd1025a9c6a1ada35a66c665852de5dc3548f88f9960c35ddbb2e6a98c290f05a9963558d58c1a6d686ab32ad86a97317356c3542f64a98a23e508d317a17a314728d329c314508a717a5ab0a08faf631ccfb0a30a1dc5e9d665ccb063b0a43c29c7daf664c1aa51ab62f6658659d6688bd9770cf32c639c6a3838c57af618ec987196a23e5eccfab61962e638cb50af23ebd85ab3e23e639821a232c64d7b16a1a2cb82ac65aee7199e19238c6797b1a232ceb50c2d46982dceb50c3acf34dd59))
(br 216
(br 152
(k 8 15 0x16a659670cd65c32d730e517a19acc97e0b532d850cd16a394b716aad8eb199224395731a638c292665130bf6240a722589334b39820cf38c5f9320bf62433460b32518bb8728a48e55dcb731e4d8448b597e09f5dc654c4a8e63d130e317ec88b5ace65aae19a54c14eb58bf1c626d872ae09b3045ac7d8e3136c38728cc94626457b1ab98458b5b1ab385f99b2d635617ecd93662c7dade1c63365397304c96a5f8668e326d63053b4619a5bd8d1735f4bf85f85eb1ab58c698559c5bc9b18d5dc394609670e55dc5cd6b55c14e5aac665a5e0cd47cb986494e0c13349b0cd32cf31992ee614be97b0614b517a0e232c5a8e333c634c94bc635775cc2bc539130bd32c2bc6799ab182d4a719ab588985b99a16e13e5ecb79362ee5bcb3b0a2deb999613e19ab79a606352f5cca72b632ccf54d1b)
(br 102
(k 9 15 0x4f8cb12f2b632c10e5ba364483c9d60f62ee18d5dd1b0b72ee2b64f84f9ca6591213e758754d125e32c33d1b7f42dc65b1a4481a2528fe98d29c519123483497a163524b512f06996e44867a364a86ac4846d5b0793ac4bcb59962b6aba925b8f32364493e1361165f94617e32c3ac56c7b26cbd15631410267838ccf46cb51740f20f2ad827c79294bf09f0a495b27c2b6cc94615b30c5194a5f9120b724408faae4bcbf5dc46cb51772362b6b996e44819cbf16e31c2fe5f8c303d31c792949b35406126c29c41ae608221cbf2661e655d372943e83683e8ab14a2bc8f06191e518688bf17738c9305f91e20c3c93e0618f22bc7d05f8c21ca33aa48f252827c791b49b5ec2ac28caf0f26586a88795e332518a497129c17f5c54927c6b5a106aae23944dc9993ece875897a9213e1caceaae0e517b2e6a493e998a4946ca8328618bb8c351c979a239436b4a0af2c627c27d3752414621c6517b0ea57835344174578a73944dc4d87597b29c21ca31b589224c1)
(k 9 14 0x2c65e4bb8ab92f2fc39458cbb9c689858d2f7a41c68986a86a97e72872acebd825e33c710c7264731890f35dd670bd97e6ab1a0799a24a85f9132926a8790c319e2764bcbf3948908d861949355130d50fb17e72a5e4f838c0e2978c12fdc92d416e30c3acc2996899670c718532c11238cb533c68833ce31a25ea5e35416e50c8d99e112728e344c5f8728e62fc4d8c2194b512f27cc1167182644979a20c116e7284ec9799e5f8c70b3af646c979a238846d6722617a3046382f4e32d52f12f2fc9902d54926c688225f1022577635492fcd5295e5069a262ce2ce618cf46c46ca32860eb1472d6c2a262f4cb18518d67456d13354624c68634b192ec28388194992c62d4e32ce50c6599e0e3614cc98d16a75a5e6a8bf1734bc4bd631635dc4bcb19777a446c44c679820a09572fd9d3549f1a130a5ac4bd770d527d8d18d12f354355a505f9aa729121323556716b0f32d65dd670d50c11aa618e344d7b14909797e388d52d4a574455c9782fc9535459cd102fd372d631e5dd572762ee97b3a0bf29426cc111f1130e321d7751c38cb38c117e9d8578b7157305371a4e50a911235455ca5065aae58cc10b3b5e2e66ac44d6364c3cc3552f0d355c65aeec6a920c517b3046458f16b31ae089b9a20892b66a8c513b305ad1a5a518d2d595)))
(br 204
(k 9 16 0x51c51d7b47c638d08afb264ec14aafb0a276ad8668a151c19a638bf524112618bf19e28e4eda32f6322334c70cf47c1134cd856356b35456c2828f8758d19854c57b1316341829898e32244d470bf31a99ad66585284e9962d69882fcb715b2f61ca334cb1528985b8c359d891411893344ed6d3ac4ed5b0898e25296e19a32c34c65ad698b3a19a1c4c485f9960e22cec493a1e4a30658cf244ca8a50954c49909b11f33c5ec9d97e14ad0826d1311351c66813ac499aa493b56cd50cb27630c224b38a3a3e2764d84f97edd88f85ad1f3359f05fa3e30c45c57c9f1864d98f1ce5ac2e68fa8e89982ab8262b384e8995646a8759572f6608508c4a622ae608eb3351f3cc31c67830d7319e6a84c9d64c44893a618bf3946a8cf2958d0eb19e2a87d0634b717e6a9896541f4c10e54c43ac43c75982316ce8608cf18e13a2845197e2e8679aa6691208b17f3acbf0b796b2fc33d8562c3461952fd8d18eb58294bf1e6c5ae605298d3549897e324fb05f832982668c29aa4d93e3160c33ec614bf1133ad6f1475fc9d83549b33630a4c4c99cf62c638f30cd635732ce276b1ba60eb14a4c9311aac8855cd18b19c62fd310cd163071274bd1aa4d8759122624b82f450a62c686a899122c2826d5709b4ccc132d2f06a8c329430c65a620ba3544499a09132c5386683894eb98979c667866858c911d51cabd85e94631266a6219e44c4bd732ce0bd4c4cb635531890bd2646a8ea9460cb67d6f0ad99356466866b2e2b2334e35ec68c32c69ab634671aaea3831a9799e182d089b4ed1b)
(br 198
(k 9 16 0x2fd572d60d6ac85791309b1a2112899572ce5bb123365ac26233d6b08b13a7585f8b726ccd0e50eb334c316331c286678579920e333cc49312f4324bf2652f0c91a233c3442ac224d113666b12798292b389884b9ca0a739410e98ac6244578892d5130688b509f394890b513a7599ac498532c29c898cb0cd2f61d533438cbd4c45287199ea0837667d7722419e6694aa1814e7199a0a994eb999e1734c4bb8bd32d2f2ce12f33c19eaca8619e98897b124ca360c399233d3115e34c2dc910bd2863cd5915930a19298a3609791b4c44933409938c5f99e19150c8d9a213e2246899a528b38cd2b216e33d2f12f19e4c84bcb5a626583344da62312529590cf4ed1b3959d0525595fc8d92f0689866197b13e1865a936292558f30f32bc4cca4941614326b198e2825f826cc318e2fdaf02dc9b25459cac9a226e6bca0b0a2845fb425284a93b0e512a2824ecbf30a3226894a0b717e344a50a52540d252b12a48b9852a92614a10d699a326ca96d1a619350c66b4226ee88668c2ba2a0825472b823443343351352450dad2cec4831d431d14dd91225770d099162cb9967050a868f8a099623e32d4933cd5)
(k 9 15 0x25ec39d656c46d710911430cd46c65ab61a222ceb62418a5089161411b335710bb8d10b1aeed68bb9ca25e7599a0b725e46c7999a2d49512f14632c916248904bcb512f3358923614279a62146142ca88994a0d319633d1b18718f5ec61d9d50d590eb173286678224b717a2bcd116331c55cb18cf32c4cd854bc55c4ed2f2fc2d497a624c82d44d889ae625e658d162419697b0a19614a163295894bcbf0684bd44d6d1870bd2d6c28d117713e32d9d564711c12f66b4c286b4cd6245e4625771775ccc2a5e226226b9ae21ce3cc5fa6e0bb9bb0bba5e5a8f361c32d930c2a36bda8e5ad59189157394c2a620bdae23d8224688cb1a58905ab0e3262dabbaf639d5902d4ab22e4da262c65bcaca5ea18bc8c3ab25c45dd7b4ecc10728a51ca4cc9b334334950d6a665f89b9a2c49c10d15043456d05dcadb2e2b6b9b3e2662b65dcb99362ee5fa26b884cc4cc5f94a51d130a54bc2de97a82c28b683355b65c1b4529a219ac98689970cd33c136669975dd4317e19e5dd2f0cd17e9b8c997b0bf94a9bb0a2b619e56cbf4ed9119319d2ee2f62f6bb9822ee46cb5ab6ed8cf9a61826b4d08b8b2628668ada2f64cd85564d5)))))
(br 114
(br 186
(br 112
(k 7 15 0x21e11e5a8528eb2ee7d847c314b512e56c9b96e34d57064d732dd4304f8bd90e27c5b9d656c9d04791f25e2d94a13a51c1c4a51124b9f60873ec830cd12e27457a4605b93ab98a092e0b95cd230b9224791570a3aae5e9a60ee0fe63499912559960c31a6a38c5067a8e152c297729c34c51cab32c2d52f0bb85aab648cc34dd11)
(br 172
(k 9 15 0xc126c56ccd98f19e3c8ad982ddb72372e4874446d85342376ec9121d661599044996264d163466c3443c84d982c9860bb268419646c895ddb510f17a0a70bf27c658f252865b0a5dcad97e34c4d93a2540fa609a23322662eea1ba226650d8f1114dc891d91932ee765bf177342615d107457751c698cb6ec2dd372659d05b8970991127d8bb956658bb0878b726c5cccb30c67816a4496a979062acc138c5c854cc12864d84c89b097224cb0b92fcbd5dc5b97b19625e5a8659472867585cd0f33c1d6658920f21d6658b51a2e4817ebd8da1372fceb0eb25e5ad0f16a6094e14363487846c51ccb185264612d44a8659a20cf51ca18f269bba0a532c2f48913219629c372674cb2942dc951323c85c85a9120ab2244d85a9965e8878a19373ac5a97b29cc10cd19646c19a538ab15e197634b512432c2249b13e29c449aa2dc5f81a996528448bb97e6683d82d6e8b3a6a8b52547906a895664449a215b6745a8225ad2f467585185634614999932b64dd992646b41964f91230a64c22450c9b6b4bd1930e30c99124d97a0449365eaeeda81964497ace83ad432f62d430d3729c2641bc9b912294d189b664c17e43915b1930b55dd4315b43c5cc718cb286664eb0e32e650c778a194e08951c4c8c12f46ecdc9856657b0eb4bc5dc75a6e0326ce9aa52b320f6ad84c97a99b4a26632c2fceb0eb0a730429c790796645faf60bf19e3c83c9321b929cc12d4c5)
(br 102
(k 8 13 0x679aa2dc4ccbd9822660fa1e4c132c758294cb0609969986255713abb8ccaa6112c4a926a83adaf3425dd2f2fc2fc1e4eb05b97e67a820cb2fc2fcc120c35455a6e1aa3ac3547b0d523c30c8917b12626c1e49f05f93e2d65385f936449820f613e75a5e8786787b0bd14e44856cbf149224d50cf2dc08955d7732cd309b821ca917727cbf55c061a6e4f8ef1e430c890ef5cc3324e84787f2944a8d29411e4bf0bf1565c9aa09b51d1b0a48d31064f8a515611220427c4ccef1e40f24f8ab3049b1732bc2e63c881043a661d62663f93a448204b9504bf32d23)
(br 92
(k 8 14 0x18631e57c73887354d515e2466589f17339c5b8f639c719aa11e304c31732dc2accb2bc718c30e310e5b84398213321c47cb532c7b51c16a6094e1ce5ecb984fa6628e91857da316e12326d712fd5709183f9562fccb0ab46cbd0cb1821d6635d10cd9c6bb83445f94a3ac34577274b1a5e1ce2be61812ec6b5e15613e3d91233663cb8aae6aa6e13e3ec558e750c02044e97e918c265825cb99963c9430d14bc2dc718c299631a52865a468d83c8bdb722941b91e4bf12a918919b15cc1f58d35541)
(br 82
(br 232
(k 8 12 0x3448d85ecd116a17e5cc792dc2d43c85f96e1a11e4bbace6582d4a099616ea38bb98d4bc48d1b286678bb9332dc5b3ec51c9705e8c2524b51561e4cb1430e35dc1a5471771126352f33c9904d996065a466146115724654b121c632c5ec1c4cb6757707783c94e6185599638c68a8e08f16e6185baee9ba220952ec658b51472825ec1965590f19b2fdaf3420c2bb9a20998c25f8ab0268bf184b522417630c5b92326c1c44dae6055c71525772d6504bf05db1e5acd086184f96e43d772541495dcbf13e072679123c9aa1234dc5a92f09b4cc2fcab92f0bf4cca18de0b538cbd16b0de28e4d8fb25e50c51d1f5ccc1)
(k 9 16 0x6a97e09b30d372224bc5b97ec88759570955ecd11130d52fcc10790b730c4d8e32d41aa5fa4613309738c870f215f21c9b25e0712664388f1025f99606a97e9189b9230bb99648c9b97eab86585b97e644919d60c36ed337d40a732cb50ab8f21f62aca730c344af0a18578830392accb0a94bdaf33229ccf055ccca926a8625574449797e4487784a88917d21e2dc9b30c2ce2dcd51573163ad112fc0b76947938c224354bf1472827194333c6144dc9997e38c2fd7b30464450497a1e55c758a0af6688de09796a304e30b50b538ccb02ac4b90e658c326c32c4497e5e82242245915331e64c32d7718468b12043996309c9091b12cc9320d150411248c7f06a97e1aa879232744bb320bf2f45ab623885b8ab861a6e88867a5e54b1a2ee0b72fcd51770bf2d4c307f0a7282624953446145a8ab0bb9f6688bb95f26c4ccbf32c3bc13359ccb2fd230b719617eab82eeab97e3ad2312319699bea0539965a85a91f33c16a8895e2261e40f2658d53ec1e46aa1e2265a8bba5e618ab86255752443c719aa26e354b38e323c4cc719964bcbf22422c6590f0cb38c1824d90e08716a658a399e448658e3071aee5aa5e25e2666597e5e829c43c4a91221e4d826c792dcc31570bba6e8892f2fc132bd88938c5242dcbf14138c38d472866785f8bd9c626cc10a72ae5ec55cbf282688de09b16a658cf1851364c832c9938c16e439a219e26e4c88d8cb3459910f0c33ec6c4ab0d51962926796a68432c978619aacc91219e1cc38c8915f2825241c56732c224b1a5e062184b70c48c28897e16e1572fd110bf4bca9635f9))
(k 0 0 0x0))))))
(br 216
(br 151
(k 9 16 0x6656b2fa5fc5e871ac63222f56f16f17a58d850e31961f630ca71572c65bcbf2243ec44867a1e2bc43c9f1522621a43e9951c24bae6332b9b165ac316b99a161cb196f18719919561d730b55bc30e5a8bf59c2fd634c42dc4b8cc96f2fcaf9d6266187655732be332b58738fb1732fc2fd9d5bcb1b0a30abe8879310cf2d4a707134254ae63323129897a1522fc4c4a716a448708912c60912f45ca62c28b596f3ac58c19658c5d5cc976e4591732be3162fd6b18b196b1a62cdace2e6999932e67d8b9a363ad872be5fc5cc2d5475ac4c4659a117eb1b12193262b79672c6c88b98c7b0e16b2f4c787d94e14a5f865a82b7963614beb4613b24435438c5fb0e1f6b794a14ab18e11872ae5bc21ec396f61455cbf0bf27c2fd630bf16338cb53042fc3ecab8b797eb98628bf61438c5fb0e5fc16a5face1c62fd634c418a3456f2fa758de05d9aa30c5e9f611232cbf185089524b50bfb0a30ab397325c0c293b384448449225a8b9a1e5384894132c163294b99d132a5a9c619a19a5489d94a5f99e0bf0cd32d6b2fa5bceb0cb0cb19ab986ecbf0cb19ab9aa62e6ab97f025c53aa665832d9b32a5a98f59c17a444658b70e25f9411f6b5838cb996a1965fac698b1a18a172a185d8af3ec1062ce3847b33c5d84898d30ca71a23bc2ae224b531a58ccb03d8c12d41264885394a678528fb2dc579c60c33ec778cb0cb38d410354439f6344359862dc678e343c2aec5855cbb196b98658cd634a086544bb161aa2e452b1a55d3b13b58c4c56f2fd77)
(br 137
(k 8 15 0x2f4b5062c892accb02f4cb1a6c298751c112658294cb0cb664bf4cc182c4869a8e2e617e4d8b59491a66593e17e2ec16aa3996bb86596b0c15dc5dcbf30c38c12e5a89f32c9904597e73aae2be4dc2e69998f6143054714756c58d7708930e4cc664bf5ac32c57cc31ce5aca485596b2eea3b262d60ab27c26caf1ce2be5acbf4cca4b1215b15f524524a52fc73860a6e09f30c65a8eab9aa1ce1f455c2aca72940cb58d531532d454cc30b533c6984d9ce988b98c995639c5acd361432d735bc32c5cc8b0b7b2ac993638c29cb98579c668d8751c037e44b1addaa698852aae2aeca97e2be2fca985dd3139c66c5dd7b2a661a6e88861864c9b30a32c5dc224cb2ac334d31c6a385a8cd0890b538d4733d1b0b518233469832aad9a63ac6086099a1772accb26d43)
(k 9 16 0x19114a1911e5311312820bd3125dcc8a620e252aae1122945e8c885d55cb932c29246879157157276504972465c84dcb92d6322ab91219555c55d8933226e4ed7f141644a53542e426c348b98b89125c93b55c1335cd572944cd6b16b4c4d698224655cbd85dd572f6a496b17b2ae9d85e8a70e316e4ed570a7644a50bd8bd96e112c68adaaebb8a9ae62a6b796b4c5110891de0bf5dcc10bf1793055b0c147c2fcb70ab1412fc31a99b2e0af48c4ccbf23edd9961412fc6583553367c60ae602fccb176292b18af48c17e9da1e29255861a6e6aafe1961825f81733046a9364f865c9b2fe47857cd2996354bf48c2fa9189f16e9b85389896e16e2d64f99b0c6a462dd4118d0bf2dcbcaee2e84a85f82c9955cca512202fd7730c6594a448b935417e0872fc9b11e91826d47276878c7a6e60b761472dc2dd4114117b4dcd505fa4634c6a8b76259155c1a66585dcab3054304d93e2ee13e2dc53a8e19e51d7934c182b989b19655865d772d65ccb1a621a648d3b09119e19e558a504f99691a828d99a16e15611e2fc5b84395e31e21cab32d331774ec2fcbd98550474448d3713b6ec17e6b57758c6358f18527617e61448d8d4cd6b02bd337945ad952ee32ac6b260bf15618d48ca54cc0b72453311266941624d506ab360b933c378379266097e9186aa2e0bf48c609861865056b12319e4c8524cf22e65867a7617e5baae0ef0d329cbd8b517e9d8dd96305aa761f5b916373c4ed7708917e2d58d6544ec55cbf2f60892fcb50b532ca506794e70832d891c664462d851772d454cbf054ca52fd8d4c42bc6986086094e7185ece32dc344c296f0ef56cc30c68d25dc55cad97b156528bba625fa6e888c68698e34ec32c9dac62dc3bc8746d67)))
(br 210
(k 9 15 0x1232ee888cca7632c5dcc15fc6459d1336240a55049d9aa3056b05b9911913547913b304ccaae0bf057b1291898956658538b713e2ad1b17f0665bb55c55a8e28eb5865a6208d625431714dcc106589b16e488cc97e2465c8698ab1772fc2f65fc9b0bfaf6332ab97e918a1ae63c851d231562fca1937304d53345dc5dce72d622e0dd94e558c99cebb9365e55b5c4659d6b78c126cca9962f85599a43c9b5dc64c609575cc12e23d572fe7188d9d12d61222e421eb5ba2b78e1615471732ae62465a621ce5dc39d5709f1ce1cebb8bd98688860a869b830cb597e264614b58c9ae2122ad85d95b17ecc9aa99a260b51932ee60a8e1476ecd516f6742fc3bcad8cc97e17e65a663056b0e32e66745cc7199d16ebb85ed5b19d5dcb18bdb26608608d3355431bb16b3bc326bb86298716e32d7304db7617a77af6a38af861ade3362ed774dc0dd956bda8e5bcb1a621ce18212a57aee2ee528bb8489a6678558e73ad43445590999b915f68d7f0fb0cca663858519e2ae988ab982b986645f99e3322fceb0913326e475b0a0b533c75b462ae60ad609164432d110cb6642658507db2614ac29aa1d664c98b3a3325f87d9433056f1110926145bc3ed6b2c61966148907dad6cb8e3244245736342d4c98b996e38c3265a8e316ea193b0b72764b8c2a820c30772dcfb1c6878bf5dd2f)
(br 204
(k 9 18 0x15f2fc2444ec1265face1e4a515f44c15689b1e9985f99a17eac818255a2624666a8e31ab181e427c8933459ca52b2a4848c9d0bda82478934ccbf13332db929413e658919de1236e4bf09d97e6346889133cab09d14a5d8688bf2bc6fc6689185297e99947055a6614a5f8ac85f8cd48d8d3543545ed3b68c8fb3a19a052a666aace28e4cd136246346a91f17a4c81f62fcd5294758c4a621aa8f96e17b1590bf186b3865a26999476e48f982b583444d973334c49670971a62be5f4b597e14a09f48ccd2cec48c4a2665804498666b761861868993e59d0f13709f32cb3a4639c08f29447ccd13646821c9b99a4c49f2fcc10c105b92232d67039cc144d950c4ace529912642dc246468af93b22426cc13342ce5b9222462765f82665fa46b399109997e8994a6aaae0d13ec7185b8bb19a2f43ec8998633c8f0e31913445e932185173634fb32c0c6aa6e894a19666811232d3361475b122d6089635892ae9897e13e2ec658cf02947933cbf0cf22459cb992e6a87d82bc8943c224bf0b19c62fc6f04386f2fc7d8a727c2fccb3052f0559de38c16f44c911130cb48d572b219abda8e226312528c489b2c6668c517b3053125e09125c2c65cd8929410e58d890cb48ccd5051b)
(k 9 19 0x9d16a12f3842f45a8d55642b265a620cb2fc6a99a448d10a099a46c888669aa91832c979124c85c8988b932c1245ca36196124d10a519120429469444262ce8e211b504196528cd1672c619a8d8658b54bc59d114c4810cd0cb4ccb91130d33354362414a624b905c94a2c8ac8b91a4248a08e26a899724262c48ce99e08d334344bb17a2ac5c8448922d65dce4ab209717a2d53119a385230bf2e69892f27446897811a9897e17e9199a55ccd17225c4c4bd1562e9120b62d44b8bf2958932c172988490989721572e49514ac48529a25b8a193117728211212f32cb90b9335316251b0c497e0cd6246245f94a44834c895645045a8ab12e286564c49415dcc29726a8688262659125e8b51aa0d52fc6256725e724a51c465c4489b17e186156658bf189322ab94a17e724c499105b8d314a46ab2688658bf1591960479a6ac8439964d9125a8898898bf0c36e53104d89b90e38450ccb225592f511052a5e2664bd893220b522416a7199e0a1aee34cb517a6585799d355591672b22664bccb2e4991844cc6694309b96eab85b9bb15916e9d94346c3ed2f0d32461a68986682ac4199a98889891956999961a65b88d8ef19e2dc55d3359c5cc262b999608933d970b538d2f62432c8d85a8cb4bc4bd910c2a36ac93216e0e25a88f185254558ac9a21562bce30ab17727c89089a8608f2d52f2826789793b2b24b82accd48cd50bb9361c69b861871a764385a8cf196186186d0ace6253113713626e718bb8e350c16a698cf19698ab213132c0ca6794e38d2f4449119131250c33c33cb9877624538e30bf19e478618e2978979322ee0719122d53b59c33d430b39c921c2ea920b529d2f0224a54eca497e0a54dd91444a9)))))
(br 186
(br 102
(br 145
(k 9 14 0xa0851c1ecc7292ad91e0bd18e5fc8f0a4afe538bf93e31a504524b50c4a929995e65823cc70c129c57a6e28201e4c751c6994956c8f0c71332825246391e1472d4638fe2661e4a08bb81e58f31d471a64f99608f31d3765c5bc51d7f2a617f266778bfa9265899b460c751ca48c48c12fe658609b13555b1892e25058b0a49aa3cd37063ac6b7ab6b8863b4663c32d8b2f69985199319b32c13e43cd356d4706595b19f1de4385293ae88c910f58d49189189524608f34dd970cb0790cb63c8f14e1aa62ccb8a484799751d5b15726651d8f27c31d0f15b19657867d9936207915665a924cc355375fdbb26c1de3a2199744c73624d9d2136798638d89de6a827c578a70eb3624db323625e9963123a45fccb0cb3bc19939ae898d66c1d2878e89dec4851cc51aad6936376bea92030c9b3bce90c304d902d683bd89524cb095189524d54cc18f0c75bce929c1ec8d96b3bc2bcb39e635431c4f85eb1e31e778a495e65a82b984e9710892f421c184bd2d42c62d489524528275ad0b68ea34a5297a5c41d423c5b563294648b693a14ac4a92314e90a509d1924f8c50c954cc119d05ec56c9d22458cc1624312b1aa61d118d6249d5dc54c3056d3254935a6a8ab8c904d84f9892747514a0ea5584e9862e2d29960a527426cc30b893a2d45290e136649d212a2a6625493553309f062aae5fc5fc5fc6b5ece905c8891b4156c497b2fe2f65fd77524d54dcbf)
(br 117
(k 7 10 0x1823787917f2acb705bb7633c890c138c2d460ae60f2284cb1772f49994932c32c8f14611213e32c3f4bc4bc6797714927cc12fc2842ee5a94612a284224b53cc13e5598209f32cbf47c18b524a085b8b98c129c5ec9b146a3aae18b2a6718bf4bd0f)
(br 173
(k 8 16 0x3147b31d170c4a2e6084f8ef09b31c3bd7309f2f65faa62ee344b99530c32fcb71571572245dd7b08934c6b4c91b12d4d5023c5788945cb511f1a6a9827c8916e30c624a52fccb09b0c31365a82dcb50890da224b526ce9089354c7026ce931c830af0b533c4d8ef2840c73546086396e4d8cf1de6484d8479462bc1ed1b1822f62d4d538c07b2bd0f0e92d4ab8578cf46c2245cc9f3042ae6896e6980c25285248735a694892d4cb51c1bc418c707b1af19618ecd96a4d8b595305aaa62bc9b34c11e678d30c931d970d519254c699c63454318915f3541ec57ccb1aa27c5b8c32d4b584e9bb54c2dca990618215e6594204eaa6498294cb27c27c3128b95f6b4b89aa1823548716b2dc57cc32fc1aa8b8b8ad654cc94cc3542dc748d50e916e5faa657d37)
(k 9 18 0x8f83099629c718af1d51435c43a5492d43a53706899638cab053aa627c5b8b5a5e878112b896d1e428e87b326a817eceae22e2c4949069ba24a8ac9a11a5057a864dc5faf6d682d4cb189125d506597e43cd10a118b34c08734c419965ec6a96a04eaa658ccb2fd497845c4a4861b9a14132c58d89525cd2fc09b196a497ec693707517e41862cb5a5e12a748d543c1964f8368cb29c43cb715e12ac69a61710b751c6597a6341aae6a925a84d8d321e3165a9a506ab3632d471430e94dd7b6b5b10898e317e5eccbb4a18b6e47859d19d6c54919d2543cc4ab5a3c829cb507b34c5f8b72a407926cb506a9365088d8579d228ce309b2ac1c6558559421c64186aa6e1d287b2e15628cd104488110657cb50e3136558d132c2f62da3ca9228c0f2a49d21120591e450834912a48d1102658b1a5e1d29b97e52aee26666cc99771332ac0da4d9a11772fc47c55c87861a6668421ed5aee4d8d7b16266b5912ff85589f17e17e17e6494614725e4d8bb43c3364d98b55c13a3249b1af2ec55a66e9830c2ed7706f2ee71854ce31864da1e18664cbb86a9c6558b98e332416ebb85dcd5524bf5ec13eab8a30752fc31e55a66659820d7a828f82a68d96b50513087a3ea383328da3ecb86bc6ed872d429cc91062361aacb9a6a185ecf30a133ecd8a3156332b594e2a657d1317b3bd1b11f15307b5ed1b0b53cc1125a97b1422aca350c47cc11aa35e3461aac6a2650d2f0e3b26a38559432263bd495cc62c2bd7b1712e42f651a864bc1ad58cbc96a16a08f08935ab196a35451b360a32d57750434a1aadd9793265aa8e2f617b1aa2ae478a366c634bbabea08dc97751ca117b286286ab92f14328c64d4708117b12a3daee64a361636445a97b079146a19561125ec5ed77304e30bba5e2e26a86a8bb1535ec2ec55d7b5dd492fccf))))
(br 90
(br 112
(k 7 12 0x5b8f324664cd88918eb6b4ad8ad85095248d4913335ad083cd675ec3a5135041a688a6e14e44447cf31a63a5471b112428e748c20cf29c699410a751c19e89a5e54b0a14e23e618c705b9d6b9875829d7331c1f6b9986a48888e918a137444c761448cc29a63b81427587591e978bb9430cf4bcb704aab630a3c8973a4e3)
(br 172
(k 9 20 0x13719e35a75812e3d93633c5f8e316d354a1057b0a30a5396d2e42fc7186284c996324324e33ac6b55b0698e31965e98d1a50bd6b55b06597a31c4a9d635a6d4c6baa0eb2b62da65b5a17b5ddb5524890659d6c289217a3a423e4494316d38c5f99e12f32c28e64ccb2f46a96d0bd33ca505284b9964d86b5e11bb6e432e785ad50c32cb686599734d492240af224bf8cf51c524a512a292978d697150ce31632fc32c35ae89b951d851d11d13c2da8dab9209b0d32ac8917e38dad0d5615375dc336c284a8c90c714322632c6154734cb69121476e428ecf87189b65dd13a5ad19f0b918732644b5a11732d977855b18419f32ccd8b723e23c6e4c70bda3ee499631ef88cf51c4bc31cdca8e71879a6ec2833dad254b6832c1d6e6b36a381b4c299e16f33c659d6d694e1122fc28e878a3b3ec289534c38c1963ac9b15b2eed28e319ecb838da529c65cf88a768456c99853be215b3553761435a6855b19e698bbb6ab88538cb8d6afabb8d68d69a6ad86a99b2e638c3cc4db5ac9866dcd35a19e6b4a71c934c0717359b326dcb0a2eeb68cb850cbdb2ebb835af09122fa52b26daa923c8a38a3a8614e286bbb6a2864cda107495b286cb8e30c9ae61a6224314748a75cc34c9b51c5f8da06d3a4b6a66d6863d7175435a5dc2bcc332c6a853a6e38c196a38a3a2628e142cd8cb26c4dc142a3936619a613e998dc864ccdb72a3838b4274b0a11f32c51c3ac4499230c156999472be6589b94334c9b064d472864bc9b5cc23c5284d8af2244c8a138c05388f32d4726c72463d3338c9bb0a5e8388cd9cb34c31417e4eae20c558c65c62b76f08648e2d685fc6b479b7635ab9b260e333ea3ab63265fda30bfb26bb8d19776142fe4487135a3a59b6e4376d6ada0892e638d9332e2c62fa9b9715dc64cbb91f66db5524c1)
(br 92
(k 8 15 0xf322238c11250c504e333d1b1330cb24633d892861c63a465a82308255dd26e50db11820718da4d88f8d5182d88a926cdc9463720da6e454ba25b5731110a76c4890d899e112cb8758e71964d860ae638d430a19d664c51daf2da0a751cb6aee978888891e63553708d8c21e47580f68d99e54833cf304a98e748639962a523505ad1570ada8e4d85fa6e1961d24d8bb8f318639ca317726e4ccbf65c28621ce6b6213328e439821474447914126e5f81eccf2a4890c798233c46c8938d710d511b1ce2bc9b56c39d1351c26c30cbf32c39ce31b111b504504e90c73045046399615251cf35cc30c7394114138c659463621aa32ca31b1033dd15cca95052f0d51c632c312e6863bb63d8a736204535433c638f32a5412240c36bca09aa3cd37046db91849b9b16340b998e32c51cb99aa17e61bba3c8658c70c33a46a8c20c71ec74982392c68a94cd85)
(br 82
(k 9 15 0xe91b1225cd1464d8bb9412fc30c4dc21c979336bc31c51c9996e3d93607917b4dc4f2fc5c4c487da8e7494161407130431c5b8f24d82e63c986508388b703c83cb72304c4aeeb697e1b95b489044b62c6a926a82fc65c892e630845d972e6136625471534cc1854115334665cb9a5e0388c2a097e5e843843a8628c9988f9a514363c15ee6aee17721c3c8e97449994165c54ca097eb88308d884591211210e5e8c228c2bce951c4ccc11710c32e2e888f99b51cbb847d4754c28d2f1e4644c6a82c28505c93126c454c97b3ec49711bb0e2bb8c4ac62e6cdafe0f2cb8d8b0a0c2c4ba2e6815e4bd891b91e5cd189163734e88c695ed891214121c13ac6a5e19b31aa98e89675dd170792dc18409e4d8f26197e0918f22f260b3664c1b92fdbb19b745770c16256d051b766346ed895f54932c19b5b5490b88f21d12da362c4a9210eb894132c21c3887929c184184cb2f45491211e5e4b184f941186354524811523c85dd4917a9797e044a922f4cb079149224a70791825f941614cf09904d8722641ec6130450c3092f2242242bc8d8c214e31c678d50af9aa31c97a663c83c8d0a663122f4613049b830a82c283088d8309325e9020d54cca19411475dc504a194763c3043a54774454d375c4264748449aa312608748550bbb62c4b1a3260f2305775b41e4bc8c14bd4914314146c58cbc88d98e978bf2a4e3)
(k 8 14 0x2f663c896e438dc93a2695411431962fc719331331c6e4838d4323654b423726941c699b426085e8c6832cbf6442fd791412e6dc8e3204c4832cbd1890cb644610e316e08f46c5b8cf21c154719462fca92243722745dcd19536245093628e44982ea81963c84499e2c651cb38bf48c6e5791cd0eb0da9aa91912e8b361af246dc98235e0d799f21ccb1aa918cb8a93ac33c5f8919531e6c9865cdd936402b983797ed79cb3058906084e8a18cb225cd6242465ecbf10f1822fc44ccf196c597f17e196b3912dd8c90c938db919b0798da9aacd989065b6acb912e8aeea4832c3b9021025f833d491e42864cda12a454cb98bf0f3136c487c5bb192bb83897a6082ee579963ac32cbf17733c32c0cf196c4977114c11e63126ab720d552454ba21d62e6a1865a662a5a1225ad)))))
(br 96
(br 172
(k 9 15 0xb598e16b31c31d4761431d5b19b14331c50d5b7544dcbfb5665cdd97326c51c51d972fe5255b2d6878a384e9a5292ad873a86518cb8b6831d6b2f5a11471a20b73a4e31aac2a6628e13656cdfa8e754891495cc4bcbf1d66385acad94333636b3e1ce2fc6494628e31e6ec6ed3754c614d29792926ec9bab618e26d932d6878738d54cc9f1713a26845bc5dd532e656c192eaa86518286559a217eb68bd0a397a648e33327587186a8e31864d8cc97e9982acc2a3e5cc5f8e30a3b2638c50cd311f2dc9b1f62fead98e0fb0e326c75a5e33c698ad9ce2926145eaee3326a824c5b9f61366195315625e7584995356c56c3456d1a66a91230a26e5e8adb3237e5dd490c74cc9f43dd31b531e66ccf9971c63bd772e664d4315b6646e5851b95b45b57952439d710ab21e688bb94e0e31365197a19b1c63d8a76143266ab3209b16e879d2325470d6b0a3722b6cc99727421ec299f6ec64843dbb192c998f4cd7b0c297751c51c51c38cbd0bf3457709b4bca30559851a6a38a1aee1732aca18bf54c9798e0639f6a39d61532b664cc71bb16331c64aee37617ebc8c93ac1636d577193336dc999192bda9217d0af64cc930a13e559970ab2fc2ad8f4cccb)
(k 9 15 0x16e519570fb31c758e30eb2fc38d330355572fc1aa89a924cc24cd52fddb0bf5cc5e88b83da8e54ce90ef23e2665f8830bf5dc51c970bd1d27d946bd80dab99aa1712926a97e33c9f054cbf33c17ea49aa91828d7117a18e7d8a106397a55891831d2328c58cab52427ca9838aee5f8ab8fb4bc0a3344ab50c63c4f8438831561e44b9363cc6384f97e999965282a85f8e35c46882ac5f9a20f671857ce31a2ab85ed713548901aa87b5e44b0a0e328c65c8915b136045b62e8ae62e24483edad156718da14e31c518739d613e2250f0a35ec31ccb61431c67831ce76142ace32a45ccbd9af14e2acab8448ab196439a2a38508e71a235e55a8631213a342624451ec314d087513a624e909f0cb1aa4d8f30bf1d2744c75c46841d287b120e931c624e35c46d0e72a468a665c8c48d084d9736247197a15b62426c56d970c719676d7319b2e65ecad9c618f65cb98b995291b3237e38c28c314eb21e37e38c7d664c384d8bd9c6bcb5a1bb2ee56dad0e919614a1549b15b38c56d6b66448c71af25ea8e35a1c6d08448224c901552326ccb68463c32d891927197a1ce32c18e27ccb18f0de31cc55cc1922ac5e9964485e82a99221e638899aa4d82d6529531142a6354a56ec2949d089324bf06bd7b0872258f1476ec648cb38d994cc2b6c495315b5e426d331732b66642fcb58ab4cc891965eca19a23366ecb98dcb9633665d231af2f22f2c9859c32d732752314713328e91b760bf6fc31d93396b1b121d566448c35e4d9c964dad09d1d64cc4cdbb1935e58954c32ee4862db91a3674d6b7615e2fc8787590f2943ac376a9b9a316dc93ac48c599b325775256d))
(k 9 15 0x558fb2dc5f84bcbf0bf2dd570449f61461f65b9862bc5fa826888f2f68d89f2229b89f11b146a092e1bc4dca08f248c46c5195625e5f98e11125e5f94308d8ab0ab3bc479a22f67189797ea08a38bf2829199e528a385b91b2dc2dca310e28255d2f25c2dc3ac2ee4aa36a09566886897e39c5cc4a82251b2ac1790e358d1b11b226478f3504971ce25e5f99e19e0b71861c66392e9b8a117e0894dc5b83ac4aa8e28c7b2ae7392f4441e61e6a099e2fc51a465c85c86797e17e9185e87538c6481923eb2268834c71ab63ac648c98e30399c65ecbd33c33c3247748c4ccbf0d435a1566899e17aa088d92e2867593306491b17ea0a46d08918a10aa2ac6881d4a325e44ce7028d5b19e738ab38c177186aba26063a8e8894314746c5b90e698888888ea5f9121ce1a22fccf0d0a2246c5f8a325c2fd231531e64bceb3140712acd10d13ec91813e5ed77246625110e34bcbf14728650491828c918b7524bf33ca55b41f634c33c6255b0cf29c21d435cc2eeab9c62ae21cd10ab294324718fb4bcc296e18655c30abd98e09519e91a920a54dcab044875524d325e1a6a3a221733240753bd850a392a29d7331c6143b848d730d31862e6558ee4a8559a24b831cab1a648c890a713714e30c95137344649d60c74dc5594a798678444a52ac7d8418a711e30c67a461c62465383a942344c928ce1))))
(br 102
(br 198
(br 116
(k 8 13 0x34838d0f0b521ec98274812fc311226642f45a8911e132617a26c618cb0cb46cbd6c541071af662c65b5a3169baee6648906d27c6111215e408910551971b15cc950a71de26c9d065224c911b1a641869864a9246871a6e33218954ca496b3323297e11b0612bc890d89122c826c2bc7b23424a9208f2245f9491b446c638309a64a8912d5310a72fe2ee7784797f2ce4dc539122ce19b4dd5717b2c6312b3b763320a55249993a15f524bb8a4986b1afe2824cd6b2fc1a6778d585ea82524cb09f1de4d86591b31c26c6594e17b55c2666588b624b597ecb8778c782ecbf19614e63a92b187785248331c524d697e4e8658ef46c2fc32c5f8a7525995cd23)
(k 9 16 0x53952664c91990cf2a50f044996918225990b72a4d311b1c169432c1732555346c3245f8cb4bd310ef0d132d23124528b98810da4c42a4409161721a21233254923433c8107991aa48bd324408b1972988989221e62ee48ccb06728c58c9896e448ca2861a27985a9966986e4890cf2d41b9194bd35a98a3612f1bb25e4c48912446c5286aceb620659025a8910469c2328950af1962e67984aa36508798b70e346c11a5a99616e3cc2c65a9961a632c50a361e61a68d8cb0d89964bc79a9232aee4482845246505796a0af19549224cb0cb34450477a36149194b197e918b988d9972844bcbf0f32c646c46ce317ebd82628d9425a85a97b1e60ab2fc7194a08b2d4bd9d654826e7994291850923262292664a532c28651825e7597e1d6cc96e1427985a8999312fc11e27d4948c2f4a49a6658cc838d99196a094346c17e5b8c39465484785baae16ea185f88b28c22c2d491ac6658659a60795632d421dbb2f4cca36d89122f628646d771d648c22417e44a4617e529966886a04e8d332c122bb96e448244890afa5e5ad993ac52523236236236448a105591e20c40922988468cf26221e34c89044996918aa08b13158d2f0eb28c20436a360bd244408919426596a2eb120af13e2444492a08795e2449504f8bf6b426c698e316e17e618c7254895dc50c254a1ae60da15e4a9c606d38c5089522412aa097e6785f84492acc80c93bc9519626dc1095112d683254166412a2c6b5b82266d685795f282cc97e9182fc0fe5f892918ab99e16e2fe5f85a92315715719cbf0cf16748c8b04d96a2ae4f9a6d89121a622c508ab850ae60bf2857f48d990a5142348b98664bf48cc9524d5))
(br 116
(k 8 12 0x9d8e343c0f2ab89f1742fccb5245e8891570cb5244dd7b13721e5eb5e1e626c13e4d97b43d9330455c30c7184498ea38d315f2d6578b718ea38718b9a92a9a1e0a527ca997b2fc26c234bf32e9d85f53b4dd5b0a9ade1de27d5715e13e5f9374c4136bd8ad8895fc62c28e3bc9b5fc9bb9a0d19de6186994e2b64d82249f18a2c6a499626e2b64d98ecb829c9b0bf95f2de4f9962927784f8a72ec27c26d4709513aa498eb9818ec490f58c4c43169d89dabebf85197f52429228c41b1254dbb5ec276bdad617317b2c65cd8952461837e9dafeaf8af8c34dd572fd23)
(br 96
(k 8 14 0x9d31e246136176878b79d632d2f1672e6799630caa462c679af625e25e5f92f66c890eb57cbe845d730caae65f52f04dae6af93e17e57ccb19b5ec2b632c53ace57c4d82fc9d09b37eddafa91aaea484d90f1bb33635497ae623ecb87590f13e0dd93ead989336a495f18ab9aaeff8bf8eb3262e6ab91b0699a2adba62ae29c244ab32c0dd93e658a755d23047ab61d611267a3e1367788f99615671af6a3843d63029c891bc5f85f88908d2b691936ab855d0f32e2fc71af69d80c52fd231e609f26d5f55d37)
(k 9 15 0x11f28e17e48c1867588916b4c4b705ba6248d4155c2845cd232b624644a3617e1733165acbf4c52f0b71960bf32d4926e0b992a5084486512a698329561964bcbf4c42dc7985faae7582248f2e63bc798688890891545246532d230d114a2543445ecbf2dc62cb99420bf55c3d87991e44847cf328c18b29c2ece343c285630ab93e5fa5e08921c48d6346c16448ca10bf29419c6998f2246bcad855b1ebd82e6918d317eab93a0c748c5289d0d12ac5ec5f942b19961ab1212319e2a4c50c5234448988a38a39d64c45cc98a82235572dc56c5f95f5ccb785ead65fc29d6348c0f26285fad69899634211a9882dcd311a14e649123151b0c396f3ac3acbf262978b18988eb13658d2f0d315b2d65f851ca09124c42be29c8948ccb03ac9d2fc9194621e1124c4bf4bd570cf2622464382853158d1b62425e4e855a6256c2344089d0e32a4688aa28231250465aae0cf4ec56d472828d84dcb73cc33c5bcbf2629791213620450840a7614763dd926e62b3a2e87785057332c718559361c62ae5f889855a3e38c5f94232e5cc9133c5cc1e452a92d082fc459422dc505a1046d1f28452b26448ab8618b715e11264a8e4ec336ab93b2fd5b17311e32c2bc9b17b0af3bc5bcb9996a38bd8bdabe55ca097e0cb17ed884f88f013aadace5cd891cb3366ed7f2fc6246ed7326d5709b0a52ae37632abf9125f8ef5ed4948cd5))))
(k 0 0 0x0))))))))
(br 174
(br 160
(br 114
(k 7 12 0x8f82f5990bd2b5235f41225eb0ab38568d23843858559c385495d4316b591f33448cba88fb0ac48b984298559cba9aa13762d7b63ccf2fcc4a461726a8679962dd672e60931867c85697333c758a49968f8b98c198b2fc2dccd0c196eb3a62ab86a5730af3125d45e85a8c309995a348568d116a57b520bf04e9962ec61b46918d09a916ebb97219636a37ac48cf2ea569c2b3a7230a10a07d96e3bc5db064aa625d51b)
(br 90
(br 152
(k 7 11 0x30c8988fb6a2fc1d24490a3a4b38af18d33e1d2daada5f9730af2ce569961d238a66cc78e959c32d136141d2c5812a74b162d60e36d58b2dcd30d32b44eaae1d22a63066184a8c1aa6698cf47c6581d28fb2e38ab699a38c32c61865b1e0e29855ad8b33c5acaf44d1b)
(k 9 15 0x9c8cf16e3cc1a615e4890a5685acd51d228c5d4cd091aeacd95f1469c8bb89c99eb58b75b4bf05199e55ce30c48ee312142488b92b42da5f56b0b9624bf0c599b5b57532c32c798e79ab196b69b11751d233665b121aad09ab2fcd49b119b32c31e659223856b614312b38798749c62da3a4bf5d40b1adabab1665a922ae19a33c59cbf15e6591b16b2845b42e462d6d6d459d855d474ae60ad3843cd850ad2fc2ea6a823cd319b31c5f8c34e45b8539e6b387999a0d33e4e94dc1676c58505c99618532d67065b366b45dc6794219633d671e5a10c5bc2c48508cf1963ac19e65aeee4ada1a117734d6d186172c284b99674aea0ad17e6797330a19e614af99630a1a619e5f8af5b41722eab699e3accb62c30e678284cf34c57985066d7515e679961965bace1a95b430d771775ccc29d2b58bd8bba9236ab98335495d45ad6755c1a1715a90c5b1e57c385af6d42dc748cf61460c5dc7c96957c15e698cb63c30c6b58b0a16bc38a2ea6bdb534a6a4a157c2d631eaf95a30ac48bdaea4799eb6a368983a5b51b559c568678c91427c8b399e15e5f8c1b0a17e9f9aa32e61433cbf32c09b15ed08f20bd8f2d0bc20a10e931cf90ad33c2eecb9963adc95d41d244cc3196342ba8b49a60f93a4c71c50895d438aaf8af2ea5699e8d831c9f865aee7486b4c1abe1f24fc758cf5acbf0af59c5dd754e56d18505b8af0af33cd50b699e2da62cd09aa15a2be25ccb1aa34d8546c34d5744c15a1a9284d55ac27e418568894e4cb2aeb39222721927486785797e6a815e33c6559c568b597e658b996d5d4b91490694e907915e4fcd55b45b5675ac1aa2e6e2ada15e5cc5b4cf65c5b58b46c32e1d6e48b9ba2b6aea236524953351f))
(br 106
(k 9 15 0xb38306392ba97e23e224a30fb2dc2bccb0f931d1f09b1f22bcbf3a421c568d109195e2f6ba8919865face16e2fcb58688a10af0a35d4bf0c27ca261ecbf59da1714f944cf965d1f6956b3520c359c89832da15d58508faead386385ee0d5d43e489b4a7859d11f0cb5ec63a363c8c199f2ce5d5392756d18b2f62ee61db51236643e4b48688e36856d0e4ad2755891a118731e6ac6fc47da1664196d0b62b59896141f25085197b196ce831691b3a62415e91b424a9b51230a112ab5b0a0c492a91baad48da99d1a11a12e6b68b6ace8f85ed6b3122d6236618c709534e5ecaf47d8560c224518a11b50a16a4b68ce942b6abe8d85cca15acf92d25b8614b72b415611f34cb7224cb11b2ec5acaf08f95631609f5b55f28408962ca10d16756b17b59ccf44c91059da9254da8b98624952da6143cd9d142b388d85db3a2bc50a264897214247c55d370509a96256705cb422bc5cc246c497e38c44ace0b959d750cf0b597533d7344c2ea48cbf1122ea47d7362c1a67c97727e48c5ccf32ea9bb3a0ba8e95dcb4b3a2f6246c497559c48cb3b162ce8f88f88daee13e9f9691371572fd232eab992a12a1e45099d5242fc38c27e4e97e1f24d8f22466485b847d6b2fc3125faea4483c9721860f238c4f97317e023da15ec455d44499e15628d3f16748ca117316b44c6a5671c6489695b4cd)
(k 8 15 0xa32c666a361362fccb8cb9d2ab85a58b2f63a419d48ccd3cc3a5394dc6a432c639d20d49d28f91346c0d495a65847da93a56b0d323e32c2be65a268d8f21c2167384f36646648d8e9624cea3e4295f31e33dc318e6acbd842b6213a34c214af44c056ba24c4d3254688e30678c79a6b58579b151c12e5e8d10872b43e4254cf63c4eabe89a3623e344214518e112a2e46740cf23cd3214ad59cf324585068ada18f5b4e8834589214ad0bb92359c9519d0638cf684952da5c82154917212332c59ce8867c67d1332d99614e119b1bd38a5fa72344f0b121d659dc90cb68459cc95b43447249cba2324725a109199632e9b985075a26b98e4ace708b96746744dcbb985384a492a4e833d1332e62c3cd3716747c2ee344748bf2e65b8508953cc224cb52411f0f2d092332c0f2d090a1a22241d234444bc2428a162411e4e9677256d33575))))
(br 180
(br 90
(k 9 19 0x9998b1365688508528e658b695b26e62cd555cc48c29315ac5e4c593144433c51ccb47c30a9b89ba3e798714c48d6a725fd6d26e31e4849b98a2da60579065d4747c565376d433d5b26617f44d470b3aae9d8b39e6b68346a3a2647cb38c2a76c08d19771e644c32d1f2e447d590c2ab29bbe63161131952fd572b2a9864ad6988a98ac8c5a6226e62aae2fe26eaba662da2fead91f51c5b4b3a76de98230a5b4bc91f1311c6131334cb1bb2fc27c65a3ea98b3a7617936a2626d48fb16aba6e0d28bf56d6d18959c47cb3ab22ce70a72698ad8bf2d62b256d390b39a68f832a9c91156de11e14cc9886bc8896b2fead865d6b47d470c2a222b6b5b7a2fe9b95e2b64c42ce276c29316ecbca2216b51c4453b26ed39892fe0b98e32cee2ada5646d4e11b5655390bf89f4dc5ad1f3cd871831833146bc8f85c8679c2655130715a50c199b7158f2fe31ec4997346899bb5b5471bb153614bf973564384b68e32b29c8ac9b559c21c324714d8abe71a768d84e51f2da44447dad1731bb5ac2625f9792e6888d533456c4c4bf08d9a68f8e360c26ebf88d97f5b55909d8cf2b25dc2fd116ec444a3088aee5b8af862d115dccb065a226a82bc2bca70ad19529d7734c628ca99235414e9195f32c324324b718b57ce346c17e4457716ebf85ddbb27666c659e60f35b58959c182ac95b26e2225f88d86a88db36c698959c306dfa3e23e4dcf36153f)
(br 98
(k 8 14 0xc16746058518532d5b2e61a62fc9fa62034ca399acea3e0d115a9d93313b4dd673cc324798b69373543cc5b4d52624ccc10cb0cb3cc6aa7ebf86882dd37334334bf0792b46d4ce8ad26e13b26ece99a12333416e66a6e42b322625e4a38e70bf4ed3b1263cc5d85f93e2a617e4f96e16e6a8c70ad17e31ce74dcc10ac9962b69d8d38335a71e6c596717a56469d734dc65cbca8e69aae0c1564898b6827c69a266084a869a26ada8e1a61e62463057716e57d6707db0a59d594fc182778c319212269a768d8ad8878bc9f6518b99375641734dccb97f564bc8ce9a55b40a98c12ee69b3a9bb2a9089b8ca8d22ee2f2c1ada17f4dd592fc2b46d4af0bcb3611aea87998627ebb9c217736ace9c11b5685590bf714564cd98f2f27156d0bb9595ccb959d39)
(k 9 16 0x1111965e8b91a213b68c44ce7236226b5834d4747cc1060ace4dcf30d10f330521066a7e4dc3069f8485574dd8b0438abad6625bb3355b2b24848989c87852130479855d333353767467417e8891b4ec15a3051b068b3a32cf34fd6708d11310e2d65f9673053118b3320cd674674c915a79851c9daae60989089b5e0cd1a6b3a76888b38b39a210e60a3617e304908d14e56d1670bd56418e5acbf0b5a8e898b5ab22d6bf98228e65847d5919b18948d670304d344d472a64ed1b1590d11823129bace79860a42c290a03259d654f3038ce12dc8d8b906992e31e8d88f8daa6e799a217a88834c9d8c359c9b869a625692212334459c62d3765c4fd73026ec596eccaae2b64c49fa226689b860cd31372b668b2a2365c8ad9792ce70a721bb33c6386189fb361869d95346c0d347d1b69c6fc889531ce5b89fafe26244c8fad61114fd8916718348c62d1f26e79869a42c292a05f8bb95f32d1119d17e79b3ac588895edda761562bc658b70bd9bb31677a768d82eec5b763358906097e998578c9316bf8da8da97eab82b2908c18c6972ddb6a2b53959c0cb19d34c7da8e36a1a69d83ec91b769face15e34da52442cec593315e1124e44fa8e2bd130fb2e44db1e2bed2838c4fca11366990e27e4ecbf192608a3855c9f97e4cd673356d04d9722b4c08578b5947242d19331a524261cc0a760605212bd4731d9d13b28e236c1813657922dd85fb4a16768c21cbf136608999472ae6685798e3256d06389551c9f839d3f34ac58a3a424cd8556c564668272c5b2a564bf82bec5aae66b6a0c10c12e4ad93b2be1362fd8b55c0c162c9b18b172b99e6ce8654912b45fd854dcd5)))
(br 210
(br 155
(k 8 16 0x61aee16339caf8698e95dc48cd8a7e6aaea1aabf8669590c299b5ccb19770cdb3e3ad3f5d42de60a76798314f92f64ec1ceba8e53327595b0bf13ec58bb2b61c6314ba8bf5ece70e766c2dc738668e35ec2fceb17666d5f05f85fb3656c2fcbb67c2d4334c548426c5c8cd09f2fd7548c5ecbe98b2f29d9822f60e762cbd9f21f23153b0c16849885e53b56ce909d9f22be2be2f69d9f26f59d2b619d6a5230acb4235291b6a6a8175354c4b1666cc10cd93e9185391f3acf355c2e4704bc8ca6d42e51f17767417ef281cae8972ceaea0d2628bc9b51236a4314d485dcb72465c97e4a80e32dc5f84b986ad8bb5dcaf9d20ad9a24a869830d5b244b50bbb526a8bc98a2eede9954841d2bb88f8eb11f1d2bb83565b8f332ebbb3ab996356539)
(br 152
(k 5 8 0xbf86587498d34d8346c34c88b3a1cebf8f35cc16a564564c146cfb)
(br 143
(k 9 15 0x5d42ea558af0ba93e1750c15649f614cb0608eb27c355852fd6b08daee33c3245b83349f33e5fad65d479ae60cd5cc489a61a22b615b2f6b6aea2ee1f6adad61f6c4843d5b675a90af87d9a28d8f35e42f6ba97905d56d18e7da362ee3e487ad6cb8c18608d3564314608489aa12a879215ac226b586396b60d5f1e62b2638c1142142304cb0bb8d5564b53ec2d5870c70fb60cad9a63325650f5d43ec484c1abec4b0a35e352c286283546293e2dc68a260a32f66a8c71a2ba8899967d8af992bfa8e15b34c2ea5ed6d0d356d0f55c1d25d5a91735645b45c9830b9aeeac97e1775ccab00ea608c532c9f0ab35427cf906a59f0ca96d5cd8356cb70bf8bab3e2e660da756cb19860cb1aaba8d11753144a95951c2b260abe7d82f2bd96b3166885ad6d3166a82fd7b2d66785d4cf1f235427457aeeb985f8688bf16a16a6296e28e638ba99eada1e0bf60cbc96315762c57c679770bb9229fae60caae65b5830b75dd5b34d39)
(k 9 21 0x2225d43e4314eb17f614614d796aaf86299d2ae8782d51b0c2ad61822d57532c28c5a82846293e1365b9f26a9f61ce2be1ce75a2216e0b5614d7abe0ac9825a9a68d8cd8fb0b558ccb5e43342d462a421ca2d46297e087aae5f96e33a5b40bf3350f0bf3ed6b061d855ad213542bc2bcef0955e4304658d88bf97732c5fc77936ceaea23635ecd9bb6746a56d12aba8d10d399646d850cb19a19a61afe47813666a3632c18e4daae30a2426ada95d4c50d305a8c534da91216146bc284d35d57d12318a64860c8f1360af23c5c8578ccaea5089098a6aa1e2ae5d455d1303057955ca339c3140f261443d992745b4c296a3057511b09f17528c274c30b52dcd544cfb51c3ec0b555cbf05aada448699366142259d43ce9117065a2e2fccf9753ec51cd31752fe73a7e17e2ee6a9574cc376bb8d7b060f90cf97f485a95ac5fc67cb997f60cb717551c2d53b3ec5ac0c15b56b3ecbf1ce15e11ed7873afe2f26744cc1443553308f2d49509567c6fc6fcef2fe67ca36a45e4d4ae6ba84883157931661cb997506596ac48344fb18ab586a82bcef34d776a427c578cf1963456d4842541aac18bd179194b918a38218e62b2a32a0af13a3c8c118a3ce5ab8216a5dd7918b2ea315995b4bf48c08d344950b70af1952eed492a5b4d517a1aa5c8468850692da2e44e9aa5f82bc8d18767c3a45f8a360c12246a426283449d04e8cf254b91a935575074bca34c1a6bc92a61c1d2578d331465cc18bf1a661d6d0bf27409ad48e8ada315752d50f4e55b))))
(br 190
(br 164
(k 9 19 0xc96557f19a314614c486bcd586d1c26158956c988bf9825a8334c5065a46352605892e65a8bfb0a7981e43896a394648cd1231235ccc509518a33216ac0ab6748c08ad8c086ed7759c6298b48c678bb992658e12b4091ace62da90756541bb48ccb604ad0b50eada84dc66b761c4c53043166984d89b870ace568cd48c304335231d6b99e6ba8638ac9822ce0bf59d31079182e298515b185565e515b6f43040c156cb3b76e0859c55724bfb2a1132b4b9985384b515931230431c9d5d40babca3c86ec656d4b50bc8caab617ebb8eb43c27411e5f879195665bb18b26d23254cd17509508f17759ccc95a2ce60b2a182ac844cad3842546099a72a2204db76334565791234dcc10c166426c2f26099a136e28f219213a698665231a6668c525432c718bf099302629b515b0e148cad1a919e15a1c56055b35ecd9a10a3ab6c48adaee3361672b55b1969184c8e93e4d3095091b02302ca8e12b49d06a46b08998126c8f0c359c59cc51541d6da99b56411e59c4f8aa1c646b2a6096a07399b186deab62b66092334cad196384648316608e12b5b51810c7060b76699362ee47c32c7598b605b50b387389f62c8f8aa56875ab214e28448cbb8cf2b4749c25a84d8bf1426d4cd11f018656b52654709a6ad86a58b3242b45a8e133c664cd0cd19247ceb0c09672d431c679c2335232541363ac47cc36a470856ce7604ac84d9821e648c60a6e19643c91937137304cd181324c55d4067a223c99a26426c2b24d89519e2fd1109932cb508989b26448c5b9375d4c507384d9a61ce61ab62ee708f91812f259d230e10871e4b399e5685f97915a62cb385f8cd314c139557)
(k 9 15 0x2ea5cc1a617e91b8a0629a6e296a2ae72ace1595cc6295937a6798a2e4d08bf48c7caceda8b39835e41d25d5771773043ac1d673b161cebd86d59b2f6608cd831c5facedd82fd675cd2355d3705f86295a91ab64c4714da8e50b389198a62d571e69b93116756d330fb0cd3e40c15fcb50cb98a8d9571a32ee37ac1a3e15744ce55e403a589604b57142d4628e965444ce502bce922622647cd68604d318274831c658c33a521714b51131813a4c50b70e938c4d92a46c6584a9d2f28fb23e18126c6098a12a1d21d26991f484628485f119714647d812d4ad5d5a90cd0d1b7a2aed48bf91b315c51cabcab6a383ec3ed1b0d49b12bc8797f3a4c486c4ad9832b28daf21773ecc48d48cb57c1b12451b34c46d5947d472624cd850c3139236bb82fce530a0fb2bc5f96a6085f85a9110e34e4d333c19e0d329cb50d319e72814ed49c11e4c52b416a395110c51729c8cdaae5f8cdb0a17e0ef62cd1ad64e433469b76bba460bf304568305775ac654e930a0bf2542fc668918bf59ce509b1b1614b54455b091b3656c608e74dd3b))
(br 100
(br 90
(k 8 14 0x1e62e626235abb86b461b2aad9d2a48304e92b6a3839ce91969f8568246b6b2aa48a39816d4d51af2da878c516d3ecbca8e32c3a55b26c538fb06797f48ccb05797f56d735241965b4fb0f35cd3f0525230af27e7d95f5dd670fb097112304ad9d231429cf34dd750cb0fb1a94fd6713f1965cd5b0678eb1f69f94747c4fd5f5ac342ad93115b14915b4dc56cad43c2b4b3a46de8bc9232ce15a27d3723e0e90cb47db52daaf9821733a448d792ce1955cd3117347c32d5f18b2b62b6bca6e13e29c6798a698524e915b14932cc507598a9b89baf259d7555c071b8ac184a99a38a62859cad1ad25462b2a5d5730a71969185babe013662b2ab997932e98aa630e30eada8e4ed1b)
(k 9 15 0x11f1672b4908991231a12622b49d3cc12e2249d1494c4e90ad9d26689f8908989d22da2b4c152430e74a8e2e62b448c9b1214dc1e69b9313a42e679996ce89188fb0e5cc66d6713f4c56b13114917f48cb3b5e13638c5f9310bf3059b15919b2ee34d490bba9260ae609f136da84f8bb16e1cf234f097ece8954dc60c304e92ce56aae42827eb3a4627eb9a36091856a1e3ed4756c30466a7e0f31963059d0609965cd6d02847b2ee4e85098239cad5241d6172284f36740b893a91aae5687d8a13053716d16e878e7304bc8bc9d2cd874b0e1466a4fb51cb385dd672da9f8568e90bb9de7096d13e6584f97e9182fd9b08917e658304d4aeeb69f61e6c38654ad2dab9a920558b73cd211122fc388a119a60b3a1c2568669d29b90a0e91a95e5470e916e4fccd2662eeb38ad8f31773a53709d0cd3a479a920e9604292b38d095b302748aa9092aba83a426d1f15417551cb9b02ad8a48604ad17e32c5acc359c56ca148c4dc604caa92332ad861d5b0c0ab6a384495b2b29b8bb9755259d1672ea0f2a482bd4756d6d0891a21424849b16d0ba9995b5490a4b3ac097e173604ad48c47c67448dc104da46a4b02564952742fc224a30518af604ad18d254246634af0a35d56d4fc17e9185d5234dc09d12622c5197e91ace17e8f85189f84d8bf5246a45fa6e9194215f59c5dd3717309f146285235242ea5fa7e4481c6a39372768789bb0e051ace5f85f89b2852304aa924fd7356ccd06d42bc66957674bf59c5249b08719a1565f833aa4abe5cc57c799592fe9b9368f8524870af59cba86185f8ef48c5fcab9754dc38cceabe668bb93719915f604ca8ca26eceab250857d1f11f1f64d8e313f1772eaa491f2ae2ce47d5f2fd6d304d50a301e4ad0da618cb34c34c154d51969185dd7528e5ac10a524550a4a8e65a46578355590852bc39c56c4daea55c55cc315b32c5525c5d4cf0b73acc5))
(br 90
(br 240
(br 155
(k 8 13 0x6d41a954c54cad97f7149fb1219b565b50d4b165fc9db2a74817f316d4aee1af54cd0aa6625a932aad9d2314334285591591124fce96d46a46a4b90c5564c15d45d4242da9590a99770ad35455089625756a4055755752f61d2565732feca8ba9d51d2564b90878b71c64a9590973a4e14e43a42452118b34231614e75aea315730eb182624650cd17524669936798da99527656c1d65ece70c11a962c39ceb57c30c6a84f982a9a2618b654bc862d9536a6246a5792452118d2e65fd590a12f23ac654c50c4b525645ec629721c6cd9821d6c595b5d557)
(k 9 18 0x27e4e44e46a4909f6236bcb0e0d6b52654e918a1d270b5e61c62aead484eb2a9c8748708eab529caf235e1c2315394cc684caa768781c251c55d3b5e5bb1392fc04a8c495ed797f4e4a3aea2765f8a399ad4a460376275752ae5ad0f6a42ae878cdb2ebc8d48c51bb5e4da9a332ec386bda957c61c6a55f5fd4744c1771d67d86a8cf43d471752d623615e658d7982057b120896a4cbaea87887b0e74a8e032d756bc32c5797e918c48bab526550f1ad189714cab0e9c8655392ae9dab606a4d19822ea67b5ea39a157c9fada0b5b520e9654baa721754e43849f97560d7956c2d60e92d6d4a72adada2ea99ae62b655c1f66a8cf11b34d870bb8b932a5b4685595cc2eab58bb98356c19ea395b61d0f4e45e42e6ac96d4e46a462da155ca9abe1960e91a12f2669755ccd34fd1f0714e908db625ac738c560c13a63d95181046d6d6eda11575e5c554d730e72d6564fb16b23691a620c15b40c095a5b4d50b6996c4a461235b4da89f92318a5b4cb66c5b49fb0e16d60d735d443c38a56c9fb3661d8915b0cd97e38cfb0bf026c568f6cdab613217e669f287aea0f92b64fd752eeb98142c4982af9d2091aea624cb23e7984a8cb9736d4262bb95f2e63846d5596341876d5311c2d08668e9625111772625b4262c18cf34c33cda9a95646d46045cc62d6d685131b560c342c5a423aa17b485b56a4306d08bdb1a66c304da9d6ac8e157c34c34c5dcc4b023855b1d62fc5ccc3056ada384cf173336aca1e306306b98ba85fb1217ec1ab62e63125d57f32d2355d49))
(br 260
(br 155
(k 7 12 0xa48334285595d448b6a0c32ecc595b5dcb71772b65fce715b0955d4b982557562d532767489f9b505c8c35d4ad13f62427c5d4d319a4d9e60b91e55dc755955d459d8d0c115a2ea4ab122b617235290aa638454d8f2eebc85d577565390c78d0a76bc8315a162cbf866d8f066a46bfae226233691b1a37aca869890b7a56c34d8b0718bf714ca982c4854cc11a32e631edda462461236bda91b568475b361ce3155b5d557)
(br 145
(k 8 14 0x31666834c6392a0cf1821894e4cb1aa1aabfb5290855da92fe6686593914717930e136d7ada254136a398a196196b68c515e315af30e4d86792a32abfa72d4aea2ea2225ad3b1894e46289d8658d38bab5e57a72b69312fc2da9c9750bf1d15d4c51954cd7356c56c56d81262222668668d55fc1945dcc532c2da5fcd51774445dc634635955fc5e58355cbf0bfa421aa32c30d7f2ae5f95a1312fc35466aea32c79860cc697eab8c187256365460d8d5fd735240d329c3165799656815ee285caeac48715892ea634c3ad663da92e603056d5fcd52222da9c96b0c315b306a4aae5f85785b539157354655110af5ac6697e1a633ca74ec2bc08d21d890a72e6bb99611a11a6599e0cd354bf4fd67)
(k 9 16 0x175524bb8ba8caa72ad96b14915b30cb78ad85b5493e49f23e29267aae0bf6a5530bcaa630c6c42f2e2b42376caa361532b5112d69884a8d696735a4a8870955e466b068d88d9d214e6d51108719aba84f8af19679829d672b6b585b48719a5fa7e0c32da5f97f2b2163654bca222b26bcadaea1822f288aa62229f93916d15b2621462b647a92748a3afe17352433d5b4449cb0e738bf8c48d495b5d56d0cb0e358cad97e7497f5245fd1b15b5ac9886aa6616b56d392761bb5acad97f2f2524b3a7e2f22368f8baa9228ebf88fad62feb3847da92922fe71ab64c43167486aad614e27c71a369f93b1f11670af04a8c56a49156cac8e12153961c5d42bd9535e3e475823e4fad645c73a7e18f3a53126615b60c5dd7f525733ec18933411e2ead79d2f28ba92a1d262835575018ed49813557556c302adaae0fb35474ad6b682dcad9570d561cb5ada8f856d575e54715b15b55c079132749875d45d4b75dc5dc39cad9d2bf83caad9d23165698703355b0e30ca3e48f3a4758cf66d891972e619a4d833d772fd115242d6d49492da9d8b996717761c23c715af3826c45d42ea314b6b364785b5756b5a91b10952daba8c55e45e4ba8e787cb8ab6b0e2e65d44e9876555b4e50f)))
(br 155
(k 7 12 0x5fc5d46ac7d8ab47ccd8cd9f6bf9c15658518562436a5e461aee27eaf865d79316a984a9493caba93b3a43549f95904a87095a5cd952f2ba8638d31c2c286695327ec49e62f259c748bc9721d570595056cc492ab38ad9d2708b9ab29c8bc8bfb6262c5e491b1a31a62cda8cbaf2d08699bd6246c4d09955d557)
(br 175
(k 8 14 0x196ac8cd16e5f8c68ac8cd2fdb51c69f85f8bc9c69dace28ebf86c4c493b2441c69f9c227e5c95926608db3632cd1a8e89b0a08d96b0e12dd3f59c99ae6316312898f886a9754fcbf13b27e44cb19c65cc33ea396b34e28ec488d983684ac95316b4cc9db0ab686a868dc9362c287496d304614cb12117f604708cd62417eb39132b28883a45d86696d62c7597e17e728bc9c6246394cb55d4918b0eb2725acbf2e6196c295301816c56b69d8551d1f)
(br 145
(k 8 14 0x2ee58d8b13f2c6bf9572fc1956ecc28d799b5b57f0fb5dc2ee9f96362ccb05d5396243624e5755e419a5d5491395e45d435ec4a72b697e1af242c49c119552434c5f850996bc8e085b5756bc2eacd85d59b67d7914932a5e57f1793824ec6554961c8f6ec3125e4d88bfa42a38b5a765258556c5245fc2fd832664fca11492ea4cc9f96b3ed730a70af292658cf624e1524384a71f61492bccb2ae569852e60b698d3557f0bb2b6ab8668bbada659391725f816d524d52fc312a49969981fcb79961965681eccb043996578b91c2334a717333c5ac4446599a0af5ad6d049aee33cb92fd3f0578c31aac28ad0a730a678186ab8c1272b68b599a2d65c97e9dace2e6334196dd85f97354d111675fc8d83058355d31)
(k 9 16 0xaf6bc3056f16733c5e46555b2da9c8bbab22ceb58bcaa62222ce55d771d23021bb6c58b11b2ae445a11832b2bcaa69885b88d9395dc21c9c8f311b3a583060d7946c950e12da655750b394eb58b58af2fc66a7e0e30a3aea899d20a4aea74ab62b6bf82f2a3a265fc68c2fd7756d112722f22ea6544857f2da2fe2f2abab2a4871a7e4e57339c16d3546bcbb96727e7497f5245d45d54916f5b427e74ab61d23557f51c4fd1b16d30a2b69f9675ac182a494930a47cbca8e1aaadaea28e56d7f0baa3e8d8748a3a369f85f8d316d51d6b61c9d84fd6709dacebc85e58756c1c6adada9c85e4b6ab616d60c242c19775fd490bf1a62ac5dd171ce9fae67d87d85c8c0adaad8c298747c60c5d55b06055b6256d15b15b625793a4624c08c2a3e302b6ad61af0d55b4b9aea5ad330a389b56d1116d55c04d95b2aecd8adb0ea3aea05f9af5d472aaebb82f2bb9d2bf86c49095a14226439c2b4c70e716ed78d7a8ead8baaee1c2c29d261d8903dace136ad8ad9592fd115243e4bb8c5a3e17759d731892f261cd0854da10d6ada6bd895d46c4ba9876555b4e41a132a615111576c45e5392d6ad8fb4ed0f))))))
(br 80
(br 250
(k 9 15 0x7499a09f1492ce9199a888246a48b99e60bb93e48c5dd73525110bb4dccd0bb196748b9843a662669b821c9b9d23349115926e758a496d2b29098232e14943c9b9c6222b98ad9d22b4e121409f92269851996b38bf0e15642b228ccb1e44442ce7d996122699373041d24880aface9f9964887919e70821c74922196998eb3048506797211b2442365b90a44434ce9384950910f32d660a42c287d9371772e627eaf96d524b18b92f228e4fc9d48ccb09b94955cd3077137614604ad3843849502e6ad8ada46569a63044a93748417e4f8a4ae657c56cd3a6e13f1e4e113748ccd0d324215f4fcbc8c497951c26ccc8bf1995cc87a9213e3cd373343acce8a4a661a16144859d5642663ac91a8e4fc242625235256d30432c1e4675992f26682495a7090aba85b59b2d619e39d870cd48c2422423a2ccb3aad83ed870cd95b2750f246b6aea30238c4858557c59c2eaad98517537659d6d48c738fb2be5cd3316715f3042463ed6724418b59d232be668afab217730eb585f98759cafb029d832c7f0e90568cb48c48cfb59cac9220bf48ccd15b09d61cb984e8b697e919469f857ccf0af48c428ba8d206918626d236545b4c098b1730bf48d332b228c62462585484c10bf8ca2246582fe998a36ecab9212fc31a18648d9955cbaae619e48c30557242af99aa48ba89d24233a4fc246c4a9231256d5713f292bf9753340c2304cd2e455c48cad96f2ee6158924413e55cbf97530413ebf975615594dcd5)
(k 8 15 0xb682bc43ccd182a3ab63069d90a2b298866889a625644a9335cc384609892fe242254ac9e69b85b45b55b23ea3875a7e2b20d2c49735249b982384751471a6196a489526e2e62e64a94915a7093a1d20e95cc9b8f62465191b1e666848cc10ada465cccd08917b15b43ccd51c304a4ab20918c13ad6d4fc6d45eccd4dc2bcbc84a824b3aa493f15719a9b8ad384855d409f16e4292a30651856a262365ac5f9750bcae657d5712328c28e2beabaf289824d134dcc10608bf5ac13e918a4ae665891a364dccd04dc9119a5d4c1091a8e65a4262817761cd78fb2be48d6d51c9d93f13f5cc2e6136af90e58c6045b5c50cc9c55b4ce8c4b52ba93a157304baab2246564850c12469082f65f8b997b5d42f6ba9733127797f48c32d5f335490654c155c1d2d4874b12312899223125c826679aee48c6253f334524da89fb2abf9590c11a1254484ad0daab2684c50cd675754dcd5))
(k 8 17 0x34c87a3e0af51c9c8b9a7eb684e58305fb0651834d1b334305130cb18274ab615a9885689f89fab674869a6244c5647557317e0e947c89b1e122b198226244c2d89dac616d51c6c53f292da8f22b65b434c913a45fa7e55c51d592624eca490a2fe0d34fd7317e292af90f334564748bf06a5633a55b4e42e6ca8b9b3a1594e56d2929098a19a066ae68f866ab64c5952544fc33c33d9b062a8ec38bb9a157c9193f5b43aa2b2da96d27e54d1f266b985f9632b24842beda99a275493542e68f817e302ddb0627417b48c5fb7615e8799a44d9d56c24609d57cb9a26ab855d133840bf0bf34432d7348c3d8c1444cd2b2a482fc5691b48c2b446d9d5cc1ce9fafe1f65cd6b05fa4639d574c4e5))))))))
(br 182
(br 106
(br 156
(k 9 16 0x26c9d1123c8ad03cace43c1e4639f652815a294e9644b38448ad21c21c650c5112294792442b45642b56732cf104689b0c585f9d25d430d6748c9d05f96748c56caca1e2e62b62b66397e7d831cbf26ca51e426c3ecb994a488ac8ac8cb1364e86594a074a3eb99672dc1675dc9f95f063a4657c878f156c9d2fc8916459c5d4d29c626cc166410e55ca30c10cf3c47dab210f0eab1ab48bb8cf2d2c882dca517e78ab250c22c609231e2ab8b4ac60cb17e7888d27458d4159c2ea23d0f1f621e14a7d8f15642149f90f19948c9711a3ec9f87da1ed2816c853c443c3c5a55d423c50ce70b73ec8707da1e21e7888791a4e94613621c2944484d91ad282d26090e58c58caf0af332d290a08d1e2ca87d98b6949d1691e2275752fd5b3445d43a45fcc719e1368f8bf58c47d5705faae0bf55c9d2ea50d6709b0c718618e30cb53a45581a24e9f6b38e30a0957274bf57c644234e90d30c127c0c71e4bf2942fcaf0fb21e2ec91946d2834a9197b0ad5a414610e5d88b2b50f1e431c5f8d322575048c31d0f08798e23e61aea5689b1e44684d9a615e04399f6e4b9a1eba848c791860f257b4a15e4683cabe5f857cad0af9752b423caf43c0f228c8f48c23cd308f2ea14661843abe18e43caf2fd912741f659caf90e18633ca308f1225785193615f2464d830c57aea2445d55f2b42ea57cc7224e915f38c1124392313613a6955f0618af90ee6aea0b3a4657c7908f21caf2fcb556cf9)
(br 120
(k 9 19 0x44824452a266288d85799a1124f9862ac738cb15e89857a3e50830cb484faee8995aa38b4856ace9f8ab97e2ce9d85d442a8e0c33eca11360c751cb38a3ab654ccb16b2fc314a9a6623e59c44c9b03888932c68459d5f2fd7550418a2d55911b08747c11e618ba98a8984391332d47089a8ea98bf1132b22fd330bf2d204e90e2bccb15f2fd75504456142b259d3f1131132bc558898b4aeab988f8558b996e89912a389b17e13659d3b0bf0b5a265fc15e508895d443a8e2d617e2757550456446ccface9fb0a2c8af831455d5915a8f8c295b32c32ccd11b0c3302ad8bb94a0c32844798215ac28cb44d4705cc9b15a63816e89aee59c890ac89b69447d733042f65798156c5cccf50c2fd3b18314314a899675040a15645cccd2d467cbf4fd711470af50c28e6944eab62b69d9410c718233c478af50ca316721c5049f97e061953294a09432dc558cb1ce1860ab51ce72866086095e14a5fa266885ed9909b2f655c63aea08f889b76a986359b58c7d8cb5d458d7f6142be89857cb70b7304639f632c54c7995f47c59c9764c59c6588f99a0d7a3e4497330aba8b19572fccf0f0a8615f6357f2de5ec62cbd8cc996ab9871c92ce17e33c33d4328e23e2fd5766c47c5fb0ebaaee16a9f8b386784499a2bc37e578cf59ccb48d49)
(br 102
(k 9 15 0x28215f6346993623e5c8a096927e5f9f228250c4cca1852a82e493f5c42464485fa822d4504af93f08d0f6058de15fcbf2e6112778929194232549048c699360269363c96a1412a63c97e0b517e294792245c9f2032c8948ca1089504648648b38d48cfb36316dc99617e77865ae691987091ac6675411e54905f8ab97b0bf274b19420ef48cc9524c105c8a19367cad2ba82a6ad9635cc1568f85b86991e28c1ec51942ad82bd5b38cc9324e917547c32cab15b23e1a6ba9421de186508e343c21e5097b19657ae60cb13631d7515e91a8e2e615b30cce832c890772846bc32c5ccd32849b0c138d7515b13657a8e59d69048c9b16b5cc31c43c63b52136b9ab624665a8e19e2bce30adad25f95357c51d2f03bd2356c718b48ad95e5f877a1e17eafa761365cc5fc274cb2760c71e4a519e5cc9f862d5f304bf04f86597322413eb999eab9a60a111e2bc6388932c2844e844ace31c578c10c7324ef0bd8bfb2a4e8bd87958c1e41e56329428cc10a10490c71e49d2240febf9670a15d4c92fd2352599)
(br 96
(k 9 16 0x54c9d85aa8e13b2fc15b6954744cb389d8cfa7e25ea3b0a228de88f89b27454c9fb0614714755d136944ecbf0ab97e50cb50a1b0eb3ae2057cd294238c4da26a39531474bc59d3b0fb50c4ecbf3e468c7d98717f2aeaf859c7d96a17e4ea46a48cd8c924657c0d7bc2508b56ecb18509922ce58cfb1772e659c59d7b61c13677967050ac613615e5fd632d42bc5d8508b51534cc9b6ec6497e91a920af9368f8e312311310f47cf91c617321ed78ada46cc8778e32e6c294212f43cbd8ac96a0389365a85093e898c79467d88788a48d9931e5ecc28b197b246a487d96330a1a9284f92d4790a11f6142ac85650f18e11f5657b05dca143cbdb322283c8b50b9a1e5eca11c67c8d169444c4d8d7923524c951c2929188f96a9f826cfb1f2344b9a86ba8ad8c91c61365f84ccbb84d9f2236d1a2611b68c2be8dab6c2815673a2668816e136c2afe898c2a5e2c6689f618e3b6266c28f909b345135d5471590bf60c1a2de88516a615674ec376324b1ace9f8b18d31130b73ecba8d2956688c950d69)
(k 9 19 0xb381915ace92264bd851850b99855ace92aeada8e4eca18c287da3e9f897844d732be678c284bd85326af94a065a5eafa7e04eaae5f8fb06399629462458cafafe5f9d22be3ec2945797eb3a46a48ad8bf843caf19b17f3ecad863ad6af9d2a389faa64bc57d3b0b3a463ec34297abe12355c978f21f648caf834c750fb24604db9ad0abe3c942748f297f25e44a9213631cb9a867c80af51c9fa5e62444c7d857ace8d857d475fd850e30a992f284af857a8e898508afa8e56c9b1912ce2e638da1316a18979572fcf95a42d257c342173685bb31e19eaf8f22a6b4a8223e9f8c08c49a9322a98b3ad2ad87d91f564744d487d84e9a531ec88c8a3e6a47915310f5ac225632261d213e8f89b0fb1d267cc70c75ad5b604079191284a519e8f8b972409b1e4fb05922450ad2a3b0a1412249182bc4d8a548dc90c28ba19e39c2fcb3a4644b020b9a7ec0817e5fc2fd813a49b48c678b99232241f617e91862528e2246648a08da8b98e33ecc28bf29431c62cab8ddafe58cbf1f617eb38bd9672bd231594fc2f662ca1ae65049199e3ca9228223c57c2b6a391f2ce0639d2a389b31c6796b47d5f2ae13f47d53047a46a4943604892d217e26c590af9632b4352644ad07498e18e30cfb2b51f6054708911e718b1852aa65f8b499115b33ec084791f5042fd5326c1672fc7189b58caf9572a6978478b497e9f86e4ad0d326c3ed811c6a18dc8ab96748cc38e6826d7b7257304dac67da923c838cb70b71e40d6524790fb4fcbf1490f261830c5f8ea03117e3a8b48bae483b82248733c30caf0772dc30cfb14108b1f6a497e0fb524a09472866985283795e718af95316951c58d4926c790b70a395e698cf17e11e618a38a194734c47c4799e28e6187d97e438c20fb47cb595b286186ab94927ec085a508c088fa8e5a4a09432e4f95d4b5)))))
(br 98
(br 156
(k 9 15 0x2be2ee518879d20eb33c6197e17e69aae3220a35cd750e960d4703c88a2f4b98214bd2fc5ad215641d518f6445ab36918f10c119e3c491ad61a666d6905fac6336cc82fca96f47c866cc31f269afa1e264432cbeaee1772fccf064491097214609a2b4ab22ee182688bf57c17ebc8b4ab29face059d691ecd314a24267816e60a422949f8909d60a3344cf2343ecb493e12131c678ac92134c1a2ac9212ce5589096abb8b39f21a22e630e2d25dd735644da42182749cea18698e716a0ac95e2b452b322a434cf91e421e10f1c48d18668811a919a20f2548b50a943ccf0fb16a7c9460a516e1772be65439da56649b0f92b479057999182ea8f91991f21ce4db4a4682dc7915e234b53a434a619790790d130430cd379c26c61b9a1e22ea3c81e4a51c439c1e4c35e4204304a50f2d2b321ce57839d8358cbf48c4f8b495e2dc57b3a2d2c08c1b529d8c1b4e306ac8c099357c67d771770bb9022445dc4094a78b320cb6fccd8488d35dc0f62bcd360d910d4b0616960cc30d348c2a433c34cc31e427c2fdbd3c43966a4af2d56b0619e23961f2d38e68c36fd910788b57d41e5cd6a55f0878f234c3525796a0f6664344b73c5775d430c37a5d5912d2cd8afb4e17e1956b16960c2bc2becd93617e6196ae28c3814a678b72fcd3a760cb66c7a5a71a917e326b993e1732946598619e2dcc98b9b4e7cabe3a223e13ecd8c3ba223e3bda75cc5f85299e38a745971a2b588789f15e30c7786097e33c3044d86092e69aee2e635269847b7665c2bcd160da54855b)
(br 144
(k 9 14 0x16b48cb499624656ce91820c916909f6a52332c2465a55b2fd751532e605189b48cc90b99672be91854d932be6096a748bb95f5fc33c32d23074b2ab98a98b9a46246658a50cb33d9b0b73363049185dae6bb83a4c5b6a182e2abeab8192a996743c5bcb39f618b5bcc098730aaf852850982b9a5ea482d4b3982292568b3b3a17e34c2fd2305691e3bc186cd9a72ee5fab62b614a26cbf1de60aae2b255c56afe3222eeadad6246324a98c296757c30d570528c32fc324ad0bb90f55c9b16ead9d29d8ad8a98d30d35dd690b5ab67d8758ad0f915b27c7cb362eabb95a15e2b4c112f3acfb0ad61c16e758c398273b5219a34c32c1e45096eba85dcd309f34d532eeb48a51f2568ad873ad2428739d217734c13e69b3661cc126c0af2eab48e733c5682b4fb294156b487db4a34cc13445a43ac7cb3a05a9f2ea9d20d3654ea8a9ad232a5a410a5784f9222d5d539cc119d30e0e734d576940c966d591ce1d63e4655a163c1ce7c8699823ad530eb5ad755cd43)
(br 120
(k 9 16 0x6985a5132ce658f302d2d699b46d47075a7eb593b033489a8ecc8a3ae23455711b2ae5ad53054dbb55d493043363725a5ad18f5c428c52b22ea85ecd16954315313f13f5a5592ae16775466a7623e2465ed573026f42be4d8abb2e2b4cb5244eda502b2c7baa61dbd1d5192b485cdd52e22262b2469a239da550d9d16b015a898d146c34456a86a393b27eb49670a311f2ce1a26685e4cb44d1b0cb1bd47c898c097eb58605911795a4b9a86a98a1a920e71a646c54d6944c30c46d6959c694bf08d9a25c4cd55dc50791422a42a4a50c1169164cf2046149f17a428c732c55d1f1e6b98478d2a3e146658ee1a613e2f44099656825d1319129c30ca31f6688b99870cb59c30a48ccb0cb5cd532c62a635eb999b18b33632d770cb2ce91aaea48cf85ccb5334b48eb17e9f83345199e1736b43365699131e5cd471ecb582bc668b726c2bc519a231c678ad5dc3acc796917331c14e8fb36342344e69af2d2678408d16455305795a26ce750d75)
(br 180
(k 9 16 0x89a8614333d2f08103c9922a83d88992f1571e58f0795e450c9f99227e55cbf215c5050c978f2568b3b6a04883aa26324552b42e843c648aa51baa0e725e3ac67a260cf324a307b0d133d672142149f97ece83d82c6508509cea382c63d9ce2ad4344c50d670c7a7651ca19462fd1111b0a11461a6ab863cd319e8d8f351c17939d472c6978739534cc34469a860a3aae4fcad1534bc79992ba86993f2762f2a1831e8d8cb14289a8e14332450c1a68d8cb63d47192568deaa68988d957286b3831e569ce57c64a5e2a64bcbf71415a0ad44d430a399e518a1a5e4cc9f95214733c798cb26628e97953614030d9b1e5b90a16454717350cf90a1a2628ecb899ae615a5cd2f2045faea5a8978a392f3441262ac73897345130d12fc344a9091aae4fc1a61a639c5b86289889952345470d10739a2d2a8617854c2ad4744c18e7390f4bc5d5591852265a85a9752fc5649784cd7544c564979572ea5ab1e1112fc50d7516abc8cc8d125e0ccae661427c9b51c50cd104fb32aba262fda51144bc2eaa39572a6898bf58cc11530a3a1e6745fa5e1a62e62fc1a6a3979664689820cb34c918bf67557065a7e2665cc65a8eba868a8604095b32c9b21e2a42b691ae634455840973065ae665d472760b79732049f50c0f64d95214e689a62620ce4085e55b1829d8609532a4bf444cd)
(br 186
(k 9 16 0x55d232eedd8c1ac612617e43c9194a21e4d85289b2eea488a0cf1cebd9233e41dc7c852885614a18a19a24fda50a9a1e1462a65fa461ce54d7305faaeb18a4873a66c28a486227e0af1a439c8785fa46bc8712c6a4baa21e17e738b9aae2ae699f20a314aa38a39335645cce68e6a4657d530eb4fd992840ad19e08f12e569a60c155cbd9331d64da265087d8a128c0eb2460d260a925093f2fc34c19eaba461492fc5252f09b2e6a19ce3c855d1317e28c3ac3accf4bc79992548ad8eb0c096732299aa613f165592ae3a47944cadb020e74bca9352182ac81ec2f90ac89520eb2b654b02305d50a92b21722a5816b44bc152c8b0a2c8978ad20406995250b2205699e2dc791821d5b90755e426c1e51f04f9d2adb0215a4bc813e5470f913615a3e44bca939d43058c793e4bb89799e2a67584d9823366a458d8517e7d8cd95313f65433cddab20b71963ccc19d6648ca8c358d7304bcbf5643049b61c3cc156518c332c05f9263c9361c429cc93a523524b50b50cf27e2863429f8a3aae524d35cc524bf0b3973744b18c884d8bf525530d7ae613615eccab6a38a4a7e918688182ad8ee14a3047c93632268a8e28e5dc4bc6ecc12845e4b50b558d4943ccd)
(k 9 17 0x39d3114918e3d8452a663893174378638f61ce4693614731caf06f136619f23c83c9721494c4c28638b91867c89727e3a8228a38f627e4b9221f209b4c42bc618a99367c93f1e43e4285490752a49f84593118e1f24d8f25683a8748a927e56922e28a485f475a92e28e28c312f04f88a74922c2897869aae3cca91c446cbe84d9490a4936aba460d351d7317e2764fc29c51c5cd4926c07955d3b1635249f97e9184fc48d5729c5784693e13e2bc8134ce90bf28e11a17e52a9203ca9251d572dd0f04d8cb48c21eadae61022465095f11a17333d7d5245cc26c34d7351d310b98b1b9a9195f19143d530ad97e2b6678538bf59d3b444cd15709b09b56c51d8f09f14eab83c97e6942fd6348c28e23e9f93e24611327d471632f2a485fa76ab9a62ae2c611a4fa925ac5255315b28e3bd3b43c51c55cd30aba26738a18cdad64bc7387cafa5a89795327628eab86f52f2c65fc74a921852a6b59492fe4bc525572d50f03a5d550c2a4d6831ce958d470b552409b0c71c4b5735535cc63c3a444cb3b1e5a824cb558cbcabe0c2ad64bd470b5a8ead897aae4ec3a47d8e750da5604c1))))))
(br 90
(br 186
(br 164
(k 9 17 0x8732c43996bb8eb0cb0cb1464499e19661865857a266084d8a399630a2ee659867d851d7f19e4bce30c11f633c9797e2ce50c30cfb1d62866799215a1927d87d9827386194734c3ec31c6685b9a67c86594a35e30a7389f0c954c3252f0fb30c7c98212f66cc4b263ac153285af1891d154d8b33c9fae62ee1d6648e719b38c5cccf038cc117e30cfb4bc79830cc13a4b3b0e2ee2eec58de8ad66c2b42b4a70cf2fc3ac3b88f08b2fcb70c126daf0614871cecd86058914766cf90cd9f20f926daf54c182d78c5b72182cdaee2ee3045f826c719826492e0c12c67194a748372b3af6192c58678c90cd2fcb3b5e18b6bd730a711e08b2426794235ebc8458bb976b3b360c138cfb4bd0f0cb0cb5e40b199e65a26d781772fd531792c6679963cd8b069a2632c1e4e33a42a6dda862f230a1af614cb7451f0dcaee1931f2da82b5935e438db91b95dd9b19b62567504067ace7986984d98e7494e0e955c5fd8b0e959cbf0c73ec1ec2bc31657a8215e31aa099e5fc62ccb97eb186fdaf33635e67c3c467b12a099559c18b6e465d9b59c59cc95dc14a67867ace5cc5faa606b58c6bcaf0af5fc59c3c87133cc332d23)
(br 161
(k 9 17 0xe72822d2504739362ae326ac84daa6b98d295333615966d8f1ce504979c61bb5a4a08b48b4912196528eb12f3049b09b0612841c4a50cd224e331e5dcc7936439a6294758699ce31eb980f6568b921c5298e38c33c759920e3504336b49895cccd2a461ccd85048f1ce352798a3196448a395315363c97ae615e2e46985c99e2267395a15e33c33ca325e71902ea8b48ad844ad23ac6093619a1123049b5cc224e30698cf21c6686995a1d63349b0d3136334891c6548698e7352334335730d308732c6691238c810cd19e2825a4811ce5cb5a09b10e69826cd36a45684f8439a6b985a4d330421c1121e4ad1635cd4133c3a425e4d84d91e638b91820ad23ccf39c0f6a08b18d35cccd060936719f211f34c738568979961825a4b999239c6990e38c34c192224e312f32c47cd35a439c699f256c0f26992f0d0aa64bd731f6609360cb1c639da11590609c697ad22d6ad87195b5dcaf0af089644c3829c71912b48a99892b4cf0cf29521)
(br 173
(k 9 18 0xbbb5e2f45dcf917209f48c9b0ad2466195f07c95a136b98af91257810e1ed2315f30c9b03c9365788790e1ec74a4611e47cc316e4482dc47cc313e9095a698748274c70872f48f1f673847c35a4384095e9083dace5699e24212310e699f22bc48c7c8cf30c734e72fc11e679831ce57ce3071a721af54c719ad153484c29d29985f835e52a2e3255f16e2421236b45eaee2dc48c7b4e42fc23e408afa422f53930a6199655c1ce2257b19638c66cc48b9b02a9847c334a10ad5e454cbc9c6ea9021af1f62a68fbaa5484391f0cb5e423c23e448c126c32ce32f40e23049b11274848cbca363ec8f952d6831d5308f34c678e31b95ec1728d8136638d31d44e8e311274b5a7c83ec5dc6199b2be8f99608732cd307b10e5acc11bb3a207905ac8716e6998239c61833687b9e6dcdf87db4e63ba232db90c364409b34d0f23e37e65c43d6b31ccfb0274815e21ca147c3368f99667b0aa386995f15f33c28c668e938c13e699f604fa8e54cd347c5acbf0679af2148f8b98f610aaf99639d3f)
(k 9 17 0x32d690d7a465f90f1731a1322c28cd1692fc2dd1f0ab63c5f9960ad2e68d99e89816932ca5172c283db76b38899920a51f2748cf16e7185e5690cf59c2fd231d212f5a446c294a133c102b49963a4b385fa46ea8284ad2ce2fc718568b746c186b39d27cac6a08305ab0658659d20cb63d676142b452b1e694568bd32c614e947c2bc2bca12f218654c74a3e5f83e4a1063b1e8f8c95cc0e2bc8a105b942659670a51f2749c6a0abe5646bd5702b431eb491ed797908f6b4810cd16934c6185b9d61791428d99e54832d770c11a632c32ceb26c284cf07588f15e295af0a75dc679c65e826c3d96b0c79368d8b734c738a998638c284cf177304f905a51b34c13611e27c7b2365ac5b9a639c619d21362f457ce90f11d22c8294791827d99615f32ccf61431eb485dcb49365e83525e9736bcb4aa609b15aea8d32a42b419e79821cad32e658cd5a432cc10bd9967584d9531975a5776b410e5686696e3042f25aca08fb2be644b998e749f20532846ac891e60d2ad28d8cf34c2beb59820cf46cc702f6df9363064383dac65acc716330ce9078876c8757cb4b366ac1f63c47b58c505530fb2825ed6b32d8547d470b997b17b32d692ce0bf1ad32d411f2b1830c7c8bb8f9734242acb5228264d731692ee5fa3e38d5f4e434257d232ee5ac2e6b48b999a2fc62cd305e9535a45a577153504cb47d3f))))
(br 156
(k 9 16 0x35e0d314133c504579962fd6348c7c8be8b1b1234ca0ad21823162767194e2466586997ee293f09f9962fc71abe242ac8909591361f255c2c67cabe2aec98d33a41a6af97e1412f46b4acabe10e5dc519021575a5210c32fccb0519212b2448b913f2d655c30d632fc2beb3947242316ab95a67a3e04198e34cf90579ce31e18b47d571952bcd3073ac61f2c796b2ee638b991731e5accb0a718b15e5dce315a67a422ae32ca30b48e72f42bc638c99a617f5a4cb0e35dc224cf485590c71a61e26788bb2618e7c93f38a1216d4af59d430bf0418af3e42f660c9b09b57c27c7c97ee29d219357c3da4220c57ce90afa42c58749212bc9b15a09f18913e4396b62c618438c357c12323cf91865797e6988f8af28e33e2bc5fa4615f484b732c6540f2e297e67821e3d9590af484890af9d22bc909361f25f82be908ac890abe608484af3a49b1ad2421f22e657d213a48902bcc323c2e67c9821865b97e6985f82ca42678578e908d2fcac864cc32b207730d6b0cf66d2132da5147121624c193b2be2be43c678bf5dc2dc679f21463a4e738d5b)
(br 116
(k 9 17 0x1422241c62fcbd2144915328217e58d4926229257d3f13f292504f918454c9104d8e3071a62b8a8e2be2fc879712e6a98224b997aa185e9232be9f8be89b1c58b19643abe61cb9ac635a685791892fadd9822624b84d8af9962ae6ec438b9b4e30cbf48c48cafa7e05fa4657ccb2954905f56331c58d492a618eaf82be5f4790af9832fa30875285490fb2d6a389fa86699f215b0449a638cf950da515b28e32e57d5315b15f1c6a38ad95f2461cd26c9fae6a989f97e5e86382d6a398e64ca1ab627e51c27d4334cf9038c69b36878698c11f22957317332459cb997f48c5cc13623e6590e5e421c9d3043049703c996528c6a7eaf8304988ea3241c6c98f214a38afaa4b8a28e5242e6a493b27eaf89f8d69530c119b31c658c357d49276c9866d936ec23ec9847dbf54da704ea92292b193b0c751d7f15b0879a6a383ccd354c43c9195f14756cc75ad8560430257d5b0c99a617e55cc31232b6b19530d4ab66155f4ec1bd2eebc97319b06ec5dd575cc796d5a10b9b267155f16f36abe826c7138ac4861cbeb92ca9820af9f64d9970cb5cc2c6438c317355c6697e32abfa463023125fd63032d5f2fee498930457c58ccb25d85054cbf2e62e636a5fabe1c957d8532c2be48ccb30ca552415e32a34da1326b9869b0e25e7d8719ce69431c738d33e43ec738d35dc0e734a608abaeeb998711f34c8914a0ad3ed5b50d21)
(br 226
(k 9 17 0x2364fc504918851431e66984d850ae657c91a362d665c719734fd530d316748cafaae18e113322a99960cb44d4708713a123524c126628e15a32c136af982a4a262921a6be90f59cc8aae0be9362fa56a26226c3973322a181c5bd13a4fc192738de1c663432d3f57c3ac28e54ce3304618a997332c9b15f2ce63a5e2ce34cf36040e2ad95769450c61865a8213638c65827ca990a286798cb284cd066d1b50ca3826d1b040a366589d1673055307199e32d4928c5ac1d6a1aa61968d88daae08555cc284da9260a260cb54c2926093b55cbf3c446c50ca9a262364fd2f15359c19e34d130cda8e54d2f63c3ccc799a2822864bc7991b51c286508cb1e69f90e15f27654c19e38d4744d1b2ae1c6979822be31c648cd097b0a334a1046c97aa6c294e0a0889a8e8d8afa5e4fd8532c34c6687992f2a614267a264bc578bd19a3299623650c978ee2a63cca192f20c196335470c11a6a994e25e3349b5cc51c54ca3a5e25e59d430a9a2623697869ace2f5570bd2861029799a7190a2a60c154d572fc0c9504a9a5e09f44c978c3063d5f44d412ce4ec9f8a3ab61e2a9a361136ec39c8707b19e5484fd5332543097a8e50cf90658c922c548d31f2ab95ab4856cb48c132c5f8e317b0c14bc5f56f0c157c1a667838d9b2fa39c62d5f3042fc2a6625970a526c438c332d2355d491671c62ae26c5f8e32fe60857d494bc79a7613638cb4869854cd35a4ad0d315a7c8a505695e1932ae569a661ccf50d21)
(k 9 17 0xa9a5e2c6a1a423e4c693f05faa614111f376a3a2659c15e54dbb2be58d2f11b2a658c9db26196bfad252490b0a2a61572fe898aba764fc38c89a867c9591a56b40a3ab254ccb14738d1b185226bf823e5c5a5565570d28a1565430a9ad2b38bf3c438c695854bc1572feb3a7612f5ec5cc5cd7b55cc38beb0a30e55d955246545dda912f64c784dab4237a34231e4bcbbb6af0afa1e16558717d0e339a196b98af266ca826c71b2a32a44b42b48bb98732655cb98b9ad256da550d210deab259c38c2a671ab226cbd1531535649fb0a286a485654301f62268fb368d87da5ea38dfa7e37658d5361428e59c5cb0ad6834a6ed132fea389daae50cf95a42f62c65ccafb2633662c62d7917d5ed575243ec4bd730e339ca9a8615f5258503ed590e339cb985ed592e6b4a8657da54860130416b51c7954944cafa9258c305530cb4fd2f0978f35249face28e2ce5ccf36b44bc6bcc38cf44d430988ba27e152a49433358d054a4614925e8784fd6748cc3b02de82a655d132cec0815289b02a1b92286634af9470b399619a59d430cb6054911b0c159d573c457c4fd2f2ce27e2264fc46d2f54dbb1bb286668a38a9b763768db5a286286b38b385d1676b466a5e15f33c1652f182346704d699619666a262ae5fac6b4863810e69a3615f46ccb51c4bc3168d99634d4127e3cc32c79828c5a51332c67a3678b0a182062d5733cd30cf15619ecd8fb09b39c66c73873afe4bd691cb25e63d7358c38c67b0ea1831648d576f4d5833caf91621e57d6319b2be6f45088926660b2611648c5783894ac0897b0ea4985484163305731e154c326b39632ae3054913f1b751ca190236e50c9fac627eb389f9536edd51f228ec28438fb163322335432ced6833d633c254d215a446c485532ae069aae61d211931bf5a467ac6a1b9211b5a4ad890aae4fc61d493c44c49f8376b39e64bd490a950d8d65589)))))
(br 82
(br 186
(k 9 19 0x272878af85dcb725ea1854a8e27287859d5f15f4e4bf6442867d8bf017e57ab6609434e450c2dd2f18643c5589797e90830d3927e25ea3897a8628e50cab2a5690c128ea3aee52428d393eca988f2dc3cca71432925782dd432ce146a382dd5b4e4c713f2fc1f637eb3a7255ca98ab967524c33c42a41f6548f12bc59d39504d10b3aa624233259d3957c9f9490908c8897ad268a862ee4bc9f95f304089ad209f22c79614cc982345470d11690c356d214e42ee284c1524fb0a389989997e3ac6e4bb8f2a484d97a28e4fd69304322d78d7b1635e54cb99cd525210ea8af89095eb383cb32ad8cfa8e9ca460d17545e89d504cb15f0f21f2344fb09c8a325eb487917e548524bf30452451d7b0cca8e9ca1e272a0846ca32720b728d430a4a1e60856d3928621cc71392fcf138c56c9f9491772ce5acaf94904f982ab8a48c14bc2855309f272a3a1e0a152417ea498251c664af9474e5230b711e16e5f8e68e328c1a2284af214524795040875257309c96723c22c504c491e22e41a86688b99421430f2518438a346c5ecc138c2725b8a309f2726097e7899e1c632c408a91363442a6b48524748a316e8fa825f82e6a48a48eb18e65832cc1a925f8f23761d2a3b2228e2fd690cb1de59c16332d492fd4148c2fc0ce5f8c12f418432d6950428e02db3e4f8ef1864d8bf48d990890cb1e413e3bc9b48c719870538cb48c48d635cc19c42826655c7948ce90478872c6919962c66097ea49421a21a2ad8e304f9d22223a5b90bb8f217e1e5111532c648cc10854bca15242fc718578e33a4518b75045cc478359de33a71838d5b3a444c4d8ef2b625e304e32843a4524c147d4743c2842f4e308f9e6a493f1471472f41c62fd570a15cc91a9260941040baa52431c8950c3cc2248f08950cd13c4cd)
(br 210
(k 8 15 0xc750cd13c4034b8a689e22b655c11b48d9d51c5cc448bd38a345430d1504cd143484850639231f6a395928d1b15f13f56d6b1472b2988a390f2be978b98519c63ec5a4d10579a290a8619a56421e718ac9135cc689e21c6af84d8b8ae6a192317eab8ab8564e350d3b30427e60855cbf2862bea085f94143ccd3a41995a547131304a1a2203ed2132d970ada42b9827e64487ab6518879435640b75dd5b17930c30cac95f3ed2134456c5dc878fb564e30fb12332ca08c33a42bc1f2332af835aee6886395e30c2d69186649f186af8b732c27c6199e38d5b2fd39)
(br 218
(k 9 14 0xaf8b1ad243cc1046b722b2b497d4e44e450c4e50f5a5210cb2423a43056927291833c59c9c9a2438ab8d144c34456a42788345391d2a08184788c492256b325649097b1812426594959ca317e4858948cc122250471860946b382d2b1aae5f92f09194358cafa421a2aca7209188d21e608916049c9d21e8a199d0be8b1ad27d83a5492d2878a4a46608ab8624beaae505672b29c8344ad3123042b267a862b29c9e21e21829786096748d8955c9d8be9d217d2fc87a7217d4e55910f16748d530fb50d216f41c6608c71413442a4504d105f9c6152638cb1e430563068b76acad20cb1e415954cc12fc1a2ac91317e788e96644bc5f8d11410795a45055f59c665594e41969c9430890af8a9a46625492d250ccb284788788c4a7268a424284fd5909cb92565690b399e2722aea49a2788748624851e2a493928690b1a18b54cab8332ab96332c77a920e9624aba422a6111635491492ae90818250b12674abb722aebeace3322ceab8b193b27e276ab97e1992fc9d94728688ad218d05f9d2aba46153284a1a42b984d9730c598d2f21d290874ac6a48cc874a4210ab49634ec9f97eaf825e42854c5ed2f6ecb19820af6ec0a15cdbb1bf2a6bdb328881c63c963664e905f9d22fa60a42a493b0778c48c144c71b32a3a1e1432dc798c6a362c61c68d8f30c4ae626c71a864285e99904f90e5e4b1a925a49993f16950cc13c4cd)
(k 9 15 0x71ab656433d2315b19148cd10cf81423a5476ecb38b39572fe3bd730592fce9068ace88a9266a46cc81673cc204664a144549334748689f6c68564cb14934454c2ae4285085097d32ce90e4afa62455c334e9312e6982a4a462869ca422923441d2cc93b1570bd9573046e427cb394288b320b2cc93b1995ecbf048c79664bb1c674a92668142c48a4a22668e96341c63445ed9156caba72878689911672a6226a38bf28617e9c9521f2724ac8a930427250cc148456464497a720c71572fc51d0f38cc39636447d8bf344a90899a237659ca902fdb758c34587644305597543059913916350d212142c690b1a13f4bc6250f0bf4442fcab93311151c9fa4666ad21493348d82e63cd89236668c704796e6890a3aa34466844cb38a499aab866866a2659d89664c108998638cad0c89a2565393c42363cc8513b28e8889788da8e27687869d3b2a65f98203054738c67a362b2799e21d21671473a4c11e2deb0223617b3c4c11d24e83c5c52223a4714a963456c31a7355f2fa1e279832d5f05cd5f32cfb4bd4948585))))
(br 186
(br 66
(br 164
(k 9 14 0x6985dca38cdac68784f9f660843c6398233c65a46027d573052304f92f304678979d60ab6ed7743ccd03a5231d6668bb88932c2dc669a64e83052319e34cad0cb1a617327cbb156668b70cf2fc699d671a5e2dcbb9531560e31123199e1773346793e60a1e0a933c1562e64f9961892e66597721cc115734c1566085b3c22745cc87060b12b18438ab13ee899a919421d62a633c27cd79d619e4bd9327eb98f08eb17b1123ad2117764c2fc7199e35e3266bd2f2ee12f6bc37ef0aeedc8c9ae660a1e28e2ae32d770b99360bf62cb99961d277aa6918a18a38cf0fb3acc1a5e1213eca1aeec399219e2ec5f8c70cf1121e45f99a17e3ac449961d62a450c6f4e91420bf6f4a9744c90d317e324ad0a934417e19659cb9a464fc7599a152688225d11526493aa0827c91891956668668cf50c54827ccb0a32bc33cbf3241a2a0987153286285732dc28e5dc21d231231ec48c9f32cad19b2e654c5e4c70c748c879820cb142304a70c130e8f89f8c11d6a18c48ab15a31a6597b59cf317b0e31d62fc678bb982cd97319b1533ac5dd7b196d78625671af5cd2355cf1)
(br 161
(k 8 14 0x3ac56856b522ee66ce32820ad6e4e29a119a2245e4e334ab48548a918e738549a6b48b4867952a08a1173173504cd0cd19e31c38ccd9732d25e821cd32a4f10eb18e2a42f56930419e548eb06795a335691121127885e98264baa1ce3c44e810e639a615a67867ae61ce33c19e439a6718569925486589b3345a4649820e733c684608669126487d8669a62e6738c9376b48ad8208ad5a46085a47d2e6678eb3c4bd6b415267828ccf3c41132a4cf32458cd285bb2216e78941192448649d61ce2bcc134438c7586844f87599ea9871aeeb48cd99f1951d61c6d0897b26b9ab21d64bcb5b522e65dc5cceb6445658702b2509823442ec75992b98678d11d6c88b98c708938c38ccf0b71d6688c485dcaf38c778d13056939c30426c718648bf98f38cc10c932c324bd0c1345590c91a238d5b3ec38c21cad0eb1c62b4c90eb2f4156a99961d639c579a215e1a2224a9192284cf3c521)
(k 9 16 0x778bf48c6a59b3240bf33432cc959d6915b0d499265abe0bf0c917e65a421a2668a96441e24084d8bf334c28b985fabe07b192659e219659d692f42ce5a4af0f1324d10cf1a615e688c92ce548788b499a1a2548b382b51317e548b39a267ac6a08cdab20cd48d571772d21ce13a08f39caf0d11694849319e17e5b832c32d694847893e608718d119e1a61de738739c63c827cbf1ce34d912a41ce34c5f9521e5231c68799e32c6986797e1967890218e08713eaf996123644cf48415e739a25685b8bb99e1e2af833cf12fc6992307d12323c5f8e939cbd56c17e5e85eac60cf59ca91a2a0a720893246688788dad26987884085599a3443ecbc992b49966143445dcc917a13ac292e17a17317a2a4719925b816c4b97a2842f4c932ceb0a70eb15654821ca96743457905496b1d6cc859284cf0d78a90fb5dd9917a3444cd8515f67c6141a6c2ad61e268a1e2be1d6b9aae04fbb65e43ed8511413e758cf1563eca90b7345693042a413eb497a0bd182324324a9755530b48c954c7d9a217a324608739a217a32ccd152bd83bd6910f6ec73ad2d78669e23ec74830438c5697ab48d11e2bc8344fb0bd5e5a50cb325ad0c719e3445b8b497a3242dc5e82dc8734c2d24398e324a90cb1d61de1964f8cf55c6398215f3243256909f07919234c9b48c32cf10af13e3bc6794266b320ef33c67c609f61826585e9d2c2ab60b5b0a1e2284a917a08143cad33c5a430a7895a2840873c58517a609962d217a614c11572a4d30698bd2242d25e98266a3ea38a99670a095a2b6548a09a232448ccd28c29c4f82fcf11c62242e62fccb0bf224cd2f417e2ac811a633c34c7897a5686642fc5cc9f0bf2accb334c294216e16347cad99e1a65f8e32a42c654ccb31656cc119219a68ad22d22825a4a9192c68ac867ab638c648d13ad3f)))
(br 102
(k 7 12 0x34c224ada1e1731f2524d31491721d27c82dd4922460a1e3c86086654727e26c32d491e429255cd28f25fa4618222422423ea398287853a7e18232cab09b48c23e9f97eb485b8bf1de09b3ac3ad730a71533a523524246538e30a72b674807b31c519d2ad96926d471732d256c75a7e2d2a199234ca487910234435ad28d15a45491223e2ac2be7497e30c699f219619251a7e23e524a19d61e659c524cb48d41)
(k 9 19 0x48c61848ccb1d62466397266421cb39432b630c18ead9ce18e5f9f20ad9b93e40d27ca821f2cc95a4e8af8af97e5e87c9413453905b8ad98e18e0eb324a350ce712f05b9927397e25e2b632457cfb31c31d4109f9925f9c612f1d66498616e2ae1866395a1112aeb4949286898a09572d218e888a19e62d229c7196e438ab9112fcd309711212e12e2bc61a261123eca093f21c2dcbf5a475825cb71e6649a254831cb399224630c2242b474a4625e759923454903126995a2b668ad29c80cd95a698e731d69169284284bd0eb0af25eb48979531d6b999215e3acd150d2109cab632c39cd11a62e6a18bf27e14e17734450cc73ec918659562a64fcbf1130499a2a18ad97e738ac9530fb51c9f94338c226698bf18532c24c21e4395a29c558b7344344c297228ad20a19ce2ac27c558a90ab29cd322439cb9121292186484d30c32ac31c439ce568524e71493ac558d32fc16e548524e716ed18438de1521bc9315f0de5582ae90952bb85c8eb15b21cc738c2fc34d490af17752463a460fb51c9f949614cb1e409f48d4916929251c4fb0a8796951ca194921c50c292b990e909a617a3e8b91232bc7585cd4926615b55cd330c17748d490eb4fcbf1132867381f2ad8bd1561de4bc57aeea3873a864fc1f6c387d8759772c687b72a481d65b887525a30ad90e17e758979431f46f38ca1061ace17744c2ee8988a1c632c538c70873bcbd51c31c458ab0e33ac38c75aee1963bcb3a4617e38cfb1472eec383a465a461162ac65b5e196758fb5cd4927e15a39cb4a8605dd9b0a1565e11671f6d4a921735bc38d2f1ce1ce778af50d21324c1)))
(k 9 18 0x69a3618e3cc34d1b6248882fd1125e23637846c46c979c65fc6588db46a39536f434d1f12f31c51c51d5f1134449d92f69479982057c910509d24e9a6372444e70e913b28e54dbd43c6f444d475a425ea393f2bed2982c086083a57d524d2a42074b3219924433cc6aae698a48a49d68781d2ab855dbb2846e567157325490444a1192a4b1a37651d5b34a9199a0698b744d571e646c97a8e1676ec7189797e9d93f031d2f0e333c899ce14615a899921bb44cd350ca912f28e4443cc38c38cc950c2a65fa5e069a8e2fca128688902668ac891aae222ad85e47da265641068988995e54a8e06990e6087395e1827d889992a18a18c4ace5653f05394334c57860a1e48ccd345691692764fc1a2b4a8e524334ac91b06894944c665592ceab868ad22d2e29822d211b5a5c52925687c5312762369fb3a0548c144c68a8e4fc2e6aba920f320451ca48a4912cc99a0dd9e6a4b1ac49e22ae19132c738749a60a3644cf56c11b56cc70e71332d2438b711a5f8ad84397e679520e728c64411e30ec89ce578cc8af2fc33c73ab2ad9a22b24bc2fc13e39cbf1e415e5f91a548e9305390cead20658c148d534cc305590cd1233043a43a57f2ae648658c95cc33a624b9857996799e2a48b4a721533acb48778b48b796954cb58ab9690b738d775ccc10b498e19e2dcd106397738cc382dc558af38d7330461c55cacb3a30e58d6938a18274992738342565e11632b2648d0b4a608609a20af304718b1992b49f6a1a4214114171459ca994744444ce28c5a22d38a088da8ec489994164cbf8f315327e51cb1a5e17e26246c39d7f0d30fb46d130759ce36e7da5e11b34c8751c0e31965fd1351d3308dace9d869cbfab22fcc48c5a5e9f982b48344a315b0e31a62a657ccb44cb395927e0ad32c6785b9a2a0a3611351d7f054ccb44cb3959089aa65658d1476956b3c456c304678f15252161485))))))
(br 164
(br 173
(br 145
(k 9 15 0x6691219a21e6993631c214cf0699366283244db3a33a6686eccd0d26297e1ce27c5f8bc99e458e51920e52fc9f10e2f2314e70bf5fc1bccf30c638274d798e0c32fc5d9ca16a284e699e1832fa625210692fc4a9a61867091e568ab8af07b6bc30d7f0ad06b2d426c604c30d2334a11671426497e0af4844f8c117e6284e89f17e7d86082bc7d07d1e41eca13342741f41f581324604a114a9084e8334c3284a33bc3346bc604ad35a5a85f8294bf2d414a18234942908cd7340f2908c116a335b90a133a16ac289504db066283c95a7891e6a81f49b2e62fc2a5850bf0d518a6084394a1a67089d1571a62bc274528872fc26d73334a10c530a1cd2946297e1aa0c52fccd1a64d96a1a62fc0cd26c5f8ccb9a255af33a0cd2fc518d493662b76bea2209b3046289d14a04f9362fd8118106195a3e9826484d8c50ef32414a628ce9925f99a17e17e698619e50664bf6749b2e66685f9760d31d45298250819b33edd98517c43c63b2e4d830273936bf8304708ddb025698523c2946697e5a8528314c76ec4e8528e12d4312dd99abe9d22662fc0876eca10e911e33d571bb31c14a5697e04f284bc94660839a5298214a568d518a9081f423cd38784894cc51b3a508c709b314cd0ad1aa13a15a999ca0ad18ebe9821a95f4c507d18a668728908c72b430c6a59d15a6086387d3341caa3b0a2ee35428cc319e62b723c81f5330d48fa2a6c0a42648629570850fa518315212bc30c5fcaf25c2bc5191e13e3345798e0fa679e239a15a33d890c315e2b45503bb0a528cd2d4cb)
(br 185
(k 8 18 0x19b0c332428e778cb35432cf10c91de32d531a72f6738888d509995769c355813524d9950d56e5d31952a43bc294668909aa16e354669a755daf62470b9a1aa0f13542d5810d5295af0c3384ad0d561451ca99950ad6bccb28419aca8d49592a65a82a64d9aa15e54c619967886b4cca8e28ed386591765432c5fddd66db90d51966b432d59181196a99921af26c34d211923bc5fb061d96a432cc95f4c514718932a39da70e8b3e3bd8315332c2846e4d896a3ba14a625cd305115e432c624312b797f35e65a2e60cfb1950c18a38c56b5810878f260460b2a29435ac09c25a8654b5372304a1070b5a304c90c106296ac09215f418a8783e9922845f97d334e9)
(br 135
(k 8 13 0x1471cd08bb7256b1239a16ece8bf0933141ecad0bb19e1365b85b97ed7aee1461a6a38438c139c1e4728c133c3128b85295a5fb3632e66c5a8cdb7a19e39c39cc91972ee15acda8eca85f8e345c6742b51f18adfafa31254c2d4384c496a3d95add8bb864936cb8bf05baee1c6a386b4b554c39ca385faa664b0e1822fc6f42fccd15a304c90e31ce6b4385850154e76041ece12b45f96acd85682b4b70e161471aee312cd81ecc716a6399531cc11a65683059d38c38452b0aa38305855642b4c285696a564e76e445c628ce85a92a37662936117304ad0c515a7382b4c119a095376a396a71afa7485d8bf09b11258cbc98215e34c6148512a19a528e113a314a105f98a18a4d85f92a1c2c2847979136e696a0cd18930426cb50c1315bb5f511)
(k 9 15 0x698bf1ce11e618314a395a13e2426795e16a2bcc317e65855c3e8a52b46294619e0c52fc8f861b3aab98208f38c31c5195739c2bc739a628e28ccf196a191726c8f1365685a99e11e4b8b78cf28c33caf057a8e33ccb09f15e33c27d13196618898c494673812a578d389f12e56a4269869d8909f25c60ca30cd1172955719614a568b384f98a23cc32fcd509b0ab99e718ad0cd93e658c3066d572b433c5dc33d9555c47cabb06dd82aec1b766384f8cf32465c13e624b57342d4cf186302c18edaee909a61a619e30c19666d770bb986ab98334dbb0d348430c629925f823c5696a15a27d4304fb5216aac98109b17ede98a17e6746f5af69c50cd7af60ea3025a9d20fa0e315a5aa862ae2a426cb53147499273afa1922d46885a97e31c518908b53a42d4cb0c70c70c732c870b51d232cc314616a1d2c28cb1924fa8e12116a6586395e1462bcd11832ec28c639c606925cbf45c61428cd50af50ce71210c924238da90e91925fafa7d8628d11aa2fa18a50831456b721825097d6bc3144d96a16a6a9ce1ce354c19922a639c678518c296a306909aa788568569aa44439a5a9431b94459f1852dc54c678c317d3045ba426985a8c511705796a718c33ec3142b45f89b0c515a615812d4e73a587))))
(br 171
(br 145
(k 8 15 0x4784e92109b3259b0cd0c526c61b765ec324629793ac2f643cc317b33c31c608508c5334eb08713e5fcbb11130cd522c4cc355b526c568be98a5edaf06299a32ebd82097674832467b5e7586ec75b2a605792fd730bf0c314e67829c182b98b997e67916cd8568d18a08528a911ebeb7619eb9823d9b21cbf2ed670eb1760df9863ad9b06f18673afe0cd1aa378e717d3064381aa52976176116438933346fcc30ce9aa4db365ec324629d65f85d85284799a0d23366691618a3597e0bf33acd9365ec9f4dc3762a6568618ad1822d462b2e67823d9b3464f859ca116729433c438cd0618a566c6ab2ece8bc821d9b59c5295a5f8bc859c5095a5f8294ad6bc69cc48caace2a62fc30c876bc6bd7933c28c4f98ab986183551718647878878b760c366cc91215f4d18ca97d5cc9f19b1772b4bf5fccb)
(k 9 17 0x34e22e4bc6a487aa6c583c55319717e73af628e316ca9895cc1865cc8b061a6e34c7886188743c9b09b91673826d1725e39cbf0d3a1e34eb9976cd861854d73324cb097ae60b526c30c2fc4db4eb98cb66c0cb3252f62c6fd7b0ad18e2ec5f9cebe859c5d91f43c0ad38c53a1e39c5faf617e2ec569b919762438d4162c38cc58ca94118a5edbb12150d7d06257306697ebe8a99a7504dd8c32fc8f8ef2863443041b569ca12fc778c55cd9b22c6ec3597d2e623c11e334c32fd7b0a518b334b98ef28623cbb6bc0bf395410a716a78996678c697b0cab7217e30cb99423022946696a87830c5f94a316254878b51a666a821861c630c528e50d33345ecc10bf605bb5f417e29447c5298214147cc322c1a62825f91666b3605ab76699730a704a99a5fa1e095335412ecf91af30662c3cc5b8cb0d125c7183359d2fd410c198b5f4316be97e738608cb1ce3243cd4166c5bc3249f0bcaa662cbf19e17ed7ae60d166c0e32dcbf54d371a91c632ac59bb11318962c176c59c6d98d78bf0e362c62d3754cb797f12f65c4bda318b222cd82ddb33961b335ec68c6b16a98334a166d7319b0a12f2315732fe65cd18ca98962c6ec5657926e17e1f4c909b5cc3157d5ecc143ceb021c9714e34c344cf0cb2fd1f1c61d635e62c9b11f66c62ccb19b38c30447ceb11f32cbf1950bf44ca197f1de1de5fce339c66c658ca91f19ec59a6be86ecbf1bb66c2dc30d1f17e066af6734e5b32e88c92c666c186c699d18d19d2fccb336ddb5e0a74bc8f8b197e306dd8e368c0ad2ddbb12f38c6eccd0bf3258b5042ec3adaf2c61760b50be99ada976634b797e47c77825db92fa718282a997e38c9b62c2fe1d636a314569765fb163bc8fb361ce30c30cef025ccf16ec597e16e33d1f0cf38d7b43d77))
(br 169
(br 160
(k 7 12 0x3c58d137674d518e1aa518ad0cf18ea194a18e1e26a82f252a863766a97333c7d0e50cf17e0c58cf1f947c796f5850792ce5ccc69ca528918d11ca324528fa6583aca91730cf2b4c296a0a925cf31967081aa528224cf625af0449bd6c58b2f2f289a065b62448d10d10d5225cd1f462c354a51b13167c85f99e48c48d670cf5e49512317e38c48c2aca532c1d66596e16e2f265a863cc12a2942fc89142665bb1926ab3a17e33c758f95cccd)
(br 120
(k 8 13 0x63995065ade2fceb0b7af233ec5852b5ec282d58b33c2fc1a51f0a32b2c296a35e639820c523ec294a0a750c31c65a3ec9828cbf1c61ece335e16a53a861561ed1f1966782fca313e38cc585a8a10fa314cb1e675b3630a2f2b98ccb1659c5ec142b994e62c37e5e57b0a762cbf2ced7a1e31630423e798448c994a30413e52959614d526c16e31c6187b3557b1d69b82fc799435dc354354c31e638ca5026daf2f2314c596a25ebd90f3043445ecbf1c62425399e17e16ea18f31132e6c19d6c3832ab98b987d33ccb26e59d23)
(k 9 17 0x26c5d8c28d7b3e4857306bca544456827ccd3a45ccd791f3050f06f4e99ab2ed9d37618e2dc878cd06a93632a4485295a60b5e0a5224de85e49b69d930a918214a6ab0a9b8878bf1435cc9b9d632c2a450ceb02fd215dc66a6e0bb93e9b98219a6bc7484d8b38e9154c143c50c6586d5af0c721e3e86bc7d15aca9821523ac6699eb986a8ef0cd1d25f85cc5f9d26082ec3f8a731ab98cf17e65a4664834cb992e33c75862a4615943c2944cd8148c10a878e709b48d7910f1bb14ae68e20a33549d12335eb188786aa6613643ce31d69b837887aee19e2e6ac90a354c9304564b9852b7a2b2d487d09b9ce30e69874a1e5cc59d2317332df50a90a91f4b9842ab26486a8a50d548dcd4844bc35297b5e1827486bccb14a27c5597e33dbb14e062996dd9de1632fd6748c1c66a5d10c15e5870cc9231123c2608cc97edd8918d5182d485f9c63ad370eb09536a315235cc1c2428953246bc918d50a5246b985292ae699a50844c3a58b61c44c23c32cbf2ce91b5e1d216735e658658b199a5fa46246e68919a6cd856470b9a1a930452b5e19a6786a58d3e418a649d61af1d2658a70cb33d235cc0cd98e8f98518b2fc719d21d22b56707b0718f614a31d853a41c6748a728c3a4b75cc1e41d24d8aa564618a5304614c58605855cc29d671130cd26c33c6697e176b3b5e97a1e0c131c2dcc3052b2610f26c5298221ec291e18218262d770cd48cc293e1820e694ac998e1a6bb863b0a1561aa4d9868f82ddcd18556411e9199a5f8eb4dcb5)))
(br 172
(k 9 16 0xa71d6186ddaee28ec197b2c613f25c376bb986065b9ac293f51c6152f2d42de5a9ca0e750c97a4206a8cb51cbda262f6185484cb08f99ec6ac614a29c31ca399f30467a861e64fd833c465c7d97f19e1f6c18cb8cf5ec51c3ec73afe5bcc19d623e32c0c150c74b767d89b1827d97f32e136a199212a284304fb1d27183a54339c33e33d4334c4ccbf5dd7d09f8e909b3c44fc51c9b34d9b1830b52426983bd4313f60ce72ac39cbb1833ac51c2bd332862865dcd31771aac19f60a1aee789831853a57b61c17b66453a5e1bb3053319b32e5ec3ecbdb261772f660b0a7485dcc29d20a3b3674982b1a1e1630c10eb3cd6f2fecd9a71bf2fe64c16a6a4c15bc63439cb54fd830668c530c31460d9d2ec2ac3ec5fcc9956c18558fb23e3147b0cd1923c44cca111f1425a9866a8c191f18318a284bb0b52ac758fb2dc18632e6accd9568f8668ab176ce85a98a3acf319336a36a64ca70eb65ccd85787594ee588f9a616ecf8699dea185d9d2bba6e12a1a72fa07d8fa1c4c90a75e52f305b512f3142864a8a1b6a314cf1430a18856d458c2d52131474982d689b8cb06994221e14273b7218a78ba619f6cc67dad0c134c1826992f6e4c1af2062a42242cca5e7d819f735812d4dc9d2c282f23ec62b5a222cd85fccb30d470c539c799833ad73)
(br 177
(k 9 17 0x27e182302294b51bd1c2c28e308f2fce90bb1862fc63847b4e5ecd505f9862f630a5a84398ea399618e2949f8908c997763465cd4af631ac29aa04398e6fdbd2f66082d46397b51c9f8c0b0a0cd2d42b44bb1a5ed77186658a18cb0cf09b2d432c67a4237abda3e799e2196336336b78caa7e19629ccf2d42bc6798e0c12bd212f62de0c699e39d9330a5a86156f3c433cbf0c68cd1d232c7996a9fb12b98624b718e654d389086198e5ec1aa0d5294b52dc3ecc364c2f6384970f30c496a6a94ac282ecb54fd8311f05a8f330416a618e16149fb06cd85693f1a716ac98c1b0a738508f10509562ec648fe47d1f26c5d96e2bc2bcc306194a558e72d415e648d318a35461847dbd1bd2bcc10d52952105dafe15e7d84d8fb5bcc711128647d7b17b1d25faee9b8e69850608cf334a103d94e5a8608e5ae666cc284d869b3618eb9826daf30a7d8cd9c6a387187c936739d214238c31cbd8e30b72fc1c63d8c284d8f65b9f674aee878578b51e62b42bc9b1373a4334b38e90c48bb3a5730cf1895ccf305daeebf94e3ec30466824ccd2d43345a98a18a5297e05fc9b2bc17f60caf23c63a6e0624ab176b389b6ecb98ccb1618d62d830c6956186d59835fcbf17f18316a5f9f66a8728668f163419721c7b1af31659caf0af33429d7f0d50748d66197e1866796a1a751c30c2b58933cbf85a9972fd2101edaf2ee59caf07917edf8579aa639969185dd8d2f62d42a45ecd50d52d41e4cb33c32c5a8ad0638cd16a6595e0529ca2d4cb33c5f82d4bf3a41e2c687d0cc97e3124a9cd196669aa91848ccd43d41)
(br 145
(k 8 12 0xbb95611723ccb2f61aa29c192cd8cdb7218abe89f8c52d4cb6a43342aca51b916a3240a1335bb504d50c48a5354349821766d46ec871861f652830ccd314e907916a284608294c31aa5059d32cbf065b16196d194118d34d8b1aa33a6e4cb6a46546a5895ec33cc69d30a097edfb3614e37e354282df9960cb29dd35dc0cb634f1282c482ac2d4cb12ac499edd87986799614277814ece8f33354106a8a5504bf65c890d317e14edd87990e5fb7620d9b0a71e62fcd4b465d879b16186182638bf19ebd85d98b18e2ee394ef19e14a282728b52fcd50154b5242538998c59463129095e316778bb887282638439410e516a61843b16182484a52fc5f4618d516a504cf32cad0799c235a668669961d21a966c66cc3282658658f973c504f35f429c284ef0ab31c1d16bcaf141142779962bccb1de30c3bcd510f2ec32cc72b43045282d4a09965697e0ad29c2b4cb05a95a5f99e19e2fc9562573)
(k 9 14 0x225371e25ec624caae64fc66ca0b2630e286196bd97319343c64b361e632d7d0ad1aa3cc2d4cb504cf0a50cf5ecc58cb0b519e788a11a937a56af614ec5a1e0609e21c25ab6a16a4a9f616a6e4182285b90a16bc3045cccf1c65aa1e37a3165a97b0e33ec659e2ca82b4909963e46f4cf5f4604668659bd304c90de90f66c3a2cdaf614a7c93f32619ec4a82978a19330fb224b98be9961961545296a078b12de8324ddb7a32d7d0e1196b999e05aae6ca8cb0dcb1631acd8fb196c4b260cd9733ecb537216abe9f28b8a18f30a732cd118e352618d49ab32430dbb12f38cfb0fb2f632cbf0cb1ab36a7d98d2d43ecd30558d49f65a85ab361a61d22fc5696ac58dd8d30973c4cb0679a670830ccb0658c16a46186597e7daf6be835e30cfb0c317b664bb0e31ed2f1d2878dd9ab33662c1dec98bf1af2dd7b0719aa2fc568224d51c2508224d51c2648bdafa2d4ab0ef3cd370ee8bf664dc86d495065cc59ca3c454b7a568cf8c31960d13ec659e217b66ca9675d10ab1e69b8668549c26486e57b33643dbb50577)))))))
(br 160
(br 161
(k 9 14 0xdeb0e19733a66ccfaf219a5e5bb192bd8335975c45a45a4c6aee1ad5a463d8d19a67831ecbaee1926798e25e5bc7c83e4b51971f2d887caf6c79c668c2ac952e6324559395ecd10c716a5699ec889782d2cbb3667af21f20b53546594a2d216e2ad772bc978a38568cbb5acd856aee15a38d710d88b52b4c682d51365cb9b1e67b6ab18b52b4688d30708cd6bd8f0d15ec28d7316f23e0d1336548719a667aee32265c31ccd8cf1771f2698eb63c3ac67af6a386885cae2798689ceab8bd99d0af17732c16a698ab33d635ac29c6786795a19e68ace08f92ad08ad1a108fb36b4b5a15ac68c98ad1c6de826c33d731c64a89c9a22b412ac69ca0c93444a9731c637a56952c88548758f95e47187cb76f28b889c8719521c61a2639e25282ac688e72a4b91391a20cf2e64a8e30ab192688214cf1d6d69527086989b1af0d799e5a51f5cc34c559a238ccd67412a2b4a91ca19e5a8e70cf32433cd30d30f92b4254e516aef8648e10e106358f255af33cd08eb1f2b98e36d436267462ca50a56457718b14a33569029cd3334f905194a44c0da28c4e4c7254729c21922d208929c50b5e355731c66699e1a2294eb73553)
(br 143
(k 9 16 0x2f665af25cc3443356705b99ab99f21a20eb5e5b368412a12a68af22fccf32619e0ab34e46cf116a079275f935425c2d4cf18e708709d20f2384cb61414ad285eda73269b85ed3764464c65acebbabe19e18f2a46ecf338465832cb52942f6de8cb05584b952688cb16a5c8688344a91852d51b1e632c569c2bc82acbd9966697301a254af22d4b92ce6140974e4d119613916a4a8cb2b4e10bdaf26697757d690665835a415a0a537ad18eb2fc66456a1eb58759a360c46db70cb0674eb27c5b97e0bf254cf5ed790e516a3323161a738accaf22d5691d670819e5f9f23accd0d3b5e68475ba21f268475af6b985a8bf16e3cc33243ccd9735ac5ac6759b5ec66d8b33d6755c6ecbb96932663c37a15670b76ce8b5866956688ce85a8deb3add97e0f134433cbb97e6586c4d084fdb33346cce16ec2d26987c98e236384bd99ec783e4b496e3cc6ec734c799a67b160cd674764ce9f20a919ac68549461725aa7e2f62ae548679e21ca63db5685d15cc1f263d730bf0950a93e573744344b993ac887982fce532c0792fcc6b623883d9d21a11c4d519e5a81963c97e728274bf18e78831cd12a4a50cf1ca34c30cf318e32c3cc9d0a11e65a8d89d270b0a0798cd62cbd96e31c5f8798bf2b422c5a9d217e1ec2dc638bf1724d84d99a6a82d24a8b5384334d11aa55a6e1c20cf62c19ac58e13cd731361a63c412a7992e12a559a20c334430cb70509523c4cf0c299e5a8d30d11f233c4d99a0ab13628cc29525cc6684a96a63a3619e5f833c5a8791ca5c87d067952708a52b41e4e907930a664788668b55a4cb5e553)
(br 155
(k 8 16 0x1de2e4619cace991186668394ef1edbb19d30a17e294344bb62da70951731ec6742fc4fa464fccd3a431c4a8cd0bb9c674b260c36ecc28d10d506aa464fccd030895354cc8a9294bf23c0b9394d50e52947095a0c30bb9c25692a0d62ce4797e1a2254d504a8bd35a5c8d69c2294e94e43441122e48f1421f4669aa2ee7493f1d65b8918e918617eb986a92362cbc848cd50c317e3a5776443943947d1d2da8da9911d21723a5232b417eb48c72f69c85a4bba1e4fcb758c1722e2669aa3ad5f0bb0b52b42fc6a89b02756f2b4478729aa167354bf2ec63d7b48c33243cd798f62cb706493638c5f9d6ab82ec9f0c758cf3)
(br 179
(k 9 16 0x678e30cf3445f90f0b530c32c3447192e1a2618c8ae63e85e4688bf4bc748d50e13cc5f5e525419b31dad37217b48c5ab2233612f3959143cad0c70b92466a83ec354bf48c679772b416a919d22dc0bf66c8b0ad2ed2f0cf3cc3942fc4485e94a2ee8996a65b6a05a996c7865af20b72a4728648e92d416ac79aa4e4659720cf33ab98bf0e91967199a19e3ec5ece319670abe07933c698bb9862d65f8618cf0b914a5f8d11c6478718ab38c7785dd6b2fc5d94a0b55dc3bc5f9ca5c85f991334d50d10a533c5dce30ef1c617e3bdbb13a324d528c3bc1769197e6142fd7717730ce90b599a0cf2ec2fd6b4e43345f9aa638b48cf2dc1bb214b98b798e1c2c285c8cd2fd230c75a429c7196f2be3bc5f94a077a463f8bf16e17e6195f5dc3c47281e4a52d4cf32c79aa615a15a679b533a19a33c78bb23365edaf19b0cf2e6b586796b1e6bdb4231663ccdad20dead6cb9732f615add868cb99762fadd8438cf5ac14a33cbb186bd8674d5334bf07f0ad29cb78cd9713322f4bf0b533c0ee52897394cb48d57)
(k 9 15 0x6ab4e2dc6586cca9b1e1d633cc9075b3250b3a2aec58529d214219e668648b55a43c8ab8a9b1e548c293a5c819e295cd3356308518b32c32c67b5e3a46742fcf93421533adaf55c294284cf58dd10d7abe27c11b2a4af8b56bc196b1b16678b18b199e51cb5b260e92d58518325e2a6678cfb760cb51d8f12f12f6d5635a4e10bb1a22fc33c67b5ecd8678bb69d1b0e360c7389796e3a466ccb0688c31833accd8cc8d6b5e33c6bd8519967d1b1832365cccdb1e14a2d4cb5a547147065ac6cb9730deb72c28bf5ac2944d867b0a10a10abd9a20b733d730678cd23ce30b494a19a2d4eb19e6586146594a14a2d5691992f6344b98658e1614970d11c65cc6699e8d8e957c1d618d3345aad26583c8634b51a28d8cd33c30a65866ad23e45284299e5b8e954c5cc2845c85b936648af89f32c334295991525f8659a231a0eb3342fc6694acc867cb730657da30d163c2945a996b48b985f9a617e618e30cd344f955d79)))))
(br 156
(br 173
(br 206
(k 9 15 0xca90a484654699a23325284e9720d32fce50cab5e6fc5c9bd153344d6887831ca312aa9870a460c754cbf09b2b269b761596b47395f4dc1a6224224c1565215a4484af834d9b56419e9085f95f15f48c274d330c0df982d4b3248434cd10b72fd770d139c7c8a2d28254b91822b4bbabee69a51a53058115f2a621e1865faee52809f43c95734744c56a4304878a556431434eb992a38c2ee9190f294e16643327d86797e34c739520f66e4d282f63d98633c6d0a52f65f82fc3859948d331a51f64dc739d634ce51230c515ae88870d30b3ba22759160438ca5031ca560468c5298ad29f206786798a2a8618cf18a4a89d1b9048d776e47d39a60b520d31cd3badb9ad51cbb9836042ee54ce33063146784c89d34d59484790a9a420a32f42b461a421866882b5211a2428e50d10d133c6392a0f22ee54c204c3484484d08fa62b5207298a4ab2a15e15e664c51ca0e216e6892a0951c44c97a274394c10c130d591531c630c2f25e8bcb32678e5294f1)
(br 230
(k 9 16 0x9d0c13c47d09d2243ac909322a410eaf96b1e239c8795a0ad3c4c51372460eb2dc629e21f66192a1c231c658908fb05543cd50991823e4c510f39c7909b1c643c5acbb953159242d28629867893706596a9185a9ce1592d46047892a314bf1b93126942d4e137ab497a1ca24624c43ccf16ebb8d68bf1ca7395304c98a2d4f90c50f92a65f87596921e2d4cf056887126265ad0932dcc725412a67862aa6908254d10d103c92ad6972079394c1079242628c081c6c0a42e58f927e68c0c347cb96b4b57140aa5644a8e12d45643e86792a7887898a5e8728f113a1a9764bd0518ea6087895a07d186164f1314264568759ca0b73149513a3c8e16644f19917923e3ec568f107c95a5a9461366647c8e50f92b4790c716a5ac47d370b59f6b98a3ad20659f6779af1af2d52305696a7382b47935a2d50f21c246518f116a62815a16ed7a1e314918619e215a38cb53545cc2bd9b05796a9181c4f13145acfb32c23e8799e9085a85b8708d55acfb24616a5a43c83c8b53ecc70791aa878638e33c40b547d0f33c951ec0b990ed19f26643045684d98a3c85a8e16b412a0876a4ac810e4c88925595154b57541f2ca9ad0caa3e4a8b5b466f4254e15a43541e4870f10f24a81e4951523e45e8d20f2ac8c096a0932fc3c85a92a628e131c1b92b4790792d42b48913a2f4354af1522f447cb5186cd8639875ac48c4496b28ec48c5aa612a08925423c9b1965a84d85b9866bcc995aaf81ec7918626438864cf957c68d6b15f54cc56041e4b59890796a40f25683c92a3044e9aa3482d581181132628618c565d59484d3)
(br 212
(k 8 13 0x1ce3e8d107295a3140612b4d54846bc699a2c883547d0619a63147b13edc953062a46246315b9354ad13a0ad4cc629ca3c89087285ea42f285f81dc3c95e908a331418631c5f89f0793541ec4f83d98662a4228cad3c4394394908fa1aa2749504495a2646647d0618aa4a8c51a531272b2218a3ac4d8eb31428cad1a343cf90ad2ce2a660c8f9cabd8305a51c5605990d507d3140fa6295a908f2172102384dc95a079394c508911f33c7195a2a826479102629f207c9324d8892f415a624892b290843cd30f92fc2f4718438c334c708de159484315d531c48c3a55f0d318ea99364a96a1a22425689098a3943143eb320d21366947d2f434c688d53461aa34c9b1d51d51a4c709198e5e92a78bda07b08134c6187709519e719c21366247097210e3a43c9210e515a3eb7205697a3e8e516a6241c4953c5ad)
(k 9 15 0x1992421f49b2e62e631c678d335a2fc2e45125466c739c6186688b98bf0c3484c502fda13143159535a063972345ad1ad654950d69c631454cd16f4754655bd042854bf308870c02d695ab48d18d7aa624234654ce88b91c238eca92ab9833c5c92a5f8ca98138c12aea95a1c218e3847192ad696a1a21caca830cd132a628315d519e17a529ad25438cca838da16f428ddd35a3e9e20d1654242485ab3463e4b560434ca906a97e31c3ec5f9963a47194a0f65c875865cd5152cc8264d5152908faf287283e4ed8788fb21eccbca121354e929421e07d9963da423a46894ae886643a52119f59dbf15f014ab58f290b32dc8a9b7633e5dda360434c3e4e910f346d7b2a56824c3d8f22a52116b68ca98242568f2146549970faccb021a26e4e8a42242c08355992fc31c579f23c83c9521021a4f1294754b917b17326ea9b2a6287283155306ed53314c723e6e45ada3654344332528f2264654a9018eb58f20f27894a4a8b974472cdd86e55f06e5215ccd1887b76b598a376a9b02372034d216e4ddb02b5810f6ecc75ac485a703e47929553744745890a9baa3aa2a6db9af31cdc8d7b46ca95a081302dc9951db34665471487ad6cb8d79b926c372cc8dcb0257c295531af62454cbfb2a2e4bf0a9b2a1f4394b914a71bcaf68908b90999ca05289a275213543acb93aaf283e9520cf2a6428658e90748d315431d532ee624d54845a451952394ad0ad34417718615eb58f254c17e61953205211212a41d65f9ca344c56f591))))
(br 161
(k 9 16 0x9f0f62f4738bc8b62f234c950f90b96b5a50fb1a64386285ecaf37a14627c5e8ab1f435eca93673866c62b2a698a54843ec0e963cd79f66381c221cb5754d31e20c721ce70d084aaee788d79f613673af627e47c67b6a19e34c6894e6bc5e90e1c21a62e5b52546d5f108fb365ad7911f645690628d55a4bb937065b1e7d88f9a611e176bf9ce1f64dc5a97d1915dc5287886894a3ecca82559534c37e629ceb495e15a37a2fa66da93c42ce69ad239ccf485630eb27e1e235a67b3612a3146b4cf61c3ac254cf5f43ad731cb1e69b82d4952426983945e8eb17d33de518a4fce70b50fb1ce1ce5a85a9a633c6a8a503c93666cb998a9083c89f8cf2d4314314d53c4950cfa7e3ac678e71a672b6a09517a3141bf34cb51963446a912b481ce908bd35ab498235235265dad0d31c65e8d14fc39c65cd32e62e65a99e2ee5cceb7340c1484c68c3ad269851c9f3ec5fcf10c6a36156cf9871a61a61e290ad24dd770265211a6628b48f12f4e7675590ab0b527c29c6385ccc898f2f23e8bc829cd164438cceb0e35eb994a67875a7e788909590d113e9bad22d215a678b99692d41824f9366983c45c89b2f4758ca8cf6bc2ece939d53)
(k 9 19 0x25e5aaf25a40b933d7915f35a24670b52172c08678bf30c17e17e87b6a38ca510f05acc72fcf90bf0ab17662c29d6b43ccf1ab2e6699770ad0ad0a5484cb0cb31c30cc5861ad62e4bf05f97633d7348d9107d1a2314568bf05d97e17e6585f9a23166ece32941a2878bf0e3376d68bd2e4754c69bd1796d4684ecb76342ce9c2b4830c314ce97333c37ab599d2fc12a678a71567194a0cf29c5fb521961a2678558cb182718fa78aa63363ec758bf9830c1afe0f3735733143ac9fb523a410f2423c58338cc117e34c664d19863a460cc55dc3947897d5fc60d5f0728c98c5484c10c33ac39d695cd9d564182cc9791ad43c355210c53ac2ac8786384d98a0c70792ed211ca6a8c59a6918df879852b4e62cbb2f61762f6728e36ed7705f9a217e628953ad9105287094eda8bc9361d2568bf056af27182e5791231c24fda93223ac950bf36a644c518b32a2546186b4e92e4ac8bb9c217e75b9a5a8528ad0568b717ec898a1363042dc608c35ec528eb6741a275923182295792ce16e3ad8b3c43442b44a8d15e41c2bcb6a12add8689bd17b5e4c519f32ab986ecd31213147085b92138d9d19d1c2b38538b71aa3841a2709a6c5833e478ca98a59dbb0e6b166d434d9d0e35e5a70eb0d362cb72fd6954d37057cbbb9a18636ab48b5b42b98242af8b1aeebf93f6a457d9d1631b5332b5b2e3062c62f42f5733324fcc11bb5a43064daee33675a6eac86887d95f5e4e686f4ca8bcb765686b57934464dcd5a456464d7b0fb2bebcb522f22f2b4b3a0fb58c19e3d8bd30634d6965c57c5ed6964457cc98d7b1e18157c6a56b3e4564c79d631e655691a90f95a53f0f91792be759935ed7351d1f)))
(br 180
(br 161
(br 230
(k 8 17 0x12f484fb0a12d42d47d9820c11f4171304788bd1523447d31412f3ec6aa422d431258cfb3042a4689213c4a5052a422e25a8c1695bd0649521825286b4a90609ce325711f455c60a6634c5c421cd332c254355331961923047d0950e70c11ec648fa284c514a90832c7915a2247c8a914a1966286492a5ab2a17f0a165d711ad1a335a6492a0cf1ce628890c528426ccb93e4a8890c52d42d4cb3245281e4b512a294d5484294d10bb8b52542846b4953142d4a53c41742844484a89290890996112694b52f414e2d433a284a731439d571a6909d517a34465c77ae260ab20f34dc2549bb222840d5284b585c4c132262b6a698754d692a354c90a5142324699120ee1a63243c8a12e24d8479c616b5ccc51a5224b506997a34434d7132ccd019e308bd254b51a216a2b418466953255ad0a9854cb5346538a9b5eea8bd0558539f6b184a96a54dad0bb8d1b1254c54dad6d4d32a4e1)
(br 218
(k 9 15 0x1dd19b346c49472a61c2bebaa153385ad1f219e90839cb91d537a6b4890deb3e4d81e2908f9354a51531123246999a19e19e54cd317a07b2d5ad1127088f8678f8b3a44ab2dd81ad51cb515739cb91bb34a1a65f4bb989485bd07cb4a0bb93e5ed473249b99a0cf3249b9c214e1c228e6586fd9b1567995e1e62fe5598e11646c6584a86995a5599e19eb585c9ceb186fd711ad29cab84d97a33c5c4e70b8b7e25432cbd34c31a7d85799235426c629ce31c678659a690ab2cb8d68bf864d2165cdba5e90b3672cd69335ec72ccb1a633c668c96b51756458d892d60d333473867992a98659d52a61d53c4cd29439cb909bb121a6325530508cb34c6499a35a4bc35a8faa635a23ea995a2f4b53857311719b5c433c1c22d4952fe2f666a2e39c97ac61e212a5a8d68cf0cf67d1751c5fc66dd50f10bd32e5fcb51a62feb8b5aac869833ccd325530578c71f4284d50324cb2144a8428519924484a9aa13625e3d96a2fe2f4eb09532e678b98df9db2f6bf99730559484e3)
(k 9 16 0x325210c91a21a2de9522c63e42a57107d48426c2364bd972e6548518d9ae61bb1ec1ed9726c65cb98eb19e64a4210a2a4d1654c50cf0cf32472c66dbb3143259707d35434c648e71f24bca90b3ae62cecb8e32d45c8a52540c9754c692a05dccf25e7192a5ccb538434448434c851a439c1ecc911334c152ea96a34458cf96544849b94a1925c854c33ca904299e31a54b36376bbbaa7095a1a63c433cf911f7543e869937314cd0e31ce1521822a4856b4688a9aae16a1ad31c5ab2a1d5654c919b34c65419eca9526887894a2d632a684d89b319530ed6aa635ac699a0cdbaa14ed69521531e6cd9a635ac68b5384951570658655ad66ca9a8e4d82a490b2a6b4669bd1c26886b5471a135a6c4dbaa6b998a38a2a6d98cfb7218d3859b07d0c12e4a999b6b416a0a92555325eea9ad1f2305952b5790a39535e4564e70d321c6ec688bc84aaa637659d9534c66c3e8b9376739520fb1ce688b99f2d28bb8a94dc09533c2cebb8978ef54c54da12faea810aa999e15a89973254a733c254ef7549fb2a04399e4a83bd7b08527c7d0b98ad33cad9c2d68568e35c4a9171564c90dd97954c26c2a6dd8c9344324cb1a1254d6ab211b565713c41a6688d9ae62e61e654cb59a6dd8254b987238422416e2a8e1255d504a9736b4a90852f413ecbae2648688cd9733e5a51534dccd0b995739c1ecab98a15e1543bce73042546299e32c1823a8c534c33c578750892e62e6658e30cb26c553240cf3255708934cd10c50af324d50d50a39ce608d119707b2b46898a0e7077992355bb2e61de718f629c32473aaeca8fa17a05e90a5799230419f26c7c4896ec33c738d365c9f0648cf0b7224bd0648a12f4c10eb1765383bd9b34dd30a11aa197284c50892f5bd0a10cb9572144499222e324699821f62ac3047d142224bd05799234cd532d594859d)))
(br 155
(k 9 20 0x5fabe27d5b2ee39c33456d5f3547985d869d736742beceab614a2dc614b53ec36a2b65cd9d335110c513e0690f22b6de98a3067d869b3a6a8b99852be6182e26657f6d44cd9d5dcc10daa3e1a75cd9d1d679ab218a04ab766998631c648c5847c9518b295213442accd09b1725f942669af2545cb5a5c432450a4234d9d069921675730cab5e242ceb2233a6ed67121066b9a4a99d1a2c580f650bba6b4b8866b7a56409f284b899a5285096ada84a83c8a117e18eb9a42344c51591591725ab0a6a8de829478b7a2d4d505f9e22d5951c2568698f32b61e6b98668668779e6c58c5aceda84d8bf1e60fa0f634d59484cc8bd67462d790c71e6c29820bf6f4674628638d1294a916a0b8b3a60ab204a9527985daee0d623c5a98e7084a8d7b6a322629671b526634eb98cc97e15671b3a33aad8b986d4d33440a523c5b8956d4bf62c13f33234edf8c6b3e5fb1619962d7307d316ce95b73438acc96337a1e6c58cc98f6b4c6af266a22a983bd8909b1cd354b70d10d50b733e69c9b09b334bf0d119526cd354c1952fcc118326ce70689735646759514a2fe2e6ce8d1334354344f316e39d8b07b17f48ca917f15362cb50345835fc6757309f0bf54c73b1617e5cd233040b71824f82b59d1ed5317330659cc30c139c63cb997f2ce32a11ecf8bf675236ecbb18933e1c730c17147cb71a3316c4861b7e16e4f814a9098a5c4d5735830ef17e73ab631630c1c662cb996e16e5faa616e738f33ad57)
(br 159
(k 8 16 0xcf0f134460831468b0aac8cd14731210ecd8acad65e458d7f316658c18c18c18c196366d59614b998b34c33446cbc8cd99a32cc59a611b2d4cd98b1962958554c179305532fc344c285e4d32dc2b4cf17938c1a6c28e73ec2f2888b71aa5f810d7932c5ac5659d1ad152e69ce27c5b8fa22e57c62d8325c6959b16b0b545ccb07d8d5316314c915f674714d699d695d916318331585073b065ac33a6b5c73166559b5e5a30548b546c888569961e22d41a26a8fae68d299b19b74c37ede8e7336bc98b6146ec698cb0f9334664d51ad332648608d56959d6e419e19a659e217916a708cb34c19a4f97e17e33454c3d86797e658b71a660a3ead811b66d7957d67)
(k 9 16 0xc72ced786bc635676ed9d15b6447342fcd7a4216edd98f62c1bd6ed6761436a65865873b76ce8ce9f618a182654d3b3a33a25ed79c225e384fb090b3a195325af1a60c127cd7860a5e7d996dc86bc50b3633a7582bc34ca1674cb00f6ca9cecd8eb01ecaf3245a996334c50d316e7d93619619638435e65b721ad6bd950d9b723f6e3b1eb985c9951b9384214529966885cdb92a623666c66c658cdb5adc86692a219c637a152708b96142365488d99218a324b51961533accd869996608cd8cb3349b5e40a51c250ba604338c614d119519a4a87098a1ce38cad5e4694305793ec34c27cfb2f26bc484c532c0cf3246995213e1a647982071b76609aa10e334cb0d54859d0cd0b743c30cb50b539c5e430d1b1aa648484af19d30acd9a61a639c618354ab9a6cd98a17a2c61bb3359f48c07b565211826485a8cd34c484668b55e4cb26c6b46549087d9522d4ad0cb1591f63843edbd285851dd1a5242ac96337a0f22223e8cca4204fa424d996e68d6985764c51951593042a4cc99233e43c6b4c93345ec71d9930ad28aca42ce8de9950b735a32c430cf94619666af637ac2af2dc84382e45299637a56b9a236354950e70a50c926c569aa46c658fa16a34a5185490e254fb10e608e724225c32a608aca42878d30a33ec12a8d9211aa3343ec7789b304c967432c372ac9821bd2b260921674b1b0a19d65451921121564c50ad182294658ca92a3357931d5b15b19a2d47881212b4c3336ad9a6056d9b376deb0a17b65467af22f2668d330412e1865b8af3843ecc7078b0a5e4cf0cc84ab0a709a50cdb4a5a8c289b63cd346c6145a8558cb99e34c5cccd2fe19e2a6acb0a789e61a61a2788b50d326c3c421559042ab20d2629821973363d97b2a65a87d83d982528e16142d5910d115a15a7d814a609f62b278b0a09b564708cd34d5b15f17b3ec27cab32616a31e6151319a4859b5fccb47d47))))
(br 155
(k 9 18 0x192ce8738b9aa6758af8459ce30d9b0c71c633e4c8609a62427780c127cbfb6a7d863db53acad84d8e31a26a59f2dc16e7585b89f34c32acf8e6b1e63860ae63bd530bcb1e18f3ac38cc127eda9730c53bce750c2ee5a8d693f19a3099905b8e70c730cfb17a1c6214628bd2ecc10c71c62fc54d9518a1a95c4c11a92d55b3a42ec2845e430ce51e4a50e918a5e4b5066d8367cc6a7e0f20f2ccb0a0c7136358a135233af284f98a2d42d53f04f8e5176ce8ce8bb315770879b91e4508c50a14cc6386996ac28cd8cda1e0f26384d99b2d57930461439c5b8c3394bc8294cd7341866090f1d23157d1710c1664c29423523146a57930a5aab688861434c5f86989d30c62ab6908314bb0578bb60c6983d98aad84a8c530a52869c4fb4a728619120a5614d293a2e2254cd1e410f7357115b28426c508e3038db96741c655864d9d26cad9427345cc4d98ac1826d9d18a69a4212124267da508f6e47db0611269b3a1122fc31c5b9368f8c50d386193e13669a421532ac61a1e50b0a1422ed5730418a9082bc34c5798a90ab614250c38c4d9f613690982648c28bf18e55c31c7b1530952dcd31ce056d2130a50b4e61831c609850f64d85b8bf18e43d5b0c33ec9f3c435ae689088f8fb5ddb5090b52142da8da9f6608daa7e050aa68f8e69a50b717e30d1f0fb285830ab0c33ecd361439ac1830c2bcd347d851716555b2d4d5090afe614484614c1674242698609212ee508b50c10c31922ee69a4214ac6850cc118a6386d49b2d4ab6ec2422d4b70c116e4f85cd830c10b56155304ba3e24277aee558484c12edab060a4219a10e27c27d1f3042d4608ef5dc26c9730c27cbb14e1792acc28c131d9b061ae62e6539533acf3)
(br 161
(k 9 15 0xeb26dcd04a9a6315a917b38c1a65587593656d470953bd1b1c639c908a731a1a226c344a73ac33e688e30d11c61a238ca32f5bd02f49538c4bc53936314b503e8c533c33ca71d60cf2f44bceb5e57b1a614e2422ee56cc71ce19667c7194e1c6678aa1c65dc5dcd10e31ce33d5b51c11e17a34ce30e329ccf46d9b3c432e34478869a4224271aee0daa42bb8ef3049f890ab61ca1ad5dd9f05a9122957b15b2f67885e9d618f3accf97b2e2344c1097b6a1de67465da95dc4bcb597716b34d9f0bbb6a2eeceb1e90b4a1a22d4718648f11f44847892a3144fc578c13a44fc608c529c68c3bc5dd9f242d49a61c61828b9471471de73af20f233e60869a4233e78b3ac39f618e2ee658bb9a63ac3ec2dcd31772426087d9d6d48678678ab1f6bb82557718269834cad8f629433cc166c16a7da5e7183252116a1d64bcf1090aee324c11a617f5dccd89f56c9b1bf05a992156629d616a678c11de73afa2ae0bd214c90951816d4b506b57b2546d4bd0c5344f10a99ad1ce5e9210b508bb5a39ca997a1c60fa648e71a690b6a3445ec688738d3484c530427c7797f0d347c63ccf6741965792f1172940b546ccdb1e31ecf99e1ad45c9785e8da83daf27899e15e73af60c73bc5283ecc14bc73a42c9864865aa62a63ec5093e47c27ce73ad73)
(k 9 19 0x748748c3b3a878da8324cb67416a304fb0d31f66287d99609b304e9614678ce8e68c7b0a0c13259d32ceb0b990f242c987890f196186528cf0b521e609216144bc6087d8629e2659bd078b1ec9853b0a75af25dc07d93eb98e73ac485852eebf80cb66c619a6c28305852f4cc89518130621ecc8659e217a355210cf90f6143552134dcd06aa420a12fe6a9921a6be875abe1ec888cf0d534caf17a31c2fa34c791921a5354a13041aa4789b2dd0f0284649826a9cece89085a869a42af834cd50afa42659921d60ee4783b8e6ae6658479a27882d5111827398a1111853046388d8c11365a8b734c6142d4c160c34caf996336444bd5e416e614b50b534ccc8254c73c433e518bd9ca1865fc6399f2d51b08f13e658ce8c28a3196d28c92f2609f60e319a878372ccb3a3ca3bcc13246b4305a906e59b43c2bc4d8e361c6e55f614b50c15f4e956c097354b98b98cf97b3ec1366994260860a1e11b57c30c306d28d29366a9f61832e657cd5026cfb304af9d2638142618f613e4d9a634a0a566c7b186336af9962be43ccf2d435446ccf1733cc1f66298e15e6984842d51310ecd99678b0a336336bf814e78b36c2879b061e6b99d61e212e2f634a34c6596a34a609f618239a78b3637687b0abb82d42dcd50e6a42d3ae60cb16e908355cd1a939a186dcb0a185355a52d55f0bc84f8a169585021c6e4e91aacd83db4a1865bb0a5a8608d55cc689f6069b0a5a8e69a50d2b0a5a9aa1852d4ce869b4a60a1e19e19e14618a3d98e15e31cb99a66a8679a203d95ec299678ab68fa8e032d472d4bfb3616ab585a8cd8c3b3ec28eb3c439caf8f11791790fb47d9b0e90955e47d9cd14747d8705e55f1ce3a5851f62543ed1f67c57c34c7717e6296a13e444eb56d3f))))))))))
(br 114
(br 170
(br 174
(br 102
(br 106
(k 9 14 0x4dc57c9d926156c79470c7a662fc1569987942ca3899986879571335ac5ccc4a922be0f2b5a8259b4216e1c6558619a6186878305a116e5acbf05ba6e15734c5ccab0499c687a822d65f81deab9a62d65f8ab8b728e8793717b5246f03c95655c5acbf1472768798659aee1225d4ab85f89f1c215610ab584fb4217e5b8f2a0855d8f04597e5b96b4ec27634cb30b32ad4733c4ec2dd0f0658cf2f45b8af13313a2ccbf5ac2eea49a64dc0b32250f1c626d4756c5dc51c998f70c496e1224eb3ebf975047966099966379ae17532c32c32d495fc5fcba9ae4dc9f0c598f5d4c48ab8a49b14cc35c9115626609f654d299b524795fc03054930d895fd7b26dbb15f3161a11a157cb30ab844922d2b120c21bc17c499221e49d4cc2442456b04ab4aba8c4972a0813a44aea5ec186baaee31a186bb86ec6f13e0ce1bd7709d22c892bebfa9215f07f5dd7532a63455c55d493366557f4dcbf0b5b421955dd491415d4504ca97505989b5045dcbf6855719b2fe34a684244245b16356b19f059b62ab99d2feca8bf8cb63d335cd23)
(br 116
(k 7 12 0xce91a6b53109b304196b98d32ee26e7584dab68584484e9312ee8b93622e4f8c49062fc20ca70e31bd0f00865f8c2988309771994c49b91213e2dceb0448c24dcb31824697a17a1532ee46a623ac4cc890b0afa2dd37055d772242353134cc3)
(br 141
(k 8 12 0x1732ac262408ce91a14e4496130c48ca0865d7551c9897a0bd0bd2fc891566785b8a397a608d083bd3b08d525230a997a30d310b3102292538ab33d8d0c104fa16558a0846a625e832c44aee56c2353108d304c31792e615f2fcb091927c27cb995617e2dc538ab5ec34c8933c2f5a33162fecc8bbb42608850b759c4ec5ed47292ce85b90b0bf33d890ad97e0b35cccf0a4b12bfb769192217d18217e4085f82cd6124613e60b76182b391a6185ba1611a0bf5ecb0b2a166bb85389f5f45f45f9825d4cf0cf0cf51c2e6a0a462ce9d848a6216748cc12f557)
(k 9 17 0xab174cf11a4882349130c21c619d6246464bd0bf1861062ac8c97a99830c4197a1864f84f89b9860dd93e57cc32cc8d14924608f27cbf33c26cc6977684bc842c9f17f48d99244504b908d19542c655775ccd08caad663c5e57721435c5c8fa2144696629c684c79365eb622e65ec316e89a15dc68442842da11745dcb9b2a2ee5ccc797b2f5b1332ce84f8bd5f44642ee5f57f48c5f98218f2ccb98b595b46456cb593b2fc23461982b382fd313125dcad8b999e13e6088c9c211e13e26cc489d35c4ecad87595b274bf17d4dd2367c0b9902255b13323057d17317e5eaea5baae0a3a326182e6999864dc30cab2345046b8a097e51c11a30c5eb4228e2763c99e384b31950b30ab26e2e89f0ab2f42ace12445f8b93ac13e619825bac22e65044cc9891a2cead82fd310911b12e6a0a4617f48d472f40ba538b71232cc48c27c29d7751d9d38416ea092342c2fc5dc5ed47234c30cb9c22665e82fd2309997ead859a266181865fa46b3b1208d2f448c234bd27cc100a74cca08ab214bb9c251c48ca0a160b98d24e8c111261b5a28e0c51e4664e12745c8c15f4156328890bba1e418608418ab6ec26d7348c2b6a39a61121124097e5eaea0c31a2bb8709d61c22fa618244bf2f52305f91a17e5ea6217d32a5b88c97308d3845590a30c17e42842a3210a2fc892f42acc105f9d60e120c5e8c48ddb624684f89d2fc59cb9956918d886c59d235316353315f044ab632e75a1e16669859956a3ad621e21e1561725dcb75045ad472cc16e619473ac2acc1584cb))))
(br 116
(k 9 17 0xeb0524eb26e85b2a4c42624d97e0ba2b64682922e9d6144444314eb2349106549c8aa658bf25c15315326d110cb5dcbf96b23454c5d4c4b505d05d2d6988c4ab65c81369997e11a4c44896a60850411e4389b33235d8f45cbb82d4b70971b12d4cb54c31e25cada2e5dcb594711721e4c4b09aede832c98a1e2fcb9032cb925c4c4bf3146097a11225c5f84d96e1575dc5ac685776c4c297109d0971365b84497e2bd951a42d64f8878f60f25b8998bd90f51c5b96b2342e887843a8e24c43cc28bf4ec37a26c9d12a5b8d259824c4a9f61e45a8498b70932f454cbda8e4b85ac9d89331251db12e26855b2e435c1bc498972fc2ee56cd31ae4f8468a48bf2744f99634625c25da104a92ebb96e28e56c4e95e2665c9226a8d68b99610912fd9509716e6080a22c25cda124451c89654b50eb04dc973143149b8bf314579331a44dc992cc392a48892d475b2a2f64dc1bcb53043425845f82dd0b314b314928e4b82225a96625d850b53ac166499824882d42d5536fc6856708b2ceb58c11772a65ac6096e9891a2a62eeb385988b5ac5ac4dc26cfb0af2fc696f4684b52f420426e3ec5f9025e8b72e4c3)
(br 123
(k 9 14 0xb33846a83d9410b72361aa6589dad6bb84a86a91a3924eb0aca82dc889869887097a222222bd813e4686558d274890c693a709aa2fe16e4d8a71232742dc2dc30d7b2345ec9d25c6787086797b2345ecb72ccd11750fa2f67097a16e17a65816e6149718928291af66a9722d81e41562bc5b8824eb2a1562247d0b705396e4e8c69667082765b8cb14e11b2346589d30c970c31c25985799e6884b91916e1961ae918cf166348354e119f4e48904e577224918cf1f4bd1362ac918971af1f4a09aa2762cc2e66aa464c4b70b717b2826a98d46c28e112919aa12e11e2244da469c8b71665e8408b70504a3aee4b9aa659723f833c469820fa2dc3047d33c9891a19e4f8ab0d8989524c346c35c654a384787b2cc6553b1f40f6598a49ae4ece109b4c4384a7444061a22bba9217d30c5f4cf51c19e3e96e2ea444a9a626588885acc10c132c26c44a221a1305611f4bd1b116b684b08888c1111089525b10a3a92bf8a3ad6182b0b2a0cf1231ec4b9ae708d09726a96a0b71669c8c317a2c217a234c305d11a2f4b70469862f56b3041951364e97e2bc5e8bf96b2d42fc6888f17326cb705fdbb31e2dcc49610bf5ad950b3aea5fc2ac5b8af63c2fcb0ad6de9821262dc5d42bc852fe16ed18ba97f26cc4a465c9aa16b2cc2f4c132d33)
(br 137
(k 9 15 0x2fc2f45aa3617a089136d096a1bf2f4bf1c68888899d16a63cb59820b5182ab8619960e32fcd511b15b0b55dc5dd67444222bb848b12be99e17d15b6fd1102ccd55dc2d460afaab9ce11b19e16a2ad11071a365dcd524416ac49c2afa920c2b1e598ab9672fa0e73558f117584c1030d6130455856c599aa5fad605cd31182614c310f3846aad613e45c61afa1c227c6ab1e65a660bb96609f304182bab0a2a6b084f8e75dd8f355370e3055afe9986786196a1bd2ccbd5ac1f45c85e9c2336bb8bf953584244cf9333042f4b330c1a62acb31d670ad63360a743d6b33ccb0eb2d61c6adaae1d633ead8698ad9770b526cc318234626cbb996df85e8ab38d110624912f429c4f84f96a091304614b50b56f57d15713e4598632a32a244e333d1b0bfb0a236d1845ad61a6116618ca9872cc8788795ead85a8e70b598632d0f5dc56ce309b2c239c7d84d9560912ac579c66082ac489c6679aaa382d60ab2f473afab08be85eaee4d8bb9c6de85f4ab17d39c182be9861aa54c2fc55aee16a2fc55cc139c56c4458530dbf060afa2d4cf0d516a71b2a1025f41a4e705d3546844998f0895acbe8739663acbd2e425c17f23c9716b27c75b0a2ee63cb317f13eb9831585167584cf38539)
(br 95
(br 152
(k 7 12 0x62d6b32a2fe5ed710c35dc33c619752d617b186b3ad62d6bbb622d6bf8abb3a08116e38aea5e9961732ce5fc54d7b6b42f57546c1532351b17755c2dd6b30418616e6591a1b12f46145dd8d0b996f0e35dcbd685bb54c08754c8d30511)
(br 92
(k 7 10 0x6a8348bea723552304b8afa466a89191e4986a87f3544888548c75956123354e7024cd5091266558be93e2e9822fa1892745d17335a4289b9aa09ca2e2e9372764b8349d626626e488a709a6096e11b24c4e56b023cc320446c9325d612ae5d49c93727656cb713909d2dc619411fc2743fa66658ba939354354308d2a72428505b110a2826a9229185b8853acbd)
(k 9 18 0x39c2ae739a208d2dc17455c8d39cc111b139097204b7222224c305b827c792cc34a3ca464e86b4b393a448c109d83c92e5b88911b48c4ccc11a155c2156b234d5039cc10c12ac304b71743165c43057d55c68460a722ae305112342ae112999962828d8b584d8972ae40a725e89985984da66608bd35446c684d505e8fe9c83c8bca72ab89da224e82e91b1964440fe26e87933095136ab8af234d5075b6246c2dd39314222759331396bc27cb389d936ab98217f2d655c525111e4c483159f4e434cab9124eb2a34854d332ee1869b93b2fe23c1744681824da4662c9d96eab82f4dfa462c2be8918bd1571572f5412925b99628248c1b148cbd32c9d8c15ac2de918b98caac2292bb8bbb125b8bbafe091b16d097710f0932dd3318b2b69dad66a8af8b5b1617b62cb706784ec3896a6a8459562e86fcd512e4685e4c48ba234c10619d656c6fcd51124ea9288888953276444cf1533ac9195b02d5114ed77161674c482f288a76608b0933354b716132c16e6a857d234cc88afe15f33c57cbda762e62be9da4656d1b6b42b6918c68bd4ec2cc2f49d99eb086185a9232dc30c9d1562465044cd612f4cb0ada4630a12691a768d8678b51860972346196e2ee235494442ac5244699e608a48276cea225acc498d5dc25c67b0a2764ccc10cc9a133a2766ec9bb1a2c8624af96b2ac5a8af1bc2c64dcab2142dda317f2d6bb8c48cca762d6d09412924ea463664446ed2302adbf31a9193a684685370ab246246a48bb844a764e94126ec58c488d2bc13a55c2756b48d33654d559c91)))
(br 179
(br 67
(k 9 14 0x1a234c8586596132c9111e4c4538c4865a825c85bd0b344b70ab9390d1166889a60a72346144c5731a24e8999121a2b0899972659c22226089c8599963045388795e17765422468a76046922a4844a626580fa53a76b08a498211e9c96a111292234a711e27623423541272282489a22462d4c12dccf0d6865afa21e4c865b2a3e82fa5dd492764c5112d430a5b8890cb1192dd5b0b71731a26591b48c4ec4ed77272888baa624e8c1043d112d48d85a9962226882444b9a25b8ab8b31222ac524b53048d30c18221e5988795f25cb916a3424689d1c1045d416846856b332362156d0b1ede8fa0973442d65993211f25c8910f28267899982ca8224b919e32c3445c96a1562d48d13a48832c5c92e16a6786791216a599c26a84643042d511236598448c111b2cce3196488b08cb9820c32cc678cb2248c8678c138c61443c65912464696f44e4698b71bd0974e4488699126a83f848c7f4e44893332cb90d50d5122b091127232ce11570c15ac8d9114c4bd)
(k 9 14 0x5aa467084689113130c30d1708d48c55c19e4696a498993045f48592346c2625386895e2cc11e2723d94e13b6b4b306f1c25844c9ae5a829c7b18660a221110b55f448c698cf1749109112e618cf2225a8608a0b0abd85cd57236445236542d4234c14c42822e97235a9c8689110adaae8c85dd734e4c284e4a099e2cd61384b704b86ba46274b715e2f6489232dc2465b99e1de09148cb70e333cab1331225ecaf18f2cc33c2ccd72244cc266b9a4660b2a1de1f634425d852ee30aad96e156678778d712e56c6795e16b1562dcb0a6655cb3384342e0848c9738405b3ecb717634c63cb30d324c25c63cef11e558ba5c9aa2ea58488812265a461969884898216a30a35a608de584d70b9a16584c52dc2dc5a84c85a99623238c2d5612dc7d0cb0891775251109d96ab09221571f45dc469572c248982678b08a0b5a5c857c5b8baa82658504b75845dc23d8516133d3909d89c99e34cb096a32d1138418a598b09952dc5c8685112d42dc16123d112d42325b96133a5c8598693041226b4c12c24c8fa0d218548c4099646c4e4991955844649c99d30a584b71954449d1490b52c26588db3a18a23c5aa720e23425dd612725b82d56b16e232615232644dc5ecaba9216e58533304264684bea928891a61824c5dcc299d704b91851721b165c5dce30e36845dd6118f67465c71b323eb7a1720e312ad08b919d58413ae8b0a5b9221375dc5b844aea2ea33d610c79774e44e5611614dda10cf09d2cc5d8b76644e45858f09cb1ed0b0a7089186c53b2c2c58b0b4216e16633da10b319eaba822e65fc44577524362bf86b8ef5ac2cd614cd9535479))
(k 8 14 0x4085a8cf07199e2dcc117439c3f8b751ca096a4cc3447188943cd50710c24e426c719822724497a0ba19633cb50eb2642641c4c12f57d04493a0eb4e4cb8879125e82644d97a2242f49993a658658559d66082e9a234b7a186102658be96e0e324c22449a1e1c62e825c308e31263e96e0971fcab87198505d12644a1e5e9aa15732c2dc8797d17a61a4626617d39c5d16a6097216623c5b8d697d32c2d45b9a20fa274d50cb2244cc2e62e96e4e45ccd52e40ab32c89139584bd3840c4a465b86c460872305b12c2684b72461c635c44b1234a879aa2722c26a98618227234afa5c83c86c4ccafa7d45cda155c5f4a3a222fa1615f47f1234cc5f4b505d1616b4eb4e43bc43cb919e1f635c25cd10d0a4656c67ae65b8af0b70fe4ccab96616e68561354e125446c5dc5c9960e716e2e9ad304196b98891825a85b8cb112266608678c11967197a11b1824445d25531)))))))
(br 102
(br 198
(br 106
(k 8 14 0xb197318f1671862fe55d7357c5cd2f0c7a322fd6b4cca08558c308943c5cc4489b3c411a8595f2761333c49b878a76618ab0afa322ad6b1a62d638418469972a0966c989d82cc658bf0d32e4610e32454105f89f5242fc4d94a504294bfa6e26e11932ea4af65ccb584496b4eca09666185f94345d7706b8fa17e778779860bf224528f152411b2fd492442cc2ad1750c25406b294498b706b5acbf0bf35c71922a099e05fa7608d2cc166d88b3a765f98644813e469962fe3f86d2cc4e88b2fc32c5fc9b0bf8de5d85e93a6b8e4852b62348274bf0cb18916624c4f97e13a2ccd7224614cc26c13e449860c35fc1865edb155cbf4dc08d2fc9f12a275410af09314a25433c77973234b31122824785ccaf1412745288932ce1173013e5bae63299622435c658b71a62ac9b1570890b3b125cc65c49ad6312aba664e81fc3588b2753b1a55042ae34abfa922e6a0ac60c315622d7f4dcbf24523)
(br 116
(k 8 14 0x4097e09d6b4196b58b58cb2fc62c9b2342d66b83099621c4988d17b1964e8a993e3084989d20454ccc8235532d6309125f97a2821125e94a98862cbf09d2e66585f8bf91a4d820c5fad60bf274cb835dbb32e5cc811971062fc55c2fd6b234615042fd3705b9061261411849d2fc1063d95326c224136598bf17b2745ccb71848d4ccbd48c584bc8c988d0b75cc26c35c4f97a918428b991a27ceb0812e63c4a5504978789930cb2347582deb996e91848c9b12332c26cb315e11a5397a99a1614a65c14a59ae634c0b9b9a9894a4485cc4493e4685dc7591a14a44a6e065ae60fe5bcb30b993e3bc9b11e26e4491a918196b99633365ec294b9aa65ad310cb5dc7583489311213724410e358b326e4689b9024f8998369021122e65fc6d2349b09111e2044487f295232fcc3)
(br 141
(k 8 11 0xcb8bf4ec465412ea1732ea919412fc6589f04297e48865cbf1c647859cb597e2c617e978f75ccb74c5170bd0b7a822f4d30b9a82558a52ee13e91a16102095464294d1052a621229197e17e4486a2449d2fc21c8d2cc26c810469663d9891025f8d10d12cc4da4613124627423e98b3a468bd22449141584c305f93e17e528598b59232342ccd317e0ca97e5390a448ab0a512a0b32945390a2d630c8902e85f8b314e4294a17e29c599122d82cc8917a2946d3c42cc48c8f0bf17a5b8a508c8ab17e53862ccba76b59171742fc4eca09a62acd0ac228245c27c2245f87253834ca706f0a52f25397e14e38d176240d65845f8e30ab194a723485244cf)
(k 9 17 0x30c8b96b2ca2665e8bb8c896b1495ddb50bf59c744b2b3e13640845c9b2d6988504366a0a16282b59676c4bbae62e85ac9993716b2eedab761412ca5dcbf4c442c9188fad659cbbae617ec88c58b2ace47c9b8b5ae6cf90a2462cc59c9d97b2fc48c4ed673444d9736242f417e99afa09b48c75ae662c174be85fa66b582464d8eb2fd7b0548eb2fc30cf11362ee6894aba86855f1d616685819e28b260512e45f9d62d62cdbd16b3161eeb98cf685411671862d62ca6b99e19e5f8bf9d69d8998c30ab17b2346195f3ad375842ee69812a1f4469668c88c94e678244a711e33ceb22ea186254106253145c9197a312524919170b9a2e9896e2e62950b059d89524c311715f2fa504c4a4617e61859d2342d330bea9205d3844c47597a1d6be83e8e120c5581fc9d2fccb95213a2bc8548c2dc48cbd12330c810bf06910a55881295410b3a1614ac795364c38d312ac419191410a530cbf0e104f8ba2fc2ad7d2a426ca51731361a12a4bf2f46b45284f8a997e5e91291a66ba8c599719742c294e11862462946ed730a50a548d97624346618e109197e5e8688bf295750bd0c5b62384890bb5cc624ba9869885cce11860432fc559732f44c4559661a265c2cd7364c214558d897e528eb09f0d167442ace32e6dd891bb54c8d02f57359ccb90610e2dc13ab39865f8a985face5587790b06506565c8c97ac7a4699ad616b30c42c5ad4115f21e504c315f0d0abe2be85a6655966b080599a64f8b738455aeea19960cb30c6780ba16e2948533c33c5b9c22e5731661dc14e5993132c14a11e67a2e14a6590b38cab0a7061870ae6d096616e75ac2173112538b590b2dc5ccb30599864782acbd19e71830c20ca55cccb875ac2224cb43c044ad64294e5041162ac8f044a62659862ea31617ab596509f1562b209f16c55ad65e82d8bb2948516b19d28227c2456562cb74c454ccb18b5dd172fd2f))))
(br 186
(br 190
(k 8 13 0x608a3ad612aa082dd412860f616e6798a14333cc145c5e865848d331333acb719e85823c5b8658bf2742cc6594a3c8a38b725e4dc810813a46098616e17b2f42aea093348c67902102085a8211e618d2186409e2528204b72e40d44a8c33043c44093ac48246ab891a2e5ec4e9962fc8595b4cc5cceb2dc0d247829d7317e5b88d8348bf2dd4116b1d66099e04797ea08a08bf45c4cd0b29414a6089184e9192ccb985f94a5b8810ab0b22322ac6917e204cb30c17e26ca503297e678cb1d60d8ae62fc2fcbba826585055746c32c9b48c48cc12f4a91410eb50c29ca1ae612a30c50461ae6598598504eb43c2a42a59748c5ccab0794640a72ac7703c8b28c94a6585485b8eb14133db1584e1)
(br 214
(k 9 15 0xe907925e67829c5d304282408919d21566092f2f427c26cab0ab45cd514315b4dc4c4a70658b748c7085b99ea08d10cf5e4156a19bd33c68d312ee978618408bf2f4e90c30bd4c4cb13738413e152708c30c351ccb065ae62fcb748c246a389522e6ab623f8a18e33c467a865592317e8b855af230c12332ed89865e53704c4ab45c2acc30dd97330d2351c2dc51cc31c268845d3128e262166558bf2dc2dccf0b70b72fd235057b05f986196918ab216069504bc89b9865b850cb7061a46659c21562825f9790cb30cbd3ac2dca085e8a3a2e74851cb7081282618e10a38a3936618a394e0c10fa56d470a7225172f42f4708a3986989961960cf58d411c297832c8b8cbab622ebd98751cd543c22e3d88712605b93a7093e30c16132c429661665b842a6255838c6585e9865598218f30457cb315b2dc2ccab3542f45b83c846479354b30b31864482f426cb71866582accb63d3104d97a32c354ab16e1965ecc33050f0cb1aa0e9196ad8c116ea992f0eb2c24bc7485655b354c32fc5ec2f4ef07935c6c49b08f0f25f86a84d986079354b309b2f416661827589354204b72fce90b705b8a3afe6a9893165986ab1e6081e49d17a0ca5485497e13a1065e85e84196e548af05b93a5f8860c497e4f86a89f0bf2dd730b317e1824fb2e4285f84098617a4f83082e8f25b85f9aa4d80ca5b89f5cc26d9709b464274bf2accb48d33)
(br 230
(k 8 14 0xa723c2fc3c9193125b83c81e53342ccb0f115632c9193713345c246458c30b993e5399e608224c305f9772d661861a46d286954142c19685861912c49d225e10f224cb384a50bf0c210f1312fc699962a63325f9d2448759d222e69869a8e879962fc890a53c5891332e4246136878fa13748c890ab624c11d10a56243c5711710919862499922448cb9182d280cca8e44a1e2accb0cb2dcb09c20619566589197e18632c32d231732dc32e9196b2fd570919967582fccb0b748d330cb0ab48cc12a4bd0a39370b9505b12c22824ddb90a509b22460b120cf5ac1e45dcf1332528b5ab617e50455a460a52245dd412b611291917177246b5b623f85dd8928e504c785f85ca82918378f11a648c5fa2e2ee5045f9235ad571470b89966187084a9721e54143c5c45ac1e5712cc2ac8c982156305890c11890c12ad8f6bc43c624bf56c2bed18166d189d624bf0ab18b2fd530ab63d234ccd5)
(br 222
(k 9 13 0xa99410ab13314eac88932c9784cca996e50c97826c5fa46a0a2e17e25e184a711755cbc8348b710aa099e1021c60b726c813a42ad1b42c15b2fcb708f232344c115717e8d84490f09b2ac5f99605fa463c826c5f8fe788893a4c329463c2ac548d8a46a08558608faac8e8af248c811e21a65c841887872608788c12f2d2865923182549360a9a1e5ac685476c414743db165c890ac8b70c313eb595325e998214612466591b16e548810919d210278b4aa088b9535e4bf14109b1e22fc69860898a5e55a2e06597e2ad172a44dc978cb42ce30699523045fac25e8ac94708cae28b8bdad62a630e30eb88e8af63365ed8f51db11192c215b24626c8514a166448c78abb425c5196c432eac84657113754db12fd330498ab2e4448878f234a28e879822a630d371b10ab9824da462a63bc54cc322e266aba3221e5c48c9e23e80b92cc612144e8a5052a32708f106f13635c685191470fe34299861aae43cb307184db722094a17e2cc4643b89b2948512309b13e2cd192e479504d5)
(k 9 17 0x15332c4bc4bce122c38432c262b599e3c88929c2dca9887a8e50c97897aee8b855d6b05ba8e50d1705b21e45c464b738455c65953182998678559c2978c2021ccb2ace13441e2b5ad6d297e7488f07b11e598262788f2204b71571840f25f899a3243c5599608f32cd10f11562fd2f05f9d29b83c861304c30c99963a43a52326e8594a0d308b0de29c850d3225470d350c2d632c5b843aa64bcbf03792f2250f08117255855982998988d31330de20c892a424629c29c558d345c224c31372fdf90d316e17e659b91825c4a912f0cb16b30c4f92f2fc418659522e62fc50c9b2ad330699967096118414e55820cc126c32cf111222e71860ac23e97a0b9a4622456d0f1a68b843c698a522434c558da21e4a9860bf2541e4a514724636a9237654c2ceb58bfabe316a9827ccb1dec7a4610e31e3848c96631e91b422a65ac5b8c5a4611287ab69986181e44498665d2312363d3709511212351d1708938421e32e69a8e2fd6b1af1b95ecd18d7b1e3842fcab1a3564b89614cc33631e55d2335e99977464610d0871aee48c8902bd33464c11b129243c55d330b74dc52448d33464790b910f664246608e11ec5e956149464f11f4d5)))))
(br 210
(br 214
(k 8 13 0x123236a38b991b1aa0b733c75a82b080c365d9316e7486aac29b889875a825cd2f17914e355435fca396f2e65dc8d8b991b30419e4283c45597a608b750c50c2f50b0911d6619d228e2868b89da1e6ab0e1226ccc78a0b42057a76bfa4625e98845ce918232c4dcd5061a7697a1eb189185fa76186a382fccb9862fe9d8cba82246c49d22be16e9b8d11a32829d9795842dc91833ca716e16661a7609f56c8f85999614e678679c6a385fa628d8504cf16e2b61c629ccf45d435ec42caf9470b98792dca39d62fe0f12243cb266249185b92356cd51232e611ec3821457c6f684d998f05b93a17a4da46bf875ac21aa2dc0f2598b742c35c4d8bd48d933a445d431730ab64c2aceb4bd33)
(br 230
(k 9 15 0xb892f03cae246811ab8986b28979c231e5940c3a5e0f267ae24782ad4732c0b31d670996c783c8eb19e244b72342eee88c3ae225ec797ab08226619121a4528e10999121c20ab8926191aa3844961112599771d6a397a186918a532c092468bd46c16b22e5ccb091a4884888d1a412498aca0d22445c97a294b7624156224488b292322e0f20f2b294e5288b91a67848859aae3422dcb58aba464dc8d12f0bb55c9b94a6185e5431d622e2f230d3b55c0fa9d84d8de2865592215697891a6e5e9821235ccbb88588ba46468448b592216e24c5dcc48608895c523091a92b9899ad64698631e6642625ba2e2822dc5fa460b59712241e4449365ccf111b2fc2fc47889136919865281a45f94a182468890c13329197a74863d650a4afe5ac5ad65244282c78a094959456d715bc6248b96b61c149244c32d612248d4170c282ca88f9a361c8b8286c7b0e5056b67c5fc9b9470c30b951d6b0b0922a0a1e12322c624b899951c1e448c9150462468cc7989316a08c114148c6f16129266468c74d9f292c483265dcad89b51d131824bd711bb1bb5257330c28e658e30cf13ea18bf45d5718f08926cd185ccb5b422d621626d935c4b317156c55c2d6ab97f624b7a4607964d614ccd5)
(k 9 17 0x5ac8915720465432a5051b294b59e219f26ebf8bd97f51c978156a191b5ed1717b0599e2448bf5ac186bf8a39bb5ad0f1a10bda8ecc8cbad628e8baae2b65ecbf96f2d69981660ee26ca51e54325e16519f62cb88ddaf63caae0bd9971e4bf5ad413546646a8b594a1770c996b295c91aac8a820f2bc82cc2665f93a6a848c9b30c1865f8e309b1c648c2668b97e3c85f8b25285f8c320430c32e61a1644b2a1991775e4f12f4e90cf030e5fd332f62ee5c5412cc5accf3544082ae4cd9568cbd8558fa2e2a091a30e316a096b594795842f2619171a225e5dcb296161c5e56b1652d62d6b08d10b297a295795ec11a618a516b30e5e8b2af275858d2f2f21632f2cb9bb5ac3556143c16527ccf17914745c6894a21e45cb597a0a54645248d0b791a87891a6e618d09712d66aaae60830e979c2102362b098645c2c250c815ac6085584cd731dc448d1133584e132c5ac2448533c748c10998922e63c8911bd58468850d17304b702ae5ec8f1251b05850f156a38b0a666583625f899ae62496e2f62d6878ab12355c56537157524c117b17165c5acd897e2b2b99611b15dce930c8d0cb16e1960bf5ac708b5a16538d88d8a169984cc79136362658bf45c17e5b9a2428998565971772fcb897330c8b96b061ae2d89d218606d50d17304a50b71b116124460899b0e45821e4688317e448b916b304a701248951c0b34edb13043056108f4bc4cc4888932c102789370d8a465f9d2618a19333628b82252f143089665651991e22e57109baca33eb89822865ac4bd3356424460860a324dd611f4bd1b11b151c5dcbf8bbade5ac22448b0e2c226e51da32d6bd84ecaf96b5eca38b7a9201a94a3c8895c5b130c2ccad9b14cc28ed8a2e1575c4bf9731a35dc2ee918d8a8ebd8a395961c0b348c55b2e5cc5c5192c22e2a3ad6182332a3a2e1712b2599234cc7d3559d)))
(br 216
(br 190
(k 9 17 0x11b1d255d410b3aae998468bf06f0b193632c8d1226083049b1962fca50e9182bb82ce65aae46c74a460c1624266adae6043996b9a460c14ccad97e17b266505231333044cca094a4d96e8b8b3826cc15ccbb8eb2b618955c5e9828c92f17b2ae4d84cc8d14a23cbf05dd7317b2e65f91a749661673a43a4ab9732f6a38b9a5e2ae2aeada7625e6e44d860aae99b7604d982ab860a363a5790b7123282748cb10f30497ac60ab1f4488b985cd5730e266bd9662ae2ce9990e58c8d102b086ecc108d58417e469d29b98602dc8d8ba30dbb55c32ce3038c8d5049b9d223e4cc14a99859a5e658e95cc2363aca91022f432c326b98879865b85b85b8c34dc979d64689b85ed372dd775850b04648f24411e2cd4714729c9d8ba12237abdac204894e35d610a72fc2fd8917308d584c4a8e2ca5846f51950ca096e0de38cb985f88d94e55c71a7608d94e9d9575dc11a29c6ba762f5611652f62ae17a8caf22ac2ad6350cc11611e22825f8b2ae69799e28628226e75ac214750c619672c2598538b0a8218a5dd430418d32ceab8c5a8659ae624629455d331572eeb9862d6b2e6a0811e27c9114a8ca862662864ccb315751d6132ce1)
(br 214
(k 9 16 0x978d52fc2625f96e0cf4bca18429774c4ab09daced095f624685730a713b685772fe17333c5ccc597e57cbf96e2824c58f24446c15e9d8d15fcb9a4625e5dc685612f25cc30c9b923262bfa1e0bd46ca1850cc133c2b6a39aa14e2ad2f0c10b75dc4c4598378b98d197e5b99e2dcbf06f2acb29473051b13b26e51c8b90b3a44c44285fb461bb29cc58ef17ebb85f9772cd2f0ada8e6a92216e16642d2f2fe2766085dcc33550f0b996e2866085cd0b3a4eb61c1ae2fcb70e92364bcb319325e7582cc61ac225e3168d99ed088da463764bcb987586197364d6111346c46c46ccf1d6bc8598eb246bfa8e16e16eb0a6e0a39775e45999e09133c75b1e232384b750d6f06cce9074a16d09475fc5c42e6429a36852f2862a631667d7328656c5cd5f0b724621697ace2be0d543cafae242d61161161684585b315f2e29194731ebfb261bd3a43a55b5e421cbc8c305ba1634297864ccb51c64d8f2cc30ceb1a156c2e2bfa4650d6f4cc26c2fd3b0b351c26c5995b2c21565842cc9b15ec9a66137584584bf1615cc584354c328ede9312dc0b348ca3afe60859899ac26580b72fd894c4bb85ea4614e2e65b89f42c0c991a599892b6999aa28e5cc16626d7348c246bfb2e0225892cd232fc2356130ce913b1411412cd230bf1bd504b711f17f1bc1225997aa385cd530bf19eb1a628d88b823c2ac5e94e6085ccab2dccf50d7b)
(br 206
(k 9 17 0x2fe226b89912ccc8966b599b68c655731776ec186a98644c5b762fd6b4c45ad8f0a3a1e2fd2f0bf97730c6aa921563443bca3ad6a190b0bb9953a4a19614dc2ca8b8678c32c263c4c4cb18f50c54c9198f3a430cd50b2977524a396b286dd8b623248c57cb295f46d231674ec46d771bb5acb098611b33c5dc9d986538468e1344b30c30e948c5ba6e0cb9869b9612365ad0b5ec6ec2fc10a6794e9d8bda3e0bf29d7711f0cf29c8717b2ee51cb321604398228e70867a5e0bf33cb996e0cf46cb9a16538d56544bc42cb70e116e529a232a644b8973177091a925ccbdb762d874afe469236546557b2ca09f224d517f2f45dc748bbaf6528b6e88bf85faee6cc9795f15f5ac5dd230bfa4611aca8a50bba466a88797a1956ed731bb465472cc5fd0b0bfaca16eb884d95f2c2bda6e61821cbda8e28edd8bd94326228667b1e42d1755c59c3a43a4b313608d2c25997a30c85ae212368d7f16b24663c618af855b1e8592f5cc5cc1668c8bf22e16e918b089b1666190b5c42e2b985fb72b5aae32662c57cb59664dc5acb897342c51ccf846b22c78b39712a62cc5cd8f0c342d951a31935c5615bc1b930c5e8b996e74842ccbb72b58cda862d6b0af6998529472d631e1372942949b42cbb87888f34251cb598674842ce9584a1814a858b99a330ce90749d633d6110b5dd2f05585fad645c43ce14bc16655a8625e8590a16b174584bd14a1862f5470bbad62ee655472cc9b84eca199ec798208533cb08979d62d62d6b995b2ce438b99672c23325856b6ec6ecb08875942fc5cca75dc1d6a196716135d8f12f17b0915ac8d2ca0952feca887aca584c317a384b326e0e95ccb093742cb70b70b74ec2b643855b762cd47091684c78b996119947cbbad64dc0f2749af3262d6ad86856b5853335587)
(br 222
(k 9 19 0x2362ce5b97102dc3d95225e44ae214e55c5bb425e8b38204b75c56508c89b5fca547c2956726e1d64d87e4c456d4755c2fc810ab19e147504979952fe17eb59652dc8f0e116728e67ac20d10d21e45c8a91172344096ea18858234d314a2a45f96e0a734c8c8bf33c2f632a2e25e5572ca5499e25e858bb97b17b5c4bd16c2f4528da8d8ba1665945e8469d615231629c5b8b3156709650e0889384a50a542c16b07d62ca9087a2e44b32594b88a1af21235c4d0a665e8ba6587588c8bd9913165faae1192ee42d575fc294d11311a250d6b0aba4656cb28a382ad432d6ca855aca708384ab294102cc97122e286bc8bca665e899a16658708b290b2dc42c4099e0812dcbd5842de2d65fb325943ac5dca516642d950cf5c52f21416e1472f57917916eaba2e2ae0c5ade5387590f61c870bd94e14a8d88c97a2f6b28b2ac217eb584ecbf55d790abad621ebc96158ccf0af3421575e49b94a15714a689615c42ae4cc184ab8308de5996323414aaba6eca8b191b1635ac4dd571a46845e56b0ab584b29712f4c330426c528081644a52e246846ca56550b08917705f9235ec48d4965432a5fad62fe59da11a128e5ad991775847357123417e136918f20de26c2fd773c4a530c5ec5dc5faf258448c8d2e25e9d208b2cc5841e4bf0b30bf2957116b2245fc9b30c55c2cc34c8932eb588baf615b5ec6ed6f0bdb2abb8d18b3584464b0ae261a8e32a2dcb88c8a469b8234599d216b3c411ac88da15648c5286b85f94acf8c39dec5861cd18cf8ef62cb391ad08f234248cb950409b7348cb26326ab864d7f09197e65d6f2b65c45fd7b6545bcb88b38bf55c216b898f5fda11970871952ccbf5ac4dc25ed08bfa8e17eb597b2cd614ccd5)
(k 9 16 0x216c398f1c2074a82c793330e5e81de5997363ca39333545bc58cbd0c797abb8bf9aa62c4cc5e94164c51d8768c0d09aa42c65ad6c586e4bfad627625eb5b422fec7ac606aa3eb5b0e052a82354a9b4248c30ee8a8e31661d6b1a163d73117046abe6196b1a10e899e384a50a5117141294b7087a5e70b72282858ba16e46ca95042252f18233ea39432f442c37246a2e13724646986748376c5a8263c978c397f31ea39aab7b320bb94a2e8528abb1e31e294eb06882f5433043c4e9295777442162e8e90c11965847497a525a116114a708998a197a3425ac3493e0f7294e907494a658e17d57916333e55d6510b13616e27c4d9aa584174cb99b3266198f19e42c8d15b34263cc9977354b289992f0b350c465472f56f08d14725e5eb320ef3264692f1935dc5fc5ad9331e89aae10b64c87842d2f3ad875c4372b98e5ad61d2b8842d7168c68456d6b1bb5dc5acbb98218f304bba863762be8f97714768d1b1313422e2d1860aee978234c30b33545284489f42ce961c2b6376bb8a9ad663c294c7af2c3b3e10f1d6b999f2b61d6b896b6642f45b8598608e922e5e90b0978ba679120e9224a50a094a0b344c5ad9f224d508d17a2265282ccbf1730cf2fda30bf5dd2f1730b59668998f354346b597917f2b65e57767c9f1471170f151cbd14a31e14a599aa25e858cf8cf94a11a9796e6582ccbf1972fecfa46595570c1366354354ab8cb05ba92bfb4228630429248941354ab90f2943dc65941286b5889b1e2e632edd8355495fd2308d0c348c2cc449aa1125e89189197e43ca53a45fc5f9772ae216384b28cb43d2f58d89)))))
(br 204
(br 171
(k 8 13 0x28e58cb897b30c51d170810bf6546888c92317e8b90a2e245ca08a0971684bd81365ec795058b3542fc2f662c4497e6a8c15ac2fc21e61982bc817f2fd952e261979061a8e8b862cbf376b59d21172e62e6bc8dfb12378609956e48f82345e9825042f4c4a2e4d829c5cc5259530c8d05b98a8b9893a57d1312b625e6790b12f1126185b94a2d65e48b8235230469369d846a6e6198217d0b75ad9f0a3912978919792d645cc12f40cf62d4112f0b3505732e217e28ead8c145c37a6789dab618951c8918264d6b19f2de37651ca0ae6919aa68cbf9632de5ac09148cbf136be8598a55ccc308d2165385eaf21894c491a2e74b9a3121714ec5fcbd97351caf98628e57c4ecb89a231eb7861afe5f5bf0e8867b468782dccf34c62c2fc67ace2b6cf9bb4ec3769d97313b464688af97e428dd91947c97887a62b58b994317f48c38ea3ab616b7353145d9d)
(k 9 16 0x2d66084c56b67456d430cf4bc45c30d233a40875acbc8bd186608a394367442c2345f9867492f3ac51ca1848a826aade1633043058916b1a21862fc658b33044c46789d98232d634bc1230cf2fd415ac30d7f35445ce943c19e2a698a365ac1821c642956978989d228e2d6d09aa1aa236618cead6ad943326594bf92f2d66086ecb3a5e2d6e6b122fe50cad96b35a6a88b8d516b30ce90d6ab2216c795f15931e2365b8d559456c98ad6ce84d8e90b293660afae185ac6198216e2ad4310b3a4eb18b18968c4ecd5075a5e26cc10d511f304cead61123ac8b9d287b0e1c628e48cc32921bb32e608ddafa0c168cddb1227615f32c59a8ece86896e1192cc6f4bf19351ca09aab585e881058d89504624bfa761821e2c4a8ed688b9bd35418645c68cb99af504910378bd2ccc15f451c0b348c9db46618d1147262b5917216cea3614722e22e6a829cc133d190a08a733c5b860a2e788794cf1aa19e8b956a182464d8919732cc123655492fc57c91ac61e2bc85fa6e618618468bd14a30d3124650d17032e61b269ba162b645c17357cc348cd53a57b))
(k 7 13 0xc111e4bc5399e25e5ac9f1771826186784398223cab09b17e30c559aa0a733c33ca51561366187f08b94a2dce916b2826aade1594ec678a7214608b897a2766a86aa828d85e4ca97d6ec654b8b3a32a5e57f3a430414e428c133c6aa8628265c7485f98222468ad6bd85dc9d96b2826a85e8d530467430cc11aa32d2f14122e74a1e08114a618232b8afe6a9430b78b390e60a5e14a3042dc8590a17e65cd55ad33))))))
(br 94
(br 198
(br 152
(k 9 16 0xeb2f65f84ccbf0d322632643d59085062c9988759c5d6c42ce788899674cd891331e208aceab25fad6658282b597716b624bf1231891862464f91208745ce30b996730c4f9230c599b55cb78b9a460b2cc9cb6ecb98d9b0ab585cd2358d411855dcbf32d7518f07184d8e32e62b2b5996438224b516b16a25ccb18638d1317b37612220ccb08319762c45ad618b45c5a9b12dcbf54d111b108709b16b16e5f8b19c640845972ba85b85bae6065d17624bf09197eb582dcd70bf3766185f996d8ace376ac85bcb398689aa68d82d432d6b54c54c1ed9b0b546c2d56b0bf11614116c9d0bf2345ccb5a1e02d8e2d885f8c25a85f93e2ce4b9968b84b8438185412664e8a52fc1fc5a8a0ade45c5cd3326c58c2fd6b2e61362944685ccb58de4ea662e659c23c498b713eb5a2e2d6136d884e8c223454c892d4d748c0642fe4b8564a99162042bd6b2fc610af14a7880bf25c578c2b38458e25a82de4f8ef15e308f164cc33a41c6cd97718b58cb78c98b70b71c6d98e95ccc78b98cba1eb58538c496a15665816a5bad63164585cc5cc6ad6762d1732cbf08f16f2fc1e25f96b59c3c573326618b29670cb5cce354d2f)
(br 161
(k 7 13 0x4bc26673b1e4ec1a65c8e96b47b889a322325b9961d2cb8a74647b8e92b265cb30d50d55646593625e2ace3048b1e1ceac83ddbf1c609f32d5945c0e76ed5961c32c69ad60f7326658e36c4895dc3262ee4d8e332ca504b8a532c1525a9ae196448b59660b52bc5e432c264b35dc910b314e38cf15641b43c4b51eeba87887187d089294b08b0ab25aa5e0b51225dc5396b1935651917d18f64d6144ccf01125aa2667867a5e3a4eb)
(br 153
(k 8 14 0x1d26183889910f1862fce916ec285590b02fd6b30c2ea61abe0612d4b58ab54c8585acab1592d412223cc32fc2ad8f4bd8532c3a44ed590e92e6b58232c7ad657c859961d23dcb70b3ad65d487061abe898ac97e6a8af862d6b464b99960b542ce9684186448e34bc0bf5acc30559720afad6618ef564d516e2b2186b590b31e658b79732be17eb5a5ec2966196196979d62ea2be1aeb587949d97308b16e4ed6b244bf16b55c0e897e2246bad648ace17e3bccb8b35642fc4c8599c2ba9aa2d60891deb384d9730833bc44aea43821416a4485b97d2a57529410a362b385b9aab58b3aae48818427cd516b5d5972ceac97e65863c9b0449062d4658cd95f26c54ca097e30ca516b1bf2a6cb993059b2e64d670c35ed593a523)
(br 157
(k 9 15 0xb383ed2323638d7f2c209f0c35fc1ae48af213ec39322fe64caf4440b36143bccf354b086b84c8af2cc59ccf4456b0b5ace2b20fb5656b3543bc30c779660b330c186488ac94e678ef59c4d8ac9c6888b3a36438244b08bfab206799f0d64882455f15eaca46b584b96e6a83385a8339860678ce618d55ac910a52dc1aa19caf2be2be5bab28885286796714e5b8cc9671726aaae1861864885c824d5f30c1aa5a94109330c91614294362c299f2d6488d1ab2678244d18499a359cc30acb460b330d670b5186cbad63625ad4148d1b2fc0dd9226a8bf2944d86b96a29c716c414e8d8458892b26aa4634609127cd533cbf5ac376b38a711b0cf1bb236565232fd6b6741de8db262ee1ae67b1209133d6106797e29c7196e08b1865f8cb8fa1a35acc5857ace449370c33bc35c61848af24d85a8bf29c71a227b82ce6184b8564cf59c892cc32e599f615e1124c85649758459ccf29c22212222256489355850c35dc5ac1225dcbeb6214acc96162cac8564c596ab399e5f82940912fcb72d42d47d03596a4c8ac94e678fb38d2f)
(k 9 17 0x58425c5a8a997730c22430cbf48ce905c891ab2136246225591c648afe2b2ba8244aca4612330cacabed18bfb0e0b92b259ac26a8ac845922216122af8a505f8f7245791532465dc64d9b564b504baa65dd8719b376216be8c9aee326a998688855cb08cb891936584cb0cb38dbd071996528548309965c825d851855cc32d6138419e2956b0a52f619e3ac65d2318905f1995f4332bea4638ca9294cb0cb2e57506796e45ca996b172b0891824cbe93e25c5992324419e2fa48c815d47194a14a5ca365f85cd230b75ac5c84c8e105b8c22fc184b32e57535448cbb97b2de1971de35c9b0c32fd5704e8c32fd6b1c611726cc79932ae4d96b48c57d8502d45f8e221e40862614cb0f130c2dc205b11e2b98e329438c528aa0619f632e5ccc296125c610c48c23acbf2e4e904b86b89148cd505cd7557c5d5532d66580d278b7a0e32040fe5f8e25289196b0598a51c42dcd096b7942cc4d8d748c1ae919aad88d0857cbf294b5b1219eb09221222cc529728d8c2864cc35dc295233a4f706599e19eb08196b7b165ac77b0a065b1ec29930b72cc678a55cc1855cca50548b51bd2057506bd63082082b994a5f4992c2678599aa71852848815265aea624a50912dc21e52ad66782c248b0a598c2aee3acbf4bd41)))))
(br 222
(br 95
(k 9 16 0x15326608110a1c51b05d53908346cb59525b8214408710c2ba99606f1c4e95041c48893910a16a748548c22249f05ac810614cccb0d0858cb5afaa08e28d91102c90216b23c12c308fe11e725671c444a72618998ab84494e2d655d171750e25a99e16a2ea659110893a468c8f30d2f06a86ab62b58b88be9715ac614578c2afe282beb6213b6c5793a41865edb10e90b59631fc36b62a0a3611b16e31659d41266276504b89d2d8aae1532d6d89791231845ac6184093a2a5231d61062044294a6584b8679021d655ca92dc5eca98bdad667c1c648ca955d1b504246748d54dd75099b0a5f4b885c4a51a32c6be833d8b5dc33d6b5052f01d2d8ad648d850c3266bc97d1d60da4dd2327624699afa362362beaca1235dc9d97d5e4274be8a51522ac75ad6cf8cf847d7d59c5fcbea2eab8e68bea6617d67d411335e45e4a09d6baa723486a825c13abaa46308528196b1b6255d232a45d4ab96b3ad410918c214a48c2945b0b71d2bcb62998c297d31630a16eb597d12359c1b57716b186adb3e0b5aea5f5234cc5e42dcbeaeeab82148b18675a725c825eba961204246ada365f46d4e44ed6b26ecf8eb2f62fa5bc4bd872f6998a99372d62d4bd8b596f0c31aaada66ba8bd8978469d2998bf89dad675b323085d4cb2c218674af2ac8bd8b58d88cd9715d45d56362c66cccaf611f5ad9d2ae2d6bf996199504b58a99651852d62a65b9671c5b133a2f6316b5aea8d8ba99b0c2b62a985d4cbb62b599d4bc186b58b5b364bc614b38baad6685410c35c4e915344531)
(br 116
(k 8 15 0xbd8c210a3493e08527c990918d23ac9d32c1f66195e09721e219ae07590a10a9893e1ae3ecaf09c8d22623093a0e25a82dcf133250456d330613acd8932c28439233ec4591725c22e4e9ae3624c83089927c2724e96e1f65784c9865c81172d4cbab216ad886a8d718287aea10f2343ac989f610f5659714acc97109d98214a4c4b5b622d6cc8dc85a93b6c4cc814ad89966650f51c9cb0a44851cef1d62465d851c6a9f65b8c105aa8e11e5042663da1e8b82954142c2aea08ad91614743d171412d42dea395916f63cb8a66919961aa9d825d0b10b2d456456d7d45c16e4ecbe96a2354717117109f5e5570beab633664d475d445c87ac6919ae2822ae25c5aafa06d0a52d57d0fe25d4726615b2c6bf899ade4584f84f96a0b535c6f1f61f677a766193628e0a52249896a0892d46f0b55049b842d0f25e4186085394a78829d173ec163305b110f182cc91a718308a08fb2e45a84dcc330561)
(br 123
(k 8 14 0x2c23d85c92335413b30c9b0ab26e5398233c2d67d9230c14dc9c9ae0ab12f29cc138c48c4d865b0a33c2e427661936368a1a321856c4b8999224182888609aa7185c81f4c127633c4b8dab0af616154cbf8c9ace5ac5dcb396b286ba8a086a8c32ac50ce717f136918a1b1624632e558e75d56306a9720fa30d4125ccb14e1e2598888cb1aa4d8e35ec45c2c6619751ced8865ad6448718a71c44d9110891ae26cd525e12e6598630a156ba9190d526c25ccb1752f6b0a822ea222bdaf232e5856b67c7f03e8528e26091105285f47d3049b30a0e28c8e16c4304e3171362448a38504bc9962259730a32e0fa22446ca951c3553711728ea193608930450d975642241123e982718e15d41841473045d4a96b42ea54814982504a3b7215233d7d0439525049b93b6847d0d7385612d44bc0892d454cab5d4b88c7ace1561bd6b30451c9796b2cc3545b88c9822f64da46060b26a392f27654c2ad6b58533)
(br 137
(k 9 18 0x5fd5922c6ccc79470fb30ebbb2622228e658a998f22db10d51593050f087ad65fcbd864d7f51c2865acc9adec783557b10f5ad59664326cc939594362708a917266d753625fcc996b266658564971d69c85ca363540cb215591526086591b2d64cc18299a5e4e4990a91824c45ac888372e690f5bc5797551db11476642ee88a6e3326c4664d515910a60a6638224c528998c356539225850104c1264265391020b56949c912186266b58cf1b151c264e7097132be8b59470e725e33d7d147126224b530432c2d4cf073a8ec98be1330892d4c11d64582cd3326eb38fa15732c28e6591213e7589c966708266b584ba8ec284baee0d3156bb8e764c25c2accb5f432ceb2e56103f98616a30d4709939c26e51c51cc130c2e44c8579828b869875a7273afa0ab12e8b8bb9a63544e4e717c09751cc304b9868b89c9ce4590f26c336b78c3afe30e8d9611790b5186c3b260995e41b133d9f1b432c1b4cf5ec5dc54ccf1612b2d29652d54318f1475dc51ce719317d56cc355c2b25c4d516f2ae608cb060a8ebf860ac299a3228e1aa2ac4e5530d54bc16a4799ec38a3953272bc823d472fe19e9c85aa5e8b86a8ab0438a73052f4cce3)
(k 9 17 0xba9822ea888d50baa8e4c9611392223541f4c11171fc45cbe8c38891362368b8789373ec6d2643c41e2c28e32c2ba89b9825a8ba95b2762eaa1af22c2b5b3e17d0f133c3ed930f138c3ec738b52d660a860fb1c6ba833dbb1c6a1839d7964c38d7f51c64c33d432c25fd3b0579aaccaf60b5444b09432727584489b1c650c60867cb3b0a61cbe98f4e46156b2c2998c288917d15b26cc38c2ad622471a722ee5c4be89d93961cbc96b4443ec5a96f46c2ee5ad9f0c15bd610ef1722825ac998c79ad51ccb05a93332d591c95f429c362709960d260832d470d24c8d887793916e9990f2e5850411020eb4e4e115219f25cab9721371f4c158467c304eb26617c5ac9985f32c4ccfb059982879120c33042a4cf8fe1f6998eb2e28db46619111231a32947599613316a61982196c7afa14e45c5a8d3117444608349593545f16f05aab63ec9f14747c8b0cb11e3ec8f96e1868793619e1fc28e60a1e1f67583050f55c45d3338d751850cb30432c8918b0538c34ed1932e0cf5f4e355c33c8b97713354cb5867a76b086153146c2a6b08c28b50cb584585571613554111228243ce326219730a658d508930445ce32c299aea0fe18618532c618fe0feb08ca33e44848ccb18699833d6155c71a72b390e16f1d6c78a3aea13166443c6c57533c75ad61b159d77087aeaac8baafa19e172314fb0b796b504a393332c77b0a09998633c7390f2cc22c1750f32c16699837668c65986538b343c5aace2660c3ad687975116a39f6448564cb2ce2cc2a42a47082163eb1658ccb0b3b0a3acb925d4105a88932c186449663ac1f4c12ac738c38beaea7dac21771963f8d89570538c105d28e2dca91f57511756420c2e8478832646086f2945796a22e05dca545c75aea2bcb52ac6153301ac9906b23c6a8af1825a8ab1d64cd871631652fac597f060b6a4c5672ee51c62d5343c2cc28e478af304fb38d2f)))))
(br 214
(br 156
(k 8 14 0x17e618919de56c48c9b14133e12e8b85f8d1a8233e8b8659369184b8ab17e30a2ea4d8890328865fa46618fe0972468b8cb1131672fc6257d30d7b1232821d2619d65c8cf8cf97d65cb0985061246ba9a12c24098509b1c64c85ed752c24496a15f2244c844986758c297b17b68c5ecdd8bd97ebb8719770e356d9f071af667c2be5a99f30c9b61c59ca99430991872ea4484481cac238cc12d416a658e30cf1125f8bfa46bda2e37e2b659d85054d235d4b0b2663c59d8715b06197e3bd235ec6157d4cd5907588125cc28b30538cb2464b845c5d4bda825e47f16ac28c295956c32ceb194e1)
(br 186
(k 9 16 0x43c5c4bd8c2af22465ed41064cbd95b43d470b3505891846140d9a1eb9b0a21ebb8878f75ec354dd9972e63a52351ca1b620919f6189d62360cf9851fc75a82659430eb4bca92e43325fca995b67c33cc78ef5dc5fd5b067a2e448c15ec22e65d772b6cfa8618654d0f0e92867585aa5e0993ac87842af60991846096a11638cbd90f22456ccb84da1e2d443dbb04496a758cb9855ed8719f24656c32d0f15b30abda2e3f20e30e33ac8530426da13725857951c61432c85185224614b30c318232d931d6112186748449aa3052304c9663ac132b99971c610f2649b10f1c64298209d3a432c8148ddd02cc991a3246448923c21124cb3219748c8169430a4c98a99ab20cb0559963ac59ae6998ac8658b34cc889121d6a084cc8950c326d19772e6978888d892f505850b712e12e4bc5dca093332ca91660eb50c99912b09c20fb07f21e5ec43ccb45d4704bc65a1e5ed4730c48c2dc65ae61d232c97ac625ea3874af6a0826c6186187b2cd231230e32464289197e10e20c1c4bf26ccb026cab32c26c65a466085481849d3a4b74cd31)
(k 9 18 0x1130990fb19343c853a410f61cbd9aa9d9610bda8e8d848d1b30a1663ad892c2a083ac3bc5faeec38bbac60fb3545dcc364d2f08baee3acada865c84ed1b185504614429632ee978898f750c0b9ade5ecb7276b08d08bf5ed5f57cf75045fd630b7246b78bbacec2a361ee2ee5fa2217b5853304edc92ca1662e6c7ade346b1b0a978bba86e88c593318f048cbf46c3dc44d1b326a392f0a3ac24bd335bd852c619730a2fd632fe59d890c7877aee15f46d852c27b846d852fd7b022688adea38ad8b1aeea1af2f29222c22c2898625930a716f505854bc31eb088925ea18112888b74ec979332867b9c230e64c5ed772c659c51d7f15311f59cbba361475ccd19632ee9783264bd732362eead97f61cb3863dbb2223765f91b5ec46c186a99961862fc65a5e3a56362415361cb38cbac68daca9883ac67809b48d33276bf899b266a84bc4289b0de998b797951cc102fd2f4cd8917f0bf0b197b2fd23312a085fa5e166a3a361bb15b4651307d982224f750c9104c88504cc71899966308822663e8c9932469821875fc2451b6844ec51c26d933a42352f28644ab214335411275a5e70843cc7ae60c359d890d8ac65cd2f0c33121864daf604da462f6cb9d212321e74ae625e5fafe13e0b754d7b1732465fc38d7b58d1b4c5990a190f2f629cbc86a8fa45c311431610a3a464ecf72862fcd50bd937266bf816a45d77624bca8628e2f6a1845cf758c99ac20b7a222325858f50c9b85bd7917f5854744c0c5aeeb0ade624c29634bde5244099b326a89d8c78b996e97b622824bc9d9335845dc5dd2f50c22eb092f444917444bc584b71333544ec978b73dc3dc9ba2270864d8726e2f69d84cc91b262f69d9d232658c5bd332f6b081a65aa8e28ebd98746c61c759771636145bcb99854cd2f077845d6167cc79995ec665870ad8b98e3765875e543565a5)))
(br 230
(br 186
(k 9 17 0x21e7486592f0c33ec4dc7da460a1aeec49b12d4444ab22424687822ce930c35c990b8a6e8884e90f224548612d41ee5492e2accb02d47d8e27496e4d84cc63d2326c30d37304304658609563ec264978610a3912748c12d4e31111d22460a907f48cb75049b8b5a1e388664b59d246c5accb25e4497e26607f5045a832d412fa5492f26e388610b50fb1b11f68787db32a3865865b1217e61a664483891108793a2d4449d21ae4c89990f0613625a8971561ee548998a99125f99610f30cc126c0dc96a3e9521642a43098216a1cc659322863ec9991271bca0e238c05b8cb2fc712a415338c41305b9074a660e94cc9bb724486e4890cb0cb2dc719522c875850465aa6c28998a0a1e2dd2326e50c9b1431828f82fcb714143c32ce30cf50d77744a500cb68c579614cc7d08792e274fb14e188225b10b313a30a3765ad0f51c225336241473545b8cb6255b04b932528c289995331ed8a463088d85f91b55c9782e9965485dd8f2fa2dc225332462462dceb4e4b90d509f32c63c4dd111965ac32d476141f432ca90e2b08a507590f51c32d33073a66a188f1474448905c8c29964e9610e2161354584cb1f45283ac87a8e2c299912438329331120b3584b53dc0cb2a5850b317732c890cb14a224224b35cc5dc598c29d61d644ac2979c23461470faa1e7445bad6c28614cba826cda30a0b46cdb6225e17e152225f53a2b594766466c7392f133744136658e95058f099861b325accb2224bc5c82ee6597e46c978aba2254851cc32d65dce90b5266266ab96b305711630b731eab832cbf5ac45ce9022e2e8c990e449962b664c6157331e888ad96e16a30c5cccb3a54709b17e2dc2d4619d2136608658b768d3362531)
(br 116
(k 8 16 0x919b109c923275a50c2b925e4266e4ae20999864d9e212358d8526cd284db12fc8d22e44c85903f82b96a3c44ecc113b30c9b1c42d438c87b12312f29712244ec368590d22241fd332fdb10618830c33ec6950f10f17ec491218632c550378fb22424632c8326c274bf1863884d982cc94a326346b98b59a361cb1861d6b0cb24631424645986b78718bf58d85189186bb84bd472de54c71c64cc3624b182fc6096e17e18b2dcc993a9188908b30d6b66422464cc312325e5ada35c531)
(br 137
(k 8 15 0x1991a128e5293698843a8ed89963628d8e226617f15b5ac89664c29aa342615610c4aae64d11099b1263cc28be8a5664c109103e9336645c8913546246243556b6645e5b12c238838a220fa294c169412e328b90fa9c86242ad3332c8d89991f2d626cc102fd330b3384890fa6a81f49126444417d464a53a238543052a2eab8988e14bc10e7082ace135426c448a5172ab85accb222988c49b31c21726a86aaee4c58751c1566582e4b33542c2558599ce60a66d8817e5c93a07b2e4a91321c64485c8fa9c8ba2d628e8d852a8619e978a19aa21e38c0992aea3bf24cca516b236182979114c5b112f2e44bc6c4d538450c9984c8c1222528b911133270b4a208684dcb624bcb08dfafe5f45c43557761c6c4d198764ccc888a6e0b332c6a8c10c1295330cb25e46c88a624e5c9)
(k 9 16 0x276b5848c44ad6cc8d88489aa24613b1aa918a52dc625316655703325f56b5bc244d5199625410b76e56b2fe57cc28b5af25f4295894cccb1870d18af9b3246c2adea08a0b125f448d3b46c3ac2faa093b34a12e478d514132c915844ec529314442dc724bea461aa2ea721a12ded28684c11d11172d62eb3205bb32342b0adef29222d42e6919430608529e561435c794bf48d99326b59614cc0e25a8c49226645ac295892c299b9216e4ec2e8cb18212219e5dc5d50c5dcb1a222861f6236c38c7a821966145bade2ee44543245d104888918548cd52e41ae29c599431745b9c212328e8d97f0bf0b751d6b17750c2eea18e358c5e4c4a76070a8e5a854cc7ade5ac91276c9bca0bf5ac64ccb06f1de2e657d7f3043056128699b621723841f5e50e124622448cb919e39236b3e12316e5ca669c9ee39214af28e11d10eb38498843ca53a230a7085385988298ae60739663ece1059986529310d52e42668799644861ca90a958c3e8989122644c5e50b18de5dc5a847899106678b19961964494a1aa5c9c6d882de312b19521632a53111126244b622e4bf0990fa36270ac20b732c61470ac2185384e4ae6224718bf4e42cc70832ce103894e305311945aca387d8ab29432d312240de6082c86f1f429489060ae65c53138c1d616e32d312fa3882e931224bf6652f))))
(br 206
(br 156
(k 7 13 0x17e04b986bb902998ab1a62fc538ba2dc22422442a66265230ab1a62fc91867d2361517055a4613332c1ee4da463c51715312f45cbf06d17b2fc2fd3361c3c4558368590cb184bf30ca50e31871ce48c699722a86e5751612e47d0bf1771b956c9d95f15f6fc9b04b88d68c891112fcc306ba462be4d8e317e8bb3e32e61cc784c8618bf59cb0b0a24616e7392f5cc5857d4cd591871663ace1)
(br 186
(k 8 15 0x4d8c309b32d331c64bc33d4313328e439b1224e943c30c43c999965594727c6196b2ee7d86f1563ec890cb38cbba5e50c3ec26cc31c69bbf21534cc4ccc325e5f94a1863a2c39333420c3085996548c2b882f88b0c797b2e2a3846c89684225851345dcc2a5e0da215d1286d89720c13ec56c7d8c322e8783ed2315343d371932b63054318504ca46fc8d2865c1f6dcb2691bf244840835523265c90a51122641bc7d30430a308919125fa66044b32304993ad59061ba214ecd821c9f0e911f5acc32e64ccd196b7e468cc1564890b739c64c65860a1ebb84f8d31771111d2a395930c21e8b93332c738b726c31eb9a5e22e7184cd59073a66b89772fd31054861097065a5e3085587d35599224e1)
(k 9 18 0x1c4708709ee4bc1aa32c890f7464216998dc96545c21ec2993246b58659c20cb4ccbf2945d3920f73ec31e7ba662665f868cbf0b76e4598eb2fc7ba6650d6b1432d689817e658b59829991b04da26a194a30e14ac285f8a53ad2f0b5b0a1ee919c2e88388810c30c326c99061ba2448bf3a445c2356b3125c454c8b8b9b121bf3263ec27d0f6e4d1ad6116619d22ae2d638cc11d246d1316b2ae5bd2f4c43927451b2d626e4c46ece8b0ecf8b796b3ac6e43a46ab0e5ad0f0468b39734bc8917318521e197745736e56b0449934bce306e5853542cc75a5e5f84693650d3356446c9991117b266b58b589daf62d6c396f3dc48c2d691a666840d548d33614bbace0c315639cc144c13658467a26a185acbf96f3ac61d770bbb0ec2a5e1c68d91107daf6a39ee2ae8984da662364449997e0d7196dc85faaee88378f11f61960de67a26a1830d8517e5dc30a5dc5d177725f94bca51430c3a8e899670c14cc979c91f44bcb591702e9126a8152448ba724d0ac22364bc3545dd2f4ec4ed5712f50c6d0f715759c30ac3a5e09930d7b16b3423ac91a662eea1ba25c82cd2f33e44c14a2cd190894bc4cc979855844cd67174354b092f2864cc599ee7084c88512e18213b615f9294e91332f618522d1b2ae4442a6b78a9ae611a614429a35acbb8c99867484448dae6136748bb96538c46cb59112fd131651535bc5ad774bd316c41827251305ed1b0cf50c888827b8615c94bc266d8824699922e487b8998bf0f75ac9167c122a1832d854cd13071859a66c283884129430a4891297ba209109944c5fb620918da6a961724b9052852b12585f9061491a66304a5744e916128e63c32656d0f19f26ebb8cc8bb9c6594eb61c0f164d711935bc19642ad65853356444c09259a5e122ac961385a5)))
(k 8 14 0x1c909197e4bca90918c212e3ac2fd232a4b7099b4659cc28369a16253904da724c8e93620469ee1ee26c3dce376411932d1311338c32c678c13dd890a0aae5f8af96317e97b3248830ca91a14e42f64ccf72261ee1324d84c85a9c62a4cb5d41eecd9890e35d4c10205896d4106658f76652f0e307d8e2cc9d20b5af658caba8212f4cc2042dc48d1b1991ac7132ca911b08732c61505751993a4bf0d1b7268444c74b32342189304f10c12ace30e48610b271b0a10218622e2fe6196a4bc45c57999504710cb184bf4e5e529411a71846b0a26c2466148d3a46d464cd19e22ee64c30c4bce32e6dc997304315c9332ba84ccc108d0b90e322e584585331872664d932e4b0a117177186bd85f8cba4664cb51234cc8108d046a662d47d305b94e468c9793370559021d99312564cb02951932db1028e89b6265ac22c22264edb14446144b8eb023d13685614e4e1))))))
(br 190
(br 62
(br 103
(k 8 16 0xa916a196438c15d4304f70548c15d52f01eea196a2658d44432c32d650978b3b7a54a1e1667382dccb12f2ea0da9c98a5583146595643cc118f286ba91336ec69a34bc1aeba8f2196b3b7a22631a9796765428eba9c22eaac8ba88d2b2608ba889b2a59429d594e4b55843b205aa9288b1a5844bcc10b8a5e50db1654ba8cf8bdb2a9c85d5491591615d431ea1b5a282bb96e16a0ab5942ad412dd391672b244ccb385730244b33dc3ddbd12a11165429dbd59c55c538ba97b2ae8d82a478b7a6c499294584ba8ba91144cac98a1436f4295991bd59c7b9590c7a86ba9828c8b38b0843aeaa0845cab0cb156a090f4bc11ab08978a1aea2cab08ba5a8cc9bd1571025aa722ae50c2641752f6c46659d14325e196a0aea1e22ac16e3c8a92d5392945ec5a858d2f6f445c37b3225eba8ab85296a9c979304e3)
(k 9 16 0x9b9432724bc2e67789c9c21c2758724888999bd30430539122272ccab209b0af305432224e42ad7344c0de2cd732c22c275a5e7398a03caea4e5592ce1669781c2ba939254eb09509b0de22e4696538c38d770d09c64452f17525e739825b848c48d1107b2cce11391a119f2e69195b59c2b2b989f282ba8718bab1a0b538c6f23e2b23049b0eb584952dc13256c444b505aac2608305192cd130912726655939cd71231392eab98e32c22860f750c5cd2f2dc48c564b54e42ac5493e888294b52662ac4e8b9141091a825b85d54129457c91a66b389c85cd934cd590ab09c94a25d774bd0b0ba93913959c5d5611e42e51309d1612e4870c693948cbb89c97756414a3c94104e8fe3bc870ab27d750a521e25c55a26b99c26589c8b195b4444c8ca87bb7a6082a499182ba832c8da263dca50f704ca2648c43c89982246304f76f4132598c165427c1566591b272898f729466432d7517b2ea608305754449cab2dd8528f221d7508f2ce55d3915908732c990deaea21d1b0ab8f7635111332ae1debb9822ee177634999572cc444eb1bb16660a5e24646c12e48c7913921ccb0eb4bc1965a8c515215b565754441e43ad2f2645dc5398232846c8890e2f655d3908721e6086092a182444f726d9719519910e6845bd67091ace9c85dd9f3dcb709c859932caa5e0bb9c9265951a111325ecaa723841c259843a463ac5289b5d4cb0ba96725e9ca2210f1ee59d952720de5dc9ca5e5d4c109784c8b74cd75182444266dc8cf8dca66c98d1aee66539565731650dca667b8608deb6244d570b399928237aa4aaeba82ae6097b664505750bdb3ad898d46c5d459d3b445191bd1572ea304304305b96c4c6b421951c21eec69392cc4e460ab2266182af9475d593059a722828782cc1eec9b5a102d1b7a0bb2dce16c4234c12ae0b74dca09395ed7715f25e5c457c97b465eceb584c3))
(br 54
(k 8 14 0x1391ce10217e5292f30cc680bba264da7261932062a726198d3a41364e4c33043923c8e904a8c2608628c12364447496a2641728586085a9de2ccc10e71de5c8f60a5304a714e2c89b2c26b4754b08af936c89323723045c81848d2d4e930c0348f63c8b91232042d4e930c2e4409ce6285dc609871325399e9c8ba8c9ac230e888619d2c6ab218a2b2888888e91b11e20579d246826d23205393140ca538e90468ee08f3a49b1a4c109904ca462053906910297826c4b89193e628993a4b930c1e23044d932182628979572fc15744c979325c9ce057982468b08c12d4166ac932678264264710991e28d8ab87114e2fcc133c38c5f8c14e42ec5a9d22361e27492f0788793a41d2788e208d10c379823b8baa8e5fc6ed7b15b524b184fa7674874aae4d86c4789d21e20fe74a365f8b38304a712f504770a72fc3ac2fcbc93767ce913b2c64d9574e4c3295bd)
(br 78
(k 9 19 0xbf03c8388a48f2658a4a362929798632e85aea1864c835d0b3a43a4b0852a864cc39c888c49862954924418942c11932c97aea25e25e0bf1e4cb5d47130ca504bcc32949910b3a599017e549861772fd890e942db94e442c739d905f96e099314e712321617e738d29c8264c516a8885dc2dcb31571a41574cc691ee91a722f6ce844d392645ed1130c3a4b0861a22c68196859d20cb42c4cb1a1365cc2dcf70d194e23d2f1d20ab97b0b22e69996e6197e04cd2f5cc4bd0b164cb4e4a56541754cc8b96e07930ca5272119634992e422e28e4ccb5186314790348144b517b65c4c8eb0994cde10991e4c56b46b5c933a1d22224d8bf08b9d22648d2c22c28cb1a16e14e618b51320e92d41fc5a98614a9991a30a3927657b16a1b92cd33315390810cb0bd9932469c9432dc2b68b9d246899382ccab20b71022a5391d22648886285b8c3061aceab859a669c86184c98a1ce30d1908726c23c658a08bb9391fc8793348cad9865b8ab9ce5f8504bf3ad750c518d272186698eb2fd110f13a4690e913904cd3930c5b8f2584888e931439c4e585232584995643a45a8136a09335d455d3932c11a7490b17530a4649c9965b8a093925e5f826c26c388fe9c823c6597e44d570ab97e9785481e5492668c89b2721362ae5f9413424bc7357127238aea6194a0e72dc9c85ba160ab88f30d391852322725f96e3a46919f085952465751d2528e09192724c972de8372cbaf62d4ab85cd891671595cd391592ae438599ee1ae50c1869195b342b98c55d4b70a0ace2f619f564685571734cc7916721d3911911921c1cd1e443b7268d730cbaeea0aea1492ee1d6b9aea4e51332c2f61fc5aa722ea5485cc61a722dc2dd8d2cc2dceb58414e09729c59aea2f665c539574e4c30a734c2f69c98d18d50ccb444e1)
(br 112
(k 6 9 0x19e294564b38898d71dcb503cab259cc5038b322e699a6638a26d88ac9134e4548166a39436c444d39314cb0678b315931418b33d670e744cb54e56104e4712d42d4bb0710952a4c31962b20974e51331511)
(br 172
(k 8 13 0x1863791734660861d9d46c45d430326614911d66287598261848c9130a1171864894a22e6096e74848cc998650c8d87388d986608d199e4c85796635c99254c319629c29ccf04c8cf614d31d232a102bd9330c33ac7f2660fe4b85b9d6266598b099e4c84096a6fc538d3724cc88b8598eb30c5ab722662fe75b7a0fe2d47599e3c98a11e2fc29c4d8b99ae14e5f96e0f629c5f9961962d4e90a733ca509b9862f65845b83284dc9b6644dd6130d3316a3a4c14e424434c764919224c8a50c31230c321650de12d448d993a58d)
(br 202
(k 9 16 0x2364bc18620b721222c66ec5252326e5285252326e608dd94345c4dc488a49372950b3a414a30c30cc12f6a4bb20c31ce2e697a924c85b88b982060aae91985143182276749361820a929cb71d22ae5ec9913b2f64dcc35dc55c628c15859d0bf19ebb8bf0cb164615616745a8e904dce913326ec2b3a30a59d6131439c67833c7910e2fc4dce9674c124417733c50c9b85faae608614dd9864dce90e919685b3a528246505172dc264c32160b22fc9796e32ca918a18621630a6194a748ab8738b99866146f3046144bce716725e678c1265cf0b999e1828b90b0a5167264614b99824dcc35dc69143089a86678608cf4bc3042f660a8e152136194c14cc9b98616111355c979822dce712f2761868b9d20c519633d6713718674a16dcb621d94bc067ace5b8cb0a54bc911431bb4bc2e6858cf59ca9132d88137244a51a68582954930ce91675858d03298212a678990792d42042fd2310b25e5983f95733c684990cf2ae25e33c5fb72548ab8678c36e4c110458c5ecab8af2e61bb5acb19572eed08b9a6661832ce942c2fc504b314e32c47897aae304cf2942cc75817e6196e32ca508b96e08f294759570c515ebd9867482fd570bf314cf0bf1770bf3dc10e5f97367c2fcb9a5e5b85f99654830d132644cc22edcaae724c11a539)
(k 8 12 0x28230c710236a497e619173a4910bf1c46edd9065a92d0845dd9342b09222924c8684a182465f986a4922748292ec8e28896a2c225e585d9032c7b8b24bc91624524d0a22548765670244bf1c417e0cf1747b8b248952c484898d17b2c6d190b2d645ce90379860de8b8619360e32dc1bccf06b1d24bc3a46f30c913059909c97e08f30c558ab96e09b4e4991e44bccb2369d9372fc7b8658c34bdb106517e2d6759574e4889521d60fe26cc315e18626c793a4266ed85faae1ce6bc4cd571863784bd0f2aebb89995726c2ae619d26088585388c8e22fccf1860eb2ae6790b11e3ac23d571042fd3313661832c791c53913907196e2d50b17e1991fc65c6649b6845794930ce90e307133c35c4bc8f30c30c9b0c33a4c1295bd)))))))
(br 198
(br 62
(br 151
(k 8 12 0x54c4c4878988b996e5aa222e6222bba162c243ccb85597721eb99c22c25cc719410ef2e638c504ab15e0a0966b996ec982ccef06532c504599c61c632c895dcd5088a7661cb28355595bc4c56b0a75dc524a094a32a8896b64c2dc32c53a2298843c52a92bbae616f5fcab96b2a6262b39730529114ed7765c0bfa76d196659d6130c2bc444a90529861662dd412d60b314e5596b59c2a65aca743d730b38f121e6585489da1e5991215259d610444a0956548654a91e25049914121e3c4a538c0b98baba8cb1672e632d111aa328538cb2ea222478ab8cb3548910f27659d610a50abb622ae488ba122504d5173584e32d4cf)
(br 123
(k 8 16 0x1331412ccbb93130c524cf0cf5840d15dcb715933c2dd6b50c0cb504488a516e08d2cc5d8a496a6899e0d152414abaa824ecb09868d8598919ae1862accb0bb93b1fc4799e26c6b8bb9964c49b93b2d5af06596a538778a715e19e598b71ae32c26e618b700f6bb966a199e19e658618cb4c4b52442dc29c1fca930c32c408e12449d09d92e48c65439cb511a16a5b85dd432464dc9d952d79a207b14e9d844a864dc5494a8887889db5e1e2a08c984496a19664d410cb50c0fb47c659a226cb72ce097504e30ef4ed770ab0d10d71965ad432d435cb0a761ae5cc5accb504cf02493a08930ca50d111226cb51562d65785a8cf0b99ae3ec7784593b26c5798648809b5fc913ec25c4d9a223cb748cd5)
(k 9 16 0x2cc1de5acb335421e599962fe1c69b865a86bb813661a229888d9430678a49862c26596a88827c678e32d45c8584392bcd52440812d51123614a618cb29c18633ca50c32642ac4d8b31c6684d506ed23354ba91b28668b322764c4070a664ed8f068b32919aabf8708bb0599aa6b8999861aa4ccb719e4c56b05b8c79aa6b84ec98ad66186a99eab82dcc318f2d66a8cf5841ad34270863cbb9a1504a52dc3323c4a50f11192e5770b30a55049bb42362664e10e148cd50688cf186bd8a097248d1b063d732dd315d425c5dd4305a94e2451b1191e26a86a9316655925446c55ccb1573542dc32e99867ae66585993b3556b133276b081a28585a9234eccf09d9666182acd11c69b8ca99614e38c29ccb4c51107194933c1de177295373451104ddad444c305a99e8d8246a9870abe63d330708ba2e6d09a27d8b568cc785ccb76647194a1022dc709236b541052aee0ab16a52aa6a4996071a8263c972920bb16e38864d41384a50c7a820b74dd77065a824cc8dabe0de2d455ad65980e25a8a5504504e133cd55d44ccb084dcb3a4632c4dd7744432c888a493b33ca713b0cf52461a36262246ba91b6644cc328cbad6664679aaac90e05855f21e4f80e252a922c29998645c5cc14aba986584ab32c1225a8989962ea1228da92678524ab13e1ce6b89b8b317316629c5bc9b4c45cc55ca9294c30a908915f31e28653b2659cb533d110c79ce1a14cca4986099ae6c989b1c6528738a493ebb8a48a1922664cf35513)))
(br 70
(br 84
(k 8 15 0x58c618ce989087312b3845cc7ace4a85f933644b70c344c19e9893313344c64432d67226abad60598eb2444ecb595f30cb31d61674eccf21c4a96e44d6106799622e33c5296b44d430878c29615040b731eb9a628b84b8b514e5dc29c5b96b2cd0b32c24c5285a961282658b085fa2e29cb70b319658447ad60b729cb5816162d0f2fd41214cf0674b74c42dd6130d2f029cf72862c2525133842dc50ccb14930c9105a9969786995713716625c759225f832cb522e30c55c890bf344a50df8e30cb59c2fcb745c2ce7254930c32c61ad609a32cb54c51115722233c1dc25ca70ca2d60825999e0d22443ac678ca65a5e0b30b733d2f25499)
(br 72
(br 104
(k 7 14 0x19e32c342a4a3650c18699849a664ec5b89d59d6313a9d9375fd2314133c2dc973542cc758cf5842766a845cd559c196528b32dd570b71853542be918bd92330c48cc596e2f667a7616f33cb38b3a461aaaca928d97e32217e26659d6b32c16633cb758417e529aa4382862945a85f96e6786b94129261a3629245c4ccc332c17f2864b96e2465a830d1b1c632c2369d97e50c5b94a0bf16a8d8cb2862dccf354f7)
(k 9 15 0x11322259848ccb30c5ac2b288888a264bc29c7b96e0ee292598539f64dce930c38c20cb70e26789182dc5d1231c4888919d2c28888978ba44c292919d2b98e313314e444ab32c09a32c4bcb584c54946c9d8e211f5ac8881c4591668d96e0711235251b07f2dce930c21432c4ccb71c488810c61a6674a2e09788211b29ca08b24288d92f27628245cb71c4cf2fca51321ae1161cc166b08e31eccf04ec295492fc89848d4935c48c9b1c4c30988b20e6388409592d6b0838a9225e858524bf25e099ad638b12584c332c2feb59ad06793132cf703897e2d667ace21c33c5fa5e2824eca493707113132c33d433dc4385f8718710a7124cb4bdb10cb0591671c4cf1d6b096e19656432d2f0ac9c6679321c22262fcd70bf0d626cc309b1a616626cd70492fc4d0a189a524cb4442ce3b8e30e232c61442c770759312463b99658435c4453126c25e9890b38c32c4cd172fcb7088a626981c4124774cc48c5285a3f8930268ee5f8710d6a485f849167524b304ba9216e1c53106f1662493606b2fd3730ce92d41963a5731c605a8e252858d1b1171f64cc46d412945056b02c94a9d97e0e92dc9d93625e0b715e0d65f821cbf4cc5905b9672fc2fd411c4a532d8505b9f611f2dc5f93638c3eca09961c61492dc9b84dc5938cb393b2fca55dc0e26b84f8ef04fb0a2ceb989b35cc315e15f0999f67493726c3b96e13e2e64cc4d96e2661ad5932c3f9630d6a49572d62d632c558fe24d491491c4b7062d5f2e658d4922c376d88a9b2ab385cd892ae1732dd6b02cb2a5641ac498e2b3a660d619426c7d86b58c564b18b21951857445927430a1b5d11c53b0b3aae2dc30c459335fd372fd230f714912f504cb0359560c34eca08e219430c4ecb51172ac5906b0ab1648b2fc45c5a84bd4132ce333cd5))
(br 36
(k 7 12 0x74ab22240a99365b8d7444444699ce0caa923084d0525117845242fd536c425589224409869888895925e19661865966ce8b592f1eec49610cb50c13129c8988f30c5dc9899613b30c699668893a708654448aa4c8132779662b22926844cc664c35648903789791b564b30bb48c991041bc4cc619d21d2918264b35646912f22622435d23384d5)
(k 9 16 0xc88ab91b59c225310d104ecbf6b44a8d204a8d26a912ca89b84290e3dc2148109b86a911196b399109d97eab9a25046905a99e17e09755c8d9a2b391325e3888883dcb5164388d10ce45c998736bc6bc7f09d89e1fc45cbb55cd5224a512f0a516a2cc2cd3b2ce6a88894334425e2c8d132ce10709590b26a8e90850710174b31fc43c9d93a6a8af2242741368b88932c5f809d1c5850bf48d333541fc389867494a16612f2cd952640e148d670d50f72dc2dd9129416b48cd50d523650d9d56448c214214d513a528ce91b564bf3459905b83899633ca50bf09d9aa14e8d9432220bf355412940ab34c5383496e295110b76746aab236235595345c90979652644cc619121892742ae9793216b32a5988917e748d211e254254209661320d71669d8d330c890bba6e748748614991932467496699ab21121865842cab09a629c3262ac1ac6998644a221a6264d55642c21aabb9851d629291ab219326617e525671614dd5930ce909189b0cb2fc30c718ab8c326c2fd492dc3ac2fcc30b726d113a42b21c42bc999d2618c987139c679129896a021c11297b122e9962149d0598b38ef226618449964ea220cb2244ccbb15e2d450c978255232e6999412ccd53844cc708cf0879aa6184381ae44a664dcd516e1128dace0e3112ce84cd9935559043ccb19e44832c893542ce43c895cc354e34bc0e265861a3626655c55d3b35433c812fc14e2d4cb11335c14e97859c8944cc30a72fc45c524c355d112944ccab84cca532c8d8528348a521cb70e144429c30c5d8b51662922ac4394e88829c872dc444850889d633d610a4a362d6a1b3210e077a66b5943664d556455c524cb13b46c654266ccab22ae9b9aa2764dc3556b0a4996ab89d830d2359d1b13b2922ae9996e528a4875a762923485653b157524a5444bf34461))))
(br 106
(k 9 15 0x32c26c5792e0770b7216b99ae2240b73a4898e22249b099a161365b9965a81dc4489b266244cb2ac2244d91325e6183484ed993844bd4118f1a15d4ac857db90af92f245a12b2a481162dcb3922d09594cc16e3c4b585fa1e99b322b22d6cca763761eeb5865a5e3a421e385995d5412958512f11b6cc25ea0ad663c2ce31e348448694bd950a0a362266190b0bf282b5844a5e52b422662d62664ed196155912f0c214916b4cd1312a4bd993845ac3a48996b65457c3a4fb0e92d45594a112978778c31a616a5ace95644bc266ac8c2504e164cb31a10659320b74dcc31a461cb5ab20bb22450c9d9662ae68859a82708b983493616e1f6599d20b50c23b9961e244832c871ee688a482ca822dcb38a09574ec5047d9173a4bf2940e7224b51862bc2fe295492825acbf0c30ca8fb524bf59c2fc5285f9869d847cbf2dc915dc69466443c2153b2ce16755c879125f8c996b0b39f6a49890bf6644c8c49127494a0c497e308d205aa924eda32d626468999266ac8ac8f70689ee1664ab321eea09c216e0fb1491f6b996e3bc26c1c54935c699d22de5ac5ccb5916342499973cac4865db9655670af9676fc625955246547d9330df93359d891735acb71571775fd370bfb326545acbb82bcafba2b3b129d8b596f2e646cc8989504bf07f0951365b8af0c316e1ae5796a13b26c4495615f2eea48bf97b2e62ce68ccaa92c48498ab5ac9b8b5a821995ac0b76ecd1ad6c48af96746d3b2fcf70d70d13bc4cccb16b2fd5924523)
(br 82
(k 8 16 0x5045044d96a25c1dc913a45b8b3874a9243843a4630a9785a897a8226c97026ca4b327485a8534bc1d2a092e87a160ee0a94bc2448713685956044a5e2d92321e0c214e1dc44922156a196a8899609f10e0b611242a5e0ba2448304bd412e4970892ac27c43d2f2ce3899625e1c4b70970d12ac5aa22708858918cc92e28209a4896a28248d173a432c389c26b868854c97a660cb5d497a822928896e5f8549891892fc6251b01222cb125f96e0a91316245311e312448505752fd2f16b1332ae08921e204bf0f725c5aaea29255d1332c2cc23cbf11221e2d44b94928265827cbf10f32c44b1297847cbf0d74ec2925f8a49a2b38a093b3dc89a363881962d4530af2252f2641ac2243893b2fc8985385a8cb14e4482465dc671961c45bcb75245ed370bfa92684aca765f92213b2fc9b07b9362fca9444c3)
(k 9 15 0x246c496e344910cb1a65c8a191125e7385b90b1110d150ce7564061122658b91362a66b96e988ac84c9ce2284c4c497532c47832c872649798615932c5649790a065149224cb0d12157504099612f32c8550c35c2cd111771d6a192f11710e14e50429d0f4bc40843d2f2dc12e328891a25585b877956489962e9c2ee8ac85b85f8265335aca199646c97bb22664c45f91b1ee1491574ccbf0cb3dcb70bf0cb5ac4c4c34bd891592262fc5b84d97317e5d865d592ce21e59d2f32c5dcb1a26bb92f2242a49b0911521122a5672fc59c97ae6a48448bf4ecc30a19c21d67255934511048a2242c5b89d9862a47085b9113ad610c48ba74b2a097a864c86b83a52345cb702825c959584b70813a4978d112f0b34cccb42c2b25a8b7089aeea185fa761ce6885b9968889784382dd730d29793216631291a3625e205610690b30bf4dc911930bf1669d8ddaeeac8538bf4bd1130c153173266658d745cb71411534448d8a9a5e61a621d616e97943042ab24bc5e4ab10e262a08ba204262a096e10e91aea21e21c5589890225e5b92313159d8905052f17440859922b099617717732d431772765992f0d34c511385ad)))))
(br 206
(br 78
(br 156
(k 8 12 0xb948cb70b91ae344e7056cd71963d8a7384112bb8bb8f656c2e4ca99948cc30d10fa2465c8da0b39932ee5389b14c5c84c91225e688af91e26c7f30c30cbf2943844a8a532a44c294bf1173a57b0b71a232c2fc858ac9a10b726cc36142ac738e112f2be6196656c0bf29470aea5ec0f6acae611a2943d8b99c2b3832acfb0a3a25fccfae62fcb70529732dce948d33097891986ca8b911325e7083a4c88b9a5eca8b91c25b8b989796e3446585b9172765dcbf29557)
(br 186
(k 9 15 0x4c8e95645c83ac879331a2ac8ba117175311770d1644d08c88f0b72308dc99139a3c8525d10a39a2c89a12a4e177413233250cd1091b3299ab21ce2b24c9720d344499a621374446592f048d8f2b215648c852c2658dc959342584b74cce16b41ce4dc91aae372bd90f1a14cc3a45ad0f0791d29985ad0f34c224615a566559091a6643c18443cbd8b0a663c8f634c5acc2825444a6651d2312311223ea3a1e0b71bb1bd332cd9912355ce135430cc38c38a39a28785fa2e22212f32ce12f642ca3a22b5a1e46c1968796e19651d7b0d1a1e9798618650c51d113aca71910cb1e442ca985fa5e30ca7152998166999aa2ec43c4bc2a4850f226d331333accb1231731b95ec6e50f14c8c83c8878fe5ec8912f3ac6e53307f26643c9b30c7b043c8b933354790d53c4e90b59c210a2dc978bf070a3216e7d8bf2b26a87486595685a660de26c3c84d97e3acc30cb0cb0d717e5d87f35432c978bf091a666a96e25e17e19691a666185b9d6cf88b88bae226651db92d62be5c5a35ec2666aa1635430dcd17e0e25b863d3328e68865ad63a5b9051cac996dc8b21864d8af96b68d0f66425e5acc30919aa99861a2e25e688619172fc1864bda30b897e998b99475acb755ca5)
(k 9 17 0x8794a186998738c35ec42c654b717433e2de998f65ec698ac9d26a82fca182fcc3294b709898628e57c17e389a35ac4d8b5861aae8b94a14a858b5913384d6805f94a42ad699ab265830c30a214cb166708564b33448d1590eb38498b5a2625f821443d1710f42ccb0379a22ce5ad851b35ccc304cc712766197e52a5e14726635ca52b20b70235234cccb2950b3a45ec4bcac9891a30cbb729993b5ac35cac8ab4cc4cd6b15328e42d7b32c164c364c624ac82dd33186c993626632eb5899a5e4ecbf0c355ca50b894a0ef2958f09794aa3844ca55ac28e87859d6b2be99b0a2f64cce116b0e75cc08d1659330e87ab25982e2a39b91a3372b59892942e65ad33564564e156c5ec57d7f2de16eab81bd3359c2dc5fad60bf5ac0f74cd6b67cc883125b8af97e9985fad674854d330af176c793b59ca50f71f40ef16b1bd33276b39c22fe5ad5948cd5664264708c3ab23a42fc2c2c89c21993844137a09961d590c3ab2689312342145643c99617e3dc173276d19771129789995725e658bd8f146cc30cb25e708e22160b9a5ed197703c996899864c81d65ec9d9862dc7917e17b30c911a2888266879962e635cb73a4a50998664a497e748b5b3e6452317b2e22264bd990f71e96645cd8915f2d6dca6625e52444c97a8e19f4cd231475ddd10bf33e6ec64cbba263329799155ca50f71571e45c52f1f43a2b58b5a8e644b09770adb3226619f1e4f12ae4bc3445f92f664c88e9295716f42d6c28186664794cc089665332645cc91048a6668b261d22d6cc85795b24587056d0f61d7756425e2545ac26659a8e89b3225e44c910891a2c88c3933564e1355a5)))
(br 156
(k 8 16 0x2ceb2afe2ae3ad770a91a24cc2ee6186b8cf12330d9f19f344998820d324636e5faee326b9aae2260c130ce95ec1d6bb863c63d2f64d7330e226ab97b1f5950c30cc9864c8c1199167332c28b9b0e998cc8bf8e4b0a4c8810c30da4ccc10608b730ce91851d653b3e14e186332b9a6615629cbb9d634cd156432c5ccc5030ca92b6c2862ae6898679ee18616662861aae30a3157b0c54cd670d3047ace6292a0a73dc22255a5e688539331991a275ab2708266b996e26610b4cc74ae65eccb16e9b8bbaa630abf8acab657c5dc1b4afb3e24699ace25e64c5bae62ce57d7b1591772244d9851235ccaf9d261826c4cce930c7598222e14e224ab33c5642cc4f14e14e14e2c89b0b75dcab34448c1733a52330c68aae2662e65dc8b85dd1755c5399e4442b611e59ace15e3883087f2dcc32fca5)
(br 216
(br 152
(k 7 13 0x22655c4bc74a2e122889966ec9ba221d24582443c9d25b8b98e944c2dc711774bc4bd0f30c44443c3898616eb597e053ae69797b2d655ccf0978978cf22e2e9961868d833c61a5e1172eeab96b2fcb711717730cb586196b68d110b98cf32c4bc2fc97ae65b90a5486182a663d7b3dc30d77444ab96b16b0c3444aba26054ccaa46b98c9aee6196b3a4c1)
(br 112
(k 7 10 0x2c22c2b396b30c578bb0ab4cd6b22659899913122b09aa0b32946585cccb44d571772c2a1830ec2a260913dd7b3220c36149dace888244224a70a73ec51cb309114e87ade326615991990b32442ac8794ec3839d7355d2f)
(br 82
(k 9 16 0x679111e5672fd130bf4bcb30cf157355e70790cf2cc5b0b33a43ec2fc598cf3442fcb71863885ddf5149594d0b762ae35430d114dc31e5c59f3223a4d708d94314e6792f06099eab8bda223422d655c4d83c97e999373541668888f16e4bc1e426d333543dcc10a393335460aae6186a84d8b59ae1aa5f8c29863c86ecc3304e91bc23c8889b9860af30c710af3a455c2fd3313b26e12f2cd331fcd5224224688448a90852ad2f0c33a4c8a1611129c5dcc7829d77594911371aa9b8b8a8e7b89bb761ee4a9135ec21446c88af6b38685af1652452f06e5475ac1675ed4928e8d92f66421ebb857c9d93728edc9775ece918525e25e59d7f2e63324bd710e90e932615b35485b32dc85b8c31bd6b4cc1375ed6517b5acb986842d6d09aa898c7ace17364d2f5c43a44bcbf5dd577e40b71863457b57c236af99b5bc1d2bd98754c61d770b7b5e2d65fd9904896e35c608c33a430e30d8544d470e93321aab894731e3320b3b32c2b7202dc6aa1e21ebdb0adc9d2b5a661d222659c5ed1130d3717317b30c2fcb997767c3a5bb0b5a66b391355c44489a86e8855c5cc7b9672ddb90c303796b33c619376e4c1089aae1674ec5fc2456b4cdb93545bc0de26c2cc291221222c8893548585f89126e61b72136609d221e1822ceb7816587354911672de748b38c28d0ace6a897ade998b396f1975c4b9aaee78ab8a19a20bf1663c83d9571644882fd57344d514317355ccf041122748748d142c85050cb72ae32c55cc133c4dcc304898626e609d228e24451ce910f4bc5255703f9129d9373544bd0b5dd95)
(k 9 15 0x584a391b0d528e748b9a5e1a2a184ec16e74a8eb089dafe5ac5bd2f43c35414e5b84c98a16b25e4c9aa5988909b1aa9185fc7b0b7584b58619d260a6628635429d1b05dcc130c6a9d2bd85b8bf16733c608998993545ccdd885ac26b85b8d50d53049b0b31935842dd3732e2eedd899ae66182469dace18b2e643a5e68aae2361862762dcc3aee6a94313b5ac688b38f7286608b38bf05fa36678cb16e1772f6619d219e6a88985fb0e2eebd9ad0c32eeb38e93056105f9aa2be5ac99848d7f13b5acf70d1a46b39820c148c858d53a5991232f64ecbb84ccb72ce3a56109dafe5ec51dbb19633e59cb096e6a8b787586aa76c3a222f61a2a98d18e92f644d470b38d730c68a768d8c38b7a661ee3a54716733c246999473556b61459c5cd2f0a72fc2cc164990b7b0ab085f9732cd2f2c24dcc51231732cce930c1ee55cb728630a978c33442ae5f92f39c1ac1accf0b59867b8ab96b2fc1ace93043444ccbf0f726c26d8f0b71369b9aa25e5cc5fcb996f0c33a448d676850b654910a90cf18660861ca91991525dcab9a21aab0a5e0bb19e6a8ab1612dc464b09860892c2618c50e333c6aa5e3c830c6795235426c55d61305131652ee7b85484cac23544ccd16442e6dc96710f5843423acb9b9e12f24487aee0b729c43c488eb4bd6118f087aee979676bd871bb0a396b61c87067b0ec7b3e26619e4dcc794e25e25ec79222e2d7897aceb785adb907b922bb88d94ebd859c5b90e22612359c9b9863c86092a246cf99110f2c21c6bb9734bd576547d))))
(k 9 18 0x37a1a6ac9a21d20b730a74ac26449782bc898614293dc104bf7445ed913545cc4446a8b2932c38d19495bd591491870e94cd590d564455ca4b9a528c886a8b73dc50d590a52b2979a2488ac8c8bb215930d850ec985564411913843e8ac891922384d51240b730cc29222661d6c3ab23225c430cb717e0cf16eb88e22922dc850eb2f68894a13332c979c217e2dc73455d71322528991bd1f4708c3933564d51e43445847d04dca1ba289922122122bd9ee11744531073a265ad5709b986748b096b1d233e5ac748b28e943d87564c11230c298b46ca1b7e17f564b8b461d275897a2e28e50d6b0d51173a44bd6b43c3a44bcb395f10b1bf745591d651c50d8f70c564e89bb1d651c9b98f67c2647482e667a5e5b8d543c0f72b2745c31d64c48f90ab5b0e13b2fc34614a9d97e2a698a3650c19e35567262b58186c29232444eca194a147286528a38fb1a348c9131e6a8a393b5ac709313dc2445ac6a93109126cde9860c368cb5917294e95ec0f2658e125e0bf294488b32b26a9430d53a42dc244d5071159354a1861838889354e92942fcac98a2a4156244d51d6216174b5ace564d52861aa4dc5f9d252861a622c8b596716b3dc748c7ab260859c608529d24bcacb0a25e7582dce94c46f0ab0e9314244d50b71aa5f86a9820b7216528b3344856e41d148c3558f0e951d7f0918bf3a56f08598f3a4acae60b71aabfae21860e92ce528e1355891730d514ac98eb4bca1b9e0529665fcd5027c911c26ab1250c2bec28b89592cc75a5ed182be919ee17e0a545cb72161930b75fd2330ce92864da6636645c9185bad62fe9d85ba6e3463469d885a6645c6fd8f09994a17edead614a266659c2b3816e9997ec885b82e6b598924426cc130c5cc28eb889babe6182fcc35ac5ad0b0c31c62fd17294e91712d65cc1d6529312fd2f55d99))))
(br 156
(k 8 15 0x25e0d546c5b8d197732a30d9330e5d55917216164c5843423c8ee344d51852dce10689c230e654baab226c5fa221721232825c98617e2b65dcc3044985354e96542cc45ccb1de16a5f8a70a7332688df8778f60f6af865db966453986ac85843bd855643bc6192a196899c2bd8354bf07b17e222539860f6738df86898517b30d672761851fcb7159177384b508896a14e61b264b86a8e12b217e888889ce30a5bab61522e53b2a656c5dcadaea57c2eac2af630a23d6730c59c4d97616732c6b89b2dc2e45d8ab3445045dd952b216e0da619725f85b86f2b21ce2dc9b1d22b25f96a91b3e2b256c2ccc316e0d11f43a59517b2be59d590cc8cb344e148d33)
(br 186
(k 8 17 0x538991a628e5ec4c8a39962829798639c39c4c8c30890da31e56d792f617951d0f0e93ac5ec51ccb1634bc8b8e7504998d2de84c829d0f07b35428e1ecd51025a8b09795ec2a4539d607b3553308d98624665a82de8fa16e42c4c85ed473420a951d79167065952918619d6186bda8243c69266e88cf97b0d118a18a9b8499970f2cf90f2ee18aada6e61a223a432e37e3c90f30ccb1874bc2b63acc51a234d430264e73146585844d996264c31d2998bc9331d61a314e584812d42cc29c749d64c96e1931d656c91a6645d9901de3ca663d82dd331d221e699991a2d29aaac85a861a1e5842d4879611a26a8ada860d550c5dccb1436657b0b73ac5842cc19759d9f48ccb0b73ad410b98b75052f0ac8b732c1aad08558dc9aaac8ad96e598658b73ac15e778659ae0f62ce3796607710e6596e91a6670887854a6628e2049991b0eb4bcc30ac91214122e42ae64bcbb9c20eb3466191744531)
(k 9 15 0x690cb25e4288797b1935c4d095925e6a8654ac9aa7481b926cb9afe136c99d26240bf62459a6613b63cd086249132a385b90e12153348c3455915951d7f0acab6a19aa1c22de7580c343cd564db90e1214385314bd99062a22132688889964bafeb98812621328d9892864bc4cc8bac21d656417e2cc9131498a225b858434d132643ac688bf1732cd2f09b0599224bcc517e3451139c5ec5dcc4a5e10225e16e5988124415925e48baa4cac22261e41775bd594dc5ec26ebbade488bbac62e6978bf8bfac617e5fd7b4ec24531444c30850758b3584b7099a5e65817b584b31615dc68a6e2f698861a5e889c216e5645bd4711128656c9121e15922ea18c30aca8e489991d2bd8bb85999951d2f15f17f5dc645931115c4444c3ab250c2ccb197b585371890bf9861222d4bf5ec7d8c499330a56d87030d7b68ccaac29d85ccc2a5e2be2deac8afab6166bd8665595cd9306f1992dca3afe6245ec2dcb9b2609162417e655b91733dd995fd2315958533355a5)))))))))
(br 178
(br 174
(br 156
(k 9 16 0x2fc589ce05fb524682eebd983254314b105eaee5fb4a09b2545f8bc9625aa460b12345a9f62ae5ec1bb1662c57b0b155d2317b57cb9b5205c8cf17e35d2367c36291aee1f65dc564bf5ec0b1314bf05f962568d48b131669aaebe8be98b2fadd98b2d632d773820b15f4c1aae1bf19e67d23382bd8ab82b5232c5b50b119f0af166bd98f6a47085998f2e5855043e4d786b8c2966708af9231f4384591232e45f491ab21a96d4565851c2588d8870b0a30ae08d795f17a34c32d411c628253830cb92fda95dcb559c2e656ce7030c73962ad9f62aebea2633e2fc4697d05bace6145fa8231e17767c4797f48cac82b5775f45dc5f96e1772264a8beace2fd7b17d1a9504504bd1232b2469623f859cbca465ecadaae0bd0c5235590ab2545fc47a260a2504654618e12b24696204691e5dd232fa5f85cd590b15d41449517e5b9d617531612a614b16a42c5950b138430cb90b98ca9a95fd231b52c42c5855641735650b0f963c66cc587055967cca8615596a4254b91592c42e4bf48c182ac96e4d8899671672dc7045bab269c704bc98b5fd772d5371a90235a55ac30c5b9832d4fb02f65faee5b98f4dcbe95f1772be5acc182dd950bf1eed485b8c32e5730d498627e5b863cc5b527c8cf0f95ec30c5a97b615675051f)
(br 160
(k 8 13 0x4c41dc688cc89190b19e30da92b42142bdb10918cf5dc33d8b2b5b559c33c9197331617b2b4b9a623165f42ce62cad48d495d40d8b52c785eb1617a4cacec28cb85dc918f919b6f4b32bd7710f33ec5b521c2baad6b385dccfb5233c6d57517548d73066a460ad6c57b5241c22e443da959cc1b0a6a8988262d49992b4cd3065d467c17eb5a62cb85d5b104c92a23e2f64c45f4bda465895a03c8b12b5bd1f2c5b522fa62c5acbe8c5b2e6bcca99b2f667b8219e15a4c58b30631648d756d56755c5dc6b462d7318f1c5066b5256b166c5bb1735d5310cf06c57757c678baad6b9a3e19e4fc6cc2ac6bb1e2eab5a62cb89885a8c317e3dd1f614122c18ad08f9ee5a81226ab065f8c19232c45ec6c5833342dc2cd230b996e9fb761976c5755251b)
(br 159
(k 8 15 0xc11967585647d634444910fb26e1f68f817e628b146c4c86bc7d35488b4a29c17e335732b606a97eb9a361aa4dd7f0b9a22d2891ad6488f21ee1ee5687b97a1eec185b8a49764a8d498533aac8b119f16b2365e891b5e0e7162d78bf444538fe32e362b98ceace56c1de918bf0d539d7f059d1148ccb0e70b3afe91b121852ce9182ce5f8b16c57346c4c4182d4a46b59222227591a17f48caf9731731ee5d52323e2dd7f0b156c5d4c0ace1c2a486d57f5642ea56b126a865866cc68c6b8615a6d59f48cc387b9f6b391f0fb56d6b09896702c4bba925d5312dd7305face2ce6b865549302d780b7524915fd851675e40cb59d955cd2317357c26d5b4443145ac63c58ae6ba9590629755ccbf0b596e66d67035cb7037b365face09f5246bafe918b382e5672fd5f46cb5)
(br 155
(k 8 14 0x6a48d19f2ead28a498119530abf96a2eacea460ad2d46085a83cace3357f1672341233342d575525a52dc78448cd2aeaac826c7197a0cd2f50b17d19a564c30b317e214e706ba4617e26cc50c556448cc32c40f963ce72161f2618bd8cdab662c4b8b395b2ea59885982be82f57516217d2c4e7058986634bf48cad06052356c2b66897d2fe62cad91a1e49b19f2b4cd06055b316cf97e2b65ec5bd3b31eb388588c8c154c5ed2319f0c099567d231cb62c42da756d751792ce5fd592dc16a7c83e58b175316ad96e17e3346a4ce9815d42d56748c5fd5935557)
(k 9 17 0x878cd1835f42d46197e19f2ae2ae67cbf48c55d7d30433eab8315572fcb71a51a543c62cbf0cfa462fd5716a6a8376e186b8bf55c2dc5e4c116b354c496a9195f0cf17e0568b72fd2355d7d0be86a4b562c2fd6f1bb2fa77a4616630a5f848cbf30a2dcb557d1b59c43cbb8be96e15943d0b062ab65dc5dcad10f1772d56719a9186cd5f1ce2be61cb98e72dc19d3347b91a67c19a255831ee19acf8b169417ecf9832d47442b4ceb5232a5aace9195905b9592d47383c8ac96a91aea6a8b998d18d6942e616631a6bafe9196a0e6b1ac397317f6946c4c6b5e738bb97b31a8c86c4b51a556466a1e262336878cd843ccb5ccbeaee2ee8c8c69b517731aca866cb5332675e10cd5f415e2fd7b33618d32add99f2ad1948d670cd37a16a695310e7304c28eb2eeb7866844ce739c87873a322dd9f0b512239cbf119262c1843cb708d30ccd26c16e8c90a1862fa739230cd43c0ad19a3c9865f8d891a182665190e12f237ad88609b1654b55dc614e68cd2fa58ab611a091304790658c285a9ae3358319d30acf967245d1032cad44c16a598d73dcb38cd3855f44448c46848ccc91a2463528c891afa568cd162c686155f15f16716757c17ec19bb19d59d7f48c8d0c499a246ac86689198d2b5a95f457cc68628c160d192442ce2b6c18dd8d4afa48a460b117e30c30cc160cfb0c319e8caf60912fc3065b862ccaace91b9e1626785b87d962b78be92330aaf84ec4197e2dc2fd870b75bc60d5f26c48c2dcddb5202fd6748cad4c4c28c2ab2c688c97d18557d1f2d51b524362362376488d785f8cb16e314b5ae61814458b2ae9191a19656c46cc58c5ad6315732d40c120cc5a2273a6246553)))))
(br 102
(br 120
(k 9 14 0x16b08906d56c91aae5889188b88bb122e9228d85285f8d2529316c43445884d922c496e17a65823d5b0a5524b58a189b45c1b43ca826a84189b91e26e3c99e8b97e14a618b3156116588da0b155c89153292879821863549b8bc9674ec16e9baae2ea3553f029c8918f26c224a545c45cb7175112b5a8614e30c45d430d1565bd6d431a1024da2e62468aea0a2428879825b82365f82fd411a48516723655c16ebd87f50d75038d7723e52982678a182ac52a868b8e685b8b317e3ca826a92a2f231e50c9db1a65416e354c692f2458713f0a511b52467d3f2866784297a53831a21cbcaa61c6aba6214e14e1125cccf304578c696ea1a2e13b2865b9a211e0ab2043a9221362cc8d1bd09b2941b4529226a8d10528b3059a469b852891b0ea49aa2d6659120ee09894aab823ca51b45248d26c68859d3b2924dc89304c367411608529d7333c2866785f9432dc122a1a7e8b89b97530cc5055cb197e9895b0a711e2ac34cb750c2dd3f0b326e2aeb384dcb356c4dca09492b63585d49b95355c9b1e455c9119d6353108f0c6aa69888d966448599412b61221b54915b4dc5249b9125884c45ad7318a5e4adaa64dc59c5ec91a6e26eadaae26e5ccb3a824098612350447d3f1232b69ba1615b03c835966528378c686f2ccbb912a48488a9aea55cada6e618a1a2e26e14aa4859a8659d41354ad)
(br 160
(br 86
(k 9 14 0x23e3c9231790a1b5a3c91b25ea49616e4c88da1436b4b0991124286524b09562f247cb097ebd8bc85ec98b7a0cf5e5cd167644b08b3b723caae06797ebd8645310cf2fc91aae16b2fcbd9f2548a48deb3e11f15667af60bf23e678a1aeeab8a49431bd2fca5055d670baaf646c62d6b16b2451f2fca19f2cc837aabaf2524c889b833d5759ca48bc94964c6a45ed4914962d2f66423ebc8ba8ccb7ab3ad60f2b0a1e033d7346caba6224619748d574dc5f4bf1a6216162919061f24c433d236dd57036aae6a8d4b260dead65ed575d5670919aa15f5cd1b52416658c5acb133c5b864c6d26269a861520f22a4cf05f8832a4f906d17d244e1585b1058855b52a19372622e6262a18e2b16e0991292292173204385574c49b87086787b106c7aee5ac409a6a189897230832255a866a4a4b321f21856117331619e35255a8618b46c2dca18919aadd92f52462c7093764433c27e699c2b092229219ea18b894912f2ae50dc14c43e5910cf0f92fd612a58d)
(k 9 13 0x1796644dcb39732145ecb39911235d5b111b2ea50c5ed611751931f2b087ca86d8b5a17335eb08b9a6e36e215310ab50c4c5756346646c573137286c696135419e4282867c8cf186698429432ac214bf46c6c43e58d5845e48db4a5d4a190a322d884288f88d90a5f8ab94326c2f6ec9b11312fc91af6baae6ee97d1310d350c50c98aeac685edb12ea2e61f2c987c99e4fd8d584b70b9091972167664a48a4b4a332c89751e5dd0b996e6342dcc6a9258491354951491310af92f634b71965ad730cb236c89430ab92f23c5ac63d57326d88c79b132c47c33c911d6d890f5bc30d572dc64ccf98b306de8244de96e0fa7c82e455b264fc7ca3627e65b1ab082449b96b65cc898b05ac9534c26cab50c50cb598b5843e431a698ab63cb58a5246b99aa0b31b4a1b6223c5b96210f2c433c5c90f354790ab0b92f47d14a03c9f22951b04dcbf2c23c83cae62e4b70793842923c83cb225843083c9c26a92a1231f44a8584b712332ca18fe0a19f269931246ab8918bf3aca95d5cd))
(k 9 16 0x5b86c4d5294295991772b62dc8d30c6893f22e4ec16e44468a924fc44417e88b1a0cf6356b0c696b0b5b4a889229f833c54d6f6c465422ebab36bc9771a22ee8b956cf8baad619145c5ac675172358d50c15ae685b8d28cf8b1b62e6a224898d525732ae698a485ac2f26798a18a8ba861672dc2f26796b50c9502ae2451733c33d6b50c4ed5b2b4244c6a9269afa0b75f45f51115333e42c56c85aae3c82ae61c5697527e8596e27e2fcc1055b0e18d4c42dd3f60c85885aee8894e15b5f45285fd772b66a85f83ac491aa4696e0c69cd234ac95b16f17eabb062b614a5faa60b317b5248d2b62f656cbf5dd1104897b15a54c1f44a91a8885f4bd91ab0827cb315f26d57304c31752ae14a888ad0ab3043621226096e28656c694c11772a4cc98d4448d345370ef16f32e62d1730e3221aecb98b5ac2fc5cc8d0c69a558d7f06d2f66897d52415ac68468355b95ec6758d1a25f54959c30e2eebd85ed753322ea1bb6e57b674790bda360ce8f24d9aad284dafa3454956c32ec8aae17e17e55d6b19909b1572fcc30d561d5b1a20f22ce8da929d8b3a7e0bf1e42eaa48d7b62bf8baaf61492358d0634b72b42f6a984f96e16e479361362f66a8c695a5faae09f16e4d89503cb2a4784d9663225683f84daae18a292d297d244bf44435c478bf15a2f66342fed2858b22aba2268a6e91856d3b15b2a6ab8a9a5e0b72ea678b1a2225e25e32c735635d46c5613326185d5115e433c246294598ab344b3a220d8ace888b398261807b5ec9d9865982c2bd8c11966189db0e345a54bc8d08889d8c32ce62d2f2f2c3afaa48988ad1532765cc15aa99f2b082dd530b755cc115316e4c5111591aa2b231aa98a9aea5b8a495344405bb725f57b60ccd83585b966858b08c13ac3049b55cc31112ae0c12dc30511234d14dd0f)))
(br 94
(br 160
(k 9 15 0x3553732e59c5e4372ab93959ce311f26232cb396b5ccc2859ccc8ab952ba8baa725686a57d19f6b45f460c9db7ad884c8a93622d5b307d164c78a938455c408ab96e634c79721bd59d7d5d46c56b5846a5572b455cd52ea067aaebca3e27246cb5ae61aa13b67cad1663ac6a4cf50c2446c49c95a6f409346cb31aa27e569c21a5244b95842ae0deaae1869cb526795a1c62b4d559c5d5310b92d62c26ab0a58835465ae633e635432f21c22e561065ac24886586f5870b55d56108b8e72d633d7550db51752ce2ea9b9790f927ed4b1a6947357517b1c2be82dce16b459c9d96b31a5edbd5845ac738b30d55dc1328c99ea18fa1b147c2145488f870b62488c6972152deac233e9cb0a7b82b58d32e614b986f455d752b42fa679c6615670bb8d4931634cb0d4afa67a861960b733ca90beb2eb38b3035ac5b1ac29221961961a525d7d2d6678b327e3ada906596e7082cec29962cc32d3f1d65cac29782dd570d546457cb5a3e36219e55cc5979196ba96b4c44e49796b5cc1a5245b558446cb59571975d4316aba6e11f4e432d7513123eb5af213146c6592f2725ad730c6922b095a17d0a96f5611b50a51392c45acccb6a316246cb99b5d5bd55d6708f8a546c11f1d110e3558d2dcb5922b0939614bf)
(br 90
(k 9 16 0x2626b58113f16e4bc65ac20c0b5ab09a93542d64bc6b561604c109bb5237a2d6d4a7e2d6585811814c432c60af2ba84d8892262c297a7226e18233d4315b6049b1126a8e3136a193727e7b88d93f26e5f8a98cb143355130a9a6250d2f1372766a4175811c2b0826cc08d72c470a7204649158581272385ad0588c7ae62dc9b93f4c432c4c47126e0e2a183898252aea0fb584989730a99390c14fc9b11f2b64dc658c7ac2448b09434bd7504398226e50cd519635860850c989c6978ba0b5a7eb08b097d0fb5cc9b85ba32a19ee2864bc6a9371374e5131f5cd0528b75d4234d50d509244846c6a9222e8a1931112658ab95317550c5d455d3709b25ea196173450d7d0d52c4711611125d55909b848a7e122a1b0238430238d43276be838cc1050c916045d4896b55905fa7617e59c9baa6102a19590810e2b082e95946456443cc39374c4896f43509f92f13f564fb2be4dc5842cc3d88f14332cb0aea25e5d4c11a530234ab0ab24485cd611574dc4bd432767187b93107b982355372760e73dc89a864d8fada8b088d96b25e16b564c6ac29d8589ad0891d9352beab23853903625fa626351b1814dc4c52f0978e17353903053159cac887a5eb5aa615f46cb587b9811c2b08af96159c5852f12f2d648cb10f12c2635594fd85)
(br 140
(k 8 13 0xb32c267aae63458422c24633c8b2dd572362c231ab3ad65f8236bfb0e2ce56c605855ac5ad610bdac255d795646047b98d18f1ee1ee1eebd99ebc9572f63c499065af62f6cc9ee0dd932b08679eec087bb1a8b86f4bb99e1ee8bace0cf3dc665670679eec6ad62ee2f6634e7196ab99f0d5196bd94a5f4d695969418a4c87c9aac081fc32c916045ed9933c33c316489772b58d45c66433d7b17d60433d8d5ad1350c55cac8b730e08b9eecc8e68ac98f5e5811812b6b5a86a98b083e4bba860ad9165f96e2c260af21875843055730d37)
(k 9 16 0x1629195959c34d1f1790d345cacac22ae056a46abace564b0a7611e22e4c89b09718215a3046d1d67d8368ab95a69a8619915aab8c19594e43ed434dc19e24460826d132ea564990970ad1b460856b1a3acfb50c5f82fc33d674ec50ce755c39c5dd7314359c50d614bc0ad5ec4ca2611339d5711756491a720c155c9c87da869b8521392ce91843c568bf59cb0aae54c48c56a622721232f69c92f54c59c91a7e30a4e46a89911b272ce84cac2acb0e15961ca70ad9435f42fc2fa6355727e6045f4b159c2fc2c5674c4aca4627687ad627e57c27e2fd6119d56573091aaeb38acab617b30259c58a4633aac8c6aae98867cd30d356415a898f70ab1a6305595f54345c2ce3626043156b1a51a95cc21cacb26c6ac23ad3f2621594fd5b0c517d0dabd98d058b1e4bc26462ab225e498be98f27c584be9735ac738b716c75a8621e9d9f6468598d894332c50ca726e4fc4dca189d8c159c8faa606d24543113122ad861a6e0b12453f6a4186ad93f17f16e9b943604226a9830d874bca19574c454cab94a5687d84cab216e8b82728b9ce6282657914345c50cfb34c6584e4acab62b22b29c8acaae9b8a9a62619362ce33c56cacb0e3ec0bd91ea19824e434d3f09794a67a2e718ad8598b3ab22b2ad81c4c3295391574dc12f2dc45c59cb9ad610e58d8746c2ce61859cc346cab95a32d534c43ec2b25ad5b45d3f2fcf1))))
(br 86
(br 198
(br 160
(k 8 13 0xcba625cc38433cc5a3624665a921524dd910ab93f2a56111f11f30c2e68d9493544dd571cd19150c64531098b62735495d46a44fcb91c223e2cc9158495052a860cf50c490369c2b08f11610678bbb1ecfa86488b08d54dc34c678d4892989620cb73435549322091ac657d8b0cf246b98af8c347d1b11f26e62d570c28b32445c85c9f20b75cd3f5845856b2fc2ccb799314a67867aeec59af0deb165ecb593f5847d8598b0b5e199294d485bac25ad8b0a93ed8517d1af2dc6e5933520cf6bd611f6b980a72dce11ce16e2a4b599ec599706796e6a57306796e71a623262dc6a57d17732c5dd8f50d2f)
(k 9 15 0x11333a5fd832ea59a6e47cc5830d370b5a326785f85f8cf4ed2359c345911670c34dd6125e1671b15ecc34c42beb385a8c30b5858a22b99a60cf32c2ae20c8d16a16b32d8b2fd230b99130d794e5bd670812fcc30c334cf14c459cab861b3a0f12ae61aea1b118b2d4c8a22c28354b53e42fc30d114c53754c2c41a44a84a94a6f41e28da622c48d1315d444419eba911464295b11e26888880e45d12a244bab62384b50d302fcb72d4b0a1e16e9b8ba8528d516ec99313c426448a2206796a7b8bf05a9aac185a92a5d52317716733c60d2316125448cb0aea8cb2a2fa2dc44c978b14446982448d1e252891822d19444ba867ac20b533c78a5eca8b092f222222be9c2046b9a88a621a619ede8f90244a53c5310b31de91a36c3a9226e2d6b08b09c24c42467db0223e2ce2fc738322708d55ac204b5ae67dac22ea585370d5183444c3897ae615217e48a46a487d8d88fb30eb38b0a6eaf96a12219e236354bf1965a8489833442362365f96a344d313730e538ce93145c59d6b0589a67d91a9f85cd8f2fa0a744d6b0b14447387096716e048a7ec896244d170b30ef2760b125d1716e1628885984b96e73aee1a63ec26ce71569f9a211927c5b88ca2e2e65f52f32c3ec1f64684ba321f678878919322295170789ee224c896abb844cd12cc34439d171f69f88c97327e3ec69ad66a88b8698558e745cb5ae60ab2eac785a8489932ce688888bbb1e156c9855ace8ba2632a2441c448a2e7b859d131eeb5a321a60bab1e8c82ada939c58dbd45d7d33d43))
(br 222
(br 135
(k 7 13 0xb096b2a60c197e9daae13b2ea18660d0b1752dd571110c5ace60d570b75d5534dc17960c5ecc998316b34c618cb64c33d7b66433c5f8cb162cd867b16b3aae2ce5ad6105ac55ccf5e45e5671e44c4b3b620fab0aeaa08b1838d5330e31644d6f4bc294504be867b0e97ace21630e97afe25e88825e3c96e44461d7d58549)
(br 171
(k 8 16 0x2fc98a4614e2fd190874dc465130c19672e443a820d22f226e3498626e5c8ad93729498848cb91412948f85991f30c62861a62c186186191726e6985f8378cbaf24c4d4b7222e42a462f28c84388133c33ca520c6a88f98619e47c5fb6e19e21660d610cf2d68f93214a2d667b16a0ace2fa15330d3744c7902fd67262a0a5e19e30c50c67d1f06199eb39315047385bc5f833c8f17e9c85f88f50567061a72bf93148cb105e5191a6a1865d312f217eb385e59716b17b5e56705299ea18679b962c67ccb8b3b2a2e5611e45842f6b0b1650cbc82164b88733c2f667a463e421ce119b2f661ace54a822162f654c8596e63c39c0de618872dc0de618d52fd234dd75)
(k 9 16 0x63c791110993542dcc51b9234355754dc2927b97505895b2923cace9186bd5b0ad9aa9b852a9250c30d313c41cea19375f430a5dcc7b2619359d6f2c629250cb11972ce50cb0aeaa08465431e219b6c54916717e39c2dd3714948d3f1432ce2de50d612d6a09432cea08bf1ce16e78937058537615531af56c162ad96748c3c459d415f5390bc98f46456ca4a461c51e4c783ca469b87d96b26ebe864d612ee17933d432d6a08524a5052b5ead86aa86286a0862a6278aea1820b5ab69f85d4b096b6c5532921f6465431e422e608d319e182a4afa0f20ba99e2ec6a8f2a1a820979862b66a94a1aaa19313c46e44fca185facea08e715b48c6e4619414dc31ea183e4fb0cf505675f4294306ad98678a7236b3e2460c33c4344c38b1aea8c8ddafa2365d523524332889530d55d5370738f144c3c4b117e4c49bab60d53c42dc32d1719e2acb5afa0cf5f4e70f72269b87b8578f71968b96714e2f267a32a188d85ba8617eb08a4937045ccb5e56708585f99eb3ac2ba82cedc977524a1842d6758498a5e11b5242946893116639c67a86584b15057b0bf27e4dc27eadac222616e9b9672d619b46d1f11126c4dc2fd3f585530cf1951f62fa739370e73c4f70789eecf8788d49ce6243c57d1530d339cb5b0223267a26a18b089b8f109b48c709ee0f25f89b8f144d490bf16b17e60d615042ce525872c25f52f16115b4dc4fc3553717b172b38b3af22c2709315041747092301e5411ce4dcb71415f432d231f54908fa6e246b389fac21c248d4954c4646788cb1e35e5b8d31ce3367d8c7a6e22e1ee70afa1f65f56b12f505435d4b5)))
(br 214
(k 9 17 0xa998f1f6232d78cd9ce2323ed7326e6e47888bafa5e57b0fb078aee8b9952f2cfa863262f6a1a822461e24441e28daf6989610b0ab659d3b0ad85bac24c479161161244b3931234788ad83e8e1584b518f16ebf834c53a6288a7e23e6141622fd6f0f927e13f2dd9359c3857b585411910c53e45b8c88c887cade899ce1ee27e1725893134c162c79f6b98344e71111ce698b74dc15b384678da304384f95f44c4244e73c433d4150db1065a8232a4dc2a4e15845852f12356c246ca8b90bc9c22e6385610e16a463c919725a8f119f161385414fc362a0a620e118f6c463cfb26e5a8f10e1464a08584e1352be84fc67977262c781c2c79372d4b71375f59f1af26e3c419ea0b8a179464a09af2623c58f0709f65045cafabda86ba81e25b858a466a9931671114dc2164453756c30d23111186988b3a5ea985853707933e3c57912f2fe2b648b0e38a67c919f62fe4444455b0ada6eb096a9f835ec789133c9b88c9a616e7387b87932219e5a8888bba326985a9ce3c5790558d55dc354e725e2dcfb50d8118f2fa2ce2faa1a82123604709416e47889b85b8fb23463c6bdcd57c2352315f0c348db905e55f67d4115b3c433ea0afa3f81442e9821372be5b9112fa48c4d8f20c12346105f0f633c7c97d2642b6898fb2f26a41965b8c09aa33c56cc359c44c44d37654978caa823e8bb85ba6e2868f82555f58433d7d1671832ce8f943504e109318f57c615411020bf5dd230a95f4b92d41f6d496115b15b4dcb08adabe5a8ad8b3a46dc8ad9233c43447d8f150c1867c96118f33cc29235040589c22e5615057d5ed39)
(br 192
(k 5 6 0x16715b13b3529cad6b38ada6eab83695b3856b1f218a738cc8d333d43)
(br 190
(k 9 15 0x504186ab859d574ec585416c46c543058567061ace5886ecc30f92462c45bace9baae0618b5b9eb3aae47c8d96150445c738f91630b155cbd94133d4314103e48fb06ad9869b842cc30b14ed6725e08f9f2b39375055711f04899e588d899f2f6162abaee19e39c589820e71f6629f2a184bd7b236a4b320cf25e2866c567306bd833cf90c319ea095f67c25e1f248d67306bd85e5231f2cf89b97f3165e460d6123edb817e7c92359cc19130918d258b62ab81e2b393755c19e44d771663047ca86cca72d48679570fb0c34dc6919f4e4a48585412b650cb95d430e19eb3a925acad9370b3a82ab8aba762f655d431610c7a265ec4a8bdacea1850c9515b4dd570c319e3dd3b6c40cf50d411611372ceab95b0c50daa18b3a76d89620cf59cb08d88b52ce0cf6c57b50c584a18b094355ca91571432cea0b322ae5ed5b14152450c55d5b4dd75033d1350c50433cd30cf55c59cab95f30c950b599f28219e254b550d7517b33e0daa18b597955cb14e4e1)
(k 9 19 0x8c95b26e0b5a768c99155c0f145c8c96b1f6bd8d797367c9b9910c8a2eaba8621e23623288b0e5e54907d8bf4fc4fd371371a648c6549897eab9430c3922236c39b327e5b98f2862ee8889fad6cf8a994944c1869baae1ce2dc6289915f26e43cab94a2765249f9aac18b585d15b0b39863553727e2465fd492865286a86a855d3730ca52e44ec33c438b320c20d3708131433c5ecc352595048d1b54c33d4318355ca4a62dc85bd43062b2a9f8e098f18f14aab8bbb6e98b223c89f9772b61874444448d8dea487ba862864dd5714926250c50c98aae4d861cbf13744d611b72760fa16743ca51232eec38c3a62a48b3aae15f2eeb38b3ac29f889a86f08ca8e127e4c41f68d89b95f55ca194a1312924fc9b97e1a63ec9bace5b887ad6dc85853f0a550c55ca998f4c59123430c9f86194a0a55246a9221869d8306344d55257f02455b4fd6b1130ad9234dd6755c2922ae2fd5330d3128678b6210f052b5e34cbca4632a4c4c386aa4614a879e230e65519524ab82941af5ecc348c30cd8aa66a891ab62b617e918919311235ec48c8fab661aae9b83e4fb1aa33c11767cb598f3ed910abb227393716b0e133c5ad7b17b19e529574642ee6a8e73c5430dc8b91e4d49310f119514a4c59135e0a9655b90b729c48c3ec3eca52622e47b0f129db11fd3f5d43e41f4cf0f92dc888b38918fb26ecf848c7dab6bd81865fa4657d572341232ae5d4796a41e41e47f2ae48d951c20ad9f64dc48dd119555c79295b90619322a659c608d117e5284c86194aab830d370a556d953c539))))))
(br 70
(br 206
(br 156
(k 7 14 0xa707d95608f1e468ab26283ecbb29423cbf09f0bf2941874dcadb06ac98218532ab99852fadc8a1aee226b0b26173294ad97766456ce10d10d12ec33ca90caae645c7d96e1f6538538d129459ca99772be2462c2ac91356cc315914a16e5397ecf8fe25e22e30c70ace2a633cada2615b294bf5ec60c48cd10e12b22dc619f629ceb048cd160c60cc30a52fc8b8bea261e24dc30c8ba46b385f51756557)
(k 9 18 0x15327e50c56ca49432d6bd92f0a1a6eac860cc115935497b0e0c3a924c52f2b625eac96b43cc997b2fa48c5dd1121ec38bd9f62f60a55ecf750c5dc5ecf75ac61d591491435ec878eb1875dd2f062cb3a36c395b2869d845c45d5950cb5aae10f2f6c3a6ecc98532263d3113144cb38c79434bcaf9612764dc26e66c7f21e2be11b294c324443d1110f2222dd31524111745312ce584ad8a9a6e10f4444dcad89794a1ee918bba2248a92c386e5531614dc2165b93110f2947888d8ca9aa2362365f913295b911b48c61c5dcc344549045ce75cc63cfb0e15f49ba86bd8345b908bb726086585396e16717e529aa3f8a19d621634442c6ab72488af97f2e64c49b8678e750d7716717eb0a7e2fa584ad8b395f2fc18248d670355232b66197e9b9131674bc65c9ba6222ea1aaed8830e9b99956425e538bd86082ddb11e5b923e30e3056130c2b68d92f12f584fb06092a56cd11875654916b0c14dd5711322e14a44cfb0fb67c4bd910305175ec6882946a8c15ecfb0d139c344913dc45d5950c5ac1227bb6216b244b0a5e56434438c5f87d8d130429c7f2943e87da621e2305590ac9a22fc5aca70c161c9167c264b58fb0ac922689d69fb4a17e32c8888888c99e30dbd1171572866788b9962d68888894930d310b5957286678859961e24fc33d4345c32d1116719154cac825448aa621e2364885b9e2a48e26194a1863dc978ab93f286489320fb19144c52996708ac8f09b144432c60c52b622a432c914fcab8b0a761f63c4232678e73dc2dcac92a22289a86688b3848d6756456519048ab29b824661a6ea981127894a264708709a21862dc6a4bf1a248848ab2a482dcfb2d60d15dc8cb323c448a8636224450d172d63ed3f3558d))
(br 190
(k 9 14 0x709811622ce504a1830d810d7384b16c40711ae8d9c25a8a09430716241366597317e505392946648896102d51759ca0a72282276b3b62c2850c50585352d898d0d72aec08c79851812c539734332a484e4fb564c108896a2c22cce11672dc1c65a9a55248b854ad625ea0ac26782723d8de96e5482a561524c314916150455c585412b29c9962b260419e2e8a1b9ad889c871a5e3894a161292de93215b59c4dd591171ce3ed43199524c11f42d64dd57161504444b0a921a6117694c116133cc6860b32a1859d570cf50c45c61ac29c8b58b591755c5ac16a678c114a8ba86c089c8990d730459d87139060a721494bc6a539264c33ed590389860e2678504d70618f6504b3584159615390b506b8a095f33cb54e454ac247859a227092a09b95b0c3585b12d64ed570c3ac255c5cc2fc2fdbf30ab388bac230a59d874e49dab237a2c27d9995245ac59ccf15b15b3845b864d732ee678c796725eb081ceabab22e6978913051750cc5)
(k 9 15 0x1111813542456111b2c227e524c5a22149294d560c67c09133cb546c4c4a1996122888d53dc174504a94bc4dc4446aa92262ab94344c50c48d5311123e50c2fd614fc22254a62c88362a4848a628d9610b0a924dc9896e0d745c688c796b33d430698c34c435c30d3152434d43444b10e70c8ace524a199e113734688e22ae0cf0d139cf750c9793227e2928982dccf19614132c504b599e54a5e565610acbc20e750c6a5370e12a49889b94ac88d68d4b225a89190f1ae18325ea49862923dcd1735110b0a7e27e9b897aae1916bcab99950c4bd4115f14339c9b9232446a4bf8d4ace286c8848ac2ac8ac9991230ba15eac8b72445648914aa49aa3e830c5497e087244d116226227eb08b0a826586a5491614fc0d13c5832c2ac9410b3ab254ca0ad66a89d93f1311f614ac38619872dcaca920ef316a48a49f65cc98a829782a698833d315241e2a9897a922be8994a07894aa9aced882d6a09592441c4e15841f6a49591492ce9f84887ba3ea09aa2b25241225aa7e5049946c1cd1676c5534dc6c5311995642a46f498b6266549445850af8992d6504cf1492c25044c98626e59c4ed172169f89f92e2922ce9d99e3acc2ac22c22c2a0ad6167292b09316242922c2a0ae60e7282619662927d8a09c6292186b097e9796e1172e65b84c9a21321668c94133c2dc2655934d430e1030c714c4528e16c414a4c4c319e385890a499e1c4605610924c4b1062ccf1ae588919864ca361891197644fca4b9a0c2b0b2a26e1371a5570688d2a49410b58d2a1824824bb23eb5205856b264618da2c24dc4dcb39614fc2ed4322434ca9b0ac08b9937286614a48c19af2ae59db11e2644cc9412942d63ec60d412cc2cca5384286524990890fb265811671574dca18c2664688529853c55935495)))
(br 62
(br 190
(k 8 13 0xc115b23e2464e5672ea18689860cadace276cc8dd94e464b0ace1362ceb08c1af24a91330d370b51ce97aae0cb48c4e5870b9a72584fb2f227233a585872f209ca46cf957315375642c2628314996645a84bcc3161384a916112f0c3585753046ecde92f19931a8885dc97b7a25ed2ac223231a888c689118ab09c2c38ccaf2a486085acc50b73042f66297916b2a4604ba9826785647b85cccf5d4c1175122634d704c99e19e608bb0cf2dcc545d190c12d435c56c67a2e1592ae226bd8abaea8b92f3141565ed1706ba2e5a982738ad84c9d616a6086b8c52dc314f905a91e18a5b9c22b6384cb3ed4307b96e5492f16a264b398616635da902c259a36618584254d72a4b714a7085849cb5206bac28d8b73844e4ba84bdbd584a91190e34e4464718e2528bc9613524c99e1322dc4e44c9862721663acb396e4bd612e45d45c85ca5e37a584a9179292528678deac22eabbace17759ce132d41)
(k 9 16 0x6b421e5b96b2464a850c991436a47089b922c889f8989370993ed81143664a51491570951c2a19591a93069fb226882dd371371ce1f66ab021ce354912e425e50cb72361c634471070b5219e1372dcf927eb0819eb08ba294cb09fac23889b838d8150c50da9091584a49aa26250c6a5371955244c49bb2288bfa2361c21c28d8294890e21965c8b996129270861853937444a921ca1aea1a22e888aea32c6aa924ec5cc32d3123ea983ed3f2be4dc9dac21ce3549ba867b8444b08cb236a489baae0e76443553750d1302dc38ccf2a45d05cca910f444cb0e2528e11492e6584a9986286524645813552f734b509fac233c584c32362c2262528b532c1c2528b935404b9867cac246c524b09aa05cb62e682dca9644ccaea4a833d3123e352644d511b5cc236b996e292658b997b23619e65ac223eb581aad9aee2ee8b8e299e39cb5a867b8d498b2860a9362988988b538c4c5930d56a573197042ccb2dd735240b5b16de99e0204a933cb76bc30ceb5852f5041725ad411610c352423eaf99e8d85482e96a8884aaae1a22dc1522d51130d370b0aea2ea2ceaca6e095505571992b2a49aa2c25fc46c6a92a15912a584d516e55c354abad6b3a760990991565987b8b32dcd109116e10238844d8f166888489a226416614e899674444ecb72d65499e05b92a2cc3268996a678898678b90972bc504b32557735433ceb50d19))
(k 9 16 0x33c6285c8e114a1862f22e4bf0e10c08e11e45c98a5a84f8e10758cf384b51724a85f94aab8c3ab29c87085a9ce1612d4cf14aa188f848d6755c39c6a467d85185584c356439c3e51750c5ac7391734c50c2556130a4647199e0cf254524acb0a2e52f2640e125453a821613ec584b309512e4d9861f66b87d870a8235c4d9a60bf33c4e4a09861a6708e21c222e679491794ec3eca1a726283c8b0ab21625653905d4795648f0478baa82b08f2598c50a09663153913b2726b9c22720d350c9d941272708e25a8d88618b0a82589220e12166b84893933c6186799d14930c30c6792a272c28e252850cf91671674eca08c2a9261835cb51852948c8528b138ccf2651b0bb9610ac9812649b2542b2352604b5254b109bb6216b362a1b02524384d49812b29c98a8885849baae19ea18ac94324430c272d4932132ac826ed4b6248b3a18650cac9621614e459cbc95b4dc232c08679e23ec738b950c59cb093711750d592542724dd59614614565a52ea0564b114a7d9872c2d292aa483484f84f9ce11950ccf60433c911561f66043489b122588559721871f65a8d29575e559314c1)))))))
(br 160
(br 176
(br 94
(k 8 13 0x759d65c8cb2e53f0d71727c8cf13913916e3a4551342e41323a455195cd05c8e9155b50588aa5d4ad0b38f7204694e902bcf72046d4de9a134a74b520921ee4b93213925cb91f416ef28cf03097e748b911b2c4cd0d2a723ad851850f70b323c6ba363545b8b90c2aea334cb0b12ea569c20cf3548d85b9f51e527e1966795a2eedaace39a3b26947d334d086c5d33422c58513f1d61a562c598c49a74fc54ccf1d65dcb70f295a196bb9855f430a568831663ad6b1a536a615a12fc91)
(br 117
(k 6 8 0xbf16b306264b10b317e16267b2a2d458a92488b935cb706797e6585d537055ae65984684690f194d70b92fc234cb3346545a84099a2e4e9)
(br 124
(k 7 11 0x1865989b19503c986b395a2a830c9c8b759c23c1e4b71ee23e7496a3e8e91562bc598fa0b31d238c7d2d4524ad35411b1e49d07b94e35c275672dc2ccd515a70816e6985b90a1867482e9aa3097204e96e5c88d16a5f83e8ca2ddc532a268558fa2fc35c13e6b8ab2dc8d1e41e48505b91a4086548c9ad2fa13e2a8f2568429b12e4cd)
(k 9 14 0x32d6743c54cc183545b9622b45ab627087d9675ec0d554cb71834ec355470d559cbe97216e4ec2dc5f8c30b72b451c9d9aac1863cb759c659222ae384384cb1ce10f68455d8f19651c3ec9b60cfb0915ecc58bd9962e51f07498347cb385a9ee3e96e6a88785f51b47c0f747c9b2dc47ccb0cb23e43d6708f9732dc59ccb2fc1723f8b53a4c35dc55c878b91831d212abaa8e17eb58b1a1e55d832f646c334c19674ec47d6b30c6b46689542c254e72665cb62b798b356a39a710f2de5bb0616a7086a8e15ec2dd670e10e159d6b027cbf2dc65922c2855b1e51dbb19655cb5843c7b2ae46c51c3350f2e6658b3ad66188783ed8347c24406a3a99a5f8879a90255a51e4cd0952ce21e668fa19a5c9aa5b8689570ad354e70ba9731ee59d8f0cb5bc32cef385772cc32a588589c21022d435a5b962488ca8b39950c4b16167654c29ad2c48524410aba8428a4922b39c25686a9a11492b4c289c8e10d70ad6b4c29225882d5950af6d445cc78beae66c4d5b2abb92218f245851850590f2499c2122d0ace4681a24ab2a12a6a8e105b98f276ca85a88b9aad08c788595abe86a87b1960f25baee5ad670d50409ae32c6a96a7b8fa04791a4a8e11670b32342acd52441565f9020b7194b10e107d2345d4bb92a2c51b0588f2204708709225699a678589a916b3845c85d45896765433c654d51a23e8255752ce70842cd107d33c654d50858ab1f4cb05b96259ce167c39c709ad1a53626a98d2e47f0678f70793547d175384354e90cf2d6b38b92d418442c67b3e6689d9730811aa16b2fcb996ecf86788f8cf2dc2accb0ef196708d53343426156b0cb42d672453f))))
(br 164
(k 9 14 0xc3033c5b82ce918f2618d256843985055a6606148ccd2b4e116a1860872b4690ca95a3e9320fa04c92a0fa3ca46ca8918e11b11f4c2af60ad48ccd3542fa60cb70c351c5f4caa1674aea28e1732fd232465695a68d7b32e246b985f4ad216c5aea2462fac58918d55cd9f0de856b3667833cad06a9765ecbf48d6717709133ca38ba8cd9730ad6256748ccb0d52fa16635cb3a46c18366c5aee246b98b78ca8bf5cc6ed7767c6ccdd8beae65ec17e5ddb317769c3e50b62d7517b17b42c48cbdafa2f6c487c9a162d670b30cfa1662cd723e38c47d670eb2fd832dc16e30cf90f91d6859d2ab85696f02b4cf655731235ec48c48d7b1af32ea382c4cf28e1736bd2355c4c45cce12d5750b1af65cc5d455cb1a46678ba9862de9d95f2fc2f6b18a3ade5cc47c6357357cf707c99a2625a861595354589d20c597e3167185f9ae5b816e48b0a1de7092e32a16e9fb422e627c334ef0d72fc2fcfb48c2dc70a6209b30c3343547496a5f85f9f6173334334bf29c2dce3048b1a32a618e32b4f960d1b)
(br 179
(br 156
(k 8 13 0x62c2c430cad6c5850fa18548d332aede86b88d2c44e8bd0b711e704b51c15ed850678b51b163d8535a4a8c28e092a2f65895a708d09851e535a0bd67c17ad8b1e31e2f5a1615232e41560d5684852e44684cd7d17d68c8f885085614ad0cf2ae0ad6c4cc862d8f614e12c45ab6a2ee16aaf82d56b30a16abb98616ebd8bb8b11771ae2fcf945c66c2fd771621852d51f1a155ccf0d51e52d41ae2dc4d2c44ccf2858b0a56815a2665fb6a6fd7d312685a30af0cb166c28ef17ebb86784c9aa1aa5c8b115a42835c65b0a2ae21cad1852fcbd48da9)
(k 9 16 0x32d7718b1b142cbd8d8966c2885a7e36a2c46d4bd09896a5ecc312318f3842f4cf12330c2d42045697a2e470b6a65812332d310ad0cb2f5b56c45dc5cd234cc2ee9883e9d25a97b2dc1c2658bd1a1070b8ad8b1e07517a384bd9965bb0a0e10ddb62c2b1e24c23c31ec2b7691891891b0a6585cd990e10c79c2c2b622469996e5ecd55d43125dcbd2fa684bbb52352b985eb1e918c48c49c22f53f0b511a2b417ed497a678b985e9992b5310850bea464fc1a4cf2b45a85685692219e1569197e5eb6a0c32e40bd63c4299e30c910bd385851c10ad1b11c2c297a1bf614162c297ad4832c6888f17e918f919e30a5989505c9562bc4a8b10f938448b6a429aa1b56846c45cb0a16a9f87c8bd4c4599d2b585e88f9862765ec16ec596b2f66545ec658bd8bd2b57d6f435e16a479956f462ccb63c1e4668bd92a1aadab426782dd7516b6646cc6cd7331e5ac62c6f51f5f423ebeaf6d48e2b427c86584798f35c6786a9a30de33c5e8852fc3446a8bd264588d199519f5f4b78b7ae633e32c346c4a765f85faf660cb70de97e102ca9b5073d736546545faf619633d8f6a418f2ccb117ebe8cd8c7b6aba95a9185acc317b05fa2ec585fad663cb718b0b565448d9b2d663ccb1832f663c63cb58b5b8a0cb654655c52dd8b1bb3362f6918cbad663c664bd5d4ad4c557))
(br 155
(k 7 11 0x19a85863d8b36217a385b53426a824670b62c282e6c597b2dcbe8262918b999a3165f96ecf862d9f19f3169895a1951954c44c5a15cc17e75b16ba8334eb0bf32e10b655733e41a1655731735f4ba8b9af6619d2ab836ab9a463acd08d0b0a1235ccbe8da9995d46d5951a948cbb16e6a8c31aecfb0a588b98c7a667b81735f4d742c6a97717d3423acbb9867482e6c59632ae0d562d7718b5ed232fd39)
(k 9 16 0x1320ef2b58b0cd57c2cc57cf733c57d830ad0c32cc5acf732c48c634c199a15acfaae0d718632c5a85c95ad88c2b3265466aea066a7e27255c3426351b2ea5ad3f2dc55c5accd16b16eba9666a8598669755acc302c45eb52334e93ac1865f82d5b51b12e4ca9d23521725acf70912fc2dd953547357516b16e39a6a8b5861aae5683adcd5d4cd3e41b116a8d8bb9474e5952d65d415f6a4658c33a42f5750c31753e4ad0c32c46907c82fdd1354c4b0648b0a2f617aba8910ca9626b4ba85697516b3545b99ab999e8f85e8c695a334c28b7826cad186b98618b961415a4099e0872b4e10e315a0e26c4569a1332b9843b0a5eaea0b70214b915ae288d5acf91621ae1171c5752f45ccb186683897a34246ad6619d20b5aea568334b71830cb5d45e86590a5f85bccb1f22f4e919919916b67dc532a1c52045b8679f239c7099932a2f5752b58b02b58d71419e65b3e316c1848c2fd6b32a569a15d46c419ac6b8a18b60d950b79a1162ca85f91f60c214384bd665752dc5acd498d05696eca82f4c3684e95cd5701c4b53dc30cc2b0617a748cd0598bd16a2c59708f986748ae1975bcbb96b2f6418b5858cb52f6362b586798f55d975d42ea6785bb0a30a1a130ce90d88b5615755ada30e299a33c7482c5990cf0e12546681a4b738ac799533c7095a15a5eb6231ebdaea05f97a2d4342385c55d5b16142e41f23845e8b96c5750b96342fc9173417a8b87b96e19abb866a4619ac78919575d463d6b20d731750bf2de2ea2dccb45c2f49f0c197e2345e9233343342f6668ad2d65f9f215734c919620cd32ce10ad0b555c4a8719622ae5ec4899a0b15d4bf1631755edad33d8b46d31)))))
(br 140
(br 159
(k 9 14 0xd48b995b2dc11567167334cf05f97f244b985aace7c87b8b3ab2334bd1591f20a73e4cd16e7586782acf717e7c87cad619eb38eb05384f9d6678ab17a66867833c7d1c25a8bb8654c51aea99d60f211a758e10b318b1742cce1244c699a2a6172244ab1773ac2442451756c2b631ac589f67d6b2fc62c62d8d0bf5ac1953047d2d4f70ab18d5acd68bbb2a625672dd6105ead611a16eb599e16b584584b70912f4cd16b1612d42dcb099e7b8c2977336ac84c8568a7362334e10a70b96c4b718108733cb50e116e75aea658ac8cf16b2fc2f5670b703e9326798d1592f43e4bf1fc6a4708c28e127c558c195917e59cb705b97e7c829ccd2b26785b82fcb70bf2ac5399a24660c7da46264af8ad59cbd09f095624b09c22ee6b4ac99ec685592316e17a33cbf0e117ec18956c49105b9a616e5f8ba99e2f2ac86b9590955d4e10870832be5f97a5aa3616a2ac2d4cb17e1c24f8689ce3042a64883057956462cf72f434c1565a9c21565e86babe1c2bb8cd8c48bd5ac2d57716b0c6ad666cb516b56c7b33d670a9af262c2d632cab18339c244cf1592f4ef02645a8bd68d790a997a7b9ae0f619e0a733cbd5ac34c678b32ad671af09b254b3ab6df83c8e10ad33c5e8558d707b33c35c9f0cb19e53813e5597e055b165f99e14e598598bd35c65b1a0bf26c558a717932d9f24429c7085393e14e6782144d956609d6668659672b22fc564bf97316f306c595b0d717eb385f92a17e0f66b88d9662fe384ab12309f2fc9b0a732cad99a4885f8478b332c5ccd72ce1ae31a5dcbf196c595b1fc18b32cb38c3ab6478538fa2b20f24d96735cb5060aea5642d4bf03792230460ca7334eb2dd11)
(br 155
(k 7 11 0x2f60608eb5d4176c38c3ab66696ea9830c305751952b6669672dc3ac3bd7b16ebeaee1561822ee6696ec78a985f8b339c2fc2fa4a8bd97e618c6ace2b627ccd48c17a9185d89f09f2fce717509f5f41bd5f30c3bcaf82ec759327386193e2f55930434617d5fdbb48ca998b1533e42a657d232a62fc4699acf82fd530bb2de73aea08d48c619732a6ac9d62fa69d5b2dd57)
(br 163
(k 9 18 0x1a60fb23e4b87da465b8ab9661612dcc507d9ce6085848f09716e8f8ef15b0912ae8f98213e2b6d79572cc47c878c15dc2be47d1b11b2fab0911614c30cb2f646c2ee71835a46ce8c518265826d2335c2dc61af22d67cafe2ee1572d6619f233d1f0c111b5dc67b2e1663322362dc30ccb6c42ae56af219e6098a21e57ab61b12f655cad11b6741668db1218355cb70ad977624568599c22dccb0489ae56c19e1bd7730e60cb34441de1bc55d1f30c30c21c5993e46835d1b2ae5b8bd97d2ee2faad99e32e5fcab305490e11122dc47c224b332c30c524b318a2bd5b0c52362acb58ad95e678234c32ae2ac999822365acbf8c390f56c698d73e5613346ec304bbafe17935c5fccb2d4bd85a86b8c11f25dd7f2f68d8998918c15fc5e57b17b46d9d17f2665ec5fc5fcb52f68d82dd7f32d851852eeb58bd8bdafe35c3ec30d7f0b535d1b17719e65a922fe3ec18232d7f1ae38cb5077b065fc3ed774cd613dc30c6786786b96a2de33d490bfab62acb595e37699ac215611e11eddb0a356136cdafe5ac66cb5aee16a30c4f8579661cecfab62d667a2206995aad8ad9661ce60aae16a1a6708e197a04f9323157f2be618ca8bc8af95b70c9133c2923f8cf06bcbc9863f8558b533c9909b06193e2b667aee6285aabe0af9863145993e19a10ebc8e32fa678678df97d614d7245b10bf93e13e698d755d1b0c10a9b0a312b097a15f304bf9861c230cb59661c21f64f89709f2ac5fc27c9730c2d661a1ebb8be96b1bb584cf32d130659bd2462f2c2b7605a8f632d79077af2bdb4630acb8918cdaee13330446b0ace8605a332e6755718319d0c155c674cb48c67cbdb0abf82be91af21ae5dc26470d9d177304c35fc2be5ab0a0dd9a3264bd95f5e4cf46d59)
(br 164
(br 136
(k 9 14 0x674c295b1631d60cd2fa5fab637ec29860952442346199a385890c31d62c6c295617d59c5fcc39735fcad8c6ace2b65fccd18d34656afa6182ccb7156c18be8bfaae4f86b82fd1b0bf68c6557b03bdc32ad8b59c2fcba8ca92a15e1865f8cf2fe66ab61ae31659caf58d8948c2c65f8d715e918b1b0a2ae7585f96756cc30dd95a56cbd8beae62fab78d795b59ccf091aae56c9f156cd83052330a08d614e10eb0b330a469560e2678678599631677d4cd06099a55833d671ae708d8b0ac48334bf1962f65ccb30cd1666b8ac8244d72d58527d5f0c30af07d2cc4c84696e688918b305fb06ad95a2e662cb185f8af96608d2ccd70d72dda3304e70e719e1862bc7786694e3e865846986304dd89d6742b63e96e0c35fc186568a715e3d8ad96eb3815e43cc31ce27c67b761861952b4cf19aad82fa61ab633862d231de1864f95f19e658c197d02fc9556d893162265658d55c19a7586699635ec58d7ab60cd26cad97e59cb72cd77)
(k 9 15 0xb18adafa2fe39d771a72b65fcb38bf9262febb9862ce6785f8f705f4cd1829995b0f90f91f4b50ca9a7182614c324456c489c215b5fceb60c60433c7d095314654c11223846685ccab0e1186ad8eb21c674675f52fa6558b5dcb7027466a46ba8b1ab20668c515a91aea7095f1632e61752744c88d0cd2b270aee57cb71232fa57ccf32c5f4ac95f0bb19e19e5f8b348c44c9197d17d59c14e3a92a09f1d40f23a966668be92323426c59ab2618dd88715f0bba26be857c93246c1875ab259859976738c182b6bb9663e46095f5f444c44c30cb35f45f58303e4c35f4bf39c2ccad98b3325ec8faea67d7d2ce6783355b0ce97eba85f96608717d30cbf59d232b417e57c2b691afa19d5645f85fa46bb98617b2e6ac8ac856a46ba99e658c595f1732fa376bf96748c6ec32d8b5dc19a19a5d8e297e7c92360c62c60c7192a2be62cc18af9832eeb999a10a27457cbb87187cb16c1959244bf3ac67c382c49a748c68c335a717367cd28479c2c18cc9bb1af67c69d755dd5b2dd570d1ab215717e19a4887096a7c96e02fd5b2fe4b85b97d30ad7859caba3e18d654b72fe17b724275815f4f90e1a3e55c4f982c198619e30c33d7d16e1263125586793e19e5b85b98317f564be986c287b8d4afa2fac185b85bb1a669f2af8335893360c69662dd8957c5f462d5f17556ccf05689b16e23ccd066abe598c51a67c8af97b19b05697e66d8d59c2b2c69675fc5d417edfaced182cccf17b1a3624bf56cc348d1b))
(k 6 10 0x5d5792d6ad99d0718bf0bc99aada221c6619111ce1865fab60bf5e465b16bab5e15b1825dd1165c122889592eac2844487b5e3bc2eed78889d65f8b70bf30561)))))
(br 190
(br 155
(k 9 13 0xf905dd592eab99a72f656d0b0bb96e19f2c45ed671d2858628bd1860bf5dc5998f2c656cb396e9d83a4b397f42c9d982b087c87c9ce04fa1657cf930c2cc628bf0bf5e437e21cc359d2305a9626ba161f24f84f97a0b31162ec619627387382349b17519f2c4ad30c2fe67cb119a5886191a162334bd26cd70739621ce468628f927cbf48cc1008d27d23304c306ba467c833ed496244c4eccdab2739322761765d8d32c434c2f4eb25c6081bcb12cc16ab997b30c3e45ccc30f925c684c127c2cc34cb1186ada167489d8b79364eceb1cb1b3684685a75cc30426ceb62c33460af66cd1f69c3359f5ccb3871af61a6c59f234e32add98b56d0b06cccfae6ac818666afedd835d7f35eba8bd9bb27634ead97e13b32a634ad2e62fd6748cb755c2e675859d336142465e96a2ce61448d731733acbbb3e2f62b25ed0b1b32f69188f99f2be2bed08bc96748c1d6bc9ceb98f29af2cecd82c50b1a13e58b55d39)
(br 157
(k 9 16 0x2b5b108795a2fd83055cd342ce90c18bf55cc10c096e69c43c15a879796ec2dcdd9791865f8569a66684d85a8d799743de532ac18668589a62d4e905a9d2c2a220b12eed48d497a16e2bc2dc5e97e1b51f16a4c319e2f4ad0cf0ad17e5eb0a9c8699d20ad2be5a85dd5f2fc0bd0b72eee78b12fddf0950e1302654ad0c08bf255b56ed2305e96e5ad854442be5a82ccc32fc2b5a31222d4c68b10569625e97e0e10ad2c5a93bc6b82ccef6ec5dd8548d1b07099e162ad821c6246196e18d684cf2fd2355d6705f8ab8bf31a598334bf0e367ccf029d5738433cb559c3345f8e956cd30e906796619e5f8599863342d46f4b10b169c709ae888ad85f8cd2cc1c2ad98b35cb743c17e619f6b085a8d318633433e1ae74a1eb081de43c668cf6ec59c634b334c6b8f62be16287862cbf48c48d5b0b11864bb4e15f69c5dcb3b766086686697e1a6748ad9ae0cd2fc678d762c6245896115ab38e32dd1102ce30daf48cbf1233bcb78cf0bf0bf59d5f46d49)
(br 163
(k 9 14 0x19a0eb2f470a7218365d5718546c3e4bb8b5b3e68cc1b3e31ec093e6bc7785988999e0f963c44ccf2d45ad9f2ae6982c58315a5ac5acb19960fb0d3604f93a50f0ab97944c6b8c79f673ac20cda727384ccfb0fb06196a7c8eb60c78d6b58491afe0ef3a41af44ccf1d22d65796a55c17f584c139c5fc39c66aae306568d795715aba98548c1865d45b85b98a2ea608cb0c53a57f1de7d823c598cd60c2f25685b98a33c5e45b99aab8628c29a67485e8b71d25d4cb43d5b0ad9a630c2ee6595b0cb1a6cbaea5fc44c2b57f048dbb30c6eccc8ddb3669cad56c0ad56c6597b43d970bd99e71aae0d7b76694d3ab62b67d9ab10f68c3ed835846bc0f930a2feb09865a8c2af67d8bd95633c2b415727d7f19edd98548c57c679a68da922c221e2aead8eb30c0ad57cad98632c55cd32d416e5ecb58cb43c3468d9a66785844d8b92dc588c185dd7f65c5ac3e583584604ad0b09d27583a5612eaad9862f21d637a5aac226c5697a7d816216a74856b2a619f62d6878d306990f44ccf6151f)
(br 164
(br 171
(k 9 14 0x588f915933c61832d8b17367c62d132b25a8694e2b5e6d43e460b5236ad0af61a53e42fda160c1c2bb85b9f2077aeebd9860ac9d65a8b30912ea35cc50ad96e658b39868585a99b085b7a5686f56710b59cad2d48716716e4a8cd97e1c259c244ad2c465c5dd7356466466491334cf43c56c5885682d55b2c50b15b0bcaee569c212e6184c8b108d314669f213e13e3c88d91a2ea59c6695a679a60eb0d72cc2449b2d41f4ac99e0952344e9861773145d48998633cad05a8b309b56c952dc1865985b895183314166628c32b55b04796e314eb0ad3e435ccf2c43142c5110b515a488b72fc5dc588c19132b4254628ad11a5f8bf913584c139c13609b2c4d766c0759869997e3365dccb6ec18a5f89b0cf9366bb0605f9864d8b11952b42f666daf19b5fc336d48bf8cdb5eccb76ba8604bf60d5b0b31ae32c33e5b95a15a2b2376619621bf30cf90f92dcbf05faf60ad2c59b33d670c31661772dccb05696659ccf0c11b52c42d4589830cf304cf8d616626ccd13a6b87c8888ad39c6785dd3317556cc32fc7047058333e5e49f5cd23)
(k 9 14 0x704c3074b4ac183a4c19a61d234cb52d51b1615fd8330c3a50b11109f1de2225fb069182fe69c70b06889cee182225d5bb48c8587db0611160ce75ec60cb0847b762dc664695835fc7d9d621616a33458a222465d4679961623145bc32cdd97f5dc3328598a35c6696e196cd9d2878b082d55b1112e6879965fd7730c18a87887aee56d0b0fb1772164b87d9665b8c10b51bb11132c32d6143ccf0b51bb6fc30d0f02b4cd1c2c484a8ad5fc678ab2fc2b4ef0ca95a598618ad32dbb0b7196b9a220699de30c5b95a5cc2d4664b119b048af6df9865fa369185b8859d2624bf8708d346c2e6bd97f0bf635233e5670b72162ee304e7056cc317342d7503844fa4642d755dccb05e4d730442c5dce72fe598ab0618e72cc1226b8ad304b50e72fc196bf8d78ccaeaad86bdbb1af1aebf832d0f69d730668b71625f8ad59d23445330cd18119a30abdb12306624c318918317f0489826697e38c62d8579431a3acc2b46ac832d7f3842fc334e31855fc62da318b5ec5657369d1118b34a684c182ddaf34e2fdc318b0bf1826146a4f970d7f1833165cd8d18b35261589071b12614d48679af7157b46d5f))
(k 6 9 0x75874874a3e60c60cac97e0bd9ceb087397e1ceb9a26ab8cd9bf7142fcbd162cf858b36da867dbf336c2a4630a336cf97b33c48c67ccd9bb61469aee2d619ed08f9058b520b16a45c99b2fd2355d67)))))
(br 90
(br 155
(k 9 15 0x4eb0ad09a91722ee6a4d08fa1c25e813635c34d1f2dc62c71b1ea98a98d7b0a18f33ea98b7734d4a46c08c78b9b025dc3ed855642b21f4cd99548d4902b4f72ce5d52305f96e9f848cf763c2be42d850cfb0a5d4caa466342f45cd810e15d5b55657f03426aaea30c6f07b2f22ecaf97132a63c12e3029f9aa2a65eaea2fe54cc32dc304628991aa0c542d7f0bd2fe619a7564e906554915639c2dcc35dcc785e85b9853542f45b982061a3e5b86b8b73543e4619d23158154c2dc6aa76b084ec58b6218a38c992c2186568c7a260bf15a9dace1ce63c709733465ecca8e148cad8605714c4b75d42dc2dcf90971221d6654b730c1a67cb1e2f4e90d71860e313613662a1625c2fe6ec4cb2a6342e6bab029196eac88585f9671815d523089966246b3b1e2ce5b83025fc58b6a2fec6a46ac82fc58a464b816ed285bb2a63ce922659cf90b896ead9aa2a62b27393b06b8de136ac8970b129c35c9f42c11e27c8fb4261815b2c59f03e936ba96704fae6aca162164b96e11e2fc4f85f8d609535c564c30912fc2fd671bc5645e81acb7ab227cc317e4d85d59b30263cb148cc155c30a04c874b9ad48ca2a85b8e92b23e8e12f439c35c23d232c46547d0752e431e899673841ae2fc34ce96a423ce12ce5b8bf865da55d4315a116710b2dc608bd6155913539)
(br 175
(k 9 18 0xb58684d498d5adb5074aee5e46a58d6c46a4b58d496ec486085f8e3685c54ec2eef89a362ce19876846ad8118d704634c0b52236bc86591b1a35ac5b91138ac48d08d4b12baa7e06358546c684bc874b0a38cb705eb0ab5a761831b168cbbb4217a5658d05cd6b6d58118362423c4ecb7173336624cb0bf46d79046c912fc70b0a9fbea18d4ec6a58930a99859d81060559306342cfae62e6719af0c1b422dd8b55c0588952dc3acd0aae6b862c2557335d9f0cb3a4910795892456716738418d55da32e6aca220f76a42c47187cace31233662d8318338ac68c1b425f8e92443dc6256716670866d672e634ec2ab28da92048c88838dcd1ae588e292ac4871b1a22246d852445cc56858b0a7086a87d3020d12b46a9c27b813a2dc8d38af29a53a43cac481a2d1a46e29a959c386d19a902fd23714d4985635595257f0e90c322218665aea13e33d1b1a12221a1604888d523c444cb0d4b5e312c28d8b4219e6bc26cc10c319b33c6a8489c2c2b8a8da925ac35218268c2cd8b684684c684f97662d770e12ee27c604b13ac51cf9525570eb5fc34471888b0a9995344c18f6bd7934268c3548d8e90d3ad65ecbab02c28c198b0bfb02302c29d235238a6957f1a9614d518d1a761460cb3b4238ad4a36a49530b94e51f)
(br 135
(k 8 14 0xab83a5791815ad1f0c185b9d212e6185d58116e6a9f63ac1d2b19962226056b58411e22438cbd5d412a18a604b1584b72d615a0fa30256aea35e60cb755c2ea5988f44407b1f24784a98521c4f83d96e6987c98a748cd8b09aa65ab634e5dc28eca9a75d451cfaaee66c51cd2b2a15ac4aea19eb395955c2ee91861a8e564cb0b72b22165e577056cb191a244d351ce90ad8e92443a54718966c33c70848a46b38624e91895d458b2a18b55c5d4ca8bf56c5d4b30c319533d670b399e08d3a4b732d771871bb2fecd8cdb2e0b1136ca9775cc162b998d11ad28bf9a561559445490ad97e2b66b8e30628719d22222dd7956c8fa8ea9835d110bf1812c42222dc26c5b9ae3d9d2222352748749aeb58bc85f8d2af235d8355d5b0b12ae15b18d2fd9f0d717ec196e17e4446ab4a1a51626987d8bf354354d70d72dce95853b)
(br 145
(br 152
(k 7 9 0x2b62fc3045fc5fb0654d1b15ead86bafe32ab38bfaee18f35d531672fe16e39d832ee316a997e888b39531955d42dc11a888bd54c5d4c32fccb05cc5ccc117333c66cb997eac8b9856afe2ce6ec314cfae618abf8ad2fd8352557)
(k 9 15 0x564c48795892b25dda919f61434455c2c5112365f8634d508917e31a59a222b42225fb02da8d717eab86b85fa725b96b0bf46c6d4d51952b455d810892f5a90b72365ad854ec0ad3853908f17e8d82c43d9ae5b8859963e26a86a85ccb732c31a6599e0f7634589ae1225f9854445ccc28da9855acc497f2eac08794565b52245644897e162c297a9f88588596e30c2fe6193619530d7709b1951955d427d773ec5d411ec19225f8695851855fd590e10274d70912fd855fcb10ca99b5fd6707b95a2c46c5851815d58935416335d8b19619560c689c23166b9ee30a5886b985564654ac97e17e65afe17e384ca85f97f565731791b56842b5890f71a633c5ccd765418b2dccaaee6585646f32a196bb97e16636a564ca9a22b4b98ac97ec685f962b3a222c61632fd831835d4bd81667b8c29aea38344d735232a66c9f56435d831592fd7f1835cc12a708b11832dc0b1344d75fc3e468c2b4acb1a3dcc31aa122624b12fd6746c306ba8588624b10695cd2c58335c0d7166c198d19f5e4634cab764897e32a3065e4c68c52fcd4ab2bf85fc9f0eb1594cc5d97e33d730344d75fc66c6fd1b1960de6a8b70913067c8b12fc31acd97b2e667aceaba922920304b71f2cf91e5bc9b032caf6bd7704f94968c3ed770c30ba4d92a35e1112bc2925b93e1c29c888a764ab060cf524614591a34ec2cc65aeeb386a8c30ab93b1e45cb022ee2f2888628c0af2ab81745689559c3e5830c346c55cbf9aa2ce2f2abaee1955dc4da22a4953244bf0ab8d567c5e86b85b8d50355cd67d4726c35c2bc9b4ed810950b719e0f66ba7211e8d8c28d1354e10615832ce2fea388926630a9d9ae3140a3afe4f93b35c578524c28bf98967cd7186479364885244442e96e34a608d50d516e9d9224e4bf2c55b))
(k 9 18 0x26259d1105ba362de88b062223065ba725ac63ca4ab223e2dc30c30cbf5244e47c93127c67aae11b13e0b746cbf1a14453123e2b267aa61aa15356cb71611d265865a721312dc74898aea59d111610871f2a98b3aee33c54c14e988c5ace0e7b164897e47c17cd760c316c1aee5b98f46c16e539670b70a7166b399e2ce5d8cfab6b5a7e04c55b44435c88ab2a480bf3044cb06352445591312b4684d55255709b18f3142ae89af21d66b8d49792c46a5591662fd390bf0c190b2b6a49ae5b81362fcb716688a7e11135cad8ad97e2622c24e55b1592229fafe11351c4455b161147116306ada22a4854d612b69c91e0eb0eb4fcd726216135c5848f1361362fcb156cb761ce70236c198666cb397752432ac183545f97e7cb5e5bc1f25face8db0618356da72eea4823e58d1b2fec1a625b870ad60b75244e56756432c9ca660e93e42364f88f226c38cdb0a30ebf8cf846d9b5bc66d7f52427c66d7f56c1d2186609f22f46aa3e09f1f1346b78ba91363d610b1099a26b0afe05b9c2b083046aa26489596145fc5e85e982bc8608f913e2c432c6aaea1c2bf86256f2feb0a92186186ba8b10489625d4b703e9867c8bd47da551c34c708698ba9c2a385acc28b59f24f9aa2ac5ac12651cc783dd4758da507cb4ab5ac266c2043dcadad6b985d51b0d33a45cccb4c5170c139cb3a7e4ecfb)))))
(br 210
(br 70
(k 9 18 0x3ec2447599f276b585887da26335471a60cb51c35c2fca39aa32d6b0e90e955cb743c55c67416e48b9aab9366a46899a276588ab97e19a2dd330ca97e33ac1a729189f85ac5ace917e9f9330d089144c99a8e4ecfb0539c216332c758cead66682bccd56c2b666889ad64884491325456cb106a891334244e90d72dc19e5b85b9aa19a8897e9da1eb08b598316b31e0b75dcb59a639d611d618f05fa46adb3e60c5ad130cf565395cc1867d8618b716216e0b719ab0ad630a584d543d472be15b1965ed472beab85acfb4fd1f0d31f6988af87d90f2dc316564bf0dd96e32eaca1e182738d095f5cc16eb9b061595cc35c2fd5b60d2355c2ae564bf0bf62cc28ac8b715916e69ae60988f91c6c1af62bec69f63622beb998315f0c197ed786699e3bd7b1590bf60d5748d1b0e70916c4c483350f2623045f9230bf22638d5f5ec1de2fd2318b57d8306bc9f97e6155f21eb7830a335b157c246af8acb0ad3848c709222de99891aae17e3bda760d7344422673866b426545bc67d8951d610c1b6609160d111850c12dc6151157c12a11e67462dbb12a66b120d56bc609993dc35c8d8d1189334608668674bf1f633a614d72442459f1954ccd506b88f2c446c674d52fc56cb70b12b65985fb76abb069181365ecf70912c4354688ef1ae1a2658cf8ddaae3369997b26ccd48c2f67b9cea3afea48d89491d21735dcc782fcb71770b763ccd0cd304342bb8d0af674a76b0830426c4f8b10c12fd2367c63d130c11315cd590c798b15f5ccbfb3e31e5cd592f65b863cb110b27c166b889f2f69d85eda130c30cb9ab217b2e68596e74aae1735640f6cf83d8ddab22dceb19d1d299aee21655c3dd235fc6a57b4e537)
(br 50
(br 94
(k 7 11 0xfb04c93944c9f8c15e421e2e5472b24fc9cb0a075a7e51cfb0fb2fc3ecd35842465883f8eb4fcacae614743c51c6093b3ec43c7da8ed89330e94ec9c9721820b1276d89721b12e53948c0d73a56b2721572c4baa464fda90af51c659172662dd0f17e1166999aad8ba82dd3b58417e5b826cc148d571852ae3a55905faee0bf5dd231a957c615594e537)
(br 102
(k 8 14 0x19e3ac27c27c8f9aa608891f2a485ba6eaf97e1f244c8f8888ac8c196ea4ae61220b73e5574dcd314717b18a6245faea1aac1ab6a489d9ae0c4af660d49276c583141aa5fb06a49335cc09b1962ac13ec186a9bb624bf23c3e58b18aa4afe306988a4835c9f0d52fc5ccbd98d1715fcb755d3748c5dc1968fa8e2f231e9baae1232dc658a38af3555b2664c40b73ac354f919eb085b8d556d3b07cb2a2ea65833cb717548d890b724630c67931162888e95250f)
(k 9 16 0x1f6538ab9362ac2b22dcc11a92b26a9221863e45b9f239c57c9314716e4b8ab17527687937246564d52e41863e4e93140f226e1ee564971232bcd52e426e5c9d20ab1ce354b94e44dc1249b95e25c3c9320bb12e4c8af1562ae4d8eb3046903c98a3442acc112310f33c55c9c9ce4c8629f21a91d2ad85ba6e0fb21eba8a3a263a561137564d521407da8e619233041823bc9933c43c91848cc1564cb09b0f7344b714716e0f230523157564d502dce9654264ba873982ac961315490e916132c52451cfb2762469b80de4493e244e712313b2fccf0349221223a8eb2acc10751821311a47903485ad591d4c11d24883a9025b84e47504b8fb1ce12335c8f89c9f65b8ea6092a08f92a1a4305592dc558ab8558254c12dc7510248830c750b72acb93441e419e6081d42897e5b9220f21ce9c90213e30d1310b09730ce931432aa49311ad22206796e48b2a2e5610850eb24447c9726e48c48d3108926288aae15f0d748d570891e424848c7da924ed7b46c2bc314fb17e16e43c9719534c3ec524970fb4c44482dd174fc913a40c54ccaf07d98a5b8578972fc2bcd10b734d390fb2d648c1bc1c6489f6bd84ec911230913ed491614dcc30911c626c39c1369ba4661aae14948c9b8449ce16e7d9d66096226834848cc28d26186b8c31a62b256d232647c869847857c932fc55af60bf2ae17ea4986918524b16351b0489a60b5922588bb1727c9d2147147524c30c348ccb055cb1061a922926a4588f2ba8996544c409b52575132ab848b1232c750588ab9f2ca9d20b1655610618c29725647515b26e585954e4b7161068b2aa49314449d)))
(br 60
(br 102
(k 7 11 0xc119e1666a93f1f2a485ba6eaf97e2220b760d490a4a2207cb06a48d0b164ed5757c31663c584912dd3734c0b726c5fc55cbfb526aa6e060a76e08ccb3a33ed4ab62b662cab98330e1661aa3bc9b5ec32a4d8ca8892ccc19a95fd4917f354bd8ddaaec18a4a764fc56d331834c417b5d5572fe9b97e0b11862dc705951aaab93f26230646cd897f19504d8b33558355c3544f8c3445495cd23)
(k 9 16 0x5b8558349592dc851963a5950690c319e39c7c93755cc11222ea09b30c26cb7196a485645bae62269c9ce182b08b084da465585655709c96139c7c98a2b22b24e52330d3726439c0ee5b9c25c85b859838ce92dc5dd594dc39c8f94957c4dcb095627e16e4a8ac947292bd9330971562dc91091304fb0bf8d492a1735d41aeb9aaeaca921a95d416eb9ab29ba466a844cb08bf3542dc6a9d22c2b58b0891a924c5110ea5c8ab17e17e1ecd50918f66585f8c34441865f9612e62e61ae298b089cae67d8f65b8658b729c32c5f9373a4352524292bfb3a6a8a393f276b08858d53a434c7385fa4688922cf81f62dd391ce2fd5b04c98a30a60c7d91f17e4ab2a6a430a59ab26aa924c49d89ca6ebd8a48bb85bab61227c9315cc524b095b39c262bf812a5b8c552498ae691856ce715f52406f3554948c7c9312765f83e4bf1aa2b23826aa463a41f285885ab617e5d46ed5948cb74dd570d49aa4445b82dc658d556cb98306bf97530a6a91105bab265a929195f0ad8c1975524d51d2246659f618a2fc2b22b2c78bf2cc5cc5f99d1a16152335417642d571852b26a9612dc74a6e9993a1861ec0f65b8b92745f8e903a85b9865c8bf2542ac2fcb707b2468d8919963a4c50458c32c430c30d610930619f648d6b2c42c455a226087d8738fb58438d111492225f888ab25b844d4732c26e5b9d248856c23661a9238d830c10c348c7b26218633c5b87d8e756c8f8e351c488889614ec4e5370fb18674af60b75dc6793111f17e09f3054957c222b982c45b9395cc9d98273874873837962608858ac9ce2166196e9b82c42dd7556c4e46197e33eb985f97317f0b735c5d4c52c426c67c5e5590b760cd70b10d226cbf305490c316e0b722c6197e0bf314b14dd2355c2dc24611e618fb2dcb10d70c32dcb90c30ab84d9ae9196e5f848cb932c2462fc4dd392dcb08cb0bf3a4c54cc4d))
(k 9 15 0xb091b1963a42fc69a72172688898bf0b90bf3ac1ce899223a8918bf0eb39c953044dcac8e126213145c91070aae2c22fc9108f4e48d8918584912ae598e3304750bf215374e48f9312c25b8918d346c584910d33a42464884b9866092a58870845cb117e17e619d222e1621d25baae4887499610a1fc55cbf46c2e4759371226086b4588ca9d2488c1584c509191e13130c5589234c2fc244ab09115948c44d0f384cb053039cc32cc62ac232c122a493109134c1d4b9081161244c52fcb71610892e63445fa924c5110491850d1254254b33844884a84908f30a4dcce84586b4ec2ac8ba7e47c912fcd51591231c2a3860cac96e3441221224f8cb2dcbf55c122a489d949674d50564d15249884897e88b3223e2b6c18618b92fc899590c582fd2323c8fb3e3f8af858a464dd7b05f95916e9b844ce717eada669c93a1a21f2608478e906f304166b99612dcc30c30ab8e91c64b96e6a89b85c8d10eb304870c32b6186598385733bc950c13dd230b315b23c5fc1235ccb3226ab9822ae3dc305135844dc598f7195584b70ef0f74dc254b32266a9ce18634433219eb0aea4a85854730633aba9aa0b0a928999616e74a1e3e843c1829197e51d5b27e47c16e7484085fd232b65b8c155d37074a6e4453104ec3a8ce1664ea1e09d96e196a3a1e24855982b081823a46aaae9b8624bf352ad89d8c78b74dc3149b97e27616e9b8c534d6109dac25cc2465f8d356c304748b09aa9bb3a2ae3a531244cd))))
(br 70
(br 240
(br 218
(k 8 14 0x8d8aca724fd6723e1660d0926598b72b28d8ab89144549044a92342488c585baeeab8ac835474aae445a131a1611676c4684e9244245110b3922b5a7e19e9cae66989c8898c115f4443162dd112b2b9a925fc988898d793f5cd6139c2d647c31e74ac256412255ace9f88fa8e4cc9d82f66355f46d493ec17b60c5ed110d8a3669d735249c96b18355c5ec17ea985fad6988ddae605fa66a4b06c597f0cb1a29f8b146c889310d7b1a362ce85eb0216b6c4635bb4ec7f18b0d11593368db1aa485987793b05e9665fa363761669da225fd7b0684b35ed3909d96627656867a9227258aae13b2fcdd86aad65fcab8304c7b42675394cd6748c0cdace376c58d399d376bd8dd9595cd4944430ea3ac233ab58a495930659d572a61831a716ebb97b5845dd8b4ed0f)
(k 9 19 0x2ce2d6ad85ad5b19d0cbaee63c69cceb061f656d81585470b5b120b73a42dd83066a223165bb5ab0a764c50f0335336246b4bda8e0d1244c49a930211b5ecc6a7622299ace0d717eb395955c16e6a53f5fc664bda629182ee888c0a7e27e6089db52b3abe1d214732c51ce91892ce8895943c09160cc09b13326351b19609134466895624122c48c4aae608ce848b1288a463060cd674d88674bf3e4334334896251b19d312658344894442fce91a90c5874966c49221a96257b3055f5241ad444a398b604b9854d7363460587033457c6a9a291922b3848ccd5cc1672458d6053f0b9a7eb085cd3f21ead95708799a18b2b4689223125ad330cd17ec68244bf55d231f6b385ad0f3a4b0a760cb1d22dd772fe18743d6151c59c689734e59d048c6853f33456d47272cebb215924463439d832b2b9816e8d8e92b21c23351163446c748888c58b346c5cda72fcbf922342306ce8c09d25655757c0ce90e4898d12a133254b33542b259933304fb0bb8ccafe3e8669a20d13359d13304d244bf1115cc5fccc86ab1a4a8bf981312634ad0674bf0bf2b58312a2e6acaae9181c288ace5647485dc675230b7166ada2266a1ea48bb827ec196e684acae61ce0cb0913358d342a48878b9a7ece8c6ab2888684376ce8674cd635115cc0cd635730bf62d2354c21e60c9199d524acafe0ad34c2dd9d21e2ce91aae0bf23eb9997056b1a3ed3f5ad317d42fe28ecd8bd90b1396a487b0e17b6a52356c23e1a9684c7a265653927eb989f9570fb13f17373c63d572f69190f67499ace30644c2d6b3a7e4cc63c60c74a8e4cd0f13f276306a39f628e28e7593961d610ac92313f342b9a362e6ab8e94c595))
(br 194
(k 8 14 0x6ba220b74dcc3ac219633a66d1b2663362223558715f6c54726e8988f94915f11b44c4fd1f354b08899494444452360c1d2336a4a1e11b52434e46c65a9274abe4fc1aea3888a92919377945dc57cb99d21d20bf2dc61ce95dd611232be63ca3afe2225fc684a3a928989f93b0dfa1e32d135ac31a31abfa922fecf9373dd8103a4bf889ad687851d133ad8115b23ec4b7a10f56c1ae2cd236347d9ee44c4449121ea487ba6e0f230e30e7c90f44d6119f1d6589c218310f5dd11033e69ae62e63dd2344474aa65ad31)
(br 218
(k 7 12 0xb5a22304bf48c74b1630e4453f2ae1f6bf86a49fa3eb9874875ae22fe16ec097118105b982b9b4233e91aae30e63d394dc1ce9f9330245a12fe6351113b6050f1471815ccfb0bf1d251c21ea3b0235ea993961c63cc68bb98f35ac085eb429bac22be43c60cbbae62e64c58d1731836351b187584342af8e898358581048d835cc2e67491312360d7755d49)
(k 9 17 0x46ce92445dd110b7336aba9262cbf82dd831110b719a16e74aa69882365b92219a88a7e0e92449884fd313356b2721112ae34246c46cb760c32ce9524c5abe698a48ab961684266b994944456d4715b2e65b85cc608b14453139c68c1815acbbb3e1aa46c67d570bf444cd11b2aec1ab613331a7b84d8478ef1ae183664b30b3675493345242446696662c524d72c43064886ed4955c166a4a661229f97ebf8302d8a9255c9998d33235cab844966a48d0a223626099d3349cae60bbae6222c597e236122888c13342ee66a92054dbb5ccbb983335571572c53148c5fc302336b9b620b757d8d17709160d7f0910c11d27cb12a48bf9a128e48d3f03ad4761c9f8b758456c1d27ca7eb58a4a664ec33abf9734e4fb0bb97e3a42226757722621674a921770cd55cb5ab644c5ad1f05898160c674c08b161d6114930274a8e0668b31812fd111bb55d5b1d21aa34e5b8cfa2216e74ac29d8376ce99a98a1e18113ebb97109f2e2ab81d2bb8a9b5ac0ac24e44e460466aae9181aa30ce90d52fc91aae33e584b7272d0a6e2b65245251b05883351151c658888cb5ac5bab61c233c67cc4a8e181444605476f451d335842dcc08ab8e915b445770b72b6bfa9227651c2dd5b2927c93143c2222c2c191343ce7060d1b2fe1822dce91772fe88a92af80cb4457708d912332608b105dd5767cbf0c6a362ee625993dc6243e5b10cd3043059960d7f524c581113064db326c467d8935212243c35d57604b1088922624624092d8996448ab8c4a926099a3024ec122bfa9233e306ddaae5fab691867cc79712dcbf8a9b1a226226c08b78afafe5c4c119f0cd63cb896eab8c088585c53b5858f0c5a16bf8bf89f30ce94dde5))))
(k 9 18 0x32c348cd17254c9f9390f93364e43541aa569f29f9492767d8384b1172222568b996e314e70d501ecbb1666a8c519a3a4bfb1e17e3a44c5752dd3705baa65dcb58888ba96b3ed9b14957c69c27eba8e91774e58f0e927217731eba9aa5b97f4dd9f05dcd528e8998b2fe1835251f0d51963a49f84385b91152421d6b05696e354749111835ad3f34d730ada8e0c1174d516ea4abe2beb593104f9d23853f2767d85b832d534c46ec2dc88b0616e444b0aee9f8b08b763c6ecc1ad622622660c2fc8fa36186bfa92af8bb86a8e915a2dd470e94fc9d9f6e18708a49aa6c460d6139c4fca391105fa225b97f0e927651ca49f617f2d69f8334a49a68887156b0bba223ecb71ce98ae62221855257357d9f0d510b0de3a4684379aa10e684c28609aa5bac29b92215a2c45b8cb13e22217e5b827cb71f24c4335a160d490bba269c82e69ca3e17e2ee1a6d0b060d760d9b5255f089a9204f8b74c5111134e57339c5ccaf9710b7226d087382dda142d8f4dd5708893906f4dc4dcad8bf2dce717728e7d89babe9984455b1f21572b62eac28a9b425c4b70559aa1f255cb763d372620658b9aaebb96e2ee88888b36a4856c2cccd15b2fcc2a22292748888bb8dd9a76bd8f30a31e4443db06222d0860d5b1a71835dcc78d3b165985f99e306c296eb096b4ec186b5889af22ae1f233656aea2c5490cd0cf0d319eab95a2cc2545c89f19e166668c29620895d4ad3542ccb59572ea5b8cb56c2e4444c30550fb69cb718f3026a8cf0553343bce107c9a6334678678c316e2ac7c8b335587061d5b2dc7498a32d6151d0f)))))))))
(br 170
(br 102
(br 121
(br 104
(k 9 15 0x31e166624b70eb16630e58cb75842cc2e9892942dc22db30d71eec798213a06598e2e94a2d213a1fc2749304e8ba6298e04e98e2e94a598c108b0b290e504a918a1892c23f91a0b3136b783a84388b1951f3044a8c683490b5d423c3f90b06547c5d11f30430485a665296e55815726c498ea654b2ad22c246823c8f96e1530c74bd7511620ccb085aea234d7085624a50a508d22ceb11f26e08312646d2f31c10e2a91b1bc141174f71962147f06c4c78ba574b491a6b8c48ba91b4bc6256523cb32d41165dc22c47d7728c23e8597726cb71863ac0d24281a48522461846c476248f1a4850c5204504b524c10a4993a5981022d4a08ba598952ac24c28c4a96e2acc109b8c31827b81fd3706950c1a43f8de21421469112bf9662ca47826d371575251f11f304b711f18223ea988f11b18208b304b719b5d459589166349ae08f5d4c7294f108f96e0de2d42168f96e26c2a6a196b27651c8f5a42863781749b1ae24c2541dcab2dd1f04589b2340de9093a152439de609a626e1bc11a5985dc62d653569b8cb17f51c32c59a82b796e1412ac4dd6331c0ae24c305490b351c8d35c1c25fc2ac5b8ea0a934c558b1afe348a5624b7ae251cc799d2fe04eafe6b8bb196cd96727626ebf94928e4cd890d428eb6899996266b39370c68c2146cc96962485147312b091a1ab6c431a9bace58cb59890b74ed650b083dc4967d5d17b189214ceb32a091e0b091e21c8d0439a65c8638549a64984982a4cb2349d021cc1234a51410c1234a33bd23)
(br 185
(br 160
(k 9 16 0x678b35c451c75b2a069131205ad6240ecb2a42b82ce8c4afa12309b4c465054b5a448788d320470a6212a35e47d312842cc8924633c33ceb6240918aa408c59522eb3a19e19d3bcb319f3ac851b118e19eab99f0bda4664d9d3559936255cb0ade0929791f1de0599928b88faa6bb846d2f2eec987782dc8d1a16b4beb1210ace8468815846b4b099267835e4bd7d0e69422cc6b91a2485d09b166428979af3a53108fb0e1ae3328f9872a4eb03a4d767c58c5999e1522cd6f1de9184bc5dcc92d65985099e1de3dc6bdbb33e919aac68a396b1476b4166978d719f27c68ccc99b2fa5ecd6a3e9884f85b8c935c658c69b11de1896b4658beaceea82a8ef12a355992cc3bc1a68fa6254b420810a9324a3b5a0b53257d0c9142bd8cc9aa6781926b9520a90a966c9f47ceb06a8beade598b799635c4f99f0b58eb35ccf0c5ace5ec5ed9f3bd235d459c2ea658d75bc342ba8b517b59c1d72d47bb4272c684caa46b789f2cc19635d2367c2ee55c2bc6b96a59da1055c8534cbaa6214275a3e16f48cef047c850b3354a11233bc0f25a848c5aac24087b9426b8ba97b08d584b933d5d)
(k 8 14 0x63c1ae6356b1868f8b595d33c65c7b8bb1176accbb6631abb85daae16a5dc8b996bf855cc13263ad6f0c33bc0c6ac6bf8af5dcb786097724677aba044a46574d52ee2f20f654cc48ba9aa5a95735c418ef33d4903259762c558d0ade3dc2d4bb2cc67852996a48ef4bc3ac0af354354d748435434d6947c1aa34d2132c61d752d461c908b52eab585596b060ade6b8b498f2f61aa35d6f2fe65a2e23e3acbd82dc3f96a2accb13619277986a38cc84fa425d40c954d691d6196908b48c11d633d791ad16b4858722c0856b4b0aca0d35dcc793e19ea98cd9535d4634d69aa2c616f2bc655631ad61cb30d51a6b4a425a857858c1fd7f0f74bcb31af0b361c16a59b1e5785993ed087b89f0f72bc2ac7f5dc3dc2bc2ccf76bc4f84d8cb4bc26c6b8cb67d6945d43))
(br 203
(br 176
(k 8 14 0x51cb48eb19e4bc830204cf20d431431d2c38ab0ab4cc0fe20d1f30e2241526b99e2ad410c316a1d655a6e2ba236d08779435d49988f828d412ca6b8342aea82598608a396677b0e0af25ec38ef26c286748f711f31e2a6a39ae286638458a196a504cf067a824ccef20c31d370af2acc908f94333c27cc10c313e2bd2108f99e27cb50c31ad50c5a96b5a4d31a32765aca381de4f98d74428ebf97b1756bc19677aded687798d625331ad2f617b09b3245c8b396628cef16f2ae5ec9f0d733d7550523)
(br 59
(k 7 13 0x3544f92f2cc4c4af05d1c2354ab0c717216747cb315e2982989f1de31d770ef13e192578cb26e2ad3319b0b315e6486482bcc92cd870b33c42cd370599aa4c45aceb2ac7d11f0d33bc629e20ae6488f88f34c51caf0a315edf9ae32c0aedf81aac395ea392f2cc9b8a1956458c38699de26cb38cb0ef4dc23613e4daa61a6b18bb8ba8c14c56b28e8f98613e2ac5ac50cab2bc46cb196b156598cb0af17716b5a54334d17)
(k 9 16 0x4f9a631c1aab58479ee31c20caf0fe2765049199e4dc5049f2cc16b45c3f89f2cc3acc719e11e69a8628e42c46ca39863ac2ea5a8d322c30ea3ad626227cbb8a396b16b28e6a99ea0a3e18e14334c9f0832eea086388f1a65a8a082353323c5bc655572824f9490b52425a43fa8e9185a8a39a6579961651f4a199508b51c61cd78c398d4c467867a46123254b89aa1922463a8d55d5410478b593e91a660a948cb789193e0c127cd30fe116126698a52bd170d50cf1aaca8528d56bc6bc655213a43246a8a55d419ec4852aea2e2524d551cb535c5bc2ac91afe50c4cca38dda8657861c418ab2bd2f23e0ab2bc7f0cb24643830cd516f23e4388f0d52bc10e479a67b84ecb32b22ac2d2a195934c266ac9aa08934c26269a3e2ba598a08d332c5d1412d24c45990230e20ca50ab996918304919a69b93e0af5748b8304af4cc15e8b9a607f13e59a8210628e1a63dad21aa4485785b2cc7596a16a4ec27d572c6919ae17b3244dc9d92322c4dc324bda622de5d52315ea082fe5bcbd98291a661a6619de4d85a4cb0459aa2eab496a2ac304b488f156091b1e479a6196619ee0c33dc7f1492824dc5dc8f92311f4c4d30609a6a1855c3556b48c304ab12350450cd332c9f13328623e32c11750cd35a48911f64c47c6594a10647cc10a08479a68fa625784182846bcab96aa48d316b116a38758d350c5ac5c8a396a41850a828f99e11602e49f0439166084f9529994732d2315e09f15267a822d66193716b186699de1825743058734626c658a9906a385a59b067b7ac3a8634c8b0a1b12286ba8c145c30e34d6b22e98811c4495e27c41a6609f33c27c67952041a669895ea0850c7b0c9147174c48a39aa6784854713e4cc5d46a98918951d6914333ca51753acb519904f93b5fc2eab8ad69985d56b45c4ec4ec9f19e5a89997551c664b18518b513e2a5755052335c65)))
(br 176
(k 9 14 0x2fa0c15f4950e11a6d68d68be9d6558558d31632ee64c758cf504a9054864d416b4b31d605d47cb397d1aa6796a046a6e324950951a6102254b533c34cc915630e9b8c5a8216a325752ae7595204925412aa0952282c384091f504951524ecb51561ad64d372cd8d04a96ab59ae9985998635a6b9025784a96a18615e998b526cc90619472664a8812ac1865ac9999235a5a8ab2a423e618b534d6902aafa2d46a89b9864cd7116b1561de9d9330d70ef23e59c47cab2cc47ceb50433cd30598ab3243dc65ad64cc9d8369a66085bc282c599e6b9670c39af50463d5347cb509d9533ac609774dd5d16916f2ee1764fb4632a2ce1aed1b1a9d8d1a8e5ac2eec793763c6356f196d18ef31659c356a381aed58cb51d8931a55d7f02f667ace62daf0af59cdd9ae2ce598b3b162ee9bb1e2f631ab39de9daba2ce19e62c35c57abad7862d7517559cef0c8a6e62c5ed675bc58cab89b86b58b32d6f635410658b70cb27c32c9b5fc72c2e2c595d32d6f0cb15eb3811ad68a38aead66a86cd5d6257f35c13a18b6bc870c59366495e28235ac69892a4234a303dafe4f9de99a461a348ca98c796b156a18c30b497750c224679a60bb8f62346aa865796a0cf2d52f0d31232eeae96330e16abc8759869b813731c54cd73ac2fe5b982182778654c12bcc916a196286759562fe3bc0f6234ef2bc56459d6b355234cd21)
(br 221
(k 9 17 0x6f51c5ed2306aa46b1891a762c628e57499a46658b1865a8e5582ad632762623ac20ca532c276bf93348c69b162de0ab45c99982156bb85aad2182698eb50c17634c9f0ae9d629460ade3dd370c316609f204ae9a617b5746198217b5dd4105aaee75a3e1751435a4b2b0e05a5ad2d53b2ba2ba9181aaa38de1aa4ed234cc9bafe31616a14a3057963d5317d075afa2ba60a6659464d8f05ab1ea19530ae9d6a084cca98de1d63048351d6f16f35e26e4c51f246276bfac66b8b18a0ade1161166b8b713ebf85b8a116a16e2d57f23c33c75a861492d451d991470eb5ad4147c35c2bd430a99ae16a65a661ae2d467ace1674cd6b0c906319215c3a8812d459d6b22c27c5786b99ea090616614946c8b96a0fe33c33d1f30c2de8f8d72cea093316f2fe1aeb385dcbaa828f8638d750d9b16720c12f2cc619ee1668f85051f33c4f85a8a50b52346489f35d8716c59cb714345cb318214745c6093335c332598c133c2846b8b331c22c8b95e2ce6185ec8b96b2cc54c998418b35acd70eb2d26bd430cc9475ad1f32406bcb35eccf47c33cd72ce2ce2ea58cb39ae988549d6a08ba8d50b193b6bcbd8baa8e598294851ae354cf0ba8f27596a37847ca985251f5dc9d96763445d430af23e33cb51435ac30450d7748450c47cb55a4d3058d412761ae99b1618d4ec2f6a398d45c1aabaa662da6656b5fc362c69490cb45cb585d4c78c695e65a6619d35abaa82b3a4613328c3a426d4116f2824596e1161752dc58d8935c22ca32d45bc63c8f34c2465a84d96e5d8b797516a16a8598e2665bc9f0baafe18e508a997f2de4f86549f26cc34dc89)
(k 9 15 0x1a134c5b8b51ad17767d23075ad2a38918af16630c48c652841235b59906d5a42d2698b52465495d1d40a912a918448a92d5ad0b55f4324598f62ac664c913e2e5230d35a42d45dc919a64480de5593e3249189197f2dceb1d452aea2e26348b8bb879050a42b8aba2ba316999875a435aae852ae2cc8b48a1a2e698cc95d5042ee7b88f97f2864dc9f0b90f22d4b70b30c53acb496a48c9f16e2fe16a48c7f324d71712661b416a4f8b799b2a66ba9209f35ca9294142598b91522945052326677aea2ca5c4b7172e08c50c51ae4682cc791d62e4b516516a48c5595207b2a45c83d96a224d30b8a2e171292788f22ac5a89099209f35ca92940b3324a911a266529ded88ba06f35c45af25749993e2dc13e6b8c32949b85745bcbf9374cc9f14a91845c5d2ac48c508a51562881ae4f8af22e2de77a4613e61877937123485331332ac55c45d692420de619a64685b899863d1f54c9196535c2f259557242176998b7a46779926084c4d32462c628e9185aa5e2462d53b19624699afe31e33651d6f16f58c58c998a4a4631223547276bf8ab9410579823ad33246c59ae0a51664ccc91a6266919de2425dc67c90846a66608eb50ce90a10c364c5d4791710a1a3e1864dc9f5dc51c28ebba925c5753324489989981b4b551cd71de16a2ec6998715ea18528894dd690a396327663daf2ee64cc58b194311b51c2bd3b61c5045a89f4dc58c27d8b2acb30618de23e50cd315657430d3705593e2bd33304266c584f93315d58ca385aa76bf815eb7a662eea39de16a3244e87789f3053748cd5))))))
(br 116
(br 174
(br 152
(k 8 12 0x5cc5f8bd0b9aee5b86fc8d1575043625f4d0a825e8a08ba96a684cc9c21b1234b891b13635d6f15e23655cbf504c90beab65ac5e93e8b85a85b97e1ae2fcc91c20d71973bcc90bd9925fa36a985a8b89770bd16ac789f2faba8214bf0b52f6b78b89a1214c79772fa2d5b15d4c909b1a1504b897d2ee5b82f4d714e11a3325e91218d18d2f58b2b60bd73d672ee5f8c698f21eb9ad618f2fad88bf0999736b5715fd0b0811922e62fed692a5f42046297e1a1384b519d19d55cbf8bf97d5248d01845797e2d48d2f4c3)
(br 117
(k 7 14 0x29c7b14721c28c439921ae31c53864942176878468a11925e8b524c51c2eca08c9116708b527c2ee4a89989d11a254c916a5b835c5a85a9165e861cba93b664baaae5ad0f0935fca70b516f5acbf0b5abe1ae62c9bade08d2fd7f3245ac6b97327629c5a97f27c2f6b08b0a760911129b97e26e5a9412dc35c5b98f2be16e37a4e9755fd3342c08b244bf1122542fc0b32dc890c127c953242fca108b2d4c3)
(br 173
(k 8 14 0x6a8c3192061afa5a8b996e2fa1825b97e3425f4c945c2dc37e719970c49462ea5b97e858518c366d370e332e3245baa65ac684c48a98c59971262fe5bb122a664a2e05ab12d08baaa6cd8a997f17515e305890bf9922d59b30c65c354b531666ccb86aafe8b97e38410e5f99217f2fc39e5fb125b8cb995336b98c35ad330858c30b59aa5a8719c2c49574ec67c1bcaf06f066c9f1bcc35fc878cd9990af654d08378cb0af2d58922419635cb50af08798e10f2f4cb45c891211663bc6598610f45c484354870bd2cc2365797f32427cc32d49b65c1965e86b8bd2d421caf0b338431cc938d47)
(k 9 17 0x2aeaf870b123125b8c30c5a3632c3251b58c6ccddae6316ab9671968b83546593eb581b162d1b57c224cb1b10bf3256715f17ab5a162be16f55d0b0bf5acb715f2c6196b9986a0865cb0ad6a38d58ba87b18b6251707b356a38284d51172fc708c95ac20c5d4b3a1e1975acbf2be15e17ebaae6858a396b2be61a6616a2faa085f8b72ae16773cababe858778bf30c70a7608d34c46c5189508b13646c0aa37b425848d0ef0a10f72bc5991a428bd95f2a63d82546f0955844d986648214c927c2e66984d8d092a194c92c22fcb703bd5312a2fa664b89a11731c63791a5843bc8513e6497a6082fcd50bb17a2fd0b13e1aa2be2fc930d526e2bc538bf27c63d170bb11b31c5f8cb0bf5acbd50415e2f50b16b3553b0bd15e1a631c719aaa38c1057a6e0c757ce30bb3bc17a654551ad1ee4494e26e26e4496b2765f99214106a96a26e5ccb38a7504bb17e167624ba9613628589b28e18b2fd3b224282698bf16a6596e1672262be658b997e4484d8cb52422547085913224bfa6e6183554716e28e8786a865d7b17f5ad470bf8de57cb99865a8136c5afe51cb59923162ecbd97e19665c6186595f46c2be8d9bb196b18abb162be55d730bb11716e65ace2e6b5a820e32bc324ef2be3125f90f4ec316e78c49612dc42c5b8c35fd372cd77))))
(br 144
(k 9 16 0x9195b17b2a617727c1542e98217d3048b17f56c2eebfa468b834c8d2da24654d952d4c9048d732b68b9872ee16a12345d77654d50cb032d5f64c332ab97b196be860a5eb98918ef17716630491ae608d5f55b26c5dc5ecb31d656cbf30c2b661c6996a1a65ec13e698bd95e5a99217f32c13eb98b9ad6196cd8cc97d56d5706bafec397b45c3bc3bc9b19665c61c61d9756c48cad86498211227d870ef34c5bcaf5cc1873bd9719d2fab98af5ecc351c0699aa918b715b1613222a9925a82ecc92ee538bb8abb2e2ee2bc48cbb2a6176af8608bbb0e75ac22ee3acab95b2fcc34dc2cc5796b0b529412f62cbd83a9a15aca71872c62bc224d32d4c918715e0c9634b19872cc56ca518218e2bd7705995e304d345d430979921668584489b0b54bcb09862dc2dc23439ab898d2c25e826d952952305fd232dc644a50b7a46684bf42c1fc5ccbf1de61cb71de35c5d8b592f2fc2dcb98af9ae3bc234bf634eb1bd56c05914cbf14e52992342031ad0a463597e23c48c599362e65b85f86132c8d3549d16b04496a1872d4b30b331a0aa2148909b61cc96845ac2244bd6d30e635a1294af04d96e32c77864d2f1cb57c5cc2d55f17e8585cd712be61864d7339630d6b2cc32e45d711712dcaf95356c30c17e619732dc5ccb58c8abe54c9785f986649d60cb17f31a5f97a18d2ae5f8a732432a634bf3542fcc316119f2d635ab997e5b85f85b8bf5fc2fd736ad2322c08d0de9197a0b715e26c26c8f234c317e39a6f4b6848cef1532fc61caf6542a6caac25ecc930533)
(br 186
(br 94
(br 153
(k 8 14 0x81056caf2d49191216a2744097e24631aac9421a55c46b5610529022fc8b1421543bcc948c43c5f8d2a084c452a1e2fd890f70c9142205231240ea2482a849123092369425ab9221611242cbf37a10b624b58c4af60f642cc94c42fceb0c92d654d5b08b08583a9864d86948529c34a4294a34a5197e0b322c5189b14e1ecc948c54c62457a2e17e5985043da2e42c62485ad69885284294e91a1ed881ed5f3125ac26d530e30c32164d8bf2cc6c456d8922451cb59591592d442c8b83296e5ac63ca38b72d58910b17b6245ac5a9865fa62336b795b2a632ed19731975ed590d7b1a16eac8ac9e15ecbf0778bf505c909b0378bf29c4d8a3215b12c2918c20652f60f665a1e1123788304d88920c26ca109b18f6c4cb8ca585230af324c1)
(k 9 19 0x48cbf0bf20406f34a3ada12fc8908dada5a829c8510222420420589059902295a502cd1762485885ad6316919125f81969888b8b38dec491212421429444b123488b902878719a337665cb59ad37a5a8e69ad053889104249c264b621de0bb8ef2945c4d6a62648859d61025f85faee5bd8b0d719611640b2e3bc65cb0ace1deb9a4618829c779922d4328bf1420bd902d29661427589214e04593a3281bc31294bf0bf43c508d2e4831a31ac7b62c4826ce31965ac24cbf18f08559c2fd6b42c2244a98616a2fcb74c416a98b262ee10ab3844996598538b79c926c26c6bd7332c2deb9ace18b26c6357335c35c4db2e1971463289b3bc31a6b455da32ce31659d7b32efc97e0aab0a46308408950bf214b9842ace08daee718409365cc5f94a3362042dcb3840996858309865ac154c94c438c5f85ccbf1a4eb3c541012659a3656c758b72d42d50f1232a66acb98b08ef1c65cc5a9d61c68d8b98ef5ec08348c508c23c45a996a08ad9730a716a5cd975ac2b66b4b521ebc82b648ccb2e63286587b8af2d42d4d715b31c891131660b565c6499b56c2a65a8cf99b48cd70a109f48c5cd0f32c9b1532b618e2e665a1e0cb56d7b38d170438ca2f65049b043ab623c658bf99715e584b30b35ccb50b55e45ccf130d470789b117b1d6c397951c5bc4faa65ac0cb1c6cdaee2fead8718af6bcb9827cc93051750c48cb89890555dc6250b10b2c2044b12859612d429c5faeec38328890b0a465f8b08bf61cc308597e1a52fd2311231a54cbb95f38c32473c24a46b0a822be32656d0b186216cb9615e537))
(br 164
(k 8 13 0x9513104f9892fd5b0c5a6216aad98926c608ea1732b64e89516a3157d0b515956d1728e22ebe8cbaee12a2d52318445cbe8a1664e105f42b6a997e2b61ec27d2315b54c9b2dd1729448c294b528e5dc634a10950b5123734c694ab98408d309f2842cc988a52d46bc27d970a13bc1bd1e4a516a16a3aafe9193609f32c9189892326c22eb989b2cc2541d4b521c9bafa1020598c25a8ea22e22e3c865aee5285a865d712a62fe65d772fa3c8a148cbf30c30ca984d95305faa64f85a82fd5b27d172940ca4e88b95313e4287092a2b61e4b56b428216ea983c9865f8a0ae607514a5f84cca5282778619592e2bf93691822ed6ba20ce8f2e894a33ab88295176e41c62465f98d2942d5ad12ad8aee5f4c9014a8ba4617e618d204d8b697e52a4628ead848d6d5dc790528f2254197505236945056d32456c45d770c32821e5232843240f1294652846b4792d4d5)
(br 184
(k 8 12 0xb51121ab26ca5734ad8de8f8838ca532ee4b4a6c414a65d572860a5504758aa34a123362d294a99b9a14169434ae694a5f4b53242822fe43d3358420439a999411d416b2ee3ab9ac497e26617e112599ae0bf4ccb715e0ea539920b70c49125f8ea5a89b8c49615049f42c504246bfb9a918a52a668cbd95b4dc50456cd199b2fe9baee1772cc216e6b46bbaf6246adb629b852a662464c4bb846d77295410d691263b2e0aba821a6ad856d234cd970a09472665289994226661ca98eae693605f89b48c750d68f2448c1102b09860a5177285cd0a1b7a19d5ec42d3711750d770c30a54cc5ad4164da518956cd5)
(k 9 15 0x17332ea397d3845ccc92863543765cc37234d9d1921c75cc64afad8a8e14a246af9590bf0816c57d0bf54d3730c2fa56c528c150c38443ca50a530c71426ca50cd98abe90208793aad8214b348c529aa14a354c951d171c513710252af216d0c91414c44c51714131245d231125b9020b3184cc8b538417e3624490261861861b12332674309c24a8166d89231d64a999040a2e10b1d4384955045a96e12a6489183096a1b44084a94261afa09f324165991170e342c28e28e8baf20d0a165f82d8a32ae5ecc3504813c418632495304a5754026691b4a44b6218411e5f89b0b517e4484794e2462d49f1e4608ea0a09662fc2bc8921434a448a09b1214a3031c7f24c6b8af2d42d42ee5ab4a538428329124f99226605f90a624610932c226cdc8f209f1469195b15b166a3b625a8624684792d40a330d2326605991e28cb551db1224d50136988ea10b4c4c910f0652fcb78d288532523504724d295312318a32413a28d232fc2dc6296685a66146274bc9c21e2091ac22fd37078966a3826d234ccc504dcc49470bf4cc61282448ca61902091a824dc7905386916acf98d102699312b626d1706929c21644a6618945d230b9a464c44c4bd8b7a4685a8228234cc316a5b83dc30d7b13ed88599235045a8684e49b11de99931286d299212330ca3856cb32461e46c4c94ccd51430b71669980f2d89929b898a822b6282989a60614cc7e5412c29180eb38c851e4504612d4e1255ad))))
(br 120
(br 106
(k 8 12 0xbfa2e216216b898f0c3ae2b595f4cc30eb588ba86b98658cc91b225470955041666185a8a393b2cc294c32d6cb842ca096613e2925296a25e42c8b0a494a61ae61862dc1fc5c50f16b27cb30b36648964c34c778449860a54ecbf0c332c45c2954106d141224c326c46c4dcc30c32e6b8917065d717a4b38cb17aa09492cd770d6b123325dcb896b2e618975c61d47342d6b624eca498616ac399522e13a9999d16b5cda50f299566465d7117ab6851d6d3323325e9716f55b)
(br 133
(k 8 16 0x29c5ac8915e2ee2844d8af04d97e599021020b89125382048928c6249d2fc16a5389993ab98a08c32fe9886297e2cc8116a35a32acc8b9ae2449360c49123a8d3254b70af0599022d4448205310bda6ebb85aab66197e498504bf1732a62de9b96b4c44dcb31872764dc2fc9b986ad93e15e26c5982624e8a317f1315ad7b05d26c8508135a266b89125f8448504b315b1d64c4bf2145a93e0891c65992a09516a5997729cc909509529c12a5784a94e7184f8cb91229cb989b30c051b0e58cc697b30cb58c6a824cc812fca50978a529c3f82d4b314a5785a84595b16ad09770611162da5f5bd0ccad64f85051b032885185892d6bd8b54c4bf05f93a0852d65f85bcbf1424f91616e998b50a093e5eca73ac2f6102528b52fc2849f30c1022744cc618b526d3132cbd)
(k 9 19 0xa99365ec26c5ed5313e3097713356c2fc2864987b26cb30136a09661823db4214326c8daee0bf5dd7b08f0b511b5eca71662f658cbf4c42fd5b38c0bf58d3131c1ec0bf6358b0bf332b5a622cc54c5cc4593e1ec5ccb318ead863462d312b645850d9916356cb88f64485ec7b13318927d5b1734bca08adaa62fa2c6c48a0af617ea9a624d96e017e428816f425442b32674bd042b323ac5e8af11b2cc850eb27427c955e4214b56b426c5a89509d12acc826c2fdbd524cc90aca81664f8578b326c8516a27435a59995254274eb1ad2258d08bb626845dc136a4b7a37acc9d55e46f468d9910a14927c9b65422c4d8cc8a2c68539125282cc448a56340fe22ca51772e6caa921776f41d62cc856b429c14a6f52f26cbd5e4397e4504b585e4bd292bb838d79342978b7ae222e0894bca76645504d97a6641491b58d11228e2b68bb3252854c2cc5f93e8b8dea82428634852d56d13b2d615b45c9d93e2be2de5ac9d95f2cc57ceb262a0817a4d8eb1172be52995504d685aa76bb87584498e09b3162ae8d94e7182749f1125fa5ed299226213e598af06d126bb85f91b17d1d60815cc0ca409772fd3127c1b47594e2e62fc5f46d2cc910591925a82a8155952fa349420ca0eb2844097e5e82b2a482dd892047516a32458d7d0b70b70a25f43d86d2441d4b556c17e5f42a902598a10c3a660cb205310bd8aa5997a1332f4c126c3bc4f9770a16345982d5532f656cbf827d2f5cc27c4bc7bae656c5b0ad93eaf93609b5cd9708115b46c13640b32236b8856d1b524bf2941892046532a28e204750b98752041559566426c664b334a58c5ed3729444cbf82959934acb8cc9a55cd71224c3)))
(br 204
(k 9 16 0xa18a98a4abe4ec17eab8eb4bd793246a8cb8d32e60579c69b85e97ebca1617e06aaae5fa765cd2313b1312242342f646a762a628cab98205b4ec27d472a65284f87793628eb98bf9572fc27d6b48c2e630444895684c9a5e648878b59963125ac9d8b9aa6758b305cd6b43d3113b087a92caa4670859c43d7f4ec324e32e605ead698846c62c48ad69894a5f8c38c9ace18959ccbaf65e53725e8594e22659c2cd5b1a61472f64f9132cc779924c429264ab608d17a6095b14a5093630e56ca39490af34d97064d5f25ea48ad97951c324528b314756c75942b9807f2cd7f4ec17d6ed575fcbda7657c9b08f1de17b4ec9f65c5bd730ef02fa59ada5ed7f6ec1e429c4fb2a372758c70bfb76d88628bf966bdae62e25f468d7f2e65ed9751c27c5ccb317356c5ecef09b2c611ac699659c55c32d7f1732f614ac6b62cba929185090b1711972bcca8b7b9a57c89197057b2ec98ee9b8bd8ab8bd9d62fe58d5b4ec56d4910b0c532e56d532d69881633129d8ead08bd9572c6628bdabe3125c45f4c52f637606f1e44598abf8df96f2b6afa6e31a5ecbe8a50cdafe0ea2944087f4590c246b12d886357f17b59c2957303c94aabb2aa485fd3b17ab5a465f98613e2d61466198b18a5f8cf96f15b18716b6358b2f6314bf2dc16e489a63165ec4697a09b2dc6497e27d672e6618c11c213a6a88d8ab98264b4221e3047b0bf19618612f2cce319613e5fb425282e6c4a1e2a658cb985fccb294bf1735f5310c90deab2bf8bfb3a0dfa1ebf99b5f413e5fb12195234c4aaead857cb38b3ac6c497d065b1a18d3251b5cc62cb38878cbb1ab18b1ae6bf8b38adafe5cc2fc30d735f55748d4917f2ae0d5312879961828d843d7332eb5843cb7ae665c5cc5fd6f26d231730b9aae8784f9573255b17310f0e357d5b5ed470bd822d2f0c6ae64f8c10c126da117f56cc950d17)
(br 164
(k 8 12 0xd506912f0af5dc30c54ca746cc96c422e2dcb50b530c5f92214222e7086c55f3245cc5f96e5fcc9abe6eccb864ae66185d8cb0508bf30c2bed89928d8384c38f76848dae697826cc59923845b8b19865ed772cc11a979530cb0c5936196b996e8b84897d01948d97e4885a85a9362c6328c24698605f98616e5a922384a504ab5a294c94c42446c427d73324619d60c332c32c4e89f32cb710607ba2eaf97f2cc618625333bc2fe7b887ac646ca75cc2d42cca105cc9d3165ba2e1632be5cc7791a0911944a9026185094a2fe3bcaf9924d84d8cb02746b2445ecb9a665041ac508b30da5a9aa06f2c646cd5294236528851022fe6c48d8c2648308c48369aa2049108b1362c66591b2345a81ac91294c32fd23)
(br 94
(br 216
(k 8 16 0xa716b12f45cc906d10a294518c394e08529d6b2fc3bc5f98608b2242fc59c8946cb5015e25e64aeed79c616338da30b1891ad6d18bb9c65f8b1b5a5ecbe97708d5ac91bbe1632d6d195312ae6b161a358c38c5faf63163165fade5adbb16f0bf5ac0af43d8f5dc1ee46d6b2f65dcb1a46cb87582056b48cd0ac216a166648bf1022ee48c6b5312342cc95069295730d7ac632e2fd5315362c15e30d13316196cbad62ee6bd5f2c22be45c57cb0a2636e2bdbb1532be48d8b1232d6cbaf61ad62c46c988c365d6f0899c248c46ae644a8206bda1225171930f75dc5dd1b2e63acc950c2941d63296e29c4c44497e19231e448648bf59c42c648b597ebd95e2fe5cc5ad6748c2cc2cc4da462465acbf3dd33)
(k 9 16 0x5049b82bda12d46841261bcac9125a85aaf216ab08505a12fcb30376674bf505a1099912b08b0a6e918b08684c4a66e6852a6208307b9c62fc6d294294418458a5194468d21660de1c6528d24a87596b16b2945ac8da461d61972e6b599d48c38d9354c0f642c91862bd94209185522c5289889194a3786240a8207191a24819342c3108d9730c5235049b9425ab922862ee5ecb3a6e16d2de17eb584d8759232fcb993a2bc2d51b6e5410bf0bf5ac4ccbf2e6a085fa2e17e5f96b1064ea46428a992346c5cc9b85b97e17eb5b12254372b58c785fad65796a98864c59ccbad61236f57b15e61d331bb46c9b9435644bc4589d04f9922f65f89516a598428eb6f5791231bd09d0c36f48da46e88c992363cc4ac208b7644e8998ca468c78cbad64285f88d5653118f1592d698b7a2be15f3acc496163daf05ad3143c10a9896a2847b0a9859db95ac16adcb1e989613124482849d1532b232eb5a62c982d6579632364c4b5137266508bf2cc11243c5fb7216a15e8ba863125053708b8c7a82dca620c39d6c7af2bb862c62d6b5049b898ab24ccb0a46f086bd4108b3ac39e39e918b78b796348cbdb7a2e648d771231b5410eb30e998ca05fa82246468ca366c4820c5ecbf194b9ad62d4086329892553172461))
(k 8 15 0x2821332dc4ccc348c504564852cc612344897d17929448c2cd410b3246f48bb96a13626e3bd41266918eb26261898869a463ace11844dc2dcb58492cc75b6216e1235acb30e32e6245a10b9b26bb8918448615049b8a130cd50758c2246489c92b2584d8b2a192282618a19c21867587854148c98afa0448816c44dc917a4a525424650417ebd97315f26c458989234cdb13242823853109130c4dc2dd410f74cd2319448c6986909b9026183ac611610d215e309864686982c259a66919771333ac989c22666a82242625cc31215b11610598b5215b1246249924a80af13e328c22248d0892042345fc5e475a864c45cd417e4c91593926a8c493305f9026182cd3318646842c7591b2544cdb90c713e2625789897e0d32864f8c717e28c57ae63bc85325b102669897e4084c4bf2340f74cd23354911b5ad))))))))
(br 117
(br 151
(k 8 15 0x1610ab2c24da262ea2acb327c1e4e314608b44c599820c3abe9996b1462d69897e16b0bf1824fa66778c38c3943059b0e2acafa26b08226a98de15344cc5abe0855045a9564d8bf2dc085224224428792fc27c2f4895d45d4548bd5854103ca262fc346718718f250d752d450c8b33c2664f831261cba90a9985ad3116b4cd8b2fc4ece342c196878c384590a21e324508b50f218e54aea7199709104497aba861c5050f63438cb52a5611ad16a08b6f4a90851522a6b0877b5ac38bd5a40cb5acbc96f18b5d54111665d990bb16a31c559a27081714ccb314630432e5991e32d7f16b3bcc3)
(br 101
(k 9 15 0x872baa38ab973053ad6c58448b694209f63c778bf0bf14e4e952baa821972c2538b70850bf5849f0d12e665c106b795f0652fd6109f55c9d1ad1ad2757f087057cbf224548a127c2845a8f631ea9aea32e2c226c419de29cc14cc2becc8d595d0f1664afad623e332e78d191f5ac29257d996244911f09f2d6bb9821821e41e5470bd13a2d2548468c1574af8ca07951cc508b2d416aaea82b08a395d0d11332a462b5a2baa08a987d52428c890d12750f08921e4f89d5247916b0d1274bf16a16e5482c84f8591e4524c109d2a5231d41a46083f8b313e0f24e952be813a878ca28e448998998ea2822463a9525f8b5065c871943e87b0a713e449425e82247b17f27c0ca2849f0ee2dc8b17e2922fc8f2957530c3124f827d7314a448e319919965c224282ccae63456b0b794e2dc3cac20ca2a4688539972e6ab8cc8c49123455d0795849d02a4d6a6652597014e439423f8618a93bd73017d1947f2a477ae6152cb8f20ef16e548a71862f4aeac2baa460c71992ea53a462ba4f84f986153186cc891aeaa48a996e8c8c495d091a82186a398966430c106dda82b584eac20c304fb32b58d10c3575470bd1a218617a5b89f224508795057543ce1)
(br 96
(k 9 17 0x2ba0cd8c793e99ae653899827d615744ec99ad66b86897309994eb089b3bc51c9d85b86f55c2be3bc7d5d413e778a385b8fa598379ae2fd6b01955d1422fc9f16b66c1aeb58bf54c485650508b9850a8e5746527cb2af24585acbf04695f585ad0850378b3484aead62464d8ca8af9476b56108916b19437aea2425a4b5a864f8b08ef0b72fc326b0aeaa9a666488c9371232a651c232ad9975ac51c24699ad6b98a38a38b993eb5afe2d6bb8b09235d4ef0b28bd254464de97b2cab5966052a322c25fcbb9a348cef0bd4dc51c5e8a3891a66b5ae65385184f8895ad1f177027d472ee53ae62ee59961053a469b8a394947c5c4ae8b9a9228e5dd7b14948c99891a6ebaaae6184291f08fb36539652ee23e618a393b5e45ec48cef2ba9d8d723ecb8890831560a747c6b97b6ed4717e2ba51d735ac5e45dd491975ac56d3b64c23eb584ed6b28e538b58a3a3e6182ad47292aeb120e3574192a3ad617351d795d451c13e48c484ab51c5e94e05e94ea39860c951c55abab084f8ab2a60ab1f48c8b2ae6b585ec4f95623221c908ba2f420c5594a594a750ccf)
(k 9 17 0x7b10e5385a93e16613e6b84f96a13e4599231250421c464a71532d43162aa82c382248c90616b20d611192c2378a9ae6458b58a9ae62826ccb58438c954c284bd61d7533c28267833d5327663c33d4705099e8f916274ab0a71412e617a524788bf2158d18d62422442891a3217f48cb597e05e55d6ec8c90a7243c8a9275bd0c518b18ea095d14126c282b893b68cb5862d4142c6c4ddaca14e575472de5cc31d1917e2464da82234b285049b2e6858ba0c957451c539162265cc8ca822324696513742c851730c31c28cb12cc842c504a38c343dbb2be346918998ddaba246a08c331257d3709998657cc484dd235045056b0c35dcbf15d16b3163327255d152a08ad9496242eead9868c8a097d13357c5e4c494151c0e151d990c75756b1413325ed0b5cd750624d72265482faba87091216a5d5a12a57301125aae6538ba8c39755ccd70ab2cc5ccc497e5e86ada119f2de17ed5b1633a654be9b31c268464b0e192225755741ad5d49089b5cc324b99ae12a384384ab1871415d4c90ae9ad5d4b519357d1351c2fcb482758d2ba6ba760baaba5f85fb3e10b5bc5d55f68c1ad346ba98930eafa262422be62d750b36acc3861b3e2d62be918e596b42c2de858b7a465acc32fd7315d1a348caf86ad6b42c57c9185fa16b885cd5d15d15d5f4bf30cc48918bf1475cc48cc336642c18d2fc59b56af93b6b57f4cc5bc5bd331955741234cd6f31e366bf9166ac2e2a996f10b4cd8716918730c3c8ae9c262830c9d0a9a6630d2157c5f45a8224b51775a4bd1772a64a9ad1231b163cbeaba1ad2fa708c930c5f468ca097748c48cc32a5754dd610ab06f33261c26c429121874cd612ea648b097506b85594eb0b0e6784f9875cc19ec39772fe14ed789d8c3a822d25d5530a95ac136baaeecf850461d5363c5bc9f0a0b1ab59775cc29c5a81bc5d4ab29ce16251950cb7))))
(br 119
(br 106
(br 153
(k 9 14 0x2ea2e2878b9a423565ec484485a15ac5ad8f16b4bc2c287a765986194727629457a8e15e9d95325e0da5c4792d6de8908b596615ebdb0e3dc1e434a528e6942b88b597a325755a406f51c9791614630c5982cc7b03597e9093e3dd6b15325e0de4f93613e13e87a760d615e3d8598c31612323593e2d637837936bd9820ba99546461ccea4219d4857305fb9eae93e0bf26eba8c908caea2fc9d0c92ea4faa62ba55cbfa76ad83d8c7b2631e23cbd83794618935ab9b264d8d684e91e28c69464b2663c2bc598a3255190c593631251cc78d68f2b99960c16b45085992a2926583297a1662f58f65c56cbd8cb0de09d32cbd93e5f8c68574bd9365d45ed9751c5a42855d62431a5d51932ec785d4d1a8e2f6c7ae60ae93a2cd8913e5fafe09d27c599970bf25413e2cd9715d2ea4e97a06593e1224597e90827459caf634baa3217a17ac78c7b8219513acf8cfb1a5fcc78c75746ac63caf18290ae6b58ca9a103793a304bd0910c12f4276b492ad686b4955d40cb62d672e65bcbd97f2d6ae8324af08d1924e85ac8d3052158523)
(k 9 16 0x1610af2461690b36652346431a5a4bf0598bf6352322d3b0658908fa19687b2e46410f66575242b9a8e17e3122362fead97e5cd2305fd230b597543d971f42eeba9c65854705faa6584aba6e12346cb5a762765ac5ad470bf26e2d69d8b5ac22fe585472e691916ae8ab8bf1bf2ba634ba9732b6918b98ab97f56d770bfb365d5230ee2464db2e0f2918a11924dab609f2eaab8cb1692f65d57f5cc5d43285cd211dd6b0305ad192bf96b4640cb4856b16b2cc6ac9b5854709b2c23225d56b196192a4aa617b189585232a61975d45fab69b86096b4bc246b5957064b1ab086357f04e857966c6ad60a15fd690a52d63255746424633c5995b5ac192b4afe55cbf0bfb1a2feb495726c2cec49570bf32e26cc49575dd5d4ecc30790871571bc5ecc3284284bd03f89124ca39721160b62451b28c2eaa393b08caea644dead631a9796605e8b346ca48af1eec685e8284bd2cca4aea1752cc5d51b5757704a8f2186508bf04d8f20de8d8f71495d4292ba986bb8488792ea2eaccb42528a999d0a11725e850a9218f5ac2fc2fcb90bf28467d735d45dcb59732eab0aba0d0b36ae9992362ea62d6b5bc2da4645f9735d4575610509663251b5ec2442cc8d942584185751772e65bc2545981263693e5fad6332ba9613258d48d41))
(br 103
(k 8 13 0x5390ac58b08bf5ac142a194608b13b28653b1e30c276c7aba13b5842c2918a3a322fd6b13b2eaae90e2d616b5a4ae8da2ba29d5732451c2ae9da3213b4656117ebc897871a8e5842d645a869098225e4ec1a638c66ce32c23d992a192f0c6aa625eab8b98a9a5ec3854c855e5490bcb1a5dc5e464af69d94e17b32e32e34c5f8b090ac6a765d497ad605fb5a54daf0c95dca48beaea4c55d0a997e11a2942cc9146429491ae617e2321a6cb9733242fabd8bd96b246cb97317e5e8a55d429c5c8a116634a3285ed73324122b58cbaae54c48cd7ae612666c59af65f90a1532445198b09185eb424885f923204184c96343245eaea2a5615051b)
(k 9 17 0xa30a33442a6c5a66232276cb8d12c210a5a4b0a66b58b5b261612cd7f17317b5857515d0c10fa5056b1530a15044cd9709f0a115265d410fa4d899ac22825faea10e13ab09a26582cc26cb0aba31a53a76344166bd95d0cf9b11742d6cf90ac68c6ac2a082fca98598875cd415d51b0b596607b0b09ae2bc8b1652c2464b31762fd6b022d4755c51c9dad6ae8ab82423da8eb582424fad654d430b4ac255d3b1874bca70cda5e13e5d84bc9f2f64d866d2f2f63d8bd84286f1764f9615ac9d8b5aa62d61ec584b308509f5848b19326d234ccc10852e65845dc5dc21557059daf1ed8d2cc07b29c5746f5ec5dc4faae60a7614a282574538f62ba2153104faf660aa62ba2764d8bb89b16b2deb096b2c2c69772de5d5970572de5d57317b17b66431d732154118d22c2ce2c24c465cb39614eca4b1a3d8bb98e53a4631a5ac504850c717e5cc458ba94e528a096b09f5cc634cc90a61cb3053aae60a5e8d9920998a3923274988f15ac51c48c13a2cd8d4cca39315ac4925e123152204528f20a51e43448143c26c3d88108b294a109189d1d45297eba887813a3297e2a42a54714718d2745791a10e266266ae93a3c8ae854aeaa0a4623225e18aa391a59ac26582f687a8e0ca065284bd48c43c5094a0f751c64d672de998195475cc5cd7713354ccb12309f234be8c90debd85f464af654d370d6afe2eeaea76b085f49f2ca15b2e6a4aee13e5ec65a8eab821d0f10f51c698bd8d1ad2346a39752ba8c8ae94765c13e909755cc574485475845ec91a622ea2ba2ea2465a55d17f5ed191bc5a5610b9ac290a66b58b9a5e6098604cc529730a551c9f186879610b31751752cd6b28e2d654ca54645044cc6508315214229457830d732a4655d42ba5257517550519028c814cc5e8a395210e51d5d0bd505611332c2106579a29199650ce1)))
(br 123
(br 106
(k 9 16 0x508d72eab88458c325430d9904a9c632c30c1a6438a5186658930d316a5b88f93e44857cb7524a1a3e2ba3f88f92f09150c6f38c5b9492862f66c5475d4b51430c347cd30a496a30cf12249b04daea2d62dd411410c35ac9f0cbad65fc930952ea5293b2fd770bf85ba860f69985fad617e6181a3674c6a66f494a4a845cab1ae2245c8618c78a1a8e8b9c126c45c9b97e368a38295432d6136618b2cc85a82d4e326e4d89993b2fccb8a18bfb46b9845c5a9362fd775c465c31e6591231e718bf2f41922ad7f2c2147192bf96b4cc9d9375756901bc6d5740a19a6ba8bf2ba36a2e26e26e369861861368b9375a428e2fca1b325ac4dcc324430cba8af13711e38cab18f26e26e584ab5a42d2bf9615745ac4d97e9998202ac5b89f5042e655a8e24d132e42d6b985ac5b0f66b94205aca38f658513224b38b09ae65c8f0b1b4257cbb854cb98b72f658d751732f62e6a9849ac68da820ab061b762da262eeb99972ceb582d58b4ecbf33c31631ab984486356b50459c30cba8c4abaa4af61670c35fd492449d07f17322c5d41b43fae6a099218d5d46255d16d18d45d7f1670ab5fc8d98611b5cc5cd97505631632f658457c5745ab16b5a762d61162d65bae6624312c596b5d457c2e645ad6bf8b59730615d416d6258d5fc316b58c4afe6345fc9b2c2ae93a9997e13616a5853b15d058d7f2d458d7526d490ae96ab58575890b55d42ec499972a6c689b0bb5cd4116b16b62c57c9b0935fd3335c176448c48cd84fb124797e2be32ebd93618609f6ec6193665c2f6618b52ba2f4bf5fc27c2ecd717e0bf09f30d7b26d614dd23)
(k 8 15 0x51c558ae8af9922ad332cc2cc2cd6720c1568991e2ee8f823e22cc58b61ecb311ea185d98b2d614a0d35acb3052ad25d8b096b1ed430c4a665593b29c2cc22ccf3c438c324678c32ba5d46d0cb8e32e617a6791750c61ad2286488b5a660de1772ba718b59775a4c919e30d613042ac4ec50433642916b997e11ea18a194706f1172fcc938c30424cb724617e619a22ea0f6c69470c10c127c1ed233241222fc5d848b1a2c60dea1b361975056b1a351c5855322cb523c5985accb8b62d6379611eccf35d1b0538b3029d8d46c294b4842b1a5d9c6648a18b30ba8b191e708378b312631a3d9927184785e98b38c4dad25a8133304599775d42958d18b5a43d8b491e719562d21770c1156b49c65e8214ab324618cf3c52f08111211e0bf5dc78a8211e3c45a4ab17e35d330bf91ea397a2dccb))
(br 120
(br 106
(br 95
(k 8 13 0x634ad9861712d51b057ad2112294c30c35dd7f08b9755dc5a80b746c891225a99e2ae236648b714a8d97755cc917b5d4c3175564244b556d4905e96763430d690c356cbbad6089292618c105ac892ce61ad222e2365a8c30c35cccf4bc2eebf89d97510b5dc2f55b30caba6e0790951164496e2f646ca50895ac67c61864aea31ab982f4c35ad7700da5cc89635c13322f5a15042a66246d2d6254b88af93b2ae0c5916d0b121711160f2618908c3275a11a15cd6b2cc22c5ad8731216d17a6256b2746955756c5fcb69693125ac1ad5730533)
(br 185
(k 8 13 0x45c27c484a530c10e1fcc308b18608b57c8791f224b70bf9861865fd491755049993e59845c9f09993e16ebf92f30c9b1634cca096b1121364a8a1aee5282bc9b5a4136a48a9aea5aca3ab60af2eaa38ab94745c2256b02bd6b45c55a86326998b3a825998e08b9472eea48a491755c22e5aa8617551d6b07d17b59d412cccf0b51431825a45255b45c26cad93357c282599335ac2e2b588b51c2d4a39410a347c16aa4844a825ad8d33cd716b09d169285472ee0a493ea38b5067d5b5c4a48b8ad25b91205088951caf97730c0892dc9d4cca08a398f2fe2256b2cccb)
(k 9 16 0x31c892d428431c891171e4a5133304294ab0ab09f35cb30b52bc224a098715b45c5fd332dc6588b9a60b75d4978ba8b725ebf88b91e2ee2b671d6f346266bf93727cc314909ba926186184789d93e2dd873328f99e2ea63a8e2d6a19410d999e30d491bc50461a1e598458b50a39161ecb704ed4125461d6b2ccd71410b35ac618b734c45c4bc5797514345cc72662762a64cd130bb8de29234c9f11e4cd5b17f4dcc313b099a2e379ae4d843ca491265b7603d8ab45ccf18e30c30c770c34dc46cb5a3e27645c13e61a8e34c30c31d0f05b27c51cd31472ae28e8d93b16750461ca0a861a659d6b33c892cc18e2366794627c2cc9d92623651c7b09f1890cf46d8d22cd717f2b62c650458d171171e41e4c331c45cd315e13e6b9362b230cb58890a10ee2cc34c5c50f2254732d970b73261866095b06196e32d7706186196e2b6639122ee4f81e4b35ec224b696a528bf861aeaac86597b04599e19e54d870bd5acb507f2b6166678c7861cb331e678d60fe33d9f45d430cf18608b2365a856d6b30c6996626c1425a89b31a6ba7611f33c69861d1b15b45cb316f2da5a446d7135c284cb09d09f17b274cb0cb23c55c57cabaf65998619961cc49772d217ab686856d5c56b51c31c55c57d6b2cc0cb275a537aad859b0e2fe61c61ad20c32ccc14cd19)))
(br 103
(br 96
(k 7 10 0x16513ebc8b28b5a3e518175430bd5ad6916b15e28c5e8fa17b1ec12a4485ed4338c6f0448de23c4597e0ab1427184597e428254a317e17e55aee8b8519572d6b985ed6b4645ece31ad225470892ca35a2f6b88d20da528b28a30428f6bd97aa1858c46ca50bc94a5f57b1b4295571652f6112519573254929c29cc3)
(br 141
(k 9 15 0x17a16a379420d24a84583791e16a4394a31a0a31862cd4912a529120d999b2e20d7b1a44b12a485192a5285ec950812d5ad0951462f65284a96abe81425a9c616629c50ae62dc284598bd83e88e719460b528468cc69c6478348812fcbd5d407d292599435cc478a08bc89f5cd1709f5058d18b1315ccad9460c4b1a8b92209f505570cda82bd8ca814624d9b282408722f4b52fc29229414aa4b162f4bf28616e2e219b635492945eae65382e6a48504bf33a64b2a14e2925984f9712fca5224126488ad9430bd51ca314219534a32ab698d0395d4810d694624cba9925a835e3d9662bc12ad684098d654b52cabc8b2847af607211e3196a528d69651476545e8a394a539c6428cb8d72e62d61c6428528a10b31792fc8518a518b5852b62368166d8af24891619723c284e30a39c60935dcb288950c50d732cc5cc54cab8d7ae656d492fd170bf1c611e164308408fa072464916c431a478a19492842925090a14240b120bd2843e8850214a528549051ae638c508bf205752d45d)
(k 8 15 0x53859a1614158cb50b98f62e68593b2248c84ed412fc03da2e599120850ba44916116538ab1530f65ac2cc8c956b985956b18d1061bc8f9161972e6b58c3ab60b50ba45b362242f57b0952ad7505d0bd9062accdaea2ee4645ec55a3ec3b121061120a7106c38ab22d9708b5cc156459c6429461c61c6464690504a51a48905aa323d81568b96b1756523d4307b04296e8584297516b16e3258d22c558315750bd173294850858ab5ccb759c624ba89305310b29c5a85cc9f14e10629d412ac2ac93214174ba94631a3365198b1312c65ad8d2d24858b13106293e408b3b12dd90a102d183424f85bacac684296a33651ae64597e2c65d4c4862cab2d64ed6723c1162ad971062e614a4494ea189d8ba90b316458af16331268c6391e18911617a5796a0c6ae6458b985088f50cab08f58c11e558478b517a4984984491652b168b84590b29c8538d2f)))
(k 9 15 0x1167185aa824c4ad91e27c578428692625fa3607b11b5dc62428c2d575204a9a6271a5e0b59124589b16b1ec46c1268da822363d96511b27cb305ccd717e8da620692cc4d851db128630e50d890b513eba9aead96e01029891e214bb9c69785f96614a23c5b8b350cab0598bd0d10894c5755042ea58c23e689a611f34cbaae65baae17e0b497e5b8cb2242945d4205632ce989c6978345570bf4ec2be4ec4ecbf2ccbd04a92210a504bd0af38d3117313b16a5995609d9a25f94a8da160478a76f4e305191646c6f47b08926cb714a2921a62dd4359411b29c4d97abd838c5d04d94a0a738c85594bd8bf2ac2f49f3042741fd7515e0214892cd5704f9125d4d71362fcb70449ae1aeab82ca8f9aeb58e309f2a65f98208b9124f8b98ab982538ba847d6b2a6b988bb2e6b854c8b9ae15335d7511721434cc126c5049d8a096e45cbf07b17e13b2fca303da8e5395f38d1b133044aea5dca704591b2fc42844aea518539690a74cc2fcb295614e5198214a42c3d98e979920b704d98256c9f55c11289850ab62b64d89897e8d826e379771366081a88d8bb94e236578ea2ee1bc3a9824482f46591e2dc274c12cc4dcb28978c108946c3508f0ad96e44853a5e3049b9915d4a5344c3)))
(br 112
(br 151
(k 9 14 0x58cc38c31563125ccb096a1732cc5e442caf2c671b2611230c216b996665c2bca09c60c916a518164559c64294e0c352416e2a45293a2bd4132d77029ce32146a814eb98d5254214816c438c2d46a9160ab38cb9ac64884a855922b08648458b314223c5d2a4cf05a9e1174312156658e31848505282d4e314e4297a255b118905d29c61ce30a532ca94c444c53810a30ca494eb9a6219729d7710b1732ecb3055a1e316538c721642ca30852ec28c7b1560a958c63d6728e47a62112354558a48ab1aa5290b0bb1563daee216599c612a2842a45d0b996623c5384288f38ca51aa0853245487196a5042d46194114e55b5a67838d312ee3165ac65cc5aee8785e8a9284cb5d428c5586387194e2cd93113042a263557311e0a1aeacb85aca3156b98634ab18e224cb90a53864885ae6598c49750ab35412222cab214e333c2ec58ccb17317332d6b089ad659c316ba8baac67199718d16b28d7350405398e898b3196b982954138cab4c5990a91612542545e96e0c75cc63cd68bd584b314309519e428bd29d730772cc2cd612d414e19c2ec85aea33662c8b28c2ea5185d4951523c866c8f18b33c8b2d4579c632c2d44a82159d20418e7197a508478c734433c3d85797642cb393b3160890f629ccc95e18f2ce998c4b162e6b5aea58ccb1630b9b32b598b0baa665da260a52ec85899996196579c6878539430cb1dc08529c9516632c54ae60af254214a70af4cc549c619e32c33c5392a1c6548b19872cd610cb052a667197a0cb294d12ad69)
(br 101
(br 186
(k 9 14 0x16b2a63446255d2920c52cc11e6884783097a344a70d12eea494a1c6989560a38d12945e8a92ac2ac2f4548d1295770a54c5410812624cca085048bb32a484497a2ee56c98aba2825485ead2508be8ac84e96e5f57702f49f15e3d82747b2dc44a1627c6196b17a988624c796b2f5694cc06894e858b714927c56d5f4cc27c6a9770f28b94a1122625b8cc8d12954115b17a45c5aca70bd664a48adaba4493e08329429c4e9125b817aa094a5585ed7726261a8e8785782dd4114e5a4344bb88751c8916b22e5042d64faae2aea48b996951cb30224b73455b1411c62d610aa3ae6989a62a4879af10f29d332fe15931287a922fea38a38d6a66574af10f10f5242eea398621e1866b4c494915253a66cb9ad6b4b714e14e1fca90831422acbd1a108594ec7aba9981065ba1ea4859c628ab0c58cad7a6657829c5e86545c3553351d7304786bd332bd494641520652a5ad0a72f45f55d2a699ac221e2bcb096f08908f14e584bd05791254b1615e23d1918d0e898b29c0a12a45e94e3f81522f91263ade35e5bc634a92bd7310f0a398f22411e44b62584bd0c72a59750523)
(k 9 16 0xbd041841a464483294a11254852885344684b331c53a4621c4294a6893a362de8408a92bd335ac245491b11521a65ea622d648c5ac8310f37a37a24423ca948c9893a17716748d4958c27c5252316610a989a6ab858c29cd316e16e45caf5dc558b98b591734c344ab2cd4302746b4af4cc63c14e6ac5b93a9995291ac219d06996ea08bfa8e0d322457b1208315e5b844a8eb5aee10f10f6256b29234c67c5797f51d5b0b710f51c34c559472cd610891192ce382b98d08d36ed5706358b1893565fc59caf4cc890bf8af156999a21aa684a0ae6b58c789995e266b78b785796f4cd6728e0654794ccb75fd6148c2d64285bccf98f5ac43cd78af5dc718c7ae6ce8b9afe98aba17b51c8b8a4aba3122e62babea4657c5b88f48c66d7d3125bc56d7b2f2376b9a8e0c351d3118f13117d48d4912316e51c832bea0aae3260c765c63ccf96f15ec58af9912ce5cd9350463443cb984597320c51caf22434c774c413e315471475755b5ac2f645cb59661a6ada86cc82bd4708b18a2ba2ccaf029d5d152344af4ccb18579a6b58c7847c699776f429c34c9f18e3148fb32a396355c5ac54c5ea8e16615e449a6b085790f1a60d31bb2bd6b2fe2d6c4ae638d310d11662f213e599a61a234c599561521a66895e2d62dd6350d69))
(br 106
(k 9 14 0xb086115d1e4b505cccf23419e46ac22d209531c67aba2de5fd611752c26792a3325d45855d2d6639120af19e5a45d4a098e4a9475cc7948c6197355d8b2c219ea1b1a2ae5ec2545eb1ab58578a4855c8b664cf234184b519d0bda8eab9431e4664a0933199524342998f22d5751ad2762f5694645cc1844989d07b14750d1931c5747709527650c1e541292574cf2ac5049d86b0ddad6b995d09db1a51c51cb5ae619e57c478dd93eaeaae0b595e27c47aba5a851c8b14745c5aad26982ee2442bd235258d0c7089166c697a2b614131c2fe63a2e5982cc8916b0ada2e2f66356b2cd1933c22e2d6a096623e2d650cb333d7314711e1ec47c8999e48c33c5798d07931cb330d9904f96613e2b613e899863325985999e44848d49282b9aba0c323c2d42f4c327c5981666192a5785995d0b351ca199e0f25745e98eb494217614a478b314128e1495d4ab1492d42acba822cb523c2aca12ae2ea22ca315728e59aba6784a842cb512a599330952925295d2bce3)
(k 9 15 0x14e18e598de0469c6528b323c4f81648d1736245cc850cc867156c38cc98722d8d0a910a30eb0ad2095142325190a95042c2549ad2d422c64956ba99e33210a584cf0b099e2f48b8d15a4af10f0c35d462cb588faee5d4d3062d41061aeab585d4cf624bb94e14eb1861830cbbab62eab5a46246b39661762cc51d6b34d730a728e67a8253973504a396623c8f9675ac332be96b2ee51d5b0a49665058b061ace9da322d60b591e59d231666982ed8958cba811e5991f34c8b3442ea5381a6b489ba76539120c357c5754126e15634d47276598618419a215f4cc1e45fd6b17f4ecc328e2d6a08d32cc17f1ec9d8bf976618b5ade53a46057495504b31410ab3165ad5d152538504b34eccf58414a688b595b0f65986491908316ac48625192ac29c5590a1526acb1854b0eb099e0a53442a6505610a71062ad732326782accf1891568c966ba8b58c68abaeaa09171770852762accf16b1564ecb329c1d412489344d350cb7))))
(br 106
(k 9 16 0x2fc5785797b15b15e87a8e42c5dca3abe2c2624c7847a8ea9834cb314266cbd8af037b765599e2c29d82be3799e5dd490c993b0bf9754dc9b42c23637a8e069ab6a3a1e15f5248592f0b4ab22953b2fc50c2c6c6845922a48485435a41268d9491636b4a498f6341ad2150d8718f0ac8f2a4aea15f5244ec935740dab497b2ea23628c46c931492ac4588f08b485870b09261770de49a363362843794623c5588d916aea8e678a188f17206f42c236268ae972499662920f2a183586f51ccf0cf2840f2b894a5796a06f2fc15f5ec2fd1b24c326879472ac9d82e65fa36979660b52ac11e5594363c5eca18b1815f46d5d2d479684a10bd16a31e559222ea06f5d4c695631acd866d752aeae93b18f1772baba9635ec2ead0a3649866d7516d2ea5dd1b1a35ed4733c147674890f22842bc679935245d4bd8479491bc4db3209b1e46d1732ca5ec2fcceaea4a824464c892ee23650a922364a8224cf6658d2954118d2ae56c2fcc90912c6484ab8c4aba0b332452846ca52458d68406b294bf18b2ae46c1565fae65985cc8b15623c14a2857531e3799ea08634468a112a2cc518d698d22ccf0558a1146678598b514631e6b866c9b166bf8ded0855861cb48d631ec48de4785582244896a2ac6091e5283f95b2d264a8609b2b657cd70ba98731eb480de59aea2d409161c3c9752d57f56c8f05b48b66c16a45ab618746cb3061c4596aad91e047b36c39560b55d57333c33c5fc679460ba99eb4956bda8e8b82ac3562ad1725eba9472765982cc892f617a6583685f8a10bf30e558c7936b88bd92a5747902951705d43d96acd8ab51c8f25e1734bcbf22d690871491965eca52bc14a15d625750ab97e64a2e2bc9dab617e35a5c42545086b93651d7508f57489051a1e18f5a4ba859a1e478909712fc0de5fabade8c790f0ab2fd7b14713b5ecaf30533)
(br 103
(br 141
(k 9 17 0x28c684478a32d45299d0a19a645c2f4468469225a8b997765450c64af2428a08b29632e65dcbd8b9a92d986c59b1af2be6ed7b2cabe8a082ae4891e3463d8489022924296ad0b122e65f45e5ad2be2bebdac21522ee5e51903e9661125eca70955e4c90504a92f44a9422be51c324a394e2245c45e8812842f495065cd096d504bd0c6b5abc9261a12043c8584d1916254a90b334250afa5a85e855d9b17951c4995251c66c815046b4a0abe10257cb18a39632f52f2d416aa097e30e0a92f65ea825e43122e851ca92f4b502e8812d52f2848f0afa32112204b51525285e82165e8fa0b6204bc97721628e5e44090b2a59b2d414acda3207b07b0a9504a11120de4ab36648cd8aba825f9460b899b312a48c4a8e8b8cf87d0a3a5e42c5e96a6358705aa8e336624d6a92bc90aba8c10a097a0afa82bd8bd83257b505750d417e518a50bf22c5d06f3043242cc518a497911e508b297e8b90a19b50c978ab9632f69d8c3a8e1121743db121412f40f6bd99229575182049a5e5f84891a4294ecc855d89175063aeacd866d9730eb18d7ae62c6bba8211e11eba842a92af8cb97b1b12f6d78be97955c16a635af57c2d461ca3051891685ad5dd3b17519b37634666cddb422bcbaaee32e1776f465cc496ad7ab616a1ad234ba8b528d871af57c6ed7b51d5d)
(k 8 15 0x51c528a717b5dc9d8aeac216906d1ec2f655a425385dc29c4790a558559730de458ba8f6156b28369771771ed7b45c4ec4ec2d47b11c5dc3e9871411872d48f03057b1eca71bc0c11ed7b316b98a098f12a11664833647b0e908a092128431e548811f4ab28d43061cc91675045d4b542c15e1e41e419cde8cea1b0e312b197545c0b22e8fa0ba94719c5d18b24c5294e429562ea634a185aae642cb08b0b162ea2425cc5a95f2aec58c9324890ab5945d4b545c485950b55e553053956a19472148b0cd9160ab66d7508b88d32a192b29563562864ed630539564596a428f606345d15318d61cb198b2151718d29cab0a3842aca294ab0beb162b2a997e45858cab30e18763418c85081624b091615610a2c6c6916ba96a4ec8f05f9162425d445c484a72c6de8b4aca5593b3052f))
(k 9 17 0x878af9410c166c8f2c634c5f807b5cd470a3b121471ecb515654c8f0a996a6384790e2fc152478bf504cb5d41ec594ab0c4ad22d2ba8b48bd956624c123c3fa860214a5176459632d4558c784490ac582ac409595d4cb065ae661c5d4c5ace159634b4aa63125d4d18ba98962c42ac6988625432e617562d312cc66c50ccb0b5215771333162662d2b18d28cb5d42d299a1e538624ab23cc14bc0a1afe37897aea5a95f066c7b5d48f17e2ee2946657d2be14217711e9796aba8ba9732c62e657da12fd4146c2fc9d95f11755c5dc664ba853982bfa86266276408bb969165305730854c42ac262c59164eca301f452b7a5589093312a4d8bc82a8de5d9652760c126c26c8908b62c11a379764eca30bb044a666093b1eca70a111711715f295752664d85d9461ecc74bc14e9d9770ad8c110a468609414ecbf026daf1af5dd41022416a3d91ad883db322e9612e2ab9932fe61c1ed732ce346bbaea304a70499412cc282c6a625fa5e06bca764d7517f12f5d46f51c56ca38d7a822ba5f8c157d1b3240c929c2d4bf4ec5045295e14a29c5dcab85299359ca305e96a428638b99796345a853aea33246cba98728c4ecbf10a64814a5390a55a5e0baa1e25e16aba8538b397e5d45794a98a82282294ab32d0b))))))))))
(br 174
(br 112
(br 78
(k 9 15 0xa482dd534e45ed470a9b1e4dcaf8bda8eba85b9473dc63ccc93b16e31e9cace17332c32d611a20e932c770315613a4688b74dc2bcef065a261965d5410915249d8504cb59c0cb51d0f1412dca493b3ec6246246f16e2ea685611895fd37225771390b39131e56116762428c89b322d62f6c4aea1a34cc2c2998c6ac674874ae62ea4cd6b11726e57cb58c4a922be45d3359c584b19471bb0c751c31dbf266b595f44da117b079284124684a13a439c4fa2614930a585132dc9d8b98d11612823c98d59c15f684e92ce0ee89a72bb96633e51ca4851b126843ea2d657d85664376c7b42b9816e28d99312685851dc12a3c85b8a334643c5ccc76648905b8f213963da1584684714ddb42c79951336b46b58d664635c102eaa0b3ecc9a119b0772ec5ec3bb7e9c89cb1ac28c31763798d0c4a665b8cc91e18d664ab8d0aeab9899949175292b998e342c291215e1de55830c559de31c6b83795e519a230a654c483869c9331e462dbd684316615a1312674d696f2f64898d585670772c22bc2bc498c30af28c1bcbb35c1732dc950ee0792dc8915f0bb5fcd13ec2c25e8bb16e47830c3d95e28c6845fcb5b32584bd156779ee9183a5850ba9ad7e4890a9b0a65cc49571131d255c3a49151c5d4c59894cda111370430a899a11d2a48d08e28cf9672542d65dd0f1232a65dd9f356d08898af18a67dc161430ed0867ccbad6ba889b2ab98c49a29c8e199f2ae1d222589035d6b225330cb1231ce51811e9196b2dd9f0bb0892dd572145d433eba90a246bfa8e1d22ceb597568c112878e38142cdb12e8aea312d682252328ecf8a3a2637e16e4cd6b59cc76655b)
(br 90
(k 8 16 0x2ee1673449982cc9c93362d611422bca4b2a2c62bc7bb1a1a2c4848c63d410e354c65c71a8e345b102f5b16f5d1312ba81423da2607d90a5cac20c58f233d6135c2b629b2e07951c9c8c795f18f584532cc28cbb92316f2c2598918b35cc7708b12319e2f4f72ae0b36cd7515e244d108f0f725c63caf9662721e4a399e71b4211e3445083a96605acaf9391e5b1342b38184b32222223cb761ae3a59f03c9661b134259ace51851c9c99e0ee5994944c1ae33c793dc8d0971662769d96b222d898926e68423c62db10a111636269989714e0a72b385c8b344c25cd089b8976c4679ee05c8b31e5a1059172c48598b926ed88d88e227250aea35e2ead089b8c6ace2ea4bb621eee0abe5245d614684699370deb1e9d9331370c4a6ed086b9371c6c58688e34ccf70598b911e38c344bd59caf0b3316166998a144d69)
(k 9 16 0x48c598ab07d88f584614d08a6342ba87725c23c5185199e22c314718b725c28c679660a6639422ea5cc5dcb49c6172b085d8a117531c664a36847d0b3035cb925c558b30e933251b0a2222ac4f8a30c2ace684b35cc30ab389f05999e27cd3146b081f56c5850d36846159959c7495e4682e46591a2545cc3b95615e5085b8bd1991e44585e95e5185b8c71751163dca30ad97232c5095e3d8718af17605d614b911e3ec5096e2bc1462ec698ba5c8c2851b426281acb90ee23c658d12356708d3a42dc508c50a32e45dc7d5d4196348249a25e92e2ce2ce699870e30919722848d2bd690b91de5843bcd10d132c2dce333c850bb02e94256cc29122d66785db561610b71764495b11651b0e15633d6315b0479420b713ebb9372f4890e333cd316b0970cb284b703e8f211e7195630e332d084ed8b18ac28c7a465dc5845ac858b731e2165acc766461cc51e4246c790b22ca3014cd71e41e43b99638c5e887097254af0bd18f18f5bc48d5f0e333cb70719121c6478cb2ac579a6b38718af1120af16ebb85785d614973a491)))
(br 182
(br 156
(k 8 13 0x19f5ad230cb98b6946352332abb832acf9bf0f333d6b0345bd33d8f079ace0cd93a654ef2fc376b597f1bf67c34699abe0af4cd8f06890ac69ee91b3202cce362d5f0f74ec6ec4eda31d166d671af05d5cd445a31bf376b59ab13b31ed6aee2760bf67d6b0e31ad33e87857871aea5fa22222222cf9ce1c65bab635a3cc6ed750a119f17728cd113326c0af214d1634f7060b5a2b6cf8933bc59cad98e2ce7dad65fda331aaf8b5b3e5dcf7274859632fd23624624bb95f15b2f65dcbfb5a33e09d67d2304eb3ebb9de15e57cbb9c62d624666cbf0af2be718c4aee17738d8d1233cd6715b18239cb58368c55dd1319f0d1afe66ccf826c9d62417f1ae59c891424eb1a918c699e0d59733764e84e8b91b58d5dcf770461c18ead9576246b5770f18af316c4838dbb66d6719b0e35dd130cb8d69a2b3b1e0ef4ec62c62d8f18f2bd673dd69)
(br 96
(k 7 13 0x2c63cc1de3dd6748c704889a12ae2cec4aee17e33e55c5a9c62fe7babe1f638c5ad572f616e3766b8508dd9f64d8ef19b2a6719ee1ce2cc66cad8ab2ee718fb066ce32ac698fb26d1351c2ee3cc444e359c3765798b18b11b0b9136c496af38a485fa365ad7b3dd3b073a2603bd231233dce5b1ecc95748cb39532be51c48d8f6240e76ed8911363c71b42ba83ec26cd717e17e77a46246af8b4826cf748d8f5fc1ee0ab3dc8518e5fad63cd33)
(br 72
(k 7 9 0x344b538ccc8fb09d48cd11c6a4848cef4cca0891a46abaeea4899aee4cd673bc449770daa49c62ae4442bd6b4eca097e35e5dd1b33c33d470cf15719ed09ce312ad86ed470b731e2bce35a5130b716a4ec28ec48b9871a8e28e44b42ad831ea38b99476857725ce9)
(k 9 15 0xbbb9274855ce90e305eaea74b2e0f2c7b4204da467b8684fb32e38c39d5b5d415ebb95b3a5891671d231665c0f2c7b420a1725895d42eaaf9471bb5dc1427b97533c2e67ba468d8ba8b3865d772ea4485f9972e6679ee1862cce95ad4117f0c4b465fcf70f76843dcaf5a41ce1567187387963d752d61e6918b387385e9d25995e1ab5ac57957038caf6257556c55c57ad231e336625471e631218d5acc48b995f26cd70c5ad65fcc489b2fd233dd330579c656c5acbf0c58fb48c35ccf3dc46c6ecbf5a45a448cb4a365ad674ec55cba828e57d1b312d08c92cc448cf0bf8d09426b4f70f71a1285c91895d52319535a2fe2fe5fa461953dcab99e067859aaeafb161c6bbb423ca921972e6ba8c597544cab85f9de59c59c45d6318b57c55ca0ae616f32e5cd752ae998dda8e1335cc2ce9997eb59d2167504f30f30bf3bc17e5cca113b344f709d9a2b385fcf71e41575249b28e29255cbf3a4039c9b284a31a2ba8508ef2765f91314117e28e4d8cb97b16ea485fa76157525733a4b30cbb4262431259de150416a89ad6624ba8b5acea088983ca825b8b597e7b8a39ce16b2fc7ba762f62ea0bf674c69ee1ced687bb42f0a9244aee08794639c61d1351c2ae5adc905d5a131222ee4b2ea3822547664e905ace9684c49750abb16624bab3299ab619919218e448df9de266b3835cd13765ccf328c66c32d332d65dc5ad3b0cd941050b3299aea738ba9f65f85fc5fdbb1a24d857d7f1331362ce62cbfb3edd86648963457c57d7f18d2bcd1133142b99ae04b95e1865e9a25ccef18b3465dc624bf9361892826646653b6ec5fcb58dda76e4b1a18d5ad9f0af1772fea4af615f2acca99b0ab5d457c9b0ab5ad332fcf748c9d))))
(br 92
(br 94
(k 7 13 0xe31ee1122e84d8bf1ce15e15e4d85f9161365dca33dd2305595e34c25c6952319e5f8558879a67185f9131467388b8930c23f86d08f96e2fe499464cc9705f9372ced0a467b824c973a48509b9a626ec38718918e31ce9cb5a2461c648caf1390c4a7271871a824dcd31233ed670e31120af38ccf44c910cf16e19ea38bb9d21c61a6a395e1235ecc589184da8e578d339c31eb0977063d614dc68cb09772fc57c2fec7a6e4da460cb214cf3dd21)
(br 54
(k 9 17 0x161091891ac2d0b1e6245a491891997624c781ed2304f922b58b5aaed0a662d670431291ac29d85d459d57684c903edbb6846841ed751a1484685c16146945fdad3422fe7dac2122c48c297565d470f718a7046858908b0a63ec4d8c79a51ce489892ae91a72266156b58ba8c7b0a30a5a5330c7aea55da118f5852308d21e136698918d32ac3bc918f722c4b88788f95651a8e05f1369983d8d30b3226558fb136a387791618948cb5ace2463dd3b30426c518578a31563cc7d84852339c1d49b1ec305571d29c8d21821ee2fc5dd674dc59c7ba7650448c4cc4dcb3a464ecc163c07ba4660a765056b1921a61ae22444ce30ab28cc10698ea22c71aea3a5470f316b48c48cb38e363c1ec47c7795623428cc912e2463cc558f722c2bcdf9ce1462bce30e30e356cd315b2d65ed0f51c48c1d238ca35dc2d26484da46c7a6e90b3a2c23dcbb25c59cab07b1563ccb319e0974dce31412fe3cc59c87a72b985591228c9d85f85aa722723bcab07b99ea087485d4ed6b1332ee2a6ad83a4b3504b493b3243cc2d4e715613b21e2acaf1de22ca311334c7b8cf0e7224156738ef12e28c28cf70a32bc679c6a385d4909ce1a6778738b393328277ae615e242362ba9ce0bf1565789caea46cef28c2ec4ecab0bf0ca448b3ae61565185f8610d8b0a9c8b3b12a085a9a67ba4642851cd704d89c8579365a8ea272879ce0c4a72ba9de1233bc67ace1822ac1ec55d8915654c2ad5f0a343d3938c2c26b8bd8698af59cef1c69d8136ad96a38c56d3b3a511)
(br 46
(k 9 16 0x6358908546c61276429612e21670a13a53b62434da12ea15f3a4baa8e4cc312d21772461885dcc292e30850ad20d74eccf3dc46c46d6713717e12e33d6718d2e6779a626e1425f96758c6844dc973a4910e303dda148c38c7496628e3dccf2d4628f20e92cc4f85995734c888b49422be1ee998c52ea4b8878531693ec0fe4ccf72ea4b86987bb1a2258919e7991317e3ec748f715738cbb2140f2c39751852ee7b87b9a1624a31691853822365190a30844cd3069b1a2258911b28c749220f31d242888ac610a8d8e09425d4b54e41e41c64b8cf3dc5acd30851a20f23dca34dc34c911472ea1714dc3dd750f726ed090a284b50685c110a18459c8d2ec13625c7934c3dca31221425aa720a35d45a8558cb16e146919ee99a422e25a451c3e8d1484684b514734228ee294618f2ea316ab97768438c5bae29b826cb70be12e27c5989b3bc5c4bf4cc1ce3dc71b126842d43a8b714238d471470b328cfb1671572142ee51b3a2d4624a14dc3ec57c5f8d72d451a7617e17e688b30bf146778d087b96e4fa66e88b097f0d08fb63cbbb3a6246242aec48abb42c79775d45fcababe1c161428c2b8cfabec481eca3189244ab871a422d5a11895d5391753422423424bb0a5a43dc55d75625470f71469d8af84d8d0ac226e7993e18f484ba9893bc57cc496b2fd33834c1)
(k 9 15 0x1e61ce38cc105096a2dc5cce3112d282c23d90a2b62c29183d9c65a85b877a4660848c85504a31b10793921e4b518f2460d6843cc9c9a16b46858d0c116a28c2eeb499d1e5c1079946244c559c1c6764851a1123694c101e4c5684c6ace244950af1612d41262dc892b616a679c61612dcdf8a10b095e719828986b8b31e61ce6845d4739a148c5ecb74e41a291891a66304ef09316e718b495b1576842ec5a9921de918bd8e32dd370af0af5d45b8bd9ce1a2304304e33bc344f30cb1c6b0a8e908b48c11a12d25a82c2baa4613b585770c131635ab0ad2634650bb92e19e5a8b08d71de918b09a116e6089d8b728eb4b5e18d2dc9183c96aa09ee07785fad23c8e934c2663c869ad27b82c2919ad1e63c83c9ee08524ce92bc30a7b86496634c34d2318b30a9194734c51c4995e19248d330ec1ee5b8aba46b98b1899832c9716648ddb06eda126691ae65787442dc97614b88cf0e919ed09ee42824d39266c6a421de28e718272908cb34c2ce7795e3d88d92128e242b38b72224b85784292e7485799f1ce0af1e490ace919220e31e433cf7057d472668984ec931e6b385acd33dc3116b2ae15e39c718f71331eeb990a9081e4b33a44ed112d42263bc719221c65a834c9b96a7b8b48cea764dd670951611c6898bf1ee9981ece70e32fc3bc79aceab8584d08b3ae6918684b3a724989c96e2d216e5adb116b2ae2d6b9b425c5330ab1361e6458e351d213048d))))
(br 202
(br 62
(k 9 14 0x1471471874e4bf9ae2ee5bcb48ab98231e5dd610c15fc5dcb34dc65c5dcb5a722ee48d7f0c155c2d2b59a1091942999495ccef17318f28edf825d1f1733bc6bcaf0eca925c4a13042ee5bd9d2ae5acb9b4218f584bd8bfb7e1772c662cbdb7edd973142919e62f64cc585470d0aee9c8c5847982ab9c62ee266779490444ab16a718fb4ec31e316b08b0b765cd23123266d08d7aee292679e61e60b53cd615056717b16926cbf8ad8cf182b982665a91216a608cf0c12bce30e30e3304304b55847da262fe51cb0857a7231a4e85b8c917316116e3c93a14613a484bb16e6884d942918274bb16e1ad2757722434451d7f1a1292292bf9120d75842926b9122922bcd09a22fe50a465a85242d4af1e40c25a9a216a5099e1425dc68c2bdaf0b09bb62d3b26e2d6998b59425a89c87b485691372422d6909376c4484a393b584af0718f62d5a11731472e6bfa922ee276524578a4aeed8af617f5242f6a48e31ec4ed6108d62c5dda128c2bc5ad390af4ec9bad23625a5991732d65fc5ac8f17f3bd33304f7)
(br 70
(k 9 16 0x171133664d0877ac21e63bd211e43cc136908de3ec2ae248fb4dc55cbf87b96e1e6b3a661f69d9822460a335cc13441c62fc5b90e1766882644cc3cd57304872cc242598bf17638c5b855d2134451c9d8b71c6608609324d81331ecb5a4259cb317e0992cce905f9de1d23cc51c748d09e6909662467b8e31e426616637a422fc484e3304af21444c798f7079a82685c91611ee684790598f2184e90e716717e998599c60f67b83d9571243dc3dd370af2ae9993b28cc10698c155c2ccf31473a426cf70c134271838d772c231ec287ba4618248da14dd216742fe3bc793123a428ebfb32342ab87988f97f1235dc59cf328c44cb3aae2eed0851d7f4ccc11770c105ecb31c6a38b726d7f0718b75dd574854912309ba46cf833234d2343c21e9193b6b4ef0b734271831430ccb19e5186295e13a5dc9d84ead64dcbf1b31776841ad8f38c09d48cbf060afe71942b3833d6b1424dc5ad331a151c26eb08bfa8e55ce316b1572d638cc114726e69871b0eb485fd471c6a4858d3704da6eb0877aae16a718d09612fc4dca3afe73a4230a30aa38c296e06195ec284d96e3d84d8b392ed0825caf17e16725cc30772dd773a4910488cf97b2e69c97f09d55d230bf1614dc26c5fa7226e2cd7f4842244e4c12f689816627523276d696b06b4bf274911a6918cf0a48f2598525233056713327219e65ca3891a66b58b5865a8e2cd7f0e719e16661aae909de18235a246b385f982488d33ec2cc55cc10ab12332c5fc5d9a215e1a22ec5792e4d8a39572ce59830cc12852115715726cb39467981a14e5211232745fd336bc0c6578998bfa42d79820c15a43169ca42699ee17e2dc51cb58851a12923923c8d0a424e851db1312308d085fad616e15e8793b186bba725984e4b32d612ad0ab61a14e4893a469)
(br 78
(k 9 15 0xb597e37e59da11ad3425b8d69ce08b21626c9996e3165fdbf2761362fcd09614842926889c93b16b4ccbf0cda92908909ad584ef48c6ecb98dd9362242ee3a549133625ad1231de222224e967c3bcc488959d5b13b1332dc888174bf09997e445ad3bc315213041852e6918d314c5ac59d3b17b31a2ee1bd9f48c0dec593318ad697e2ee25c608b596148d21139136266449612722dc9db3e3364cc9daae5f8b082245b9225fb5a08909bafe584aba465f92a2c2142e08578915fc684de8c155d2139c31428cc10312cf8c52fc2ce5f92a9192216e449f626625c5984b8a148459cc13cc34c3d89088925417f26ca11bb1ec4cc3d91224269a4607b284c13dc1964e44798e26c5dc5f8bb96e3426258525c5c49d9330b5a424dda11472eea48d0a7230ac49661893424cc910454e4893a4690a30952ac28cc1161276628b08c32cc26643cb39225191b48ca993b0b3a76b597e13348cb5855a8e5252110f2ce1365b84b88897e2dd7717317718e5f8cc85bb4244899936ad84988b97e16e16eb39a62d61e53304d96e7d88589f0bf2dc972cce909904b8a09332cce91a28782bd230b328e3450f4845f82465fb122ee5ed57139614226a3afe2ae484d11412722ae484d126dbf1232ae3a53b0fb16f185185332dce70325bf27659c970629ae26d2312113628cc13cc524cf98d03d9462d69098218934260b0a1825dc5ecd097367c4ed8d2664b87d83f9ae15e478254c33bc4cc21599282282b08d32fc4ec5b818cbf224688c126d233dc41)
(k 8 12 0xb73dc89166314851a133a312a488883d957524890ab93321c850f710a2dc4cc890ef38c9b30437e2c69d8608a4a1658cb72fcb76852133e4b8bf0bf2dd7705b97e2d55b09db1617ea499e19e116444bf242609c605bace17e2dd7738cfb14919610e5249b97e2ce26e5198214234c518c7484ef13328e13e25c5b826e5d8b7225a11875257717311226c27c508972fc177684d32dc34c59d1b31c09b1ec71b42236a496a16a28e4b8bf1122dd8956ce92444cc2cc5719e3dc484610ab9421892858b14726d7f31255d490a10652ae5f8778f726d3309997e28c28cf7224c11690bf214950e91ce1d25d85f94617e55856c4b9d25b85f85084397e779821829992210a116214c131469))))
(br 222
(br 52
(k 9 15 0x69456d71147614112c28c26842fc16e59c62d3b5dd61147059b16b083a49996655d9717e187584c79754dda117728e3a2b5b0a3c86859f15b15b28ce70628991425dd8516b584614684362c7b0a628c598532e63cb314279ace17554c274b3ad62ae0f26b4316d0ace77aee5f8bf8cf05e936285772d27b821ed2ac230e62cc782fcdd89b1bc61aeed08d8b0a74a7262cc297f2d62d65793263c31e918f212328c4b8af30a2cc8d0c598f6849d068479ad64c865cb304cb422dcbf5dc1a324677b162d67497e65da127465d8f0e298f265854e417eb8939139614a11612ae24654c1d2bbb421a148d8f2e24c8b71692e250863c265231b4bd03a5a12febb85fae22eeb09852753709906593221e34cb365c1a6368bd26c65cb093a132c28b8942a3a421230d72b67393728c7d83bd6916b31ec286b9371de1de99b423427dace1ce1322744b9ae1672acbb8518ab51c23d6b13a778615470e75dc779712cc6945a5852843ccab97f17f1de458b48ef2e2508b726d210cda722ee5aca99de2ee9b8ab8e74ecbf0bab425c454c5d45a490b42b584d8bf5dd3928e1a55a41b4af2e29d8bd98f2d62d6d085f89b5d5333dcc1)
(k 9 15 0x26e4e456c678b30c72f4ef1b12ae4ccc11f619e0c228433c792d43bcc13cc43c694c138c6842b626ce751c48c48cef4dc275411a11a13bcb0a720ef30456d0f3ec3041d450aee33c285233cc51cad867b4219ec78ada7215e1e49c81e4b5505771827194605aca33cc3bd770a30559465a4ef63cd10c91e61415d4b4aee19e5a479b1ecb83059d5842ee79863cf34cc2c25a89d505a10d10a3274fb0d0a2e2825a93b0d096acd85d5a163c609c6b382d4a10851692b64591231e47a82ba99e5dc2d228eba8c78cf684b52242ec990b519e16e33c792842d4af38c26c51c9cab64e8ad8bb9c631e9985fcc79c61c655a8e2c238d373042dcbb8bd1472d42c2479827da262ee0c13622c2bb9ceba8b0b3a142304284609ce6b5690e70c1585710bd16b1ce1dec5aaed0869561175684b88999231774dd9d2ce284f30bb96e4cccd9a12a62ee2aed0826d335a58f02dda55dcd0a7218235a5c4bbafe584304adaea3365dcb095ea39c690832c891a216a5081e5410e3065b6238d41079684b52424ec2ac50a72bb8a08a3b624ec3c9392421ae59c7799e4b84d8ce9a109d664d1142918448a10a113b142224bd2d42d65a8bd485690685a30bf9c6cd97b51c136a38719395a58f1610ef4e4c5aa628e65cb0ad617563c59ca9b429b867862d693bc5ec26d692bd3b0c799b5fc5fd672f617a1c5750ab5ad33304f7))
(k 9 15 0x5ac5ad5b0c59335ac6255b2e65ecbfa466b418b48d6b30a9d833c1e469a463059f16b4ed7709717e1561564ecd1304344cf1a118629267ae615e28c6589d99e30561133276c28c2855985274614af0c7ad62ac508955cd1b182634cc8b5b4231e5aca08bfa92ce863ccf16b4cd731410c7ad699b0a518684ab17731263cc695e31e274a35840fe5586f0c14dc5fc8d9260a36fcc68c6b4231acd837ad631a525772745accf2fd2359c4ec5cd5f35a33ed085fcb702ddad4e5a10d6a720dea4a22bb88b91b2222dc26663d172766082c2d0b0e634c7862da12765258930a6788b93b1a366d5b1b1139684316d8b6a6b42bc698c1236ce846da133ac48625396357759c4cc4cc4dd7b57c24c2ac2acbf2dc5a8c121ebb85257756c694c48bbac65ec28c47b365242d55f1a119b59c2d55f504c799e16a2dcbfa8e899c60a4aee33c684c1444274cd9892ee9182fea4aee2b657d391614edad0b195651c2dc684d293a1566994719e448bf8625375ecb08bdaee2ee9c8cda8e608638625391492dd771570b55fd4756d1339c3569183445fa4634630eb98b98cf6353968448cd09572d618b684c6a72bb826cb0a465ac67b1e0ce98518291afe5ac0d36156b685471850bd96e5249c824d3916e6eca399d685770305375858f38c19b48d7f19d5dc5bcc5b422c6634c3a7219d30a9b89bb1e51d6139d21))))))
(br 94
(br 144
(br 172
(k 9 14 0x8786096a182558cf3443465aa8e28e2ac978cf08519e2d55b12f0ab5cc5ed4703eb7a5a982c382bcab25e2fc59a661161ad5ec38cab2d44d8bd8bb1bd26c68491132d181692eabfa8ebd8ba99d5cc5d53717b0b32ad4334428eba95f17538cb0b265596f038d97286cdad2071982cd9235cc634bb16928665c2c2de99764c64d8d5ed3339cb58af851c4e4c326d9b0b52ec2d4cb1435ec1ad1866093622c26ca398d5ed8717317313651c9786789750d9b1372865d839c67a86bd867996688b39970cb584246c6943344b9ad61c61732d459cb995609b11e38d755ecb598218f5a432c5faf64b8b585faf6918b5b1a999ee2d232c196b98c356c2bead84bcc325c56d3326c32ccf1331365986184bcc35a4b58695391bd5ad5b17b1732be59830d6b56d3316716b56ccf2fc67433c59b7a31ac985d5bd31abb850c5d5472cc67ca399ed08598598c7b463786790a1a350d9d0b35dc6958d0b326d691a12d22ee5eda5034b426f5751332b6ce8d297b63497344f1)
(k 9 18 0x14735ce70389e22ea12e789424d9610b30d726e16ea19ce6881823893609b48c609a2182509ee13205189b63c468de2844983593213628439c9951c284b7304e3025cd09a23c58d0679e263450cc1664674c6ac225e2dcd0857d6104dabe9984a8bf17326d390998491ad6b48c26c50aee7b83046959963c272d2aee6845dd8d38c5a432638b422860e23057f0c15ac5bcbfb4acc83dda32663c49b1960e25f87b8c1345690359475a4e313a17e0f14cc9b6645bc5fd47099af651cb7ac21ee63cbdad20f75a577695ad18f13327264c3dccfafe91891aee06b48d6b0b5a86678619170bbb425a49c9a21ee5f87bac24b88b8cf38d8d794910182718956956114368439c1ae4c8cb19425ca108b1473dc6189906d39c684c78c33c49b0a10b32741bc990b58d630d2309996e4b97e11a2fc2bc4b9ce13216e4b9e26882341a651c3e8de4c8da31e175684991a12345b8998990ab21e3ea8e608b4971284e36f4690c312312322cbf14716e7185992339c25c51c24668b7e43c5b9ce0b319ec393316e7196b2bc51c50d171865acd30689262f65b8a199e19e1b44297751cb5834a9c854d335d4bf1ae0c35844cc9b4dc1674cc6b5ad233dcb9))
(br 156
(br 182
(k 9 16 0x618cb0c78c121c5b861ab218289936186186ac8b703e94632c4888f33cd1055a5e50c6b8b708918f5cd132462e668c56cd105991234467cb9b2e99ab27382b618613abb91b1b43445a99eac8b717531233c694ac9755dd6b1672b2b49e22e6266cfa465f89793318d06d56430c9b0c14bd9705089b182cbaea23663c63c42aea17748c6093a2363694625c08f28d232746341b5a524460ab22d6564b390e15625d2f34432628da50d110eba92f5cc4ec9185984889d48cc312350448c1229186d274b484bab6146679a25f9de136344c38cc8b5b4a428bb8cca4611248cc32742d65d4d693a6944b87389711210a694bf33c3445acc330462c62c275992eab58cc9a557d2367c5ac62cbf8cd97f05f9de5ccbfad62feafb321dec7a46998688f11750d163c5dcac868b1ed28dab481a2c795922445c44ace2ee59cc7ad21722ce664689220b212e4490a2d657c245672fccf09d11a1365084d90a10a18634463cb59ae4e9672241993ca694bf5ac2fd5f31e12e35c5face48a46c69ee1e91bb08965c48cad97ed6ab2177112e8b1a0da23612e8b9411865ac16a658cb98f35cb3a4632ead9125cc2742ee4e8c20d2224850612d4bf6e4043c612245fa661368b93a11242b32748bb857c9305a885b4649b12e2826cb534a19ec697737e16ad18afa66ac85dc910915a428c5585d4ab304d1444e3)
(br 222
(k 9 16 0x1a2304978b08c144c11ecf85b9ce132878a138c0e3684990c22841c665c873042ac438608ab3442bce359c3052f3bc2ea4b8c10ba92e17725c5590a2d22d699982448ba9427b8498508c126c5dc6658f2ea688cc98d1695d56b3c463cba8bf25e16e2d2c785b98f5d5330baa8635c62c2fd7f17f09b50d8f0d71c6b38de31613acf9651872ead084bb1e5ba2e0bf5fcc309b17f2ee5d4f71752ee7485dd171861ce4c97e9183c46511206d26433c599e23dcbf0f15d40bf5849d05997e43caf14274ad6348b19672ee112b48b39852d21966ac8daeec68f898531e54d75068ace186bb868ad20c358c3455b5d41867893b17717e918e71c64cb46132df88b27659c2ee68b1a18d3c4739321ee3c5c31b4664274c33421a226c2ea688e31f59f0e30e71c656d9f26446c9d8688a13766788d966c69462762a6132cfab630d0f0449a20fa788855a5870992c221e182559a21321323697e1a21a2cc98d04c97e345853c42fc304690bf28431a698bf224f70bf24643ce95ac65c48c2dd531976fc97ace26e33e246cbab6ba98f169167614b08adaeac38b083bd23634ba8284ef21e06d1667797e3dc78b0a63d6b4cd5911b0892ac4d82acf70752fc748e71c6518584a31633dc2b6999875642c291ad6444af056caf39c38c8d94615e2361325a4b0aea519de17e2bce905ad332bc694a30c29612663092e0b3aee4cc9722425c4599e7b90a5c8348918971942bc1163292e22ec297238c2e4519a230a4e8a10af14627425c658ca0d6598e3184e1)
(br 198
(k 9 15 0xcb17e59c448b38e317e4a8254bf0b725e4d8b38b3b5a4485f9670f7224e35dc344276d69672fc1c95fd5f04e97eb58274b75cc2fc68ace7ba462ce17e14326cf71a245c888b70d35acf722422e7b9c6bb8a985fa36236b385f8d35ad690c5ace376bbb4259d532ae316af97b05b97eb599e09b35c46c2be7bb3e1426fc6b2fc4dd6713713a2d6d29de91bca4882ce2dcd333c184970f722425d110f719e5a45d0bf1c615e4b833c4451738cd30af1a6738678459110ba9a249851a2e1749992e7b8e92143bc2e84d9112d67b8da5c85f8891972d63dcd11234cc6e5692c21bb2d5d905fcf7376448bf96b1776ecbf0913cab0b421121126884496632e6785ada32f691ba23463a2919852d2356bd8b59bb5dc6858769425c738274e767c35d1b0b530c2742fc4e93230a2d6919694ccef1971870c28da4e9de13a8d9a21162764dc5dc9b2444485189189b24413b26c6d1124b9a2091123164d1266428614cb8d116b5fd2302f9a2bb93a7b91aac87b8718b5142ba83484682490a2543e9a216a1de32c5a85bb16c28c3ad23292e2c20ca6b84e8a332c0ef2bc6b11e32cd148c38c564d12cce1)
(k 9 15 0x2ee7b8e92225c89d16a177274745870b546c1a22245dcb1bcac486d01d5231125c868d237242d2b19852fc688895acaf82fd6b665e5694f71a531234acc804522473b4af2b0a30a788614b51172ee68c62599694e344c910c29892e5750879a222430d2308799f5dcadaea1236642d6ccb0e16b5cccbb1ed2832ed1b4ab482d569087afe21e27587665a111b4edb337ee4b464cc2d416a63bf2b193a3a45a82cd1b38c6850f1c90ddab65cc9d67c63cb5a66c3838cb5346b489190f0b32fc448cd92f5ccb1b321b9274788d18ef266cd8d1b66e4843d8f6ac725977e47659f332ba89195b2d236663cd0ae62d2b188f97309d3bc18646cbf2e63dc77b42b58b1ac2d2b0aac82d27b92a185584664d15640b095e2c9662443e86157534425c2cce3284b506930a33212a24424b0a6893a7085845787b91128c1fc8787b94626411248c519ee6890a1231ee36ad231261c36aea01267b92e16e48ca33443165ba2e428c25c8d084c8d1624e881eebb9997949d0f10b717748c186bbba219638d5f3dc5fcbba5e12a2663448916561c0f4369725f8cc9891172beb187bad224618658db11ab68c5847d132246445175dde569444c19e22ec49532ee898498d671848c8b1c65f84d84b97e7896a48867cc993a1855dda505aafe2c6cb98f5a4224f8aea6640f12d4c7ad22d2bd831d632d25ed851632be5ec7883a4739121844c96a0897e4d15d5a30d2aca33e6945a8b3a1ec28c995b5d454c57d5b13b2b6598cf5ec34a5d55b19368c43dbb5dc0bf38cb55a5870cbab661c54cadb0a2ce65cc28baab61d234a5d4ef48d7b0cbaeab4a66ac871899832c30a2e1f4650ab38c8513a0519de4282bd8527415e28c5d8cb214215690852b6122b4b4a0924e92e146599a21c612e25e184b3344b5385ad))))
(br 120
(k 9 16 0xbf63541312bb842b3219631a5f9670a1aee4bb420b72d6ccab60974bcb58bf96b4cc9bb0a0c697e50ccf0a19a2b48d08f726c2dcc792f1690b49eed283eb1a31ab39a20822846341c96e5f92ef292264cb74ec5fd3323617e4cd6b0d150c1365ba5eb8859d3317750c2fd6b63434450da15d45ec5ad8d0bfae2614b5a665d5b112f23625e4d8d888d9a2d6975133284214baad6b48b885790a2ea4c91951c504c681a5ad5a4cc8bf89301c92e7b8116c696950c4dd710cf5057518f4bc2ce60850ca333c599751eeb59a20c124c7b92f0c110e3dc89860a5ec793617f44c2bd434647d6f446cc4821e5983e9a2d0aea1225b845c2ee8b9412a6d09360fb44cba9bb1175cd8f0870b73dcd150c0d292267859ae634541182b58274cc88b86349d332af9663dda107bb12b484388ca2637ab48f763c2d25a89b09b274c108983bdbd59cb307796631d930c73056b4cc63c7b8c48932fc63ce91675ad3b1a51572fe215990cc942ba8baae62f621c1f44396a10f28ccb34423c344cb3dc74a8eb68614c38c3a3e8d85a5853ec2d430c3ec61a32de8deb32bf88f8b4afe64cd111323e2b65ecfb0f8af613a39ad2ab62b65996d34443c43d875cd750fb0c696a3ec5ecb4857b1ab5a3211e5acc38fb65c61c7d93632632c7388f88f12a304b708b16e678458b72cc156458678b32dd8d345431731a26144d97519e634b487d92e978332adb0e061a1e26d8764c2cc4d8694ccb26d1af61190779a24d8bf1b409b5fdad2d42d6bd98f6942fc5b4ce9a22fe7d90ab483ed690972fc5fcc39361f633d9317f17f1a2b48c9ad659b1a9d85a8c30c32fe688bf97e31a5a430d7f2864da6e2e608f1debd97350c3043044db265a52f0b71872fc2fc4e96631ab484298231d6b4cd59)
(br 186
(k 9 17 0xb70b7166738439ee2467787187b99710f1f67197163c2241bc559c63bcb351c16e51ce750c584246c7953684b8a6e2ee63c91843a8e17b51c51d7128c28cb49ee0ab45c28cfb50c51d2f2d6d285082dc9b1427b8879a238828e4d9690ab0d72bd333dc21c879c61a226c344fb087a8e719462863ec7b8c790f38d2f1a5bd1890ef5ac112898439733bc1366b9ee99848c16e3ea8e4d9f631e51c558b71f671810ea3a1e688b49474bc4cc7da86b68718a99234dc15b51cd109f25e7d96b43c1de9b98e0c3ae656cdd9f64dc6896b5a430c1467d9de26c718b690f1f668af633e5a463a8616d2ac66c5d84b97356cbd84f9ae73844c891c626ca10b7ac25cc719f60f63ecbd9de08f2ac509ee2c26ecb987789b1ee1ee6bb2e91a66ac9822c238c44c35863cd0a267184790e448978518448d646ce306f21cd114712f38c4bcc13ec5dce48a0b720e21b5a106b4890a9912c7a8e1c5b10895a4f7071aee3045dd690892d230468b125ac63cad85bb263a4b31ee11254c9b0bf9125f82dc6b9ee6081bc5b9827181ae919ee39c2cce328438c7b9a2d082cc71b1e2467bad2998784891821ee2242fe65c893a4224e30e31ee21cd10f71365ac7d8e3305a1026ccb1ae7b826cf73447d8c79c6b4a8e1a23423423a4684e32cc21e748d09c619722ed08e35dc890d748c490225772462fce9185415b42dc578b31ee56c73826cf7304679691c61ae18f3ec9b2c239ab9861c9b39c342c39d20cf6947d98f1872cce30adb4a6143dc719a13e2d68724e35b4d151c3ec7b8bb8cf38cb4a5e3463265a4919ee2ee66cb898f37a02f8b721e30912265ad3ec48c284f70e2c68e90af16e71a6e064ccba464489207b2ccad857a4616648ce918435c598d130426e91891ae617ecb98f3dc2da26cc1166719694cd59123027d691ecd712e38c38cb303a8851ac17635da10c23e81d4490c21c44e966688b484b923194a1384b5)
(k 8 17 0x112d0871b5a1362323e885675592da03eb5a7b87d87d9eeb682f66151b2867d8488a18d26896b565a50d11590369ee146284e30a421c7387193356426c9b9ee448fa1c61c626c77a5e1ce28e63cb39c65187186891a584448a13dc2fe46cfb2864ccb58d1564696f446c608bf0af1892fd6d046c6096e2bca39c6978a185fa3611658ce726617730450ccf1224bc7395eac8284718d110eac8a308f4bc2225bcbfab22b2578579461c65852f2cce108d8970b2689611c622433c222c78d8afe448448c2304388a10e30e35fc658fb16b35a998a9b1a2669786349b1c46b8af11216e689336b4224e350c9b922f282e6d69a3236a3835aa3b366854325e376bb845dad28e54c99b1228e48d3b026d4725ebfb1eb684b85789f35c48ca38d123c35ca11c67081b57f1b764c3ed2f1934dc5fcc98d1b1a0d719e688da2c6c3a8628626e46ca1afed08a394330e57865d4317eb5933564f72d569)))))
(br 182
(br 120
(br 54
(k 9 16 0x1433425fc68418f2bed5b423dd3364c64ca1b2227664c6857f0a3afe998aca86de98917f28663c9d9f64ccc11922865fc3cc5cd432fe62471173136428bf2d44cca39432242ac5f922b48cb830c9d564136598c163c2d24496a1222d4e297e9c85a89b0b30b330c4f8ab0c71ce30c9b09c93e51c6284f8e71864dae68984cc5a8c326c294778c788b35d733dc63cb5ace2fe4e49d8734275774e499ad6126294b50cf04eaf661c9c9895dd412fdc10428c68e65ec9c96529464cd093a14a2365596a16a06759c59c8b2cc4e8c121c13a9c9430b346c30c58cb321d911392ce2b235ab491628e31a45b221120d667c778c322c4e5916f43bc64435d3b33cb3a360e75dcad8379664e8ac8b3a72609462b246c322dead61122362ac9113a1895acc8959295390c6b42624b48b598299859d6b504bf0c10fb1de26cc313b1774e4b497e7b9a210f3441f68789b17f2fd871874642fe50cd15ec5ecab8c385aaf69d8c38fb2d646ca19190f773468b260e4ab239a898f764d330e4b2ea0b4ab88bf8c928e07b9ad704acb4a6242943ccc6ab2e4b265dd49)
(br 78
(k 8 16 0x2ea654c4a922fcb51a227687844ca3b3252533089aae1a25cd750b3b1a196166c59471bdbb2e65987b8cb17e228599a2bf844d191a216630cbf0b35cd6b0e90b334589665330591335c468a8617ea0b420998998c31a44ec891131d2266ac96639aa18cba82d2ae20b74cc5cc564b3873a26999661665ac9d9f613916b2ce9996661b3210b37e5298f0528c221435c738af1ac294975642d4f710e6884eda510f06186bae689a66cc89990f344344a3304304654c494a3c20d16fdc935a654345990a563559052b8264a92c980b2ac9a115718611230c745734e56b2862be684c488c97316732c214bf5ac2fd594cc28cab843d975d4bda8ecc82322fd6b22e30d5708c9cd6645ac665572fd3337ab885187395f24c28c6f0a330c2d699842a725f857a8e68ab631a62421c684f73121eec88b597e286ac8c6a926889c99122619626c5f9ee18d34424d3959dc113b28e2b29cb5a1930bf55da55c577)
(k 9 17 0x284b55c428e8789131a2d215b34216595214166d082765297e14a598cb2144537a998214c90598c7114a506394a56cb497537a5082fc5b90a48a2ecc86849b0c12242365944596a16e2fc8d88d9672cc0bf46c312d46386b8ef0d72ce4e4a199e3dc8b63423cc78458870d266d4733a16ea19415d4a505b8bf05fa7650ccf0b734244b1a488224910c126c0bf2dc2fc9326cb30498d622c478b70b728c2dc9b0c131c0c2438679462fcb31925290a6886899319b157326305895d41bf784e098964d8d05aba27045d5e118d725775241a14640a564cada662d664d7b1191875cd1311b30e3059f061ca34ecabb22d2ae2182232564c89421647b84cda113b5a58d37a0899ce598c719616722659a2e1567d8b88c9ae64656b0898cb2ac32caf0b9ab2464899662290a10f2e6a38c7843cb318a34250a8e8b851da15ac182ac98f4e57566434a8998d0b53dcba8ac8608c914a3dda50f0ab2c68cdaea0c12bed289d99b2be5d4a5715930acb1abba920c715e4e4a510f30469442897244684684392d40622ea9c94a18e448a188b08b1432bca4aea03595e598cb59cb515928659cc121c1670ce2b26448b2958d0579664286797f0cf2bcb505b21628e59867a768d85a98203f86f2ccb50b533c51c51d4328ed09e1392664510b50e4208c8939184a519934221ea39120b5a8e87982ba9461962bc2d4cf0d292261824cb5304f73447d)))
(br 156
(br 104
(k 9 14 0x31252849b365184796705295651a220c8abe594a50c1444444af4bc2dc43caf05295e21e6090e0d65a90e33c5586f1262dcbb94612f216878609560af184448392d5591f443c5587d9820932b2244cf1822dcb51740da4589d18f2bc2743044ea222e650d8f5d44ec4459b31e3ed2f15b1260c4b32ad97f2c69186086091a5b891ae65f80d65c95e0ba4884291a1751742cc8505b90a3e9820488ba608b9b0e5d45796a18222cda89709136a578c78c7916b98da2b65cc382b9b26286bb82257f25c9d564e7035d5963c6796718f0b39ae679463260b5294cb2ce979e608704395e2ac5f92228c34a48982368236314438da5182e972428244af18f0af214a30519566082ac57972438fa10e02cb4a618c391b24463cc110a1864394617e28c9b091197304ab234444c98578a317e12eacaee1cead8bf86656716b24c59ccc97b56c59d3328c1465fd592ce57832d5b06f5ac4cd7f1a35dc09162d9959cc68bb96b5ecbf48c9d3bc2240fa4b8af33c2fc7d94a19e5dc33cbf1b463c2fd773264882ce4ecbf5dc9d09105f8da5288d31eb485f89d30457cbf89994618f1b433ca511e2744d9821460da4b8d2922214b917f2ce5d86fcaf857dbf5fcb98afaee4e9630a3116c58af8cf96362c4ccafb1ab397e10a58c3ecb997f694b716916934a36836b1a1224cc4d8a3274af48cf7)
(k 9 17 0x1964484297e0999ee1f67494a0c713a52912c981ce44b2613a5284e96b6f4b30e90e92fc2fc77a6613a6183a4b314a7d8ac9cead826cbd9865cc4d9de65474832a4d8a21de6184d8ef15930dbd2849d0a11364283bcc6874b2a13b2fdcd34a2892218d6544683a46e4c49ee266acb9a19f2b299b2a4e839a234bf3dcc322410a2ece902fc78573654e927426c4ccbf3dca50790ef0488ef26c9d3dc7d48c3cc2251713b21630c2e64ead639d5b0598c10c109b2e699ab22949d10f2d62e6142305592d699aea0c73ec2f6b9b1e15e2ad332159316b1ce14a08f1ae1367d9760a513343d732cc9d3a41f6cf93309b63463426c9d35c285733dd23115990559ee16a73899852923504304c797b2be2e4fb0e72d49b17f17764cb58b5b0e402564266c98b49167bb1e226c48978c79112e58d5cc2b299848d672be5fcbb831addaceb59633dc564b519131a7d89187919127421c4e9827797e16a1f668ca094a718778e71862d27d85183ed5f2c67b8e948c23e146739121e439cb91d25a8c49331592d4618624e726c5a4999ee2ee63c61863c892d4e917f3edbb1231633225a58f0f759416691aee22e4cc56cb396ac487b91744459c7d859d7b2ee5a8c38639f6ad81de4dab699ab2cb86089116918756c56d77266ac87b8b195f2762eab39f616359d1715931257d3348c0e72e52315b1233a4bbab25a97e03e8f25a8910b9444e36b46d))
(br 186
(k 9 16 0xe25a4214cf0189c610a282dc9ee5282cc16699b92d09470af684598a5724724e3322a08d0ab206b2ccad8616e44cc63cf75a47d1730ad96939d331c618f4ccf70598fb2e6e48e32d2978b487ba36a18e4866ce334254cc7ad2a38da141342564a3b921849d1872d221ee88e32862d20c7bb6a3a2e2a650dbf346d084484495b51c5cb122e61f6a3a5e0b3324388cb9cd2241f4a38dcad23a4794cc19eb483cd3308b21ea38b49723684b8b31c90b34cc3117713321426c6388551d690d0b927c5591596e47d159274d16b42b2bb817e528da13a564a148c2b2725231ad5dc225891243a214adca46392c9817474b6a6b5771e5492d415f74479993372ac98f18f09b48c0c91f59357ca98f30852d5a105f8b348cd08598e31dec7b1226643c0a365cfb6fcc48e31d13125a58751c3369998b1333ed2f1bb2e638d4306fc878e351cfb2d625e54cbd856d592a651c44d7b39c7982fce748c2fc2aca11c61c63e8c78c9a464d9ee99b321e639c5a8558559ce2d4870738ef5649d0c79ce3cca315b21e5ac558fb2f60a338cb551c54caf96b16e5f8f70e328e2752f286688a98d6b261476bd9b0abb5e51c294b562435ae485eda31f6dc8c58dd8fb51d895dc5fcb39a30d71bb2fc6484d85f99277865d590ef624b34cd23524c1)
(k 8 14 0x12f39c7d214222438891f118f6848d08706b10eac8738ba2fc0ba979592348507b8fa11aa1b4a68851c6ec9d94325e7d87b96725ec78b39470bfa8eac9433446f4bd8d0afe31ec39934cc17e68b12e084ecfb14308d8f751cfb276d28bf92f30cc39330a3897936bf94312f07d5fd331bb30c4ccd16f5ad1b42b263c59cf313b0719ee2157f0f70af38d1b51c3ec61d3b4bc37abf863d7f3dcc384d8f330ec99894cc27638cb9a8e24c38cc91735654306b9e650c2a6a19ee17e978e306fd7f3dc718d1a361c6c88a197f236c387b9bf1c6c4a8ee08da073afe46d590459ce0fa5782bd472768d9462fc2bc61d1b1f6978bf943143196978999ae1824386b9460cf4ed673cc63c2762bd1b6ec6bdbf35e579872de5dc4eccf50cc98cda2e51c7989316e2bd4317b63c66c51d234cd7f05d31e50c9d9470a51b5893dcd12d569))))
(br 198
(br 70
(br 144
(k 9 19 0x664bb1d20a545c2e62cd6b1425b8f31323449d05fae63ccaf0b39d22e6b59a62e644ce71691535ccbf977048cd12fc65abe31624645d9f091ba2b9ace22632c294488ca8a55ccbf5acf708b0b3922b597e358770fa254658af9362e4274a104597e59c6985295e15e509d21a67998615915966cbb9a131eb386186996609359c658af1661a23e8348cb922284c348c1a2b398b09134ccf5acef0b98a98d0ae6caa5e32ac982eecaa2e07d25c57c911590ef2becca46688ca8d11de52afea48598b08bd9d22a67998617614612e5d9ee1222cc9d345370971870c945d770ef5ac45c688b729422e345770e7564b58b59de598b088b9c65ac6899ea18648911ee2e419626c5f92231e2dcb497233a6155925c4bc618c28cb059d855ac45d7f2fcf70b7196c985d89d15e7986c56b3267494a2be1d204eb2a748e34bda10ef5643bc3bcaf5acb305acbf9d2cc84d85855f2d65f85f9ce4e8659e62bc5bc32d8f04e88b2fc22c4e9862e657ad67782acbf13617eb981d219959c911acbf5acf748d33)
(k 9 16 0x68c34d431594ecb91871ee2fe61c579af2d69d82e5371c26987ba66c28a18871433dc5f87989d9ee2fdaf0b3ac6ab83dd3b46cd103dd172665c8a5034b7a112ac93a0651727b8ef1f62466645ac33cef22c294fb564910611222846c4699727086188504eab21f426c748cb17e564910af385230e90913dc4e87497e5287089133c1d25286985f96a30c579cd15e274c32667bab20bf214244f72e42ce3dd590f72e4fb03ed9b266cf8cf9725cce70b90e932c2e4b50d32cc5ccaf3858516426c48cbb9d21a4564991122b216a889721d20e91a5bd0c79ee2ce1767b94a1ee888529d25c8448b91320bf3a4910e939c5acfb0e68e9244f7565851b46644882949d0ef22ccc90e13a14a2cca0b0e043ab2c289d10acc879a3651819e4891626e7787793a5f83681365b8bf10414a504b91b4970cf0da5d817ea09992945d93a18630a5f85295931e4b852ad2196678528bb04da6e5f8b748c913dcd10d10bb0a094a7b9720c33a55925539))
(br 78
(k 9 15 0x3a585564a48309852927082fc6d141254244d1091524ac81861a69b8b5266ac94125d8514904ab2a614a48d21136547d0e91331d2c28af9771d2a48c2b322d669ab2599e22b216e63cac8690b7186508429a2708708619422b2368a09573441a4508d12b24a8c288b8c30fae08ac8f7222688d6891624895dc31e2263e83e8ef5adbd1136541ad1a4950c3b0a5dd591a22b23eb4a6242d66e57727623e7056b2b23085045d285850a130a4a8519a2709660ef1ee489d135a0f7244d104aba21616b468b2a1de5dcbdab2d285f85fb2a12a3447d7040b7186478b305991e3bc65852135850bb1991ee519593441962cc2cc5a8eec294210a15e30c778d228495385234e40ee9c8cd9b30b31debb8a097e3cac49951972eeac8b983494926c59c891570e2524bf704f103a5231c29cb3218e1c26b8cc9e63bc0e159cba98e2bc7790e122ac84cc5057710a524f12fc2fc1232fd3913b3c44f0bf186cc8b59770c364c5dd3b504f73440991a2d7838230b5e708dc9229c8e90e926e09b1d2aca66272645af0d11330d2ac9912446941c474b92a49e229270412270a72cc80823ddb93829c8ba9e20e274a82c294a034b7a3d8b08b30973a59509908b1327494a32a698919850692941734cca126c184688590bba7250c5cd9365454cc7b7ad78b598504db2a34452a46cc8bb859ad637ac994334dc1099b4213348c7d0788ef5243a4ccb7a5286e4b0a661424d8246bf94334468425eb3b0a99b3213326c294598b5a46cc93730c30c9b94334d590acafe2b2b585f8f1294911c521)
(br 144
(k 8 13 0x78ac62c27b8e307ba660de688c304dab2c387196e0b76557725c4dc5cce71962665acef48c39c788638bb10c5dc284f312339cbb92319448c6547b5cc4d9de5785c8689de3243bca11ce3c48b03294a1a2919ee2861ece3078ac638c2fe50cb495e1592bd8714325e7b92e12ec983dc3dcef4e432d6b48c9176c13325cc90c30af3cc5d8578b996625e619e2192192689ee52810e3dcc925c38cb70c32945a4598a52ecb904c84d95e285bd48c48c508ab0bb25c618b90e71c65b9220bb15eb48528a195e38d77173099b1eb4852aee1222e652b422c21c6bb87bb266487196e4b8324af1e25985d86495e2645089148d956bc2d6b98789a238c2446882fe789365cc688ef1ce38d331731de3dd6b5a41a2998294712143bd4909b2924e49148d99)
(k 9 15 0x578f72dc33c638973840e325cb970495112123385990590e3254991410771c6e099928425438c7395e5642467d8e715e46ca305c92e0b7504a53dcd11ad0d11c62cd670b32ee16b21d6716b2461c659d1b28d912ea5647041c65195934430cf729419c8d9121f63dc3dc889462bc2ae889410a53dc970ab1f6b59592e46d01bf276b49ce192192d69c6de81c838c8b2c646dc12e438263d693dc5a5591b41ce31e79aea0cb276b49333dc38421c3cd59294ba8af21c51aee48c32c79b5e16950c9d9333b67b8ca2ce2d6ba850d7558c8daae0a57245d443a72a09a2089564565c91c2a496a0af0b74cc2bd593441ee4d8b91de38c24670b321ee0af15925cf715628c6d11b12316e12ebb9ee44848cf732246d6934416e7b825ce30ab3dda51f634a12e30c5fcb39732ec5b9ee9184b9c20e33dc57999284954e49104ab822b2d6842b322ce146ba959344332b3ae631e344644ab9a2e09a10d1504504950baaa6a494a16712f5cc30cb39a252b2a1912ae382cb97312a52ad616665c5acafa323455964c344294cc87b891345531991bd3456b133167344bab1e3323dc97b2a19934450919122ac8564648da2ea21464891345ad15904d966649191a20d11f65ac4dac6664c72556904d8da35a44cac9660a1294295951ee122aca922360a558cc704d9666483b86389126c8c9562bc9510f14a25414a5794615e196d7ace13b2bc658b39867b848ab268aee3325240fe5196633214aa48ca043b7aba89dace0af294950af16a0af35c7794a7b9a22ea8c832c674a4b32689195645ac3dcca9492957333cf1))))
(br 78
(br 214
(br 144
(k 9 13 0xa39171714cd8506454731ec2899ac22ee1bcbf26434661d773325d4b8862ac23eb7a332266919a130a1230d15bd7f30a61cbda8e13328ebfab628e2dc62aee0a3afe2de998738bf5bd3330457ca3ab6cc8a3b0a584785777949104d8f610f24cbb8bda8e17e5b88213616e20b262c661c6157b1a435cd118a1a23b88f17e7386897b136a383e8d109b244f718b0ab51c4cd7b0bf324ef3042dc5c41966ad935cc6ad87074d9964d7b16f5854717b16e64d772cc64c5fc292c9ae6cc85dccf9995fc3a477af69c83156f0c558cdeac291b2a0e2438d70e23d8d307126c3e8524791663044cb2a32a4886589799326c07126cc992e2ee599e22ee28eb997b3bc5ccb197b0d1936c99e6618488c2b2a07bb32b1851d232b6b789caf617b13d756fcd718e30c658ab12e2cc245a312316f6659564cd10911de1ae17e558629a61de4d97b14756cc105f9a64b8bd8699e23bc79879b3259b0e1820c15cd2315f16f30a64c779662e65ed2313c63cbd84d8ef166c98afb0a24632c1dec99661de4dae63d8919851235ec910c297b3bd5b4cd59)
(k 9 15 0x1e40f259ae21ec68859923032d3364c7b0449492663d8d139c2663d9ee0e71ee449a6ac8184d10309a2524b30f270830a30ab2524e90998b88fa0c9ac234985099b0ab8a8ede82d5872920f708f39c48cef4cc8783cd332d47b0c99974cccf97b0bda6687b3209b52426c87b0e28e619a6ac9821855ec4cb2687b0e32634cc31a20e964d335641473057f1592922b274b263265fd771774bd951912b656456549244074ab65ccbb96e51d956242f64cc5cc608bfab6428bfa92ca843c999821a261da156434251c89245990bd85984b874af65ab0e3c2d190f56575099ae23421eccc88cae23e861cf89331b41c42147b1a63a44cdf1614664d156426630d850adb0e13b5fc97a1e30abdb221662ea64c97b0a2b2bd88ca662b24649b074a664bcbf5c4696f4f10e91330b338433edeace8b839d5b19f5ecb3ab222e48858dc126622eb088b6542ccca8911634ec6258f3ec186c388797b4cc5a863d9117b564b0b2a16a2f6998d31d209b5dc9169459ccab121d263cc488798f5842cc618b568430d59384451664c8c12bc6b87d9663489b0822245dcac8ac9363e85844d8bb89b1f4265856f439c2c2999de35c2d499936ac8f616a30a5dcac8d27489199104d8bf30c69533564c4922368ba97b19562470b3218534a3c8891231ee4883ea2e2c25ec136888c35dd950bdb2a7d85985b9f62f63425858530ce103bc224e95d4c2ab22b2b09c117b382ca9890ab17548ce14cc95060ab22ce2fc70a46624ba81ace112e67c63c9331267c3dd7f1995ece12c657cbb8bb97b65523099112ac89e1ee1632ee266bdab259c176b3857afe5dcf70b3b325ecb197e918255231463725fab62ce2fc48cef0e71deac9824883e9951893851134539))
(k 9 17 0x2ae2c22ae68ae207b8da2fc6397b5c43bc51b3243c26c1bcef4cc6886885f9deab855ca317ea494a147614ad84cdd148c1ce66477a665ac7b091a668786396b34d590d12922363dd7b33e4ccaba264bd7119f0d15bcc281d2f4b2630eeca66ac93730c7d98930a564689415dc5dc5cd131715647d0bf0b5ab6ac9770a5614910c499156c282b8868922bb8ad8a497b29585177565d10d1ad621e2664ed5b11325e345930afb26a48d996b15f2d6e8b0a5285199f21e1e664cb596f2e656d3356599141143344344a0a9230e5ac68ab2ba99505ecc55c4c8854d9905058543c4dd9f2f617e2dec2a664657113b0b3af625e87838aeaa082ea666883a49997b5c45c5a10c35046d294166cc8464793225d5710e4ace276c892f1715d4d11f4186b88c3a660da25e3cd331865ad8506144f4ccd1565bd3c44cc34d470b597b51c584689ce19963d331333dcc10d59331eeb797b03a42fcef5ad336645dd4948c0de51c3d97b2cc1ee3d9820c5b42598c155c1bf61cbdaee1a2c9826c3d9ee34c5bc4f9e655cbd98219355cbd8b71e61a6a38f11333a4b31044dc2c2f0a662c22fe5acb98f63c2ab8fa5ed23024660ade64cc3ac212355cc387b84ccef28e91aded08d09616142f67793704c9de60aee48b2a16635c33eb893613213651d17186ab8c89670c928eb0869ad6c384daf63445dcb89952d661c304ad9610c35dc9b15734426c688a1947584344ef3147d6f426e56d7510b079932608619661a628e77ab6c3848999060922c38c2aea688ad877982b58c98c9859859ad6c2891ab62e64bb321ce60879877ae65d43bcbaac233e326b797331e4d8f633264c3bcb38c9ae65bd232453356521))
(k 9 14 0x9b838c7b8b38f31c61867b8da5299907b94a68b7a1a211630c68834cf751c2263dd852e299899a6e369721a20b89726553359c38d132145c4619331a2ac83dc2957130c3e8b5ab20fa8b8a39a2d28b591734cd59871eea3845d471a230c2d2a3bdab9862d692f65cd332161a3644344a38b8a665cba20b95ac68850cd10bf4ccb589994361c4cc7b3bc344999ce2d669ab21a23043dc60a660b32646887b92222e2ae998d10d1132489821824cc2cc7489b2644cc912d257b2a1162640e32bc990af22c5ccd11733dd471611575c4d0860ad29997233261c4cccc9ee2d261ce3564851770bba8e286c7b0e0cb51d6b1471235ad331871472d648cf71472d6609a214328ebd8a1ad228ec38a3ad615e2e27ba6642c2ee584cd971171745470699de3a47bad61875dd435ccb916f0bba86286718f761c3bcc3050d69665330699deb5ab2d289983594776c4cc5d061d9b15762c1bd7b25d950d12d64cd59057a8e1d299826cc328e3bd2328e2dd3376c30eed9161a61662464d9e617e7b84d8990b34cce36545844d8e3266ac8f21561f41c651ab22dc38cbb050ca3876564972e426c3bc738fa0faa3850ddb2e461ca1ab21ee2653707d17e3bc0c6ab972565333043d0579661d25f8e31693260992d669b0eac8d10fa30834d5926e09922e2ee61cc297b30cb91c6a38305db15e186ab90b0ef56425ce94cc6d6f521)))))))
(br 155
(br 171
(k 9 18 0x15f10b2ce57d8b15f60428c1266b96631c24cc31532765f862d0b2dcf9049b361662dd8b6bc5c442cd2b12ad8798638bf9ce1766b85fcc09ce4d8de1c2af8708bf9ce1c2b3873ade4789d8ca8cdafe176c09ce5fa4632e176c78675812de59d9b10b246bf890ab62761762ccf31ce2dd8b0f32b62d2c584f8b715a7c9233341d2ad8b497f0cdafe9195b39c1ce59b163e427c62c9b0b335cf32d442cc78688b310b31c5ec142569266184997e2a65b9f21ae2fc2ccbdb421f22fd8162c2dc648584e942c73ab61e62ce5fcd11cd2b45bd6104d9ce5fa464eb7a0cf9ce5b87399221634e57c2d50b5ec16a85ab6d0817b63c792cc5a8a117f05c97631c5ecb317f15b5bc9b6bc1e45d8a326cc907d3024e8b09c22e43c24e9421465045091ece9ce1122b43b8ad9666184e8c52fc42c2645845f93a5d95b0e721656cb519a6b8bf86a4bb18e2fe6bb365ccf348d7515f3960e71e6c58a9b76176b98c58bf37638c5bd612ce9d89d9861c623d0b5a44ec4ec9309f126c58c596e7c8624c5a7609f604d39922dc33e5b82dc8f604ca99731685ab631e5bcd181cecf91e27d5b17e919a62fe6045fcb99132ce4689715b2765f85f9420b116628c5fd590d70acade59882378c583598a0d65c84593b2b66b84ec892cc9f17e12628c5bcb315b0d71ec9d8629164f8c586b06b4ec5d55b2fc750930c590a31da12b25a55f0baa165ec3025fdbb2260fa58822c7d216ba9122c23288585b8a322cd110b1695649db2e2de19b5d59f56c2464598b08b56c9d97e479ce216216b78b98c51664f822cd766c5bd3b049b362761046193e4d835c35cd15fc39c63c9f5bd8b0d717554c12e8598b5cd1f3cc15b24caf93b2fc5b9c60d09691cec597b276c7866c9b27622c4f8c33244ed593bcc1)
(br 191
(k 9 16 0x1ee16742cf905edb357d8518b5dc17e7c8e90911c23a577060aee6bc599ce242af96e32a163654668e95dcc909530230a694e11cf654694e68ad33426c3166b9e63ec334e109099f594e724439cb382ece7484176738d71c2ba84d8e11e66684d8af97616a618af95e6fc739eed78738649a56a437e7bb121a96acc68c6b02352bd98b57c3c2b385ecf757ce132ae2a460e70b557c3dd9b0c715f31e5a8c142d730e72be2bedfac631a1cd2adbb36a65c62bc223ee69856ac18272cce9761e6ce8ab6d4c08e6b0ad5ae615e24460a161b52846299d2ea21638cc166c18eb1858d852d4609f635658c58c48b02336ba9d2bb82ec859820d73cd871eeb48d498d0c299d234244614cd891274669420daaead18d1b0a0eecd8c292230aca96a5a5f107b879922336519421a33dc28ce71f664860975302654c296a33618a6ed730d71ce13e7b8fb6ad9f0f7356c68346b9b96346ddad2e285d85d969384cd8614ba95f2d4b49f61652ea5a99d30a1f6c6857da35a4f72f5235643cc8598f3360e71ad2ea1467496e8598f62c3762ddb105bb3e0b767ce12c41366b8dd90b356116cd9ceac879ace1361f26b8e13340c542c2b2859422b2458bb39cbf0fb0b505093e7d87db1e6b8bf1560572d41f45a4344b523c8b2ce5d86c58f62cf748d3f)
(br 176
(br 145
(k 8 13 0x276c793e0b32bce10d584cdbb5ec5dd5b67456cbd966778b98b9b1e6b8bb8d39730519debbb5a5bcbf0d19af2dc7db0abb9a56acd183bd776bcb9b2a35e5dcd5ade61c39c19aa08d5aee77af617328c6acb798e19a5a87daf6c7aea31233a0d5a7656d9d3bd7717761c624ca9b35bc13b5dcbd9ce6242bd6f1e616f6247bc79aee77b5e0f32ecb7b1e908b49411920a095ed38c097b30ab1b5e5cc6ec2bdaf61c11e7399d5bc54c2ed7316909b6bd7b0af11ee9b1e2c65ccd705aade5ecfb3dc61c2dd3b17b3763aed185796ec48b49410a09debd99568435e578ef5dc2bc0518a69d9ee2edbb0d71467d90b63d67)
(br 91
(k 7 16 0xad8b95dcbf27e71859ce363c17e4cc1f57538c62aa61670b512e3e95e9d8fb071aa62f654c9991238cbb02ea8f9125d9862927daee08d192a9a161f642cb30d08c50ad192baaa6352d28d2a16ad8448b5186312ada7621656c604b54fce90b31822d218a3ec74aee2d2b9b3e0bb30459b5e2ea5a4598c163c50430459a76b78cf8c0aeaad874a7e7382b687aee624d385d97b63c35c56c7b1af08f3a46b8c52ec55aa630a314b48af4ece1)
(k 9 16 0x19a5d8518e7504172468708cd504384356e68e3604b507d23e16a23e60b5e6142d53f5d43845a85d8ab0f2655411135a5a108b1215a4c554c0f933ab78478c51f6b4851aeee68f704fb9a60a76056d9f654c3aa62f66182fdbb1ce1c6226709561d259c879861636ecadb9ebb8c38ba85dc913a5a504e8a31cf2cce92ce468ddad2858a99e61e62b65ec5daa6d382adbb1af0f719d146718e71ae31dbb0f31690f74fc60b765daa617639c504ab5ec30223466aa6694bd96942d8f1bc35c598b49821ce4ec39d0b5dc2fc8fab619a0c333473aee2a6b48a9977025c4f9d2a9ab6908b48698650fa9098233835ce318a31e4ed6707d15e5247d1865a8c69722ee4fc4f8bb93b2d5813a413a8585a8c1302a9aea15b1d234e598ad9ae38d3b1772d273871aa69089f97b1535a4f70618c73a44f89d9ae2ee5ecef1ee668f617e35c5a49f9ee39ca08ba98718756c5ddbd0956845993f3a46294618f1561569f8b98cd136bbb560c792e8f9762de3349fa161775bd3b3ccc9090b0e65c2d43db3ead8c09776ac27d7b54cd98e708f08f1d2a9a162b611f5ec3a55b5dc1695ed9f0bf2f6c3873da905a8c973d9f2f6ad885864ab6cbaa651875d972ce32e5186255b2ce27d9f2f60a33a46acef5dd3b05d4668e942c18e298e35ed531774ed8f085af619f242bba7619d4ed8f30e0cfa16d08c956c485630b4a763961d285835c994ec53177216358358bf5ec35c778c39753a55b0ef26c2fc2fd211a13a425cbda1e6bc43cd738d5369c2ee9d9633cc93)))
(br 156
(br 172
(k 7 13 0xca8a9b0e42ccd98265c23e79860b76c78d590b2cda10ef1c167cc3a46b987498f3821ab3362c6dd9d91d2d2b2e31e23ecb8e96a465da35dc5a46a58731ab383149b0bbb5666cab1732ee85879b0e5dd5303159754dbb19f1335ddab1972ee3159b0ef0ef5dc5dd0f315cf1ec285c51ab2f47bb3e1a6d3ae624231d637041567785a9a9173284f347c7d8d099b0d0b7666d772d219b2d4f359d85)
(br 91
(k 7 13 0x31630e62d6918f316ba95f1764cdab21662c748e305d9d2282c2b52bb8ba98558c0d59c2a0b0a38d7b0e32261ae35635c9fb3e2cc629ce1955dc352859f24fce919f226708d49a127ebaae617b1f69198f59c352c28909751d2d298b0d48cf9c291867cb139c38d776241697358930ad38c29a90a11856957739ad08704b3b1224259d85316b28316e6aea39ad084a98b15ac48cf8e31753858554c694e09856555b)
(k 9 15 0x3424fc0f762d536141c2e696a0a33bc62c6baa657c5dce75042ac44d852be3dc5ece721631a615d95a42ea5cdcd30a798b39730c11f25a49fb763761ae3dcd7aa6c284f8e769c6a4176a98e7074aee5ecc369c2ead491e0d4ae6a98382caae6bb8c5af63525eccaab659dbb06ed416541c6bb8e7244655a71c2c2b420c317742d5b10f3166fd531534fc38c7390b0bf3526144fd7317331d537dc11f56cc32a6d3862d5363ca317331e1822ec59b1630ab39e637867d8b32ea997b0c3aa6ad85959b0bf54d0b1672f668c858f19cd56cc5aee2b654d3f0bbb9a6a58f28c61465d77074aeead9671973162ea2eaa9ab658caf96723dcf0bd8bab0a5dc4daa658cd183dc3dcf954cafb1610b62cba8cfb0ad48c485a5c5614705971c5734594d0b52adb4e04baeec59e6498c39671875cc136e29a50b92ca3dcbf35ac585c865624c686eca10a12fd9517307b8c7941284314d0b3eb9b2a316bd8d0aea18f385676d4312ad8cf8908bf1e62be7bb1663cd1ad233e694c798d5cc67d7718916abab9a1622fcba8f70f3028cf7504a116630e63cc59aeb987357518b2fc66cca8ba8cf97728d896955b0b997b30e15ec582bc9538ac4a821c25a8779e6b3b5233e23c33e6bd89352ba8bf15b59c59cf7059d9f6f4342cf9a95d45d5bf18b3dc62c85a7e5185d8578b39a631c2bc639c24a8b29771ae9085785d9c21421c2b391e34ad496211e59cbf0479951692e4bb1693840f67093a2ce579ee1a95d4578c59733dc62cb3b1e1eec385d87085e9727b90b4fca36ec35c6246a451b42ba8e098b17235cba97e316142b99ee1de90b4e1ee2eeba8bba7e58c62c31d9b59cf361523)))
(br 186
(br 96
(k 8 13 0x35db50c0b6ac592312ad48d4ae6352ce95b1c6508c785ab5e0e32dd5b0d748dcd09b0ca1c46747d14264823e35cb5605851231b11b1605c517a39a0711f5b132a362614b92d448c48c6d1850fa5a85943cc7b96ac085bb1231291b9a33a64b3e9f82ee7396e016ed7af6b2b526242d59548c0f262523189284cd06bc55362b2995325491971951428f891ae654cc9142ce8da8ca0cd96a745cd142c2857cc7ae65dccfb4a0478ca738f3142628d095f0b999b34eafb0a5bc67c5cd8561ccbb8a07ba3e3ecb508fb0a2a6cf8d0ae63685dc64b3a2e68f8a118a909a61ae32e7d8a133a0ab485a52f559)
(k 9 16 0x524d486847358115462862ab217748d490e92b6d49920bbbc2ce8309e15647845658560448c785775245dcd0985185565a9284186f09591e1524c2830a998798e167dbf0e91c25b8c297143dcd0e91cd385a906146152331c1ed33564bdb4a3c8734e10ec95aca9a10bdb92684177385c96559d30aa08a98c5a1627e2b21d25b8f218f2254114210b3a47785f9c664aee27e5646496618b284142695a9292998d48ceab2cf8a498e03dcc954da95ec6542e62fc384ad7259d504524282c5b9ac483bc3bdaf1a6648792a61ae39a3e8dd877b9a2fd8b0a49de384ad1771c25cc56b3aa0b629182a63cb9a1b16742542ab5264ab66683363565982fce3292bd83ccb362cc934abb85b83159b1ab2cd596142923766a4c2ab2624a109b1ee3526554907398aac9920ceaee5bcb98bd565a548c0bf38c3a5813255b4841ec518352c59d2614b70e92fc3ecc595939c0e9565971e61b568cd4a9262c2a6c087dab22e424cac885b1e708b7614971851e607d32549047cd590b65cc7b6a2bec28799855cd592cc1ec5c83b9662b40fa5f8a110b26cb7946c58e6aa6cf8e6b1e5bc1c2a984db5ec291e31e5bcd79667380f670a162ec58cb99366b823daf18559c15323c23c7b2ecd7034d5322c558b2936c59ee2be17767d493ec23c5cc9f2de79a4619a56456862d8918465c714e68c59c22e4ad18b34663ccb9a16d58118919b605850a9981614605a30a9b02c58c0ae6cf82eea4b020fab9885b2e39a1ce2a67b8fac5865c7d07b8fa56b2a3162dc62c62cad2e665db51cd1f4e11a10fb385850b98df96f615232e5b14fc39c35c35e33ed4b161626b9ce3fa748919a13855356cb5))
(k 9 14 0x46b3a0b7674142ceb162d5530bda1617b42cb752416ec5b9a33a2dee68c0aa6c78d38fb0c342c28d8b13315e0bf68ccea9216a244d4b165b85789db9a04496a5bb16c799505fb16d2aee38a2d4d2ab618b2dc2b4b54fc0ad9424fc91242ce89092ad08316b396361458cc59672543364ed672c64989d85a58b1bcb3b1e09f33434c7b87b9a2b78d786989d1eec595a1665dc242b7b16c296314935231a27ea495a282316b4b0ab3a4609f1672ccd71a631c618bb1590b79a69197218f5dc648f9090a765989998b5a49f87b869aee2824e85db0e4fc276668915bd232b42d25dc376bb992a999b15361c1f4aca4613f48d671dc5bc176b7b361f4cdade24c182b7992564246b7b1e9d8b7a662461662ac48c915bc698f71235058b0c92d2192668b48266dd9975a58f19290aa64d8bb870cc3b1ed08bb99231eb487357730a1de5bd231a12842de918685c51a6609920ef34cc3885adeb4ab20bb1ee91a823362ec5a4cd4fd73674f3))))))
(br 164
(br 160
(br 72
(k 8 11 0x33cad12a28c5dcc1a3e1672c44ab121a627ec48779730ef19e56a46668a3860d472dec28e32c659da10e32dc47d475dc59c66a7e3163bc15a7799a09d18b58ce72fc684c485ccc5b62caace91ac21a647c5f8b719e19d34cf907397e91859d23306342c5889aeeccaae1c6126af8bd96e30aa38898ef23e35ccd12327e58809333d9b44cbf1470bf18b38c2bc77a3e13a6ba7e28e38c5f9a11131c647c5f96e7c835d73033458b769f9de3ed2360d1b)
(br 102
(k 8 14 0x2ea2cabd8c731a5f8b51830ef48da5091b1a684ca8d2b3a50848c9f99d284285a51a5625751246484487b8e333c3dc6484485fa3eba8449663a57711b2ea1945683e96a34cf918b0895cc2256717b2ee5ccb39de2b5236c41ee38c950fa2ea2ea778ba9ee1de5dd57224708c49a514717755c9184498eba9a1285990651926640b351cab0ad16691819547246508920a113f2eea3b3216e5a9230e3324892c460c66c68cc5aee12373c69ae65ed95091860db158d9511f5ec6949197b5b432eb685b4b562c65d7b1b12dacab428d8254a3ba26a415a25577306d88bdb4a2ce5cc59d8b30e35ec1a46b0840ae4b2a1c965423677a46bdb3a23633a7caca0956c4448a399e4fc04dbfa5a8ca2b4f906b9f22da2f6d28ad3bd2320139a0ad3bc71ba26c59d19f0e355d995d479)
(k 9 15 0xb698936255c6c5751241af27eba912164648d88926a47d0c6b6a1f248cdab2a0b32b4235953843e4918ca05b9f25dd8d17765451c655775d4d08fa050b4e7c8d3a467146bd5f32a246b08678f932a316694caa46ba8388714a10712de68a36d0adae48b08b0846b92382246e493f23e56b2a38ac285ecb286549fae6da874b4a1732f63a5956851b1f935269561163112725751f435e2467458b1ae738f91c634a654d085fb5e3dc8f89d87d1ee6b84ecb33a462c8f9f217e4fce35842e6d09131476ec51c6bb0611f2fc5eccf0d748cf706ba7e33ce32ea8dada3c865447d475d460cbb8568bb8fa46cc1b3ab69a951cca98d384ba96d0dd9361f5a51576a4285952dcf918331a3165dd612ea9f82f660c51cafb8a8dada65439d5768431ae2858cbd9733dd1b2ae1955b45b59d5d4654d2857b3a70a4619d2da689a91a533a744d4817e91aeab6892f08739770bb93f047b3e919c212a2ee56b2abab3204a87d33a3165ed5739c74861d616147cb2a0d2b0a392ca9ce09b684ca8d296e6a42f67d87db2a47c6b9ee38a6543166bb427cac208bb42715610f965422ed0b0a748f097567461460ca39235ec6b88b89318551ce946d6d1e49d)))
(br 125
(br 78
(k 9 15 0x2da1730c95856d16d635c533a2e62e6bf96105857f2e6b696aca860b120c15b4649895d47545d4513420fa254c116ac0857c6ecceb0625448d6d46c46c2fec182feb69eeaf82fca1625231890b5604c117f3e5c506b4306d7b8a91ada0bf48d9d5841c53056d099b326242259d0c13025f973352508cc9811122da60992babc21c95fc19f2457f7442bebf99d604244c0ac2091b06e1848b3e6658908912a3a460ccc91b199624a13846041a1312c2973384625811ad183376c4ada8d8c0848b0a30a5a8b6992b0baa2fe66caf9731991997443e4bfada17ec0b063065ccc0ac20e966c16a7cb0657d8971438ac18c9064aeecd8d699d0d6b02745830e11335dd9948c30233a69d851a924660d9931c5bc66d7f2ee9986a58109b48cccb3e18167cd4b0ea386087cb026a4304b5625757346542fc5ec09b2dd2351cf71d21a2655d91123dd472c6f5a4608f1a32dd236bc314b698224613e5f8e93e43663d63e52374463468dd13858560c26c5f8f9352c4afe1ad34e0c757da1336654246d08e8b0a18d384f960dc915f16d1f2c19951e457cca84ab065b4c146c2de624bfa8e0c2ac6a3a2e65461cc499548c9dac218e246e897b2661855b4708cfb2a3c25a8b08f930a9985b58523ebd8bdb52a39895d5a5)
(br 96
(k 8 15 0x5f8cfb065b8c932a0b193f69cbf05f96a7b89face09b324ef48c15623c2d4b72fc32567023d632d42dcc93ddaf0478b796e5a8c91bb67c6257b05b4c960ca361c28eb6b4a0acbc20e31ee4db762f631c4ccb31f4a104da461f4ac83e9665a82de5b96a27e5ed2318eb18284918cab5233e5bcb71f44fd592dad284d8778fa1262546d16d2de51992ba82ad6360c5cd6727e48cbf13e51c3ddaf23e0b3192b39de28e306ac8d2983336b697b5bc38cd48c2ab213e0fa09f3dc459365b824c9b2fcb505bac6488c757d1b048dcd79c2d4b30b31776ed810b565448c2d59558c57c2eaa3b3662460c4a9471ee1462547b8facab4a16a1666ecd2a8e1ee142dd87b95f1462fcc1b4a09b28c5f966166b396348c16a624afa465dc59851d23694b196eb6811a4ab2a2ee57d810509ee26c4a8fa0fa1466b89b5b4c91671a330e9f98312366cb19732be2bec29775657f)
(k 9 16 0x46cc70b72b228c6191a05b10e8d97f0a316e23e2b29f90e16e7c851a464685d85fcc728491ac6f0860c31d5f46cbb8a3983236c38c391b2dc1c4b18b75fc2fc6387d0c75fca1048cbf2b25d8a11562465b8c38870874fc5fd2328c8d7346b4ca856cc2b064fcafafe0655992c6c1afe919590b72c2748c191330a6b474b12d28488f0ada30e57c9fb021f23026247cada19b6043cb0a654614b6ab213f614479c2173604324a395915930c2462a8c3ab2d48ca3841a24fd470dda8e918a39235dc48d595b439c69c4fc4fb36a38d79d119f565830e3352bb8e16146d16f23e2b627d230a12ce9f8faba82ea3dd8361451c45ca3ab617551cc19f257cbb96e2be4989f977324ac8344e10b12b2c28564ba9e71bb1625d5c951cb18baab62eac19ce2b25b4614912fc3026c4d2b0a36230ae48d79c5605cd0508a335c34a614d48f22eee89a5376a395f7246ed8118d58c9b0bf14261ada7ba46bf856cb19890ada8eca93b6943e4ad87c95b34a11f60cb32c6a3b0e17e34a8f97f27e6bc9313f1875dcc905cc1ee306b193624daf2eeb68c19225f9670bf0bf2c6c18ba9832c40f26049b18635c58d850d8a8e5dc7d3dcb3afe3023027b8c0ace0bf3dc4ecd71e448a7e91ac205f93e598ad82fd833e4b713f2ac3e4ad95f30c56cb793f2be8b827c8f92e16e47c6149f18e7c8d7ab61ae9fa8e0c317e59c3064d93e0b726c2dcbf09b30d5f3dc1fc9f9c22452346cb5)))
(br 145
(br 119
(k 9 16 0x2e661dbb2feac85697317eb382da5d47d133565bb304304850baae62362dabf8e49995d5bb33461428e56d855fc2b5752e69084884e98a2146a4b6982564304cd0a319a2cd650c517f675210d48bf2e658442966da8c588d98906256717762ccd5d45d5216a459cc58ce837a22c18c18cea8ebd8b392119ac4863511312bb8bb97b18959c5ed335d5bb0e298931add9a95fc376c197f2ea2ead39775cca1015aba94266828ebd8305754cca16ec5dcba8baa8e30eac81f57b19a4cd832cc564ce9a14842ced0899aea6749d1e5e10b3066b0666cc2a8e35e35d731650c0b06b0ab613a3045985999abb837e619ae2ccb286bcb3182669215fc1592457711b5cc3057f0b35d45dcbf816dbb166ba99a3125dcad856cc70c4ab6cf9335d45d48dae60a333ee285899f1814cd8531abf93a3563765fd7517560c0550facd9a7306baab6306b9a4250b9a2f603157b5d54727667ccdb7635e35eba83aab68cd6ed3f2761856bd7b60c66c334d486a52119add81824da421ae66b36a3826ccd04d99add866a8ec18baaf6bf828cba8ddafec18cfaf6c58266bf845b4ec188dbaa6a413e9999ab986696133e2f6c18df8cc8e898b73d830c4a42d4867dcd33a66afe1c21f43763e89d30466aeaadb4a0ceaea5fd591a50c75d44ec792ceb684d8a11621865f8619752b5811811731e4604b11f4236568598ad5840fa4d8b113e13e56aea1362cc619122fc4faea2ea56845a3617e2cc27cad5847916d1bb2da4fafe16618e1fc5885fc9b2bc4f8fa2fc5fcc3664cd07d1ae0fa5981957508b1365856d0cab060a15b49f5fd330c30b11f44d98e6086297f1c50ad5d5a90ceafeca8ac9951a914732abfb5e2fec18fa0d48aa13a36aeac083064d8fa2b4cd17b2ee0a1166bbb5e62c51d7f0d159cb99e628e0b3604caaee04596635d8118ac18c188b33561484c9)
(br 121
(k 8 13 0x7dc1769f8c399eb382ec0ee324bb59caf11e13b2f6b399ed7859ccf62c7342bda507d1472b43f992146508c585789f56426caba420e115e56ace5a85787d16a16a4f90a2ae27e7387d484b3890b062f6ac96d2bc4f98209b1422d4428234c11929095e2ae15a5a8a127ccd5fcb317704859b2e662caf0c592267ace0b396237e0a16ed47484af0a3a4259c8f13e13e13e3c8a10a12bccd5fccb08d0b9963234c104d99a2fe60c26d87159614796945cc4ecb99211dc3343dcc11874849b28462c26d7327e09b4857f32418761458d8b1a75cc62ccdace29860d3f1af5cc66cb683056d30a8dafe18358cb693b62c9b0b311e28c2c49b09b5fcd12d4d7)
(br 123
(k 8 15 0x2ea2be8d85ed5f19d2b22f6348bd96346c46ccd2846ecb191ebf860499afe11e5fd6d0ab58c6042753b585631615ccbb8b1abe5fcb55b458c3492118116d714c286932a4e94204e85fcb51e58317f1c52d55f182b69a96949b0bd942136142585632d45ec9d0af8fe2d46345aac61162d4afafed2822c6d3245cd333358b0dd97f16e34660d1b6bc2e65fc8d94212622cc903597358cb53340ab19ac59af3066ccd1afe16a2e6d7a36aface5f82ce57cb55fc5853b0bfb462feb993606256369caf8d385aabebf9362fe51b163160689851365aa8e16ac6afe5cc2fd6746cd7)
(k 9 14 0xc18bb19e3069f8c1851ab25d55742c60d8b2f630618aca96534a908b692118b1ad4fc909460d12d44847927e51959185484a115714651cc4b4a4e9361834845a8c194728cbd95ebf84590b17608f55c3150b0d62bc244bb5fc306ab85a8284914fc16a5b8cd8ceb06ab93a312485635fc9b0cd8b75dc4593b1832ee136baa7e2c234ec4ac634a2169f8c683d6d2ada6ed3f60d7f62cbf0af0d28fabf82bdaf09d16abfaea1991575d42c4b55fc5fc519af058b5eba95e0509a52dcb10a13165185a93ecf9360fa60ccf82757530e18ecf94617f6044886947d122cf9624785a8bfb063022d49b19d18a69455cbfb322feb18bfb164884e8d796aba97ead8b997f06d09528cab99215e5083c8b19760a3234ab8a398311abfb4a15e5092215916646868d731572fed48b68b6b062e6ac91a276b0b4a07d56c60d3b3243465f8d1ae65098215732ab097f30ac19592345d46fcc6b465ccba8f22e6abb06565a510b1361ec9d99217526c1bd8909b55ca127458cba860c3daea585731632c25d55b17307d5d5571812b20d466cadb0abf858d750cfaea55d7301e54766cb198b216bfada5a9ae1620a35648d0468ba8c1afe598ba9964fca32bcaf9592cd7315935da50bf9750a3234b308d32c584d77349d02bd611125999a2b25d45fcad8cb0d1afe6bb0a15af08604cc9464485cccf15e23ccd0d719625435d5919a4881562dc8932cc290a5082c5850c1afe33cb38b997f5645cccd2cc146b98519a2584604b111b04b8a111ebf9622c25184b8a1071275756142362c585244d705d467966508cd2b4b538431c2fe1666086957f2ea30a58479274a30a308d55c6545fc5fca12aeb693a2ea13abf8c1aae3c8ad860dcd0cfb3a306c2b4a13650afe4897e6b87343065b43e9365cc55c790795845fc5d56d2fda535c23cb5334f9))))
(br 175
(k 9 14 0xcd694274669420c5a7ee296a1c2c285f8a119227e5dc9d0e718538c594bd97e0bf39c2dc2848b38d9d045b126592215939c2442dd6d38c6398217e0f26784688f16e738e96949119217738cc16c4244244cd18519ad88cb2d433219f6159b2f6b986b86697e2e674b162ee2b2608608cf334e369d1109f8634b32d5730b50b5285850cb31613eb98b68c2ab24b84f8b696a59cb31a1334bf0b514232c226614b507d0b534d8b0c759cb338417b0bf5cce90b697e3128996a2dc2fd676842d5473e4302d7862cc48bf5b4b506197e8f9865a85f956d091f3164d85a96d2fc2fca12dcf90c699a5ecc596d44c32d730cd2fcb533c2f64e869d1f2e62b27496a16d2d58b614649ee1a13343a4674d08b762cbf1d21f2b391a18d2fca1244342508c28509a7685730c2b8a17e30a49867adad08b762c09362ce92b259830459b8ab396a27e649c68d8c08b5090b52738e2ada0609c6ac921306159484bd9ee13a2cc608d7a4221650860d9b242d297b39c6a4d78e8b4a166366d19d266c5b4724599c2c187b8e948466c3a647da3724d4ab25ab0a18d44438c6585aa2217e32c5aab266d851a9325771a518551cf95fc34e5ece71c217310b60cbd8d4b165986a4274bf62c6657339c392c58cf38c0bb68cbf2e62e63025b58b34671982d088997311310b38c5b58b30422673844ce319a2d58b34c32c34cb338410b3a43858b34c2d4e70cd9a67187181c6d0b52c5982daaee1c622638cd30c597b684bf3e557)
(k 9 15 0x3246530615b2b2c1baa5b42da565a50d732451b3e1132fec68a33164ec1d251ab64e8b086956156c66cdd8e6ab619eb198b44456d7f24444c779af192182bf864ab6bd828ed795618266d831a332e58cc29af1855fd7b3163129da4235e08f6bc5dac618535d9b2f630ac58c2afe4ec5845183a4a35d4324655116ec444c49752dc1f4444910e9384d4b4e0b14457f56c35cd797f3169f96a0e91de8d9a70ef55c7981deab91a0e955cb534ebb838c1427197ec1815a5aace17eabaee0a1384b316f27e3065f9d25b83bcc116633cc2ab218261460d5b1174fc4f8ef0b333c2d47b87b9420b32fc9f9d219e718619debba220c13345bcab9a756432a7985848d9820f330427cef55da119505f97f334e90e360477ab61821e63e845ca307d15a5a99a2feb688db029fb060af13e7495709d1212dc2ece30e9334bf0bf11132cf70b69c63142dc719d21c6b2afe27e1423357f3cc5fc30d573bd77324166b78b0b3e5a9a713e6944457f05a8fa604c91dead86495b0b7444bfb5e1af444bfb0a1d10b51c2489954445b48899233ebaa7e1af2345a8a11571ee2ae15e628ea17e5084d9c6648ca9bb0bf32aab8609c688830426d572fc9f8abb5e5b8484c930a0b5182caa22bfaee15b2fe0fa6096e085963244519ae62c598c144565088b0a30abf8bf9852cc6787dde16855939d73)))))
(br 173
(br 159
(k 8 14 0x30216e1ae284b6946ba85b8a36241d25aac21d22225b58370c6ec5d4ce94617ed38d3ac2cf8cfafe07496a39c19f39dcd445830b722216e13a519cea9828c6559f0e31813a4b554c18a518b696a17f45ce31752fe73b066481cee6a2232cce97f66c19a6485bb3e0b334cb55ad730719622545ac718719a138c6d244628af02446f16e719820de2dcb59f25f88885b4c10b72224897e0c5b9a888b68c54e58339c0e32fc7086151139d8305997e39a5b4d76b442d672d4444bf885ac2668b397f1622fc2fd611612fe7383e96d3bc38ccd325690b11d234a16aba96733eb599b27639c66ca385f9921b151c64aea17e5d56b45cfb)
(br 156
(br 180
(k 8 13 0x17e33ec28918e31ad3bd6d0cfada2ccfb16d1a5342b089b3465c857877b1630659ce118b1f32bd950c597260cc50c5316b69a61722ce778bf967306708d7b2a8d85959f01c2e498add9c166cd182c490b9a3c6e0b12071bc6b68e12cad68c286b4af0af7256d0d799f585d9654384e69956858705898361457b0a382688ad43ce681ae87b06b08889a10d795ea39c6062b3e5b4b12ce60cfb09097a2ce734569c2698b08b1172684bf0fb18e1865f8c135a2ca30ad38c58c2b82cd8bfb5a30ac49a14844ed673bc2b4584c539a1af60c6259f18365d6d062ac2734b6b0e0fb2c4899836146146158335a16e3062c5476957f39dbd)
(br 230
(k 9 15 0x2fe2fe16e89b165fda519f5d56b04eb3ec48ba94769c9d85cd7534c2ec3bcd366c2d690816ea39a73364ed9f3ed871225f89d1a62ea578a1047b0e614624cb999352baa8e18b5acc2a7617e34d5305d4d696e6842fcba90b624f916b4ec3bd5335c2fc5b8cb9875d46bc7459b51c9d9f60fa1a64a8c51720ee5884785b8d12c4b502b45ab122a65acbb8f96657528451c0f65bad61611e4cf0cf142bb8a397734d1338466c1a95d59b02d47d962bab1217a5b58751c62424d87316a98d78d7942bb8bb975444615a138d0f1a91895b49084496d5d4684b28d4ae608d62cdeb0a2d6c48c4857b4abf81b11f6d2afe3166256d6b4bf02ee5fada4e8c70bf11a60b3e1862da588bfa4250833e43d6d66459450b5204e8dd946b6942c4aea778508a303e8b55d408f27575284b1385230bfb5e624cc8b28b2b5ec38d79423146944e9f630a35abb8315775cc44587091aee246b29115fcbf1532ca3462c5892fe0b148c61cc491e5fc142c4a221776642fd8704eb3ec496ed7843c791422fcc5031d9f624bf9f6ba866d7f30a2fe3ed892e60b151cb095361c2dc2dc889a12841872dd0f2fe598304b73157744ce7)
(br 210
(k 9 16 0x2fe5b8bfa8e30ad08d78d7aee08d3a467cbf9ce5b877ad6b988f9852fe5b43a430ad3a3e0c744cc296e5845f8c73a57f1b13bc5d4314b68952740a32dc638bf2746093ecfad63062d6cb8ba9a11755ad9f1c12c261447d8369c31d9b30c5fce72760c2a26bf8bdaea1873144e84eaeacfa8e7d8c4857aee352b28bf9770c51dc10b315770af60d7316d18a5fbd22ea3525b961049b06b6b8a16e44cba8bf16130a30a11eee8c586d715a90b72e45859519711eb69d213e30e5b9f618b2bc2bc6993e778ba85786d704234c51751e962ceeb0a0fa15e6284692ab09c2b585ccc2b061c1254385855dc384b08c50c59c2c2ad6d08739a905898a5ad610af61415e315135b46a428d6d14239d7506d0fa2c26283ed751c160d8538430e5a8af1420b55dcc1b5e16a7d9c6a3a1e16e27423caf13318e60cb30d72fe2da39c7daea2ee2ea63961384a30d716630a478bbac21362da6b823da92da60daf1832cce70b0afe33e4f9f65883ea420911af2fe4d98a0af5b4b31953166147397f306306b69ae16d67c73cd7b062c2d38e7afe7d97e13a2d6b69ad0bd0950f2d4843d7732ab085dca35b57518530e5b47f46296d30a5857518b6b4b10d4922172312d48ca1a9245850c10d6b16b0834d8b6148d1c11f5213bd23)
(k 8 13 0xba98b66443c2bc2dd0f275a11672fe38ed093a38edda1e091b365cc9d31c336c597330ecfb920913a460c61ce92743d6e49bb664c4b2a3925c8c584e84e9757159b1bd38ac39af1c930e6bcb98df9af66cdeb32123386cc9e91bb725955b412aca92103a595685731a161dd9015e4cc955cc5b4bf65460c7086399f173654384bba1ed08cfb1624618e57ada33e99b0a2da5e82bce10af2667487924256b822fe5ac684ca85bada1473526256d5d4316698708d3614312b682e4bbb42c2aeacda1e05c857ada5f8d7aea2da589ce0a3162c28ad385231a334e057b0ab6b820fa27c87bc647ca12ca44595043d7538ce08e095ec48b6859d6d2bc0fafe9ad5d41f410f3a47d285956a415e70b42c383e9d52461d24cdc122205695eb0b620fa0e95ad6d6a4654654af1a71c267dc16142ee5088fb2a2e5a15ccb5))))
(br 157
(k 9 15 0xe760cab82cd572d455c2cd77584c18f66483066991e16a59b1204796ab095718332493066b7a13a4485796a30670a2230619a708324893a4b70748e69de88857a8e32451c888c91892743259955d9b05f91e16a7d8d705a95e7358916e11e16a74a221d264b0e0b785faee5b89099233ea3ac23161d24587493a3a2384485bd60c27466b32ab87086b8b73a43a4bf04597e0f65784489f162699de1d23ec39e699de35c5b8bf23d6b6950f0cd16a30c16a5796616a19a598b0b4a678c296735c2c2578518790a323435eb095e13a132d297e17e509ae7c8c199f3ec2fc18a5f8c091ecf82c6c496a16abb8d19af0af2fd8334ab09ce17e30ab38b11ad2de34a3347bda75dc37a6484859d346242d3b9ec1ac21a359c614cab4e13a39a699a967c62c275812ee64813ebb9a76ecc1b4ab59de91869c7199f584192778bf15e38ccd0c28c1ac27096a0b5a461a748d613bc584444ef2fc2fce31f633e19f48c64b06739820ef2224d8d78c0b3e60c2d58b1af2de598fb18ab08779110bf2d47d8cfac25acb134c30a222caace18b3059f0c2a22c183851133460ccfad6cc815a61471b462c51161d69)
(br 163
(br 180
(k 8 13 0x31c9506796a898b69822c2674cd09107f2c4608b567c6991e2fe34ccd0e127c31c38ccd0cd2dc58a1e1cd334589de2b8718b10c299d6ec59b0e33a1c6878c39926687187d8cd3bc674b68b330a7398246c25466c59a261de589a6368e083257f35c1c2c391b0c96f5af22616238c5fd132d4384778e3334af0c108dbce305830e11828998a0c3a1e2bc60c67d6134cbf9c61a63146b4af3420c51612bd0f1d518a648e685c98a698cdb0a685bd3bd21)
(br 135
(k 9 17 0x38d750cb1c666861ccdaea2c2ca8fa1975d4302d7ac22c60a361c28caf2cce35b432c378c483a5896ed11077b36b5838cbd0b5b0a4e83799ad0837eccb3618161d9d0dd9120e8b3244ada049adacc8cd2b46f46596d38daf06649d66d855d461cd08654af074b02654ad6bc0f632cc399732a56aea023daf38d751a1175584c48b09a319b65d811951816b5873a56d1891892d6579a17040699d2cd8749c648438ecdaead08284c3b766c4af614b57d467409095ec08c0b2ad78c0b0eb08caaae16e1c63d99a5ac0b338c73cef0b53ec7b0e3066966cbaae2dc07d2747b32c15e5b4ef0a316a718b699614632c274fb6a59b0b316b3bc71b0eba99208f166c18bbb3a0669c560da10e28669c573d836746b4242ce83845ab9ee28d6b46c1b02b08cdaae22612266871a4238a2bc8983799a2c4909421af38c7d96ac48488dd983187674d1ac2c28615210698cf61c5a823d13614e15ac312664e31c92e231211270b324e8cd871b3a6a4cfa421bd61c7199b1bd18338434d992743526c59733a6646a587334791a919a37a718659f61de909921771626788b15e32c3348f12e33eb08b138c7c8e16bc8f834ce13ecb55d5cd0de8d360c60d9909d11238215ece8c1b0a70ad60ef60c32c4491f5ac7199a05a891734578ca61444c38ccd6758901f5b13341c6e496a1c21f418acf9621c666922b08c18cbaee5ec22c57b0a2d6c385dd6138d2103e91f33a6683e83e9de0fa674519c60b08fa7081f4b1093334519c65ab920c91f44a8a11c6cc8cc8c91420a166469844996708665af33a7393a17233a7183e8ef6a5215d5a5)
(k 9 13 0x77857847b5e5a8dd99d1bb585c30e9146bf8478584b5146bfb3e16abd81de518c916a8f97f0619ae39c5b89f192cf85d4d48c11228f84e8d38d3b0671ce194616a5d4608b093a58afe27c518c13622ea5a8c75fc8fa261ae6f4c3861c4eac2d08d309131447c4eaea1612fe898b12ea60b3ed2834a30428c23cc7275130cc93ac18d8aeabf81ae31cd2aea4786384f8c72757f09d1ae13e63ad6cf8ef66cfb0142cf93aba8d2afe1813125086a4a15fc6a5a548423426d7f3341cd0b535d7f18e0b55fcaf60c34a2d5851a5584d485a895146e6aea1a5674e6833c57966b085795a669c22c20b56bd750bbaae13637635e6ecb123d7567c5dcb08c115e3065dc5d56128c16ac28cfb4a0c296a478b093aba962bf9ce1160c92c4314599a528dd51cd28428d7f02c4c9754d886a4ceb4abdaea2f66c4bf8bab1234a73431cc91cd5fc9b17539a376d282eaddb4a2ea64936d481e575175324ad19d30e146c18e6afe32561334614146ceb52187342d2834d871bb60cc90d328575013a50aea60dcd1872fec2b0234a2ea50b122fe61469d8730635e67581585213bd23)))
(k 6 10 0x192d780875d48f376325af43c0589d25f8d708738c5d4c743d9b05896f28cd796939c67c1624e91e1613343247346499acc8793023249d5d4ef1af1ce0e767dbb2421ce6497e33e7c85d4ef38523)))))
(br 143
(br 160
(br 194
(k 8 12 0x1f2c187c8d09c13a56b0e9584799755b4d8851c851830af316695c116b0f710a58b12b6859d6d6a4284c48bd8af2d66842ce79b16d485b9476543a451cb5b520e92ced48b332a7996a2aa721c10f969dcd585831cd67cba854cc5b3e3dd897e56d1c10bab4ab58e0a8e63c3cd890c5ace2d679874a8ed4a721474e44fc3a5477e5950a3b2acc93a16b28c5acaf97e28e12616a2ad6b59c12e6184b962c19e63ec0cf62d6718e1e619eb59831674fc5ed872365182d655ace25caf0b3b1e5acb13bc91)
(br 182
(k 8 15 0x1e6c18508f35d42d660cef16b59c2c2619a560c9c9d21d2cf96718f0ef624d0aea2ea2ea74ad631a5ecb58b52727b912bb8ba828d471623247782f4578d316e30d473a47b95f1392ea3cd675dc9707996b342ba8778baad6cf8c7857ad6b399e0c499a2c4f32d62fc34a4e8b5b1a17e6358305f946668b716a74813ab5b1a31ac19ee2d6b382d6c6989734c19731533066242fc77ad6c583c85fad65cc5a879922122c4b42cf8c19a32e6316cf8e6ad6685754fc6d4d499538a36ab59750dab1e69c2d5a102fcb507d285a55acce9751e42b457c51cf30c796e34aa3aea1a56a457cba8af2fc1422fdc55cc56ad64e8c39972e62b45f857cb9857b2e508b315a2be684bf46c17e308795d4b572471465c2857317357c5696163c57da917b1a560d47068cd4b9250850b6a5d42f432e32e4eb922fca16956b4e43163cc15e4fcc39aeb591b7245ada1244f9)
(k 9 15 0x60c3ec166bd9e633da12be0bdb76d08c917b3125baee63c1962fc7daee2acaf84b8c93427987998f33d8b0779661222ac2d4ba9e61ded08bf33c1c967448b8a5d46845a85085096ad48916d45c8d499a7c812268b6a6243ec558cd6742e46697e9fad609f3e43628daee0b31f24f87b95612a36a6547d07b842861942ca8fa5a86191317e1e6b38f924434cc78b327d1b1561222841e4b33ccba99ad08de09f2ae66830d5733a4b819a79aae598684cd03699a28d9d4fcc9028d8f19a7784a9e667818d26d1b13917b26cf927e7b95705c9f2ba8fb063da93e4669773a4b713f0ab1427982ee79966d48d486a4ab3bccf0b50b50b52845ba7e352bb8cf0d0a7e4897203eb8a684c6b522e46a59d0598852d407d2d457b522e48d0d0b762e433eceba248b6a7c82d5a11ee33c2d4489f227e156598e69f2b29753356b5cc1567797b2d61a52d6d299a59c910d3334ef0cd1de316d2aea16e3bc2dd8b65428c489f61b154c5a97b1bb5acf75dc890f319a0953bc7b8cf0698791b1255773342ce6992244b421e628e16a5b85b9863bc7d8d48c5ace798a98b52f67b8658a39e648aee4b860cf30c1acebd8b38d099ab59661770cd324c78cf5cc3167496e0cd32abb8335a10f763d731955d45dc64866b1e658bab162ea5baa6065b1a1ee5599a1ee334b71a133e674c5aceb5a7e32a1c44c83dcb52e43345c86690a3083e93a15a16b6947d32a9c85ada51320fa654b502ad6b30e5eda52ea34ace99a2b4793e561)))
(k 8 15 0x25cf318e59c3ccb510b55d591571865b834c25c6596e74832c274ef2ea33d775ac5dc60cb58695832d6c28558d2966bd9dea3833213a1a9275735ad574e4f943c183274b30bab4a5acc117730abd83e4c30976142dc6381dcb75dc13a31c619f2b697f183615af3a430ec2863d8516d6945ad734e42eac3aeeac9f60bf9756945ab1613a28c28c5a9ee1a53e49f5aca380b73a479922378798b70911e666b1e1762ac5b89f0ab3dc2ec5b89f5ac3cc7b9821e63dc368558bb67c5199a6483347b99216b334ab19e1a25b97e2a63243dce6b626043025dac264866aea0cd1ee2bc509a6d09e633c17e6996e0b69762dcf75acb50f90b3ad616a649561eec79f6b9a7e01a7665a55657702d5a3332bb9c11776a4d7ada16a46c1f6c086389b5b4284c30c30bdb02c296a7c81367d8c30b5614f9192bfa8e748bb9ee54d5f))
(br 137
(br 156
(k 9 18 0x74aee5ac62cbd8e71833ec21e7d8bf1a6b5b0e31e30ac1870ad618b63c694d498b43c39c879661665faee17b43c61d470e9316bb8cb8618f718e35d9f5ac51cb598b27c18562ce69c21c2da8b1b2a38a10aca8fac78c795e2fcf9063cb59633858b0c7ad66b99ea085999f070b16c78708679a6b58c198b0bf31eb58c596b61cd714707b98f5ad9f3ed691630d78d2b3ec19633ec60d0f06959f3ed6b05b8559ce28e7198b43d770cb16e032dab4cd7721e749af30e2bd9b05d5c93e431ed5966c18cf51c2dd7b0c79f22dc51daf58c18b31e61cd73e46946a46a4af39230cf918f614e90d72cc3dccf5ad41061c62b3616e15e8d82bdaf21eddb06a3ad22f65a443d8b55d6d060ccd9ce5ad6905b9a516a31c28c5a8d73e431c9d1a52d2598234b48851424f982a39633ec55d0f5fc3ec30c38ccf43c17530d6b0b587cb06624af2dc36a2b5992da5d4b4b1e36ad0862c68423d8f2dc43cc7ad67cb0a16b186878b75dc23c7d96b21e2bcb30b70558cb3847bb1e5dc11ec7b562eebd99b1990e161c6157515e34c63cf75accf5056705d8d3384738698ca8d32b27b8638c31a613e34cf71c61ee62cbf0a11d273aee448cf8fb0e763c5dca996b2fc5dce30e72bcc1057ad60c31a635c35cbf5ac9f16b54c186bb8abb062aed985fc8793ab5862d0f54cb704f87b96eb59531aec79f210e63c38418f2ea518d362c2e470ace16a6ba82b5865c2ec3dd6b6ed8b1a16bc16a70865b5ec785189f35c39cc554c68434c558cb63d6333d73)
(br 160
(br 176
(k 8 15 0x2ce698698b53dc59caf09d1a15ac658bb16e74a1e19709d27c32d0f3a58f09121e7d8b590f59c3ecbf069b1661c2d4f75a42d25a8b38d70d33ec91614890ab1f60f261439cb523c34d69073aee1f6a3a1e31e5ec31687aae5ac9f14716339caf17e5983e85999d08f1ae2cd6d15a1662dc5590f1f47905ac8f17527c5ad0f18f2bce910f31eb385c8e362cb503c93a5f85cc9f15e62c63cd30b7316878d28d30568f26946ba1eb58c79561ae58cab9772d65f99a7c8b18ab09534cbb8c597b15e718c59ce16e2c61a65d4b1b16c78b398b5dc62d5328e1c235cc5ad65a85b8156c5acec786b8b70ab62d5319d51c61c7b9670ad3856b334cf)
(k 9 17 0x67473c73ccf63cc2827d8f18d31eaf8c7aee0af156d78bf0bb0a12ad8f0af35ccf46c3a42ecf955c35e68415ed7867abe3ea3630632a3e55762c57cc19f615346cd71d20cf57c66857cf955c57c9d67436ad986d4f963c675a130aba96e18b2d2708d48ce99a33a384a133c1856a46699e6b8b49f63a43dc2e4508d727c34c2bcc31ee35d5f0b516e27cce8cd1ae678488cd2fcf95ac6142d43344e9121ce13af899d07c93a508679c60e9284cd1e43e46855f07d9f2a3868843dcf3e4d7b1e1af51c19659b1ebb85d8cb3165eccf7240cd2cd770a10e3334cf6257502dcc79f20b551c284c4b1e67ac619733d530d79ee31c4f85a8e333d7719d0cf71419ed78f91d22ccc596aafa360d72842241e4a133417e62da533a6a49d1e41e423cb7186508d10d12e66b82be4f9ae5f93ae48142698b71a530ce92d4f90f96141a357c2b58f3a4b30cb1a630c7b8b319e1f65faeeb584f8af30e14718f28e5dc6bd5f33a679c68d9220d763c6786d15e62caf82bce32be48ad2b6866cbb87c9990a3332bb867b62c785b59b1772740cf38d6d3342d585685750c795f06598b63cbd95f33c62c67aeeba866957674b71690ba98f2dc7baee316614cf62430aaf870b1e18f3ec614284ab34c6b85b8af1a357cc31a32cc31e5598e7c8618878b763d7705b58f18f1f424cb93dc624ce836aee5d46c448b0a7085d48918f5cc2ccad334cf5ad67))
(k 8 16 0x35e5d4ab0ab2d2cd839d9b34c23c5a51b2ae38cc49422cc7486b88f2363a5752ae5a838ccf30a58cd19962ae2d56b0479825a4e757c46c2bec48b53e427cc109b09b2d44ccb309b13a35cf90b51826383059b5dd751bb32eb58d785b98235d693ec2ee698598b530a0b331cad3ec2cccb0ab1992cce70cf38cb4a1e1770ca96a16a2d6684796156f0bbb62c78910d0ad663cc13ec1a11a167c2cd0f23c519f61560fb43d836ec3e46947d85b9d287ad6c3861d6b1ce34a698b30c796f2d46849998210f1b42d5a15acfb0b79f65acd75a5610d2816a60b36d785ab0aaf846c63cd2b365a81c6cd9ce55ad21f20c7142234f9099ac2d293a06d0c75d4af9f2166bb96a09f3146a5751a557c9985098e584c106b827cf74cc66d5f2d46381c46158f0c56956d16d2ccc15a4fb5fd47)))
(br 176
(br 160
(br 102
(k 8 15 0x4796719d316699873bc6b874857a76598e30bab16316718c58e93bc1c6c589d9de5985596b59d770c5849af67199e17e13b24c5b9ae7c811a5c95e33c4fae62ea19eb38f213e5896632a62cb399616b33c62daf35c5bc2bd670ba9121b12246117330e136c5844aea60c7935cf907d0694950b495ece8f2224b315a17532a3065d59d59c8f384044b12b38b3b3a5f8c18b9ad616a5d9ae7b8ba98318f0b62cc63cbb9961221e49b0bf09517e3c8ba8bab1e5ecb90792bc2bd871adbb1ab2665d42eac791e37613e9996618f6558362c11e9d8999661a716247857966bd826d751e6c586ed8b31e2cccb6bc196b993b0f7306b59ae19d28c5883295e38a2f6684e2b3a6549519d5d426633d9d2b5673bd23)
(br 90
(k 7 10 0x1661733dc59843cb910f1f4e932c4fc4b92319e14615a7496648c9d17a17ac28ad16d3a4bf62c30a588479ee60c2ee8793f3a421e748bf2cc5b45d4bd62ce318b12331691962162c289197ec1832c2dd8b18b38d6d5d43169f8d09852cce916b3dcd70d9b0a5ac2e46c438d853858f0e31721231f5bd684615893520c28f23a48d035c718f25d458be23eb2a2b567)
(br 78
(k 8 14 0x1a52c42bc3ecd13dcba85b9d2b685787497e1ee65821c43ccb3a42fcb309f8f93a4fb5b4614e91eeb683a444ada5183dd6d392ce89535c3a47cb52308c2835d951545d45d4fb0b132c0b2589ae0c1a467396b2fc67c999ee28e5dcb598310f63c5e86a4af214e95b5390b10bb8bbadad29a10856a53919d1a9214610b121e214214598c21627d9676547d012e4a841614b13522ea5cc33a658b35dc694ba84a8f767523724e108787105d4bbb2a5b8f96947d30a0cf9f61d2c5b7a1eee887d8b30f71d25b874a1e1ee5d435df13e5a11a1059ba2c18879c51f221ed0aea67d951332f60fb5ecf717b67c2dce96956d1a519f10f1d2ba8f90bf2f667cf75b59d1a53421d21f47b9673e5a909512331633e43cd71661cd43cbd9753ed853520b31f44ab2a38a21ebab3a708f22ee06bb0a2763edd50999f631ac597e91b0619d30a7093f59c91)
(k 9 16 0x18b654d28d2aea0c7966c296d1e16545d1a52ea4a82bce123431ed28d291af883dc51ce36945e8598ef1232fc7187195e2345684497ab682c4a318e1625d9af31638c63d672545895e16230ab389504aaf6ba9662b45e9c21ee1a159c60cfb0f71673bd8f48c1ee17e51a465e9723683ec9f12e59a8e2ecfb09738ca307792e4d88795e1760fb28d232e459c7491a1e44c8ad0b907792e4c97a2a8c298d0b917ab685eb5265461077877ada3ddaf1751753bd8b0b118306d3dc685752e4fb0bd0b5947614b93a41232d66cde96f4ec874b621721f6d888f1967087b8e96856716d0b39462467b9723163a4b395e3281b4b1048cd0ace778999a10c7a46ba9f627e748778e92ce59972da831c559c22cc2fc48c2e9de5c92a1831625d4fb3161f674865ace26c5d4b31f48509f9620b162cd30a31773166bc784d58d305191ece86ecc795ed7a461a67d9de1ce25c1c4b1a465f82f4ce857baa61d2335c61cbb869b0a2bce360c3126c4d0b0a3c2ce830e91b3a6d461c17448c956858574415a12aeaa46d48c18b482e45d25c678cb15ec78930cf2dce30754c2ba230e755a948cf306adb10e3b6267cd5b16c29b5352123306c39ab18b15e69b3a7088b8558bb15e2b4b1a460ad48c62ce163c1f6709232dd9559c91))))
(br 157
(k 9 17 0x12e3dc4fce307b92e334559de12e1b5213dc6687ba7e1ee608dd98b2ce578b59f235e7197e09735c38c3168896b3dc5797e5a80b738caf6bc628b79ae33e1822bd211eec59ce06d2fc11ec59c616a5983348f1af31e599671862ce579de18659c5f98a698fb5a411e2c4778cf15e05791a77966a381ae599d23bd110779663ed8f0c59f65b8274ef1f6648b58c916f0f95acb198535c0b73a5850d30e9275773ec51cb58579970fb2743ed8b5dc669ded282bcd716b1a635e16669b061bb2bc5999a77867c34d832c4fb5a50f13f09993ab78ca97734e9086547356f34ee7833b5ec180b5266bbb4ae7819d776bc69cbba7e0b573c73cd294611e588ebad6b79ee09f302e6969177694f912105a9ee0992d58f5ac1eed385a48f63c879af60c18f33416ac79ee39ed3ad6c59ae15e15e62c5a98f33c2bc33daf3cc68c3242bc62ad22d58f0b50af316b499e0af63daf35c0cab1668d692ee2dcf72fd6705189f63cd78146bbb065ac12228d8334eb797e1aeb389f89f82d44d97ec5aee59c0b55ac3045ab7662dcd63c09f22c5585b9461365fb16b784e8618bf2d45bb5e7b9f60c196b1836ecbf1831a365460cb7b9a32a7358b4842646089d32a166578c559c6c4da822d8b2ee6d5cd16d654cd2340b3604c798b34cc68b38b384db5ece84db1e2d6c595e0c52bd9509507d95a35c4ab023141ae7bada4e8ce96d2f660863daf3621ae2665996765459c2bcc32dace99a6480c560cc168c32a5bcc6a4231ec1b161956ccc7860b46b383147db0634e674ca9895ac314c587b9f6bb87bb1e3125dcc7aceddad2312634c78bb97b04e9f6b59ee0c79a723cf71e62da73c99ad6c58d387baee2ee6698b6ec31ac58ce8d3932bb8d3af618d6bd6f485a53bd23)
(br 159
(k 9 16 0x14670cc699f62c3cc38cb708b8b763cbb8c7aa6658694e919e0e96342fcb53dd6b0e92ce3cc748d718ac0865adacf8c10c09d25183e832cf71c6c08b90f733e5d56d2d43a4cd3241225d9ab16a2a65dc28c5bb1ec59ceb982eab9b1e2e6468196b9b1e5a8bb98f2fe51da50b50b562c608b9b02648c68b5192b1817e7bb4a5cd6b3ec6946489b1961ae488459de0ca8fb6b40fb5ddad694911ad634bf0b5a72334695b13dcba8674f082cd6d17f2e666b5a4683dd77032ce13345bd750652da7bb161f635c66ad6d28b698116d30466992518634c9312b382ccc599a3ec18b5d4a335c33c658d759c2ea658709f659cb10ba9ce5f85dc2fec79165d87d97e2ee22c2fcfb62c5ccbf96b3166b87d98b59cf72d523038a58aa6c585fae617eb587985799638c778bf1ae6683bc71aa6346bb86b8c55fc3ecd08c50bb0af32ccd5cdad05f8c935c16a6bad62ee31e0bf22da348cb59f6246182dd8b58918fad287193963c34a9199a1ae17e669922d61f6dd8d71965ab167b86741c56758b624625a118b655230bb8e162d0b59d69)
(k 9 15 0x18b48435d831230d71de38d0f18f10f17e3dda10e9635737340d72e6d79ce3165cc6ba1e1c29196a0d763c908c59216f4314c10c53166985c97e1de67cc79eeb483dcbf1de1deb48c58c906097eb4832cbd9de91b5e9983056917731e60c2dd731691972e68597b39c31e6949d16960c342bb85a58b60cd343c2fec18c787cb06274d718f59d234e5571af2d20c110f48d9d2d213a62b06044b5e878a9ad27183bc91866a1ec196618316687b2e0b348d7f0f70ef0ca9a3334baafe918d312354c2de99a1e0dd9c63a50f58ccb018f35cf332c4842422fb76242598cb0c333435e6591677a46d58674ef0878cd3bd690cd35d6b0f70e68f7342c1ad216e31e342b7b06306cf87b99f5a5872c62de03d98e32c5bbc62cce9186d7ac61d2b580fa4e9f219533addaee09708f1262ccb53a416e25c599d24e84b8b32c5af0c3946b4b06878c3835611ed196ab79ee35e16a7bb1e1bb06d0b730299b462ea16e99b567bafe3765184f826daf2fe5b85bad216a5581825bad209b13e5b83d9ae5a96231c3dc2664e9de0c127cf91c35fca360d233ed47))))
(br 160
(br 102
(k 8 13 0x1733165ec342b98ccb0619ec5b825d5571a31e119b65c48cd599b2fc77cdd864b2ebd8bb97b38da15b419e3e5a906ed773162dda9594ba96d0bd97e2464a83e4f09122fd756856b1a32d60bf48dbb091112d08d0b2e2ee1bc499c60e95b448c5ad6d6eccb8e37046849192a199284ad09515a654eabb21776c46c5236a58906587c92373cd1aae0cf17331691b9e3362f648da168d7517b30c678ef18b2f6718b71a12fc2dccb5d5771571232e6ba98e0c70c75cc684b9b461de3dcbf48c3bc43cbf5dd6b02ec4993f1833bc1e4cf48c48ccb2b4cb82ccaf1de33d733cd9d)
(br 72
(k 8 16 0x2765acc489188d15a658cc8e3b1211e32db11b15ad8b2be19e6c585336754ab9953125ad230cb5dda91852d62d6659576d4246b59776746d4c28578bf34655c60d9d18e6b819d274bb06b2bc5b9ae16d18e68cd719e23ca318534631cbf5acf918f036b8a75461c33c3f9336ed850c7b5266c15eddb12b6a461a633a1990e3b42d8b0a68dd117715e37e60c99b0add8685855b417ed085799919ec28c7aca18e99b5291ad655cef18512655cc782c4872c655cb738c2de1769f8cf06995a28c60c3895e7782bd3312633cd748cf3)
(k 9 15 0x1650b90f7342d48e16d432ac18b4b1616962cd09a6ab8384ad6241743dcd8ad618b312d89c22d679b0a0f37241aed086b95e3e4748f35ad6d0b5b2e2e42cc719c21c2e483eb4205d18b1c62cce16c58506c5bd6d47095a37a1c60e332e3e8bd785a10d7b1e2f6d096b2462f67cb92b6aea32a2ae5ace10ca9a11e6ab96b6a47243a4e48f713f1232bcf36541f2e48cab523e8ba8e4aee3162bcbaa4670863da91c91c53e46fc6fdc548ce16659d1c915f3361aec787d8d08b732d77066cbd9ee5fa46ba82f643dbb32ed098905ecbf48c33ae49f21ee9fb8a6a56b0af15a344f35b46acbd8d0ad608798b2beb59c224643d75665852741665788706d1e41b4b10b721e4e87c8e79aec783ccb51852c450b6a1d21c6bb850b6a30a589652b424c175b50951a96d42fc214956847f5891652b5230932d6146146428b51762bc2ee73cef1961ee7db1e2ee1767996691b0a18517463c8515a5b97205798b0b1215b51971c6d08c59c1595bd06f5c5284bb89d059bba428de83e58b5ac1f2da9c55cc2bd7b5946d470cdab0e5eda16a4ba8fa38a316de8ea92a08d665b512337aba9891b52ca5a42758970431e368c791a2d6598f393a356bd8468b3199274d714638c23cbb09d2dc5dc798ef2cc5d03691e38cab2f6c58cd887b3263d756143465985d4bd18f5946d175274ad38461448d9b2d62466158f06bd2363c48c48caf66c2bd8718f15e66d8506edd563d772bed4866c162cd8f31f6dd87bb46336d7a4632e68d6b1bf32e336c2868b8a1bb66cd1baa7258f16b06d0f74cd236a5895b539)))
(br 157
(k 9 16 0x5688db0a77846cef3241de648ab3c62bc999c630a19e23c649c65a88d8609c642c618930abb16678b70cf0b32bc62c932b23245b87ba66c686796d4458b2b21ee998af1922dcb1028caf445770ef314bf06bb7634cf30e11770b59ee2665b9421427c9692fc634b48e296b5b46bcbbb521892dcb5b0a5a8b58e91ae64830a888d323c2fd1b16e13f2162ccc78c699b31eaca365a88d88d96e649c6af8678d186ed696d43359d2b4146234cf34415a2bcb56a42d58519d1423245a8334c291a2be5f8abad2122274362c296a254e16346a413a709a22fda30b52d2614b135c19ec58468c916a688468c916b2d5a90b508d16ac6b0a19e18d6ed6931668c5b8c5aee18b33cbbb360c5b3eb597735e316bd9b31a92d6d1abe5f9ee0930cf16a4b811a67b162d464946688c78cf6141dcaf05a95e23c6886899e0f631e4985799e25cad2ccf31a32ee46c236b48b693a324d10d308f04e8fe5698609d4cc274ad2cc1e63d86b2bc0ce6197e08f74cab6ec1e6ce96b16b0ad3cc8d09cb6a654a16a4484578910f318f2bc30dbb5a44cc9d614ef48c2fc7798f2be09d57cc196e15f16a7b9835acfb)
(k 9 20 0x19e63c79b16306b98d08d08c360cc796b43c3527c85cce16846245ad8f3cd230ab889664bb891b7a0cdaf660db518ad08754595236a457c5ed236d48d02bd0f10f18d2bccf85fb3691b0a2be6140cf43d8568448ccd9b56342bcafada46bea0a102cce148c30e87ae63eda11736ac342b9b3ec29a918d08795f60c2bd7b68433657b0ada88792330ab696a0c538a6ecbdb422f668457d836d468c2bd9b31eb686d58363418633d9b1c23cc19e3ccbfb36336dd98f2bd855a55918d10b0669c23ccce8bd2cca30f31de2fc910da922698b28c68748e3245b557c6d4bb843ad657cfb15f0c198b28d235b42d6c68488748e31ee32cbf57c2fc6ed9d30a185274568af0f72fc2e63f99ac6833d8930a156b983f9962161224597ecfa461562de3dd233ec1ae24432c1bcbb97e5cc5693a0ad3bc798fb2cc85a46519420bf60cb5871956166678f30cd9ee0cd1222dcac9d25f8d711b10b24c62cb738d5f0f30e133c2e65d83d9c2162c28c29e66b828cd73443ccad0af32c1767b97e918c48386d0b1638ad5a3648c48d6b15f342d787192361d6d091aee17eaf9f65a860cc09775cc38d5f3621ee48c48d770c0b62afa222ee66d7f018ab2b36919870d0b8a31a62d9518ab987babeb586043cd231f6518b98345bf48cafb3e31628ccd0afb02342246cc99ac6b3a386246c395f5b4c918b17e2cc6782fcb71f6bb862ccdafe1768d8cb0bf8e162c2eec59a346c7d9661b52cc51a366744ab42176578c50ef2ac46d8b0bb9de658bb9f6dda4616e18b38d1b18b16665abe15e3766b88d966376659e61832b2e28f333a15eca87999a5b4c90599c216e19a5f95f38d0b5a53f1bb2e661435c7985cda135250bc230a778c698b31e615690b4b2e6342859930a38d0f0c1ad22eeaf8b4a465f85f98331e5a4af9f616931e634af1826acba9852d533))))))))))))))))))))))
(vacT 129))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro c hl hr h0 e129 e131 e154 e122 e142 e134 e158 e162 e126 hne hav
  exact useF (by decide) closedS (by simp [e129, e131, e154, e122, e142, e134, e158, e162, e126]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
