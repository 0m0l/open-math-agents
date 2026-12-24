import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H4.R1.H4.R1.H1`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1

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
theorem closedS : ClosedP 4 [(129, true), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, true)] (rootF 4) :=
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
(up (br 126
(br 140
(br 114
(br 95
(k 8 14 0x9b04ba2e11b2b65dca512e488ad11715a548a99652e4b701d53f2444e8a90912b45c9ce1221674441d4b72a4274b90c19572362dd6718557c0ea1d4512dc46b0617d55cd18ea26c4696ebb95f56c6846856708d56cc2ad6598a995f05b8eaab82f6ab8ea4a8af91a2ae2745aca93145c9d609f6140f24e97256c56c56ca9b0a4d94a618438ab8c316b1655e54114e47ca50693142948917d14a614b38bdad61662955b05dd572b659cac94a2fa5ac295672b236af209f1a4c52442be59cc309145c2ce48ad615b5ac3422956b0debc8ada2eab8ba85683c83512a52af2a08b594e5499e19127e56cd096b2824e81864eb3aac8274528b35d4952ca12e0c357ca989e5ac30c30c59cfb22e4e861917294b5b06c285ac8713629426cc196b0b3a2e5289e1f64cc22e52ace22ea9859d855acadb32136295572244fc2dd5b2ee2ce614872e4d5)
(br 172
(k 8 14 0x9f0d711e15e538b289f2ee598478950b5aee599226794a048aee30a5e4870b719e3c94a14a4e9961d60a717232c1e4d709526c5b079136bc94a13625c870254c28f25289104a9724c9661d625c11a3594a2545993a6180d27392233c274810c08b7966738cf0b3073966678c32449907d96e60439c911812ac1024b8af9d66184f84c9ce598244a72f26792a39c39991196594bb96e14339cab14e2be2fa4e9860bb94e14eb98ab63cbc99e04899e30655ce72ca4c9663c98a0cf2ec13ec1887061254b30bb8950fb25c610fb0fb5dd811365c821d8519e2e43ec4d9860d6254254b9991183614492cc3ecca9a30fb7945acd1977674c2b024c85b8439722e6674c28ab1852dd3319119d57c69cbb9835cc70c57cbb9835cd33173654b306144fae65984e996342614b95ac2cc26cbb97209b1f4a51a130a644950ce9666144b8a5274c31e4d5)
(k 9 15 0x14a2745c96e0fb5245c8738b71721ce598af12ead9aa0cd94abc89911f282568a70a7166b599e2ae0972e412e548b92cc3ec1e4b32b55b0ad0b72d64caf209d3558530c1de538ef11e7589f0a725c27c3e94a6184c8b995b2be6196b0c527cb30b30b33145cc5cd5f09110262862aaec8825cc327cb70b71850eb5f44b84fae6294599865c82dd5b0b915b2dc57cb30ef5ad85354136628d52ec2dc2bc5983ed9109f15f644b92dc3ec8f9766a850cab95b26c3145985b8c556d7739c32225cbe93a11e4b9bb69c25d7356c3bc7d91f0752fa4e9d617d30657d5b15b55c57d6b2cc2cc5acb98e65ec2cc9f2942b654c4f94abc98615b1735acb3177346c78598a747c2a63791f5e4cf5d49516504c8b72cc0de2dcb325438c5dd99594439852cc2cc952941de22e4baee5c85c95e6a8439761725942b447ab617229c970ef14ebb85289761415a3bc4b88f56c8717723e3421debb8de1dedf8b70b70ad1bc871852ae2bc5ba7611b1bc5282b5652dd5f0bd9de2bd6b2cc2dc2e45392e2f2528bd99108daee2dc6140c4a91bdad2cc9530c0751325985e4970b70b71d4b31e4c331415a294c319b2ca14aa99770a715ab5af20d72a42d65389908b2a4c513b2b45dc5395615a29c4594ac78bb98b15f56c57d7b18b63c50455cc34ec594d1ad659838861966574c2862c59a8230d9105d1c52fac8af20de5e48f9771772be5996b5ec950cdaf230ca98a0b1628230d3b0b35ac8733d67)))
(br 106
(br 164
(k 8 14 0x59af6b385dd7555c5d55b16d57c2eabbaf6594c316eba85bae65b4b7b061993065b4bf57c5b4bdb420f2b2861aea604a51813245bace17760c46cc1b264fc60d750f11833423cb0aac9f62ce2b6ba822d8157c15b5d4b38f261b622ca3063c8ac8c18f2785751836045d455cc1b02615a30c36c4991831672b21af54ccd9595d5931730e31de12e5faa6c2817eccaa6ad85f8b3b3219b28c2fc975d44e839d5b2ce57aee9982a65fada59c56c5b53f60c2ee5f857acec0830d5b0d3ab6a986486655b69d77196ba81e4a559517)
(br 74
(k 9 15 0x15b54cab95f2eec88664b5ab646d831af2227145ad7b0bd8896b5a11ad31ec88c8b2ab3856da10789b1765ad32a18f59d410abb9ac097b5aca168d5b68456ca51dd2827348909f63c22463d672e6fe85cd5b2bef88af83345b8a5225670b99862255b1c534238bb2cc8ad8afb42d480e756d5f714c799919318f59d41049685915d42feec9730baab61f69fb2a286306ad9956a456da50d6aead08bf9732ce5dcadb020f216646c46d831774fcfb6455917f3161462fc57d1b15f60cfb05da36b5859d172bc3767daea0b39666ecfb34a6b416e7d8ba87db062c4d1ab650dcd1430a139a7db2acc8578342b38adaeacc8b595e778799a55fc3bc2ccaf5ccc35a4664665750b9b32b384da2e2b65cc66d752ce16e16eb39692be51d993ec47c2cc5085189d1ecef30c3bacc8ccaceb58744d699f57c4ec88852b2646c5b98f59c7745eda116763d756bc59c1cd565751162b2d5877a36274fb17f39e5d5171e93a2b58ad888ace1f6b4b5a09d3bc1e4458972ccc360d85)
(k 9 17 0xf22fc13a4485d59d1e4a519a0a195b2cc7d0b33cc2662fc63c9b39cb5ada15b28659d175a45b4e32c410e5d8ab042ab25acb30ba8e22642ea45cc722423632c4d8389864b851cfb22e638f25285f88503093f2364385a5835643ec356d09b14cc59d6d1e4972e41662ce6b88f1363c83c8778c721c890ef09f224bf27460cb38c1877ace2cd330d4a2e5a56d04d9674cc52b321deb585289b274b10f31e93bc372b69960ef1461462bd730e7274b31751161e64e9129982fd9f0e70e72c55b0d759ca3a2e09b60c0438b35b4b92144488d0b30b759ca128c2ce4398e2be59c9d3ec1ec2cc8d1720792cc9d30c316141f6b39572d657c2d6ceae63023baba81e59d644e694a2ca2cef4ada0a32ea654ce9bd59c322b38628b3b3ab294a13a2c41de51ace16b3bc7d94a2856d0ef16731c5b85197e334b687793a44aee1f6284c332a186c19530af51c28eb694a4cc2cc6586197e17e57ad67783ec999de4485884eb2273ab616b28e17e73ada9f87d8c515b6543cc3bcb117eb596d16d15b32a508c511a61ad218313a59cb115e14a5f975173564147284a31122cc4e8a53ec2fc2c4ac8f606113ae48f160c9905296267ca396745c3cc28cac9ae2b2658bf5ac11a598599422741e4a530d851646842b658ada5642da44b02093274448439921ce324b905c946a39f613339ac08325672ca5659d2645d417b5d55b2ce4b84b8799722c56d19f0b14456518f5a42e450cb11aca3a2e1591f66442ee7dace3d9577042e6ac9672ae2fd6b0d717e2dab39470a50acab62e6a38acace13aafbb67d84589d15e222564d098f5d53305fa66266588888bd91b6844cd8f59c14a4ed673edaf0b3adab58798ef0b30b337a458bf13a17e3bd754cc2cc67cbf2ce8b827ca50bf1664c88917509f46c458ac9765c8ad9671124e9f6c1b0a5046d)))
(br 102
(k 9 14 0x538539622d2ae9c62dc648c3058af22ce66ca994722d792a42a56d644bd8a9af2173295675042ccb58a70b15e4f10be8c59668ba9217b2ce56d171675acbc868cbb93b29c59c59d79504e32542d6368ccaf252468ca935c224bd8224bbb32ababa6782955315d28ead84fc498b357454ad603d95ea389f91b14e2bc935dc2da549772929d85993e11619c5245ec659522922fcac9223a84792a0d0a923c83a95e468328950911730de1945f9525256d29456c665832ee0baae6338ad84696621e528f22e657b4e2d65cccb0d78b633214aba8debd8f661814a61b321b430c30cb327e56cb495233216661aba58862d5d17516d20d4118617646c5d55b0cc906bdaf215b1574ecba8505751412f2ccaf62da2a6bc95b46daf1bc162418bdaceb58b595b3162f6b3830d7b06f54c1a168d6b27d790c593f1995d56b5dcbf1ad09f2baa98a996b2eaa083d84fa36bb8a497530d7333cef05b95f5d4538654b75cc3322ac53ae6b5822c9f9422d22be13ec5b3258aba16b1af5d44f9de2f25ac8b0b70b7504b59531411162a466454aea2be9f94927d730d593e17f2dc891530bf9125b8ab0a9b32166af93e338d395f2fe13e13e5f8d75ac2fe4295616611a5f8d72dd3f574c9063c53aea0c92a45cca55b5411990a0aea2a645952254255595e4152152b9aea14e3bc955ac5e4b58ce9a766467456da74fd5d33c5dcb58adb4a3245b42dc4f88f57c3396614a15b14a3c92abc82fcc91962c4508a485ec8f15f32c2959156c314beae65b42aec195314abc8f20792944686295f2c467664075156cc9622b6af8952fe162d795f2cd5b04f92ab9b32294790bf324254a10a55245ec57cb30b332c69c8711f27c2fcc915b0ef54d792a57530ceb)
(br 100
(k 9 15 0x66459cb312e5193f02ec7d152588548bf2942a64b84baba2ce4596b0ad17e29c45952438276cd96f2e65aca335ccf19b13f62c15745c6196619145c9b2865e55b0af02bda756cb315b4fcfb0972f21573149b07d33c26d3f0bb05519c5db3210a2deba952ad8549162b69f9662ae4ccbca865886793f07b12e2eaa18579f627e5cab609b4fcd705cab60ea578ba8ad5bc9f96615b60d5d28c50c28c2344eb02a483d8656b44fd5d564136bb8bb8a316e0c31995756d69cbf8a49992baabab615d62c5b84db063062daad9462b6bfa7e2b66797e7385f432699adacc9790628b98fa4593f2a42b6458ad93a4fcb29460c50fa4b85990a15630cef2c455d1f2be27c8b1412f20ef2c42cc6b96e16628c9f5753f06b8fb292b688fb021debc93a0ef56c4fc5acef2cc7d8af8c347c8760c5f4b59732f25746b4a493a2f25753f18a2bac0ab20d8962d68458bc8ab8c8abe5983e93616633cc52c4a913f2fe1de14ab685489b1f40fa4d93a15233cc52c5990fb5245255907d12e35e6189996b50c6bc9f9f62a630c6656b3bc12e30c9d32c875d41756b4b2b0655cad8af9332b6594b5b3210a11452830d5727422c9f81a93a5484e9751b57905ec7514a618ba9656d54904fc2248b6747519d2155d0c3061abe56c30d536646655d2d605d0ea1b48b1651ce54c4b90ac18a9aae62854cef09d17f4cc9718629234234656cbb9a15d4a90971864e93f16b6647504bb22428cc8855756d2fceb)
(br 120
(k 8 14 0x1ce3eaea2bcc70c8854aea152b69791f41523e86a2ea1f42f25496b5b45394a3262345b5750b32dab581b4a529d850b313f29c45d751752ce6156b0a90a95d4488b39592a65ac8b0a72bd79254cf0c291a0ea614c308b214cb0c30539625b852829c3d94a27c488813cc1022f2ba94a619ae2b215e59ca75acbd98b17e59c2ca598af56d170579666181e46d12a12a48859d3f2a5792b657cb99795645f96b0a994a30c4086959c5ac64d791651965ac9114e2f2a19624585387d08130c2f662d1763cb58c2af2ba99e2e6166ad8bf02c4a922c22c9530abc8ac8b11362cc2c434260c81162598af56c5fc5fc912ae5fa2e2b62cc2fd75059859b0655d5b2c4c339cc50ad98e16631c9f9622dc2bcbf0b330cad)
(k 9 16 0x17f23e3c84596228c2dc538b28b48f61222a62ceb28f22a62f2b29460f26189f294d70832ccf30152bcace3c820d7928c2fc15963d4329c5cc205595ac2655d0bf0a52fa1b4b115325406d594b10b1095295535d41e5595e4eb33c0c356c204fb664458ad93a15d2cd3f15b0c360d5b2ae57cb3069dbb56d7d05d274c7856d535e5750ab8ba2045d49915b655911652ae1332ba55cb317926d732fe0eb122598c315e09f92e5b8af26c55cc18758cf6645f4889661525f57515e47ab658862da711e13a5b8be9172baab89f9575fc2bc4e9a10af1835757d0af0b3244bf89d2ae6184e84e986594b756cbf0971760b325c684bb2642f22cc9922c5786b4be9324e8abb022ba2bac1ad22b61795fcfb15618e5f825d5b286306b99572cc22ed697d2742cc4e95e3c8b995b2ae588c289d0b156c2cc7d97730a56caf1954fc91564e70574b71ae31ceb1691660a51462fc294b111a35e5b45493a75996618b593308b2c4ae82bcb312e1de52816c4194a2e65989728c204419850539855ad7312e5755935c1e44b8eb31cf30b5ab20bb59c59d5d0b38b15745f97322c2d62ac5faea619de08b5acc789faba7599e0ab4cc2dc2dcaf1590af59c6399e1676c4b1574e318304eb060952dd7531c1ecc19850b33142453f5646b8ad97e1660af56c4eab215950c21c15e3dab260d5b31c1592c55b33c5f8d745c3021595ccadafa628bf4cc2ccad8599590950955649d17ed58bd9ad30a2757530c166c193f17e2e6ac8ac8b32bd5d39cb9))))))
(br 173
(br 120
(br 159
(k 6 12 0xbf0b999e2b233ccf16e2fccd19285af2458b58bc9924c82a42a58330a8596b6547d86586797e2dced0578b139c2c467858992354b306a9366b83246ab225b86b99a16e0d6f08ad2fd17)
(k 9 15 0xc71262fc524549922f27387396212639ced0b68a93244a85f4ed5243b58534a1aa39cb32dc294bc8a91622cc2a4c28cb5accf1862ca2fa5f8598be986b38e09ad5b46ed790c319b59d8507b1ad244c2ab20970a930c56b5a0f6f4839d7d2cae085f4b36159145c2d66a856992598bc99e30c6d0d71862fe648cb19e4083a4c197d0d3afab68da2b4bf0b29595fc3a4c9afaa48c1858861b062da5fad234260d9107b2da19231471b06be9520d518a35d830a51aaac9671831aa2b4bf1832c4326beada18674b0a1922d6b38739d22a65f8bf96b2c42dc598bf0bf3342fcc304b97e4d8c28bf33c39c0d65f99e5b4b145c19a768c28a997e67a3ed5916216292738cf0cf146564325831ad292668af97e768b386b8d5192c18e926457c5b8ed3ec3a439e6a8cb2fc679861661462c4ac9ce09769cbf0d535c224cf1971362b430cbf1120ed2056d3351716712a2a41cf355832ce3a5855acaf04789b30c568b145c858b71ce13617eb58b730c655470cf04098a61b5a0cf28c5f9650bf0ad28dad324346186d6b9a2d66283daf22d6b69623b4a9067ad60d525ca38ad1f6d692a0cd0b333c812f218e1ce2c51705799a2c4cf1a128e6a8588d78195d76451722c2dcfb25410262899142102588d895a618324d09475e442c6491619e6186b8b117e33d172a419a408ad08b17e549793b5d50ed0c91573062b4ed66c32476ae65f47d818e738d719ebe8598c919a089334c719733c5f4b76bc25cbf0e72b51719717e1bd294769362842843b4c55f4295731732b4c352421630c33d1729412a588ad6b419b28d171731667d8b10fb1a12d22f6af8bf45d830528a160cc316b342b69aa1422b41e43898a1aa30c6794a5e4ed61575))
(br 125
(br 95
(k 7 12 0x191394768d71922ca12e09d28c458e560c5dcaf96b244d52dc69c69c23ca55f4c8859abe5b9ca0a5394519d22da25c322c19ca6a857830a2949d57da709d2beba9960b33940935f4439913958346c394d1ad6618e70e70a50e52e439cc530c28c2e57f324091294e535411e618e716e324d71a711a18af08658e52b42b4c1afe0ad5dd6b0d6b4e5ad5d3b517)
(k 9 16 0x25c7485690e658d70a315aba93a28c5490e1751eca5022487294d53b4c70cb3840a31ecc71ae6482ccd509535c9302e583196315ad0cb3840b99d21d2af8f61d2a3b5a64859ce92ce18d1f21d852e66586587b31c1ec1121463d9d207b274519c2b98eb32471aee0ad21c718a359425460c5090ebf95f095274438bfaeec8823ec19462d6acb4a33246cbaad2306d48306c893a2cc34a52895166ac860da717551ca3159146146395755ad7309138cd52dc35435cc90449913545696e9d86a8644d532c578bb0438c89466a8c918e15e2ee4fc2255f21c66cbb89759c5dd5932ced0d535c09d166b38a313f21ccb02ccb49a53226a96e0913066a9763222eeac859ace2be43996c2827e57c872ea6595a70a2e2ea0d517251b0a18e18328cc92b430a628c7564e705788f946254c51321aa508599ca3240a95d45d4c896e4e92a2ea59cbab5a644b390e579c20af384a31de18e73821c6a44aafab38166beb9aba8bbb227286a55f19323614631cc92f22cd7d0be98ec89d25682dd5f0c19c2578759c23b4c19c2bb95e35c66c8f1dee7812ab397f16e35ce11bc60c5d55f2de3bda31d20ad3a4768d531c32c0f2644d53bc7585089d09d142438ac9471832dc2757d254e10ed0598ee6a98a12a59cbe84a88760ce50c517d284e904a9c22be7285e57d2be7495a8fb0a070b065782b4e931c3947087f0e11ca47a2e0e545da30f78b68e95f46fda5336578708e50ed1c28db5e67cbf96f5dd970b70b715eac84b9ca1911aa4a82dca392a16e5084a92e70aea1992ea6a9461322fa4a8579420c92b45098e0ad324a30a125ce95ccc3))
(br 135
(br 118
(k 8 14 0xf60f6324d518aa395e15e1772bd913345cc438f64e9722958509d0c28f6528a922421cad1770648f63354722e4d8568831124386f09b3254709b45caf31c13a23c5483229c8f65698e0f62bc5d99212e2ecc51911523227487497512e6483d8c92e4324bb06d3149b39c1913249b05c8528c926c644ad1ec13a4d8ad25c3a43a49b224c72dc51c5c859ca913228c56821cad5d45287395e638a9976718cf977011644b0625cd50c8aea4e43248954c3956b2dc2ba66855c97355172fc5d454cbf177072aee54cbf5e466c55cbf59c214c505cb26614568bf19155c2fd7547ccf)
(k 9 15 0x19204ed992bcc90af35428c87126778e50615831927385882a4d72dc35cc90e32fd0b0e751c66cbe94733c35c5f85199e19e5baa6185324709aac29d25bb9e0b742c6ab466b85c8bf1a317e5b9ca16215e6a9de16e03c9c25b9626581bcd717e67ad6458332bc8bf112644c90c892a2fa748b9199324136649ae738cf1aa1ce33ce30b59ae1912b45dcb31792c4cf394991470c928e5ac1126496e748cf11119e718e70e93062fe379c20ef3243a5470e33547087485ace91c2cba161ae5b8cf73c19e718a386f28e589a338c4c9aa0b1314e70990c539ce90e90e90af1662ecef4ecc917f0af35c479c20b13467184998a0b1314e71d21d239cc90589962dc50846992196569c245b320b773433c6a97e08d17e459621ce3845885f99ebe9caae86b8564d52cc5d85f8c91ae2ed530bf9533bc5acbf1c24986b8e50e58d72d6b98ad384394bf2dc0b32c4c516e2e66a8c99920c52c4be8a4992ba828cb35dce74cc1365b85b97e17e6a82b57933c1aa2da649661621aa64462966c2821cc92b42ea648628ab8973259126ce709b05b94a2244d8bf39460d5d35c274274891aa334274bb0ce91225cac84b8e590b2eeacb0a1cd22431652b0a2857504491e668664890b394a2458528c574c28c296e51cb132c68c638b3aba2b24e8a30a51852ea306c8912dd85785cb46146564c765cd705899633cad38517))
(br 115
(k 9 14 0x2cc60cb2b22162468b79921922ca62ad21662eabb85998a32435ecc9852c57d09509517d17ebb98a284314ad09d0b997d394b32c41622fca933264b2a1362842ee4397215a618bf0ad1522e4cf04d97e629da1755bc4295f0c52e66442cd7d08f30c649621732cc71aee33e1d6cd85baee57cbf4cc306648b117f17e5983842cc4a9aa32583162b482fcad17219e58856992beaba37e66469d3f1ca5f437ec1858b3e5ccbe867c4d98a1366f4c91830bf5cc850bf0bf17d23cc519e58af245864825472863b8a5959119156426c5ccbf32432451b36bc932858588bf93661434edf93f2fec185fd832b43066fda72fe5f8324384b32b45fcb79362ae1665d5a70c32eabf97e17732ef097f17717f17e4d986ac826da70598c51bc23c4d98ebf8bf97e1361665fcbf6bd835f43065d431d936142ccad17b2fd5f0c30a31dca325cd5342bf9761465c85d84796662825cd50a3324af05191e1ca5d56f30c9b0a11ae19e12e6a9660f2254c561432433ca3175146bb95a19e152648728d60d626cc32fc5fc568be9855d415e5d56f0795fc9b05795a5f98e16606f11e598ee2b42bcd497e1aa324629361aa33cac8bf98a2fe2cc5f992458888c9284b164517)
(k 9 16 0x2cccf394598e92dcd08a50cc9852c45cafa35c2dc588a9172294eb0d714a34e19a7591e16d294cb06fcd38875f4c29ca5bb461d630a72ad6618618d52645f45f4748c330a33261454ada4385b8c30ba9a747ce518e2da30cd527461428599694ed15310e16e6a86b926998524c895a16e29423c52986314e519a3226a8d745c3366785cccf1deb58d50b119e5ac3066aa161165baba02f23297b2a4eb0eb14a11a508d1952cc99a1520b13acb698a2e4cf1ae2da6a98645c664ba8b69a557c34a46a2e0ba9866688d60c186cdad63065d430dbb54c34e694ddada6a9dab488b8b719731c1bcef0e11675742cc5684b9decb99e03068f95e569c2618d50a31de334d70cf2fc2fc5489f89f97f33473469c5ba7e5fd83574306aead6068d992ea6297e619d612e18aba8618cf65c66435a57b225b4890b718e146678c32b454c8b96b1aa3066197e7687584fceb60c574e911f17e7696b0ef1ad19112ed584c9ae25ca998acc8709a72bd1f2d60e147c768af09b3a41e4579debb87588b69c578d3aee5951f17766c2dd532d65f98634e19a54d5d051a3e2a6bc8c517e76855d1f17ecd8ce8e68bbb3acc9795accf19936268c2da7485b99a102519da1deb5861af20ed2f266952a3819d2fc3325faf2e79af04bb3231d1f3ac5782fc8b33c6a8cc95d1995ac709ae08b0bf5d5a31495e4ca85b8bf5745242fd5d0bf30caf0bf5ace942d7317302bd0b5ace911f01b4af2925f8a50bf32ce90468a13342b4b69733a4b330c6a82245f9d26b823e638cf16eb98196d19865f8664ceae6b59d617e5cc2fcad0892e60ee618cb0e92b45ccbf47ced57cc9)))))
(br 143
(br 125
(k 8 13 0x5cc30c30da10e50a117d2cce109764452870870870b22618644b3354b761412e12e57986b485ec5eced1921dac599615a0f6748c51bb30a658658bf394b7196cb8773765cc60c9719327451ae65b8bb0ab2e65f9aa3760be92e8d8c8b26cb8bf03b57566d851930c995e70ae661aeeb381d6619592ce5d45f94a769961d21a72fceb0e92b414a186759d22fd733243062ce5682cc951d2b9856985294c30c332c0b360cb9986294bf39430a2b219b294e927ccb0e95cc2547584a8beb0a2ce565732ccc338421c31c64c2945992a5bae61ca2e6bb97e17e684ac8870910b325446c8711b2fc890c3175274c18508bf34a8d82cc9510e7294ac29aaaf8bd8bd8bb8628e11aabdb0aac832d85346af818ebfab218ebd821d7557d9b0a318619730c57d85384628618c931c0b7694ae855abe09b25caf986c29aac18564749922dc2d2619c23142be7498e18e25c30aac92a28cd55cd47)
(br 120
(k 8 11 0x42c2fc336b39570c7aca59d3f5cc2e6ac8c9acec299e1672bc59d3f0812e2b999227e3cc5b8ab8c9a7e858b98c9152678648cd0ba87d5cccf2c44fc324e91730ca12a5f99e13e27eb295335c990d705292a858a194729217ea985f8cb59c549920bf3340a759c5f992b98a38cdace54cb133c8b5e41850a526d855d4c715e6a85cd590af2ea5185dd8b1855ec336b38a35cca733c244558af0b39772be5690e0af14e6489156459ca994665827d5f30615733c65aee54c2ea4b8af27e6a97e0bf6b42ac9f9022a65f46a55f2b213e54d795245a45cd3f14a224af04d90214a5f54914922575334ed)
(k 9 16 0x66c6797b15332da7054af259d751d635c196614e50bb8b339459ccf57460c5b4c29867581aab695d17769cb48c8aaec584eb06614274275855ec2ba55cd399b5b4bdb4a76abe0b717533ced0679d61565babe1da6a866d5730d731430b398366419a778a39d64daf212e334dd8669ae13f60cbd9d6ae8c197f2a61ae4d96730c334ae8539c230cad17e09b644734a1ab237615630d9759c4fccc87591228654c9b334196a997e768c9b26595711d6165322b8a7e54cb4819eb29de2a674833ccd3843162fd650b155ceb66414aac86785496219e669de2ce19e669c227e7494e16515913f594eb0665cd5c4e95e4991670d51d2385771570bf0caaae62b32594eb0d71d6b485dd672d2579860b34fc33462ca335c59c0fa6796219e1762bd6927e669de2362242dd3f3a433c22d0b1860b12ac799834fceb5746445a43acc51463aa5f5775642acb493f19eb38e90a91722ee2ee574af04f9166791214226ceb1992ba5e53f33433c19a67aa62aebb97e76ae619a171294e904eaee5a5a30b31732fceb0bf028474844962ccae611655cbf3ad5d1731860b92ceb999e32c332b495a11233c60cb69733acbf3b55f32416219ea99ca0b933c659c20e10569c2ca8529cab38c595707b19b55d731653265cce533c55d830cf51ca70b39ca2ce2c425cb71d2bc9322a6136b98328c285360c60cb495a15aa9825c5d8a612a1766695ab99c21c26a8c184aabe0953855335c19460c614c9ace858bf2a632c185295532ca4d8ab9531472be55cb110b59c5fae67298617d60c2dc67ae63bc42c17e6796e3bc394d562c61432d773a55d0c5969051aa617329d9b0b995366cbf33c8b1690c2b5630659cb4b76ba82a667aeac58bbafe558b9819a638c354d931530cd30d770bf0b70bf3357762c9b3b50f)))
(br 152
(k 9 19 0x30669c1da638c51861d22f2c89ae17330cae8b9a165faa607297e7695d55c34eb9afa0c30e3574e108b31428ced09fa1630c38d7915d1865c8758ae9ce628668c51deb58528ae94218b21cad18a7697eb480da7196215e152574cb0cb29c5b8332aeae6639c20e142cd70a715e2dced0b39c26182e663ace2ce658e30b31d638c384cb07097529c5b8f359ccd1de0cb334ed1ca55831e63c678bb59ca7186b98569962ba55c33d6738ce10529967485ccae95317559ce135c1622ec5b8cb186ab95d394970e939c186588b98931530e942ca50718a542cab0a91d25b8b98ef30ccd1ce2d614aba8c30b1574e51da5fa821965ac718b5ae619a22d6905298e17e0815d4a733c32ce90a716b2fc204cf335673c417e618ae9c27d8336708b99c63ec0a73857332d69073ae618a32d8f06b86b9ce1ae2fc619cab9b061bb30d7f0749961c26687297e38d770b10b133c6b8dd99a0fb1aec185cca7334e10af16233212abe9c274ad6ae85582c4bc95d334334ba94a19a7885f82759306597e35d6b191282ba94a1ae4c9d2858b986397938c2b407931d7315a31e31d8529c31c2ea6394e17531cb11722ea659c630a2e4326254a70a15acc735c5d4c288b2ed0b0be97519614ec1866aee7186598e559c201856ad83644ab17332c37a5fad6728c18b59ca6b8659e22e610b29c650c28ca0ca35d73196b582d62194e23cad384c3195053a5ecd8cd92f5f4bb8708ba996c78ba92f0e11caa0872abac582b4cb0328bc9752b4a717d5cc6646e4a7614e11bd2fc1bcd7040b7a2e6659e2b599eb38336628d705d54117563d8b33c8b0e726c18a2e6ba9ce1167089d2ec66c33d7728e65832d730cb2ce3065fb3661877859cb99862dcbf0bf32c65c30d7335c12f395730ba9ca5f832ce559c1cab39ae678b38dc8d765c6e5733856b55d0f)
(br 161
(k 8 13 0x1bb384ad17f1171daa9b9a35a15267867865ad6cc8538af3b43b4c71ad3326b8eb65c54c5892f2cecc9715ac5ac9931e5ad951d219e4bce11993ccbc94e14e2b26789f85199ea99da4cd7315919e4cc18a558599771dc27e2a66785997555d912b4062afaba8ddab2bb85fcc58be284d4a7e4da2e1da1774cd595cc09b5ec2ea6795a8bad27384fc6acc59664d826cc718f2d6599aa11213f39c9b324156224c733414a41816245b2e2aca7166678c583d829cc922c4db366b8324e70e731cad3c43262f6ac8708d71aab4832c6aad2b3a2e4ec2d2bf9ce3365a56b065ace15927cd519238439c2ecd51921ce6380e121caf15927d9732d175dcfb)
(br 179
(br 95
(k 9 19 0xa09aa979170559c63550b16e14a3bcc30979865ac5b95f28211b346af9aa728c189798645c35d0b2d61d21aa30c469caaf8618d511766c21c6185ccd518e978658d745c85a1e37215a8b8659da5f432cc33221d285abe10e4bc8b86b9861c6859e25282be3ec789aa32c8716e1961da16e589aa8b846c0d23b4529ca354fb6e4164cb16261830cf10c33a46ba164bb0a0c6196354870e930c196748e342c42cb70788438684b5942254cd1e45ac9d15e6a825cc33a4b301766a8b121c4bc659864b8ac9562dce50b12220bb146669921ca665735cd8522e1227d96d6e45088bb223245d4b59e2192a09aa15628c15643996768768b9a165b9120439aa3252f0768ef354658769c61aa728c92ac21d1101ac7f3545c8e9183394c30e32dc30c28c5d86b12e30cd509d19a2ec518b689d12e6a8e53b5170b98cc8f20a732c9d3a430a78aea38d0b295770ae9aa0c19aa979530dc9da2bd170d51ae6190b6f4354618c592f0c95fcdd9da10e3b4444224d52ac1bc528891aa8586a96e718d76640a53350b1793b4648769e20cb54cef0b735c1926ed992e2376c290b355750858b722e30cd51ae8dad21560973c43c4a942c6582a4f15ac5d82ad8b196025d8b3c4b9aea858afaf630a1daccad63385983c477a5e1e2478a32ac19a16e549e219a282b982ac9114e30cf14bc354a342c3bc3c4a932c2a45184a8a09a12da549752e2162c29e212a2cc519aa35c77ad63c85a4cd16210a1b42c442c69314174cd192788858c2ad662c5ad7335410c379ae3bc172bc865842b164386299276916065ae62cc5f452a82388de8afb0a504bbad6076abed99533362fa5dcc2ad6438162b2ad65dc65852a82bc9ca678768356bc90e10e6a8ab2d244476a5e19a3545595f5ac3067691b2dc2947181752b4a55045ac2e256a82574e916e668b49aa858768c92d2052a8257432d6b62d0b33d3f)
(br 125
(k 8 15 0x32c6381c65b96632c518bb12e1c62ec658b321c639aa0ad17219662aee322166c194a8d89d31c26631d7732c5d8b722431c773540c8972bb90e2cce32ac2ec658c701127793a5585098e11b31cb31462ecd51ae1125b9920e31921c62cd5f0c930a2e65795f60cb70b31bb15621c5baee16e6a97606b18b25d0f16e156af853ad6658d738446c518438a12bc5dc2fe5ed772761c33563c462a1e1c257b06c28578ee1854bc3b5775cc970c28650ee3c89519618e25c8d89d12a6a8c287739412a7295a07729ce92944bc3547090f614395730b71c23a4ad2ccc300af324e1224bb1bb0af65ccb0cb1863245dc6a8b71493241ecd70bb9ca3247095add83f8bb8c32bc30c519aecb94a0970973b457c0f657887384a532c5b850986057c875dccb0972dc12edc986728658af96e6a860cc335d8517730a5bc2b4c30a5186cb8bc9da197224c90c935c25c649aab482b460d850ad30c3065acaf65ce12cd17)
(br 135
(br 103
(k 8 14 0x4bcaba160c3614b98ad156c98a09571cac58c5844ad610b29458b0a2ea5ad730b98b99855d50b614d09996148315e12aba857ae6b5810a51a162ad8b3845d455c97b162ac30a618709bd2ea56856854b7aa08458ab224614baae6b59da0b9962858c7858a162ad8b1bd112372c29a15ace529c5ccb58b917317329454ae6294e50e50e5295850a91ca4483488d0b3294ad1e4282528d197515e569462e61524496211614a729aa2e62e6629850792e6614a906156b224b13c4cb0c9b7216b32c70b460b9b3637a5cd6b68c650b58b5ae6d191214a2d654ccd8dec29ae2ae12f664ba8caaae858ae8295a329cbb99615e7686592f1dad5825cc78729412eaca8991595e50b1dac985c81bcab50466ced06acb15e48b54c162a085882c54163ccb0a519529cab0bb94a21666ca76c414aa09322821b5504b122c0518cb2950b336a0b4616963c3957d5742aced62ce3)
(k 9 15 0xcd1760c2a2e708e32bc32cc70768c72d62d6659560cb2acc93bc1733846a9170ae933354354e12ac618ad32c04cd8f2ba5c95632cd518e42ce30e31ae31c45ccb1ab09d32cc30c70c738c1723d88d0e530ccb08d0cb30cd742d8525c28c1d245ccb0cb9965592e070a2ecb9730cb38caf0dd85595e7197631c1ec2ad6b17632cef02ecef5cc394ad30c0a742c1ca8599b45c45d7732c32cc31331967182ec999170448cb6e56b42c5ac659866b81e50b08594e32d6b0d730cc76141ca3bc5ccc287b35d6b064b2e6145681e4e530ccb0890e11de6ed771771aa718568579c64286598e5583a45725c729961721966291e14125cab0319d23942146b8f62aca70a731c5041caa0aea264e30c29ae61a16c994a1563241bb5dcc98c5aba1c6999566a9170589d21410de749ae0f25dcab1922e6574d50cb3c4172588528a72ba668ae9561426a9c6858c1810ec99770de7295a17257c4bcc99771e285ae6619661c2156718778e362cb986b8718779ad30a30dbb60c4bc8591762dbd02c50b2e61832e65398e346326639ae2ec2b4b99867083b8658559de449733542eced05288942c444b1029d0b32c528d70a53345d9c22826a85dd8b176769c6cc82ace31ae2821567691762c0ef2ad536ec45ccb186040996cb863ae661431c708b914a718d518617218531ca535d0b5d569))
(k 9 17 0x658a71da33c31cd71de1da055a2eccb2e33a23632dbb1ae32e77aba448678a704eccf20c2ccc30a332ce11de5684b8cd1c217942ca719b5747692f031e8d966979652e263cb79662de6ba1614ecd81c2bca162ea6658f33c19e675995ad930538579867083d8c33a4768cc8af32c1962bcf30ed2ac619de0ce8f22bce11662d67799ebb8ae8ae8599862f2574c597529ce118f1e65bc3328595333cd70a72f230cef12f14e76ad215e4bc2bd6b12f1e62dcb30cd9792d6799ae2ba678b58cf29c14e3b5771a95accb4fd7305cccf384384658574549c2678b48cf3cca7056ae62e62bc679e65989f9d22de2cc5cc6699e2bc9f9ae3bc2ea62cc34bce11da3bcbab322bd691752d23a4768529c6c997727e508728c70639c23547299616e71828c6f16e1c65cca71121c6478708e51c66584fce106f2ee63c63cb12d6728c91da5699e3bc32c14a7299e31c798d50b738c7796655833cad06181bc2b4378b1294e306f29ccf0cf2e619e528ad27e659ca05cca55d5af05cd9d6645cd755a433c63c4bcc95cd9306f0c7294e317d19232cad0c94fce10c316e35c9f9d28592ea08768e118f0378ba92e6794a71831ccb5cc12e326b98ad384748529ca598528326ba94ab99ae19e4fda90cf0c30b596667ae611221c679da196748da8e935cc957c2cc2d6458459122cc2c45d56b166c299e16b22430d970d52d6c29ae17732c64c31d5f116598504c719a718598c9852b0a326599160588a564c8b38c166458cb2d6b999e06a9865985b8a732c2d6116d7ae66a414a638b117b68ccb88929c30c14a6294ec28648d50c3314cb33c18e5286797d0c29165285294e0a533cb996e32cb109514e669c6ba85b8294a738c2825ac890a761457ce333d3f42cf1))))
(k 9 15 0x1d232d7f1ae1c66791ad19c66a85b9ae3ac748c9574618c5832cd3b16438bf93a316649da5f85b8eb059aba728e90c513a76830262ab21deb2868cc357c1af4bd7933c3cc3c8af0a719612e32cbf3a44eaee0b35645fcaf8d73342dce909f2165dca98c32fceb1772be5c4b686b8c5594d181de97acabca7e64ae60eb2ee5f81668b82dd77574bf57c55cbbb2e3167787585fabe02b55f60cbdaba0bf62d172cd7f076abe718718be9ae2ba0e5332aeaee34e5dd332f2598618acaf23b4cf17f2be18a6b87696518a5ecbf3ac0e160d5d4fd7339c1335cca9916192192ac95729c196ba8565732fcc309f9772ae5f8a99ae8b8614bfa2e22ed18ed57cf103258b156768999c20cd3b4ef0ed1567183a55f2b25fc9d8768c3316a9871826674996b9865b2e0e932c9b065899324768659ca38cbf1732761dac59debb92e18e266658b98a99de6184d97335c57ce30ed153394708e91731d2acb0a2fe1dac585d933186b98668cb19277831ced38d77294614bf8c2a7622eab8c58acae6af81595e50b55c42d732ca2ca9d88babec9830cba865ab2728c91e239c62c5ccc5aba4cce91c6bb96617734666cbaaae57c1da5f8324bf5e471aa61572fc6b8a70594a74bcac8bf42c10a45b161665d8ba996b999e87827e56439a6ab0a97ae61855653b089059b264d8bf30a5cd6f2f660c1925f9590e15cc5f5655dc5ec166628a5192bf9a30e70c29762dcd519230d2f19330a16697ae62b271827ce118614ab985299238ce90b89a11a76147597762cd18c2ae61ca38d7b2fc17e5986a8eb038d1b35435ce1294664b36158357cfb)))))))
(br 118
(br 173
(br 115
(br 116
(k 8 15 0x13a5789106e46523c7185795a2be19b2a6479322e64c43d90e3764e4a993e4d96a1062b450cbf841ae6177524214812ba5695e1491465682c8810975249d1990ad2048510f13ea48aa2742c95e3d8a492e5a85fcb55749b324574b903e85095e718aa96d2e44785a8578972ee5c85caea1c6bf8dc8dc96e47b0a2ba1b91bcbbb0a524ad04b95a5b4c88bf99112ec282d45d8af6146d1490daaf84b8b51751b55526cd515f19213617526c8f2d4c307908b2d4116132c096a08f2d47926c1022d4d327e4885a89b25c27c2ae878ddafe27c9b15a34e5fd852ec05926c791021b4204ae90a5798a13f2d44e97e0c56144e84e95a15a6982b48f1a61a6356a98afb0a4d96a17d2f2a395f306578beb7a1222b41ec4d93acc8c09790c916e578ddb3215a33657c9b11e4eafe1a604db36ae9812bc2b42b4c5665390b91552da614629361921365c8c5106b985a8c938c35a4085aa92614ad5d4c7)
(k 9 17 0xc913a44c31d590e304396a2dca111310e524ad02746b11e578bb95a688898c93145dcb915518a2e410a898c913a1e47b10e28c4b936ba8bf97e08f1c65686542b45fcb7186cca8e69c1aa5757f60d1311306f26c778cc856aea479462ea5f43329895a354bf55c5545dc6b57f5646657908f60c13aaa9991995e462aea9c85a8d317634422c2d4bf0b51ecc32ee17217e5aab226222662854868946aa8ac8aa94618334c5191e4fdbb08b1ca1e42d4851462a4bf16c5ccbf862ab22ec898ac96a488a9050ab23cb0a2be56581062ab2c185a85a8c3284284aa936ba8aa81e4a130c4d97e0eb2fc3146986197eddafa19e3445a93f28c710ad13616a5085698613628416a4da262b4d31913443544795518651862ceb142554bf27418569c33c2b4c316abeb721424285c8c31762fc2d4d31a2c18c98718bf2146e48f57c2be5a8d11760ef60cc30eb2fc9b07194634417d28cef69c69c69c933065f8554d517e345bb17d19155450986bb90e8882bc4389b5d415a2dc51992336678cd89b34c192b78cf54d130bb9de2fe4d8d156543))
(br 105
(br 91
(br 86
(k 8 13 0x2eac895e15e44a8e3192222c3b89f11219619e2bd910c195eb4848abeb38478892ce618f21390c323c50857ad650d2113c0991e257d211ca2a4911742a6a485acaf292b983a97707b2d45dc79186be88784bae615ebe857912908484af17d62c91022cc348448abe748618cf83d8c364c236afb2262dad1850c2ae6ba830a74986af96969c2a45cc9d654484afafa37e3544f99f044aea878dface1d235446cbab7e236d6abe0f6185292ba9d21755ccbeaae1523244e8d146d1f60c484b384f90ab5a2611204f8c619c8930c44d6b0be1a4bf)
(k 9 16 0xaf96a3c450843b22c09752f22bad284687196a0792fccd5f45dc2eecc8bbb1660c3e581694c886a58157c1dc468d68f627c2fcc30b51d27cafa142644272c09912243ec292899912425091f5cc5dc2bc1ed132d4e309d0f913e30cb52fc2244c821c9125cd17f4650890cd1a2438548cd08930cbf0b508f97e5488f9a28989085cd212d46684f8971122644e97e0439224b87c9325dcd11945d47c9130872a41f2618889525f84ca4250b9a08f15e57c47c57ae644859c793226a97522416b665135cc5d5210b99127494216b5cc57d210cd1212255332c2e67c95d09d1422a457ca9ae6cc85492e09d3e45482d6cc9164498609d445312fc1762a5830a951caf9531bb2eabb8c90a11692e6ae9aa718488669522142429c91a68ada04f996bb96b1532eeba8449af0afa26508a995f32d731751315dc9d9531995acbf08d1473541ec67c935dc5dd3b2a67185f8cd3455508f19604eb3209d224c3354bf15f0a130cb98afa8e11e11e554898cb17e4e80ea4893e50ad60a9ad630c89071b267c830c891f2578a382bc835ac7b2d4e905ac7b05089d1ec44a8e2e657cf92d464438cb509f13a5f8a387dae617e619426a84854732d751672262ce5086197e15214232c5dcbf5545548f15d62c60c32d77186b390e0af2d427ca13a51101785f47c51ce30b52ce4188f0af2ce6587187711e32c870469a223d1346d85))
(br 103
(k 8 15 0x44c4392111e0ca61855c8896b2845ac479520a921c992fc38c9095e2ae226b98b595f061aaebea425a4ad071a3615e569922ee3bc2a4e31112725f8898e2b998a224a906515723664ce32d43368f95738cbaaee1aac082eabba2223e6ab0a508b597719b1525ac265774442d5392fdd116717344c32654b225684c8508ad46cc90b513216a38c5f9aa2ee5ac5d45d4c0a72af97d1af29233248aae568be83d89f2b543486050a3b2669c17e5087196a2b5210b395a38c23c4397e0ad485934e40bf43c2fd5f0c55cc17e5aaaa2bcd55ac1525f8b51421311992857332216b5dd55745110af056a7615ab5afa5554305acbbaaac283bd6b5cc15eb995f224718be95a8db561135ac23c224c318a2bc23c4c4872fd111132b423c5faae226a1ade0af82bd435f5212b45ac10a3356b4442a5390b519a2a55715a5f85f8ad12130a5cc5fb4615a2fd77284bb)
(br 97
(k 9 16 0x21cd10449365a815e35847caf11e3bc7b484ad015e4496a3145691e5f8314ba8f10892fc2ea8f8ef5f4ad55c0c52fc5696d5cc5dd550aa8e22aa47c134b68712fcb518a2be3c9692fc5dcaf12125c16a1dcaf1de3d9422262e62bd212b43bc5a86ec7919a4f88995a09d23cab97e324895d42fc1dc4889f3144d85f9121211e4ad4e41751121b49d04f9f2224b52fc578244af31411e3d8ef1992424f85d5991f2484bb97e5088995ab59aa11e25c17e5a8b995a57823cb515a2fa4f82d48f31460c5f51f2bd93047c778bf315731991995257d55c1262265095e0653145688927c2bc8f17eb583a8554a1224628224790bf15e27d732fa568628da15e6682fa568579552248f0c2a3e4d89f16b2fcb55d45d45cc47c4f912c996b05b4a16645791e04fa3e26d9305085796ac991e0b696a47ad6c286285aa72346b597e17e1424796b2b55f3a41d22b48f08f0ee1d2448aa9360bb9423b83883891e3a49b57c57cad27c23c26c710afb0a74838a621aa2be749121d2638354a12262be7492e2be56a3e15a08f94223d851a21d2448a395ac9863b2e37e1bcaf8c70e911e13a56a3ec18c28c711eb58688fb11f2b43baee57a361422b4284478ee16f23c16f6ec8f5a431447afa5dcaf03c8cd10e369362fa1a20f65490e17322459ca915a3c8489d27785a53117d19c5a473c4bafa4785dc9755c2ea479572242bd6b2fd11)
(br 157
(k 8 12 0x5d8b517e478af15a9c82bcbf08f3351104c91e2fce904d881112578ad11ea18778cd8893a4f91aa5789706aad655cbf0bf06f484ad14334e17eab9360e92ae5f89705f8ad5ac889432bd7724c2d44845dd1111247844906614e918a578748a1a420de4795a0991d21d29c86689d444af050d212bcad26c324484c519a26cef09095e4b8f622211e6884c84d9d22843ec4195e0cd8f64d8af23cb50af2a415e749921c626cbb0aa9aa2aabb84b8469a22d454a722d211e4496b0675dc4ba222fa555572fc87)
(br 163
(k 9 15 0x56855c55cba9362fa5d5932d6244b51523348f0488a93149704c95a16a6284841933a44f16967cc196a8f84c91e15a879362725498e2721aa155354e92743a4274d52d68986a874854b224e889334bc86686b51b44c3328d95a1936b464d9909b1deba95d3a4b599218a5acb99850a134e302b58d3b226a826cb50f12e6644ad18a9ca421731acb599657823c614e13a4614f90e92443a40f28daa62727c93611e192cf9212ea60c790c53a43a44f26c1d2484c52447b0628ee2425747c9366680f6314d51cf26c448f674aea1de26d392e665cbc9853a43a539222c983b8ef5ac25c3d8b5921224cb044a3e32c3147718326d1b2bc1368d862a222226695219603d93a1e4af2fa2d4e90648f62d42fac199f4849b0ba866d1f11e628508c526c7b08f936648888e91365ac8d95e4c40e63d8af2364ba265693e23635423c23c9b57c23cc28748ba85d4e92aecd8f64da1e1322be2649b03d93126c7111b2723b84799707b26c8327c2241ec9b1751751ec46c8327ca1196222222778cd99332c32d390770a119677ad6142344658d632e8d8d689c91b3e46a8cb8f64795e04f9368d96b2ae11e5b5392a487)
(k 9 16 0xc50b9b3e1125fb321d13bd851854fc44c44c7495e5683149116a2242d45490e0da2d55919711232c32d733345684481e4d5152222668865fb4619b32ecc93f17568c66c66d9910f68d7344c2f8578ca2e6509212d46288d8c52bc7715d23c132649123322ba6645490e19962c314ba9d2444cd2fdcf04397e2e6888cd9d246d850bb1736144c44497e658b217e2e6e08b499b05f8cd314b6ae6cc8b48c53e434a6557333621e15ab4b16ae8b490f2e632c78b0a42830a314af3a42242f95a2625f8cb31c197314fb03b9f6336cb942302418c087492130262857912778be88899a6645cc669763329897e1755f49095a1755f4cb5dc15e8d831c4d96a2bc5acbf1212b4d504857567c5ad3916b444614b59d225c23cad66c15a3622b4af46c5faee0fb5ccba89b1992ea08719ab5ae65f82857315ec984d95a12169c6485797309b2b5931730892b56b3a45acba99622621c44c43b322bc6645f93a8884b87cae62245cc4b8f92fc56a7233205f2848fae611223e50b0a0898bec298a0b5b3250850b0a3b8319961853e48f031573352c18d2872b06c28c926c26c325132b51b27d5f04d8a92d6478244b50b526cc71de09b2d47794219a43cbb0e92b45dc32d211912e67485d85dae6224cd0cd06a99a3a4335312ec9b1852421227484445088d91e3b99a16950c335112720c52e63d95d3a41d23359f2be8d8888e94c49b2d46541423a47890f1ec9b2b49f09b0d509b4444c46693e13e9c91e2ea6582149893e5dd6b2fd53))))))
(br 120
(k 9 19 0x16e5f8cf1862ee085132458af5ac55cad031c9f5ac61afe65813e5b98e18327c2dd6b0ad5dcbf19e1af2dc4798614214226cc32ee1865b85099b04b8cd2dc61aa65dd6d0b755c55c1532d6b695a12e62a424f835ea3869d9154c33c2b49f66d2119a3d996ba84183c98e2ea31ca304849933caf19b32c5d44fc6bc8b1ca35e1ad6bd531f61ed752762eeb5b3e1ca9896e1c616e6389099656a862fe1835ad852da06591619e909222f618e19631d59186bf890ad63347b0c0ad6b6b5619630c32a16ac0aae5f9ca17e33465a7e0cd149294568a48c928cc71491a2678cb0a314929457cb730c37630d770e8b0ab686299215a314336c28529a2b682dc9b1864bb065f83d85b8b532227cc29361ac26c770fa3446148f2941323d83d94a2be0f25b89f26cad31c23c4f8c1abe6186899e2fd215d434a5a5831473063d8e79860f60ad18a3d8678568f617e32c6785098662b5e9084d8cb17e64aea1960f6735212446156d19b50c18e478cb0c32fd6b2bcd50c515a1a217951cb585babe658e30cb1a2354bf0bf30c1c6bc99e45860c5e460d915b4bda42242ac8a30d51865f95e0b69462fcd1057861ada26cb514a14a6883545bb5230c66cbbb2207b13e658d56e4ad0d50cb19e3d8c8ada60cc54857517939539)
(br 135
(br 106
(k 9 16 0xc196b2725fc1d2c296d3225fc2dc51912344614ad31c33e6956d0d0ada694d4aba2d6c297e1551a55b55d090b4a6c48885bafec2abe4eda535a9c939244c1b9a5b4888bfb0a2e62fc11e3a4c72d56b60417e0dac0a722762dd7f64428e639731473bc51ce364caf1951a51936e5851772fec889c8575391a24eada3165fcc29832d6b48372695855ac30aaeaee1a21e56d088b06306c596b2feb495ede89c85a87b6bc2d4e9176628ad244734294ad715210629220da224e96b46a4b99cd34a7cb026546555516b16b48415ab5ace2d633c6ec4e97f34aac9131914849109f2762e6a38b58af5dc28ec996b2dc4ed7f3a5850d0ad617e9c8888f92d64e5815b5ab0cf0bf9de2441a24392133caf0449f61dc5796e2fc2fcc71910fb1c69c89f1910912bc5fd85484bb0af19e0a531c3b98a15e0478af1ed2131c47ccf2b41f64486388f31428ca10c71dc5696e0c7294438b595e5f8bf9570ba16d2943e8c54e445ce30c0a42644ad0a50ee4f9763c818eb69553223c85f9460f25081ec791764f8af3340a10bf96b2258515f644569f65b8ef03d94713e7795e16d1676156b18560c16d5aca35dc8885b9175fcab97e0b6a725f8ad2225fcab9764eb3219e2fe718b70d18aeb52554cc99155cbf3942d4d086a5852842fcacaaa2e62fcc2b722aa17761456b72285990c8889664224d118a648b3868b5a1735b4f902cb9a15a648569420b2629556643ee7346fd77665910cc93a37260c6e433dd337acd8f22e62eedc96a1d22d6ccaaa2eec8b0ae8827d832d65dc2b4628bb0ad1ec1f41923d90e7798e0bb45ce308b16b21cbf0a308f1ec5d96edd85ac5a8275bd2846495a16e16e23e6395a2ec2b4c917e0991421c4ad0af38c5f96ae68719bf3461f4e6b2205f916324af06d2de5185f97615e5098a0e20b53a4294c56e4b98c58c57343a4cc9426458548575)
(k 9 20 0xbb17e2ee66c394bf07b2ee7199e0dbae64ec1993e57360c4b8728972eabb86295a5f819a4f97e8f85f91e2ee17e4f9365b854cbb0af021d6b2bd772a615e0ca28444ad64f8b588704e87caeab593e5f99a13e08927cbf2dc15a5dc7b0d69931bb4ec7b2d62dcaf04496b51c5b93e0ef136b99760aead64f84f8b754cbf324126a99c614714766c2dd5364c2dc16e62b262a627cad66457c21c6147b03db0abc8c951c3e4498ddaeebf95e09f15f13ea98b98b9b0a16a2b57d51d930bf95a1930af60c7b2240f62d44baee2bec99365b93a11212610e4484796e5789f05c8dc8fb2d441b0a4e8438b7062b2e4f8835cc3363d95316e16a2bc3c93e5683e49d09d24c5797eb585dc5ad8500f24d91e6fcd8912c28c2b5a5a86656d32466cd69721020aa9095a3d82da439852d4f951c6b4c296b09d57c6147c88f60c6bd772dc3325f4b998532235aaa8c28c295a26cb551c16a90abe0cb936a39921f630a4783c91228e1e49b17ecd84d8bf5dc18ab98ad112089664bf5ac9f0f935a30ad8955352654cc85b5c537e6545bb222423eacc9ad325535d4c73a413638c26c9f09b2dc0a9644a511a2a65dc7056b27c5ccb72fc28e7195e6684d8af17622e5185544697e2ec5acaf21c54cbb96e688334bb0bf1c4c519916d27cab8e30aa8bbaea5f8b5ace11662ba267a2205d5732ec5b98a0da294332af8f916b5dc5dc7c90e1362e4528a395a3d8f21263060f6cd96b07b5dc872bc2be3225690e3849d0102c895a15e2b42e67caea5a84eaaa7493e04495a3e4cc8f228e5cc569772bc16a2b4e9274b731c28c548af090aea23ec59911215e4146bb95f2d6b395a10e47cb918a3322dc2ea59d6d5ac242bbaae5f99e15a11f33ca306f2ee5d8c715e2ee5f80fb234a36645dcaf1795d42a4bf2dc15a17648846952cc84693a1463e4af1775d48734539))
(br 125
(br 106
(k 9 15 0x18557d1b15a1955dc9caaa2da46c56b2228457c5b539322604b528627e1862d45685d8b52fc294b996e3c8a10ef17eaaad617f2d660d993023722d4c09553a42d45d8b744c16a1ca8f96e16a4f85dd1f25c0a532d1b11b2b4c701dd1b57c688ad11e4fcbb21c1764fc72ad65fbce1752da30a30abaae65a851cbb863ad61991e4c35cdcd17306d60460ccdada19b5b4508b55d4568c1b0adc85ad990e92da6651b19b32e614295995d446c5ed9930a48aaa15a08db9ac0ae632e5ccbb9835b446d8517723616b6159955417eb68ccaaa29223ec28b697e5a8ad0b52857521c4e451cc197746c33230d775d44e446d810996642eeb6aea43b22e8846c3b94a2344888f2ec4596e1862b2614bb0bf9767493e1935649709f96a5acbf0bf03c94a21d1b31c0f25d84fa364fcb7946d2832c224b70ad31ca30c72d4186519752fc13e368bf2ecc91750a310e778ba91e25c22e6596a12e30c30c9f2b42b44f9760e957c21cad0e932210ebaa8e1468b84783d95a6198e14222421c518c18ba8f6244890a11dc5d48f17f19151c4b9d2c28898a30ba95f2243e9d25ac65ae62b4b717f1d24e43a5750bb9864e430c658ccb4eaf83e5135ad6d2fc9d)
(br 141
(k 8 11 0x5b8af0cb12e0c947caf96e1965791a1a22bcf91831d25a84395a3d8a50f928c28d170f910e28cb731c2bc658c70f621c1a25d8e324c1c6d88ad0c91964382451f28cb75dc3a42d65dd7316b324c29762dc2e625dad051b0abb99615a2fa2aa5f42b44896ac288915f0f960d733a4c727c61428465ace44c32cc294612e5185196e8f95f11e272579a2057afa644a32ea57c394792b447c2ce5695e17567cc191e30aaf8ba8af12e6590e09f08f17263b0a2be0c722432443aeecb82d4528ca34a44b0a57859cbe95f31cad3a4c3)
(k 9 16 0xb698515f2de19218e5693ecda4230ab39770568f61216bc28c4baee12e2bebb90e15e2b44b85a91e2ee4fc871ec5dcbf45c2ee3d96e09d2425b55f079199274d68e551c6642b42da42992908e55ac74464aee4faea18a13a5684895e09d23e4e91213a5690e1a20f65a91e27c35eaf87b2ee294af11f28c17e22468a3e4baea13a2bc27d6b64cc316b063b5a8b95f03156b1229085d4a32ce2fd1728ecd8c29860a35d45faeebf817d32d2127c688578bb18a102cb8b71a238c5fcbe95a2b2336ba89f15e63a2e0ad27c15aba868a4257aee1a29da8617e1922fc1f2ba98e2ea6593e1851855d4c717d35265a8e0af3253b0dfb0a57c27c27cb9a3e07b30ac198ed68908b998e242c2aee0b531cf90d69776142d44f8614c75dcafa4218e7caea5b88f8bb16a112638448b918a29461430a8f9125a8bf05f4c7484ad5d42fc4485f860d1f225a52f214a2845f8528164b72d4895d41772fa90aea5695e6185785ba7627d4304198e13e5787c8c297327cb71750b70ad31d5f1a930a30a15a438c957caf30c9db260b53e42dd7705698e3143529095d3245f93e1752be5b85698e27c19431573063a4256890912578bf30d6b3a40e52b46298616e63861861b22688658569732fc2b4c7074b261d2bf8439962fe64c8f30c39430cd12dd5f0b50e52dc2b4cb1a21460a9644d6aea61a8e0af15f2d4c3044abe56857cad66c16a2b49f0ad30c0c32b4b560cc70b7186628e30b68b723430c2355f644d148539)))
(br 100
(k 9 17 0x9fa865ac35e5b8285af19b5b45f9aa3157506a8cf1a2ba8bf2fe5acad14313f2fe1aad7aea2fcb599615a19633c2b4c754c45c47c2ddaf51c3bc678c72eaa9b5a09b70c9f175196618d68cc8b5734d546c28e5ddaf06047b7351f14718662832aa397d2ee629d206b4c303c98abe9d2a3b261ad30c7d3bc5b8c751c2dd536bc2fcc52da28e0e695ea3b5e5b4cb2f215a28e62835290b06b68314b68ef6b5533a57503da3e27c778cb0d511f1aacc85f89d5dcb708fb32484569812daa39832fa2fdb71835244845498a618618ef0e6986c1aea33d5716d0af1de33c5f98a4c4bcad61ad64433e32c9f1de1522ec519591b1334ba99ea98638b71c6c181de6288327d6b46d730c719e2bc16ad8838d752a49911728e5dca18b9ad617e30cbbaea5b8cc85faea11f28c4e8af175264790af2ea5a99617b66457413a33547276ccafe332b585192e0cd13acc9491a2ba85d55716d5acbf35419a33db11b130c6b468aea16e31c618ccaea17d2ead68cbaee344cf51c25c5789f0e333d171951bb5ec3bd972f25d5530caaeeb9877ad68d85cc9f1de11226cb995e2fce955413e30d210569530af31422450ada90843aee1425549f5d435aba86386192e0c72b421ccb18a59caaaea2fd990e68c55d5831835ac44c21ccb17e19644c68ad6b69aa11216d47d730892b416a4d8ad09f15e4482bd9315a1124da3e6185fd730b715e4499638c15e21d7517530cb597e748d082a55504fb52acb325a4c08d68e32e6be8cc8ba90e2a630d1319ae681b5ad1a235a54871854ccf44c2a4bb8d51864385089b335990d109b31c25c639c6c184b9ad3a59146d5f)
(br 95
(k 9 15 0x1671a15b45b57754ccd8c32d6ba8cd9772eabf85acd09d135a6e5753226a83c84e9ca2ee2ee394c318a33cb51ca565950b5b2adc872830d952d5b11b16142eedd85a8e56c5911940f21771e5bb684c89755b415edd8c8aea54a222761264ec64457ada2ea67832caf30d7719154cb59994e466c6ecdc89d06193ac882fa61b760cb654bcb3e37e6ed753957705f4caaba7297509f1863166ab3268c30d675ac39462db14ed5709d0a48f2528c51852d4e903348d1835b4294628a996e2764386286649b54c9f08b30c1aa30c872bdbb444bf8c18284aa91f664c193e0cb5b435e6a8c560cc32d60d15b5795d421c21d7515e694bca72b48cc8569552ce30c6a8605c51731a730ccf9aab6ad622e17745c4fada30c16ab68ad0a996a34eb6942908284285850c2b02484b51992b4c88c8aaa4e9aaba8605cd0cf9733345ccd51a2b6865afa2eaaa8b697d2b42d6185355a75b42fa614b699969cbaaee60c8705fc4991766c4391a0cb332cd93e32234e62c62b326c577067c4b9916656d355e74441e432da505a8af315210cb18e3449d175242568659691556642b58118130c650c508fb32d4b06175085152cc8b521c35ac598132218a5b86199690866465a42d28498c32bc32c32cc30891f2344d52756d4e427e528348b6985354b58b58b999a4f9751f2438b6852b325d4be8f930a4e85798607cb32be8dc96b604715911ad2fabf85cd6b186c28336dc857986c286195a16a6297d2da2dac8aea9082fe4995e2fed593f17f66430ab598614a14a6282bd211f25a89d4e5a53a55f)
(k 9 17 0x898d514932c518ba99b56435452575334336618cb03546f1ca4d96e19b292ba91b0de6386389f20c1364195edd8b38e90e96ec3a5930bb8af30c658cf1d28d86949d92ebf867ad60e925d75336c28419af15e0d545c3368baee11ea998e0972bcc30c727c5dc669672b25d4cf65c0d52ae1772851b272e897933c1bc1bcc75fc2f26795e718bf8e919a0cd5dccf08899e2ae8f81d2d88cb18ed6afe2ea3a4af51c1d2c285e51b6555317f5ad731111962da9c832d8b16d67cc2a3618564448985564b39962b4708c702449b15932d8514930a56846c44c65aeac28639f2b69aa15e06d2bc2dc8915a26cc73a49d1c614247c479aa1aa2dc9b15a15e11f6151b3a4c308998662846cc333413a748106d89d2c29591a95b59333e08726c3a4d89676159146cc706c4d546ce3030dad59cbe8d68c999b59c46d9f61410eb3843986c88cd32de703357f3540cb614af1c67484c8e93221836c427c6c51f13a74b0a1a93556d46c564d6a72d28659810cb0c99126388b3a415a2244d8cb3a40cb5ad853549d015a67b560cf6accb60415a678d5996b6a7215a14a65826ce91964eafe0cb1369c8ad0c0a726a8b58b598e0c35accb3a4614628ad196bf95e1422b40ad30c6c49b31c11e1864498e578c53a4614cf09b16d0e96143b84495a26cc30529d26a996baa42af82229fabe04d9aa618c71a52f267859d5f2a665a361850a3b5acdb763e4614875d569))))))))
(br 170
(br 180
(br 141
(k 8 14 0x2acd30ab31c2acaf06994e226579862dc34c9f0c296a978345591ad4bc1850cf5cd5905399e5192f2d468a22d28558c359c9794732c6799f5dccf5cc32d9711f59c33cc30979966396a08933ca90bb96a16a3bd6734c8705c9962d430a5a99e0cf191344a34e57905a9962d654d790bc8ab2a4d115315330c4f8b5af2698368a916a43aea16a16a25e5298e2bc2ce71857ae6614c582d52f15edd8ddb2e4388981eca11d45c4ac9121772e6ac9131135ac6652f1e431444cac97216a718d31123446d694d5029c65a5eb98b997228c4bc9b1122a6664718979732a42a64b93616a448d15d40591e49b0578f65c87d0c713e448a1354c9)
(k 9 17 0xcb95d31e2d450c5ab5a34432e2fcb54446ec688c7b5a6a819a649e619a11a5f8548893252f18b2e637e39acbb4615e638f30529360b997e4499a15e334a116d2452f044c7969466826cc763c1e4c95fcd5664336d79a10a951c68cbd8d0aa6688cb826d970a9362b9baa25e1aa2dd7138c65c1522d5111d33cc314d55cc5ec549c6d68775a10a5152e28a99e16b4385b1344362755970bb99b5c4e31ad5cc68996c78d69f1372284335d505cd8f0b76b52f1e6548d13245ac37266cd6ae659c6c553059db929d8b19b362b58d89ad0cdb722e6d69b12d478996c7b0a14a3142944486a9422fccd0dc8f2284c90c7aa662cb39730b99567996b0e317e5e4b72a5990cdae65ecb38152eeb6238ac8aa6152bb9e632cbf9532ce31ebb97b3466845dca994731e28eb9b26286cbb5a1ad35ea396718f35ea996b6142d67882fc6d29c294cd0bf2a417e52ada6886b54711f54c54ca39aa5ac798a9665bb5d43343346a863c6ed6f17e6aa26b586a91350c5ccb588faa616e196bba861bb54cb58dd8d159c63d733cc2843345a89b63c64839acc9852845f8cd16a449aaba8ac8a3832d772e6ac8c2ad6d28c5ace15218b2dcb52fcba85bc67d8556418ea98c2a7615ebbace33e8982a454c5ad6f2d4892fdbb1591595cc32c7085396a2765782d53b17562c8759c59cb9a2619756466d135ad8f444196bb8c98d0b161125cd8f59c12268ab21672a65aca91a22d5754e4d3))
(br 152
(k 9 15 0xbf0e533429cc51926645bc394335992dd570cd28c5bc19abbaae59c2ad7f30a25e2a6c6897b2a63cbfae618d5ccc28c29a630a2d4bf0b999accad66586685cc813145c9e62ce17321ccb08733c1732ae6590e5c8558b98b51564399a0815ccc50eaaee5acb99928d8b5851a361e646d6705a99655d8f0b519e3152f17e12f16b2845cd4932cab8678b89428d8b921c32c9d0c89e21e4c926432c2dd6b0b501a6629962365ab62c2821cd365c3cc34d1b5cc04e99652ad65face19633c5c4c7aae1a6324678c28b9869b0ad18d897e6e4cc85ab1a65ad689814a788e717e0b723652b1a2921963946e51b614b50cb1ad6ad7d6c4e29994bc710e70c30f62dc4396a25ccb2bc1e4c90af33415e1734bcfb0b76e4a4a5e51ca996a0b9a5e5bcbf9f64f9960e4ae6659924e813ecfad61853364f8c35bc326b796b51cd301e4b767cbf8c516b33473b321730a759cf30bb15e6e4cb2d5850b531cd68c95cc5f46c4b532ab39994bc16a638c30b534c64ad60ef3243bcd313e13eb98b554d1b3a41e42fc2ae5acbf14e6785f996244e507906390e694bf23612f2fcaf2e4136408bf113244c505f8f25083c97131a6442ee54c59cb7a5e25ebf8729715acbf142658b39c20792e45589731c9d0cb0c997d244b5a262742456717e264509a604f9d259c46c5cd6716762ccf1532ee13e749a65386983958d17d34c336698c3655730e50b9b625accf16b34d850c51a64da260b7072ade4d8c709b2bdbb16718613631d530c6ace26d2f1671ca34cc5aeec28a38394a494e5f52f16e18d35697ace1ca46ccf07f0c71495f462ca494e978cf1e42365252f18674ae6658615ab1773941963952f18b2f6bbace0f22746ac72b76a98c595e15e31455cc30a72ee658cf5ac59c27c5dccf5ac2dd5334cbf2d511)
(br 117
(k 9 15 0x5fcb58f316e12e27ccb0b516b2fc1724f8a912e9785f92f2dce50b996b2244bc79952315991710896642fc4f89732c798a3324344332648cf1990b53944e98532d13064a26519591732ae17f30c57cbb92e9797e38809f68d135ac2fc345ab1ca6bd2f0dda26a183951355c57c32cc882a5794bd57054a26b58f36649905f99912f0e32fca91e431654cb59732fc5e4b6b221a26655922c72a721c664cc966cc2aa630ab596f44c30d970648c9b1a899a35fc54cc78c962c38c898b58ccae62eec596eab8c299931e5ecf30558e726ccb83d8f35cc718d150c38c5c8e518a2a4744bc9a26653914733657cbb8c3021c8fa8e538bf0a3a8230ac782fcb9b5e73cc7aa65b87d8bf18b17e4ba5e029c792d44c9ca678789bb0c9292395731a12fc2e58527d1332d750c71732fc5ccc305a96f52430cd105396ab88a132c30a6b4cf226539a10626c4a497132c718d10e317344ca90718ea2d46ec33cb51e4bf0bf1532e22da5f99617eb993aba8ac8cf0bfa929782d65aae65fc5ccddaea0438c32d4cb1e42ee5b4c89a206b4bc5b8c332c9d2fc32eb998f25ea18558549532fce30bf19e2a5136ac1ec1325a82264496a16a5dc79132538a933c32c9787190e5b865976196618559a22ae2241645d47129c26c4484396e2942249d11a35e29cab8e25a864453957274274d78a72ae469a217555c5fcc32a4bf39511)
(br 103
(br 194
(k 8 15 0x3329785ccd346c57c2d5730e532ca518a2a48d83c88b0a746c6596a0792d45e4b90a7236548ba2ce5ccbb932978979e6d88af82e85aa263325f8ef4bc5cc79ace2264c889996b58899930d31132fc778cb05ab1a31d675ac46cc99e61321e4b38718cb244116b98b9b6239e46d77326d78718b5b165bcb38b5a260a11e5735052f3542d459c362bbb160a9395730795aca71671671de112718cb6c42e637a261933955924459c2ce5ccc5b9e978af8bea5e16abb85dd3b2fc10ed5aced8b5e2be564152315131deb585a838d3b6acc599b0b55ad6713b0b52ee30d6b2fcd344432ebd85dd7b59cb78a3ae62f666c978f31af2e62e644d9f46d531c70c6996cb831adc986b38dc9995cd6b1730cc9b13a2685af54c5ed470d31132a4ccad6bc8d8866cc5b9e64cd50c514e3bd6b05a8f20f26c5af03896a1e444a82658f11730d35aca90d78d32a4f363d75)
(br 201
(k 8 14 0x1770b58ab4448d94e23c46cef1592ea65854cba9962a68da3e10f15646ca70a33bc8f8488a332cd1226336395115ac9c99902659915eb5a5e0caace7997b47c5ac8f9795d4116cda862d618e28cab3bc5d459ce5091564519962f61b12d4ccad631a394cb07296a1ca658b5b565eda323e89835abb99a57c66cbb95f56425c6b4b50a70d694e3d99297847d5f44c66cbb9968dae61112ac272af92f2a65dd8b0e50e52d4cb179332bd8668bba8e0b76bc2a4c93be31ac58c68c723d5f19f0c94bc66d5f1ad5dd7346ce3)
(br 187
(k 8 14 0x9c96e2ce658d51e617e888658bf2e6b586586592f2d6cb97323e38c35e39d11272354688e32e6a195e0cb3225f866a86316978d88224bf1965ccd55acc5aae978b72d65f9431731122fccb0b505ab166585aad65385cd672ae5ad8f44459cac8c897e0712fc2fd735f42fc43b2a5e5393942dc14eb3ad63cc2a45a827d6b112264d52fc2b2b98b39c61525fa722e6ab8ac8e32e6a19a61965ac19650dd119abd87791f2861e2659a207b15614665b1e21ce30e3196648324cb0c92ce38cd19972d619265af662cbf5d42ea2ea53a8606d1aa225b106b5b129d2f2b2b985097d064b5a7545bae6658648b99566881b4d50b91229c89914221c4b8669a63366bd75028c6d1a2ba83e952264c938d1b)
(k 9 15 0x9d97b2223bcc589799647c5c543029d2f2dca1838a361de25e46ca70b544d1111b0a71169793219b31646ca717b17b3151308d94e2acef0a90a946cd69712e4410ba96e55c798c5a5e50c2265d4a70a74bd1b2241925e4a499918d3952f0e55d42365a8af2ea3951332d731952ea62c5ccc590e2eac89673444e4d8aa64bcd19b96546e4c8ada0b3b224c9395f4bd88d92f272bc85aaea2ce2beba8ca98b31eb98438baa261922a52f13b196b3b1a2f26357b0cd2ea55c8885b9aa0a70a12dca94bda310c5ccaf86aaea2dc8893906a99aa18de19a2e657c2ea5a99a8d98e7182f2a99962ea4ed1115f0cb5cc2dd3b18d54d3908b0bb17d33672af6336354a0b162ea658c89674ed571733360ccb36b996d1735e432d7568c5b432c62c8b5cc62d756352f2fc5d4b796b1962a657d1f0f312f6458b088b164ecb58cb59c17d68d6b16b59c5e4b534a6a8a312f2dc4bc9962c316af96f17d2ceb59960d357c34c3c8a95ad110ae9673323958b0e53329daae0bcb16be8c6ad69c8ef9ab1795acd1aea5f82ce2fd6b68c8d98b19618e46c46d7550c54d1f65c63c66c65c5c4bcb468daae2ba2aeb697162c44432d7d17d46c55c62d1b5c446d7557c31e889390ab18f54d7518f4ed6738da1))))
(br 187
(br 68
(br 186
(k 8 15 0x344c29975c4f0b5a15e5fccb854b0ad08c29676e4342a996b2fc1a2b6b2223ecd99f59c46daf1855fccb854ccb6cc66ccbb5605b97eb386bccb1572fccba3ebd85f865d6732c65c65d853ed6b09f0d31c6578ea98e18e668b750dd10d354da11531e2f09cd088b1a775b136a362745910cd1e1191744d119b3225482a58b3bad8baa1572fc538a99930bf59c1865f99a658659112bc2fc579c60bf21c2fca71a327c558b595e699ca0cb3ead8854db118d62de11977445ec3345b8bf196c5b723626185790f18b2f65fb6aa487d82dd1f0cb27c57a822ced782d5b13a46bc74a1e1965ec32cc32d65f861857a3669b0a2f623ea183a4d78d363468593316a98658fb30ca3b5add853812e2ad8b29ccb0ea8cd32d972fe0d8b6a65ace1a6087156538a396e25ccb47c3364d97b16e2ac659c6c78978f30973541e4cb0d146c0975247911b3346b4b56c4c9)
(k 9 15 0x5fb625ac17e6aa5e1aa7986aa7225e5ac9c85f89719a31cd532c38c354bf04f98e65a2205ab62c29713a4344888bf08117234432659cb5444cb13233408a21cc719a748c92bc4e44e4b59aa16a6589daae0cb6c4b72fdbb16a5fad62bc9116a65a223421522d58d4e432c878a723ec9ace19655c054b16d8a223169cacec885cccb048b1aa1888b2631ab593956417e2dcd50d550c32c27c659aab599a06596a1676c46c4915ad8519a3626346d1021222bc4c8c919aae85a8695111e5713a4d308893932c44417e88b22688cd1d227235432d110b389dafe62c6b02845b9968894e2d630d6f2fc2fc62d912e274b9e22235435488ace2ce35468a720b732d2f0cb3342e2639d216b444136bf89d89b444b59aa282978b38dda225fc5052f2d6658c29713a4bf6ac316ab8b38bf5aca18658a71a247d390b584fae665874b1619665c30c5794eb38aca86889a64e868821cb904ead65fc978498bd936ab97e2ac43c4b9c66a85ad6716726459cd5167322655393260870ab91a6a97e669961671865a8e316719669832ca509b2d413b55cd50b390e65855cd51966193a35a614c68e22d6186ab9525fa227287d8639c60c596e658e30a09aa7db0a32438c354688e32dc4bc7d98e23e0f261847c7925e5b857cab31ccb06591f1e43252f29c19b444cb0d338c688c92bd671b12da11f34459ccb1c65185fc8f94661472b1a14259c1aa5a9c61aa7d8c94bd910639aa4445384447934c344c292231a9cab20c72d4354d30d5324cd04bc6155f1b15c4b51713345198e19a4f821c59cc71b15c4618574871326596a1a62d4cd2bc5c4c93a51b))
(br 82
(k 9 19 0x4ec7788889d96b2fc6b2e62d6539431c63ec35488868a72658644d104c97e9c8b6957316358b593b24cb797e2dc322689de27237e4ecbf26cd519a09b2765f8b719a7487d8b515613929cb797e6593a12f3542fd110d14e431aa49d21de1d27d8748d12fa334cb0a49aa3a45b432d8d32a888e0a725f93af082fd7f06aaceb5815e274cb31a0f2b697e8886883c97e9c8244d527217e88ab21de18e2bce31a22825f8ac8a49851e4504b98bf2bccb4bc13aa497133438c5f8b68708e3196c29a52f21a55fcc9ae23c85c4bf19a32c9d3a5ab10f1362ac43cc89a230a7d868855936658bd99b08132c6156b2fc32c32eb3ad66accd84d9971a21966d4cd956a1865db530a1a2c88c2b1abdba230a50c30d1f0c28b7354639f630a292b38e919a5f85f8b718554c559c60e32ac1ac5589b2fc2fc8309c95626d0f0d53ecd10578e32ac1b562c618c6aa6a49852fc274fb0bf19a3ecd11850c31025f96a65b7630a30a4d8c597b5c45ecd10ef0bd9aa7195616a614614ab1c6344cb63d7507187d986ba82acd11c62fc59c5d4bf1c4cb05a8ab0be91a1c4bf32c61a7213615713b195322ab8b20d455c712825f85f9c63c89796b15e30c5b8cb2ae6886146c58d59c21d752b228255cbf2e4196644d1244d50d10ab32c9905396a136618bf89d8e355c1e4a709b2dc17c718b732cbf444e512f0c33a431aba8c288fb76ac8e95ec2ac2acc71c69c84b8e51d23349f11f10e1aa3c9750a7564156ba8e95041c4614d51323441e4e91730b39aa1de74b0a2b2689227d86a99a6583087484f976334791225082e4d518e0a728e5782dc63b0a16e72a5e0ca8f9961aa23e4bccb1d23349b0a109931c2be5b996334e32d51b)
(k 9 15 0x25e12f72d7312f62ccb97f1f65f8cb3362bc59c29d2f62c3ec17e65a22b98658af0e362d9373c59c4ed111d21d2ab87496764cd31670c99362fce917f3cc2b2c9865ace1965f82fc9d1ad4ecb3afe888658c68658e331ad8871b42b387186997e65dad2b23a53902dcd53ec688ef09b1764ecbf0ef17e3458b0b531665a5ed5817eb39965641c6b38bf5fc2dc26cbf0d8ae66585fafe0cb59d9344432c5ed9155c5cc3569d9572fc30a6598f62cc9a5e72828cd119f614c78b3b2e1865f86ad1f065a3ec7865acea9855c659c6c58658c593638cc95d462cd183259119134464464afe3bca30c31a661430c439963260ab32c875cc1a6579c634438c4399217f344648e31de51ace19359cb98e89791926357f17f5d55919b14118d3625fc91186c281b12fe65976b99f62e67786594e1964d8d89ab3265d49c9a21962bd974bc32c7789b02d5b16b4ae9535cc2d427d730b56c4cbae21aa6c46c4c51ab34a2ce54db12d4ba97f61457ce33a51b)))
(br 82
(br 194
(k 9 16 0x2365a8bf06855346d6732c1e4f30b995f32c32c8db5666430c5cccb346186c69ca9783451b18d32c1c92a63c9961966192f77417e3452f09709d2ac274bf054c97b9a7b5c90796c4b532c710d103c96a658f13cd750e31e610e5d42d55306915f23ea98f26585246396a07932d994bc332979532fc9903bd6717e07254757cb79962fd135ac5643c851daf11363caf18d0e22fce51c9048a26e698d274635995fc26c6587283cb322bc390cb3ec5cce31863bdcf16b6646658d18e488704d08c7136664508f2645414bc6e4e886c5536ec684d899163c7240c5725dd1e42d5b109b3c47b1d105f90f1c49d6643c4c69ed505750898fb2ce3d9990684acabe6582be658ee224629f64885a95925e5d4970ba96747c898b399623e3449116b2ce779561732d63c97550421c26c8f85b9c65a9428d9aa0775af184b514231c5c8ef0cb18e4d8194ba9965f8639c61965d4a7034665bba1a8658e2728f2e48164448991c2729750e11aa30c2d4f69963da694bf0cb17efe8f2d887195208b236156728af32c5d8c518616a2acc7245110cb17e0af0af0ea16446c7132c5f8625a81c42c9aa0b265b3207711251cb73ec27cc31c63bc579aa12f2d427413a979995ccb70b9a5e4b82dcfb27c7782e6504b7164af32c7085790f314354332b9a5e57c6653b2a630cbf1e416e68cc6a5e66c1964e8a112e2bc5d9aa11b1792bcfb31461857844851dab32cb71760b732ce30af30cb5244e9)
(k 8 15 0xb39ca3cc4ecfb0b51f62a65599611f30c2d4cb21e668658ab1f66382dcd511119a04fabe8983ca3e3bcd530c1de3ec7933233457d1b31c57c44c74ae25243a451aa614744d9919b1532ac41b76659360b59de6a81366a8e93bd4716b32c978658ab54c5ec5ad6715347c4bcfb0cd1465accb0fb3a4c365c57cb5863abe3cc6c5475c4c786c59519563c6557131a728c6a9235651c32d6b1363ccc7b326a84f8558cb57c156578c751c1d25786a8cb27c8f98619647cf366c31c226af94731e658af96b272618b89d2a085a89b14e0d530c629f63bc7984d91b31d2f5cc2eaa085d539322122659aa0c74e457861922122438f1332ac8c8887a22156196a08c7adaba84d939664a3029cc316d3ed3918e38416e7db229785599a6885055f15f15f2dc5ccdc98d2bcd514766c32c2fe558558af51cd50729aa5bb1e18d1a257846cd12dc46ccd0b523663a5e2ce21edd97954ce3))
(k 8 15 0x1cab983953b59ca98a9863d6721dab1730c599634c618e957c1de9d9171971dea995f59d1b0a398f5cc2e288aa60e94443a469a26af8a98a3ae65ecd50af98f4456711f11f59cf3057ccb18a898a986a90eb388997369457c27d5328e7497946d930cb276384e88cc86aa36ac84d97e236898332ac9aa2fc8993a28e13aaf9d2089a366655f08da26a38cca76d289d87493b6ad8f5fc32c6344e996a9bce2765648709d655ab31e1d96acccb361f6c9ace31e39e63ccb62c62c316d8ace63d7d05d8cfb6238272428ed9b62438af13a695ab0a71410716c5ab176282c69ca36217e6ab321961b332cb718a34429cc746d730e791b19f6ad735e52f050497acecd847d9b17f23ebd8cc9b119b6bd7351c67c47c74c65b3e59cdfb3633e33ed6af6a9825ecdae635e64cc5aa65ed792be2fe59c38c2ac684c8972b3865a3ea98cd8cb5cc6c58b63d75)))))))
(br 161
(br 115
(k 7 13 0x638cf3257531438ccf6d46d53f0888baaf65fdb55a45a4ef564b796d08f05c99e718759a2063afa75936ab8ad05fceb564b796d2d2b9826d310c5b5e64cbb8bba7e34d690cf2d2cb8b69750ad2ea3adaf1de2f61ab26ceb63c314cb8d11362b4c9ade19e5d5772d22e2136728d34c591069a6227e5d89faee5a42de5d49b3e467835e4d8c5484eb5cd53)
(br 125
(k 7 15 0x9f9922d65dccb1a61a632c2ad1b65c688cd844b2256855ae6bb85dd172764bd6927e5781a2df893176bb92f3bc45c5a52f2d619f5f4f91751a646d7712f5ccb70778af5dcc759c354355710ef2d215e658bf9771772bcb996e1de2ee579a60af5dc8b98e448df99b1694bc344344c7196215771aa3a4a51771771a2d299b4fc19727d7f2e614eb59773ad59)
(k 9 18 0x6695915a59d3f0d687b1af5c5b539a1b539ab88a91a253aea1aa1466c41ecad07b3546d4e6aeabb8cf0b39de33d3b04499632e2ee5199e2ce63aa68d83aa345535d56d02a6bab5e8d82bdcf0cf0cf54caca36bb831ed7aa65dceb04faa633d311752ce5acb6a7e1462149f8b395a354578d78cf5d4b6ad2b9846cbb99e2eab48b99d6be86351737e5ac7789f2de2de2b4b586b42ac44dbd262cd95ab38cd8cd89d95ab39c66782bd670719672841974446529c6282bc2447959cad33d77062ab22b21753255333466d670e919a292b686c55333c33c2bc604e96d42bcc556419e57acebb85c46357930219abaaa630215666d672dabba7e2e214e32e2de2aca72f2668c70c599a5b8cf54c2bc67ace9884c43353f27c4fcef15e33d6b5cc5f45cccf2762e62e62e6bb9564ed670c719ea9833d7d5acf90538a91422bc2a5791562ec2d4cb5dc38d3b0af66c6a90e0652da43992344628324af2b56709b37621429d112f2173445670bcaa6ba8b69aa66865cb99751aa368cb87188897565db518a5cd711a2ac9135a4d30ac99e4bc9d867967262c786985585ecaf4ed675dc39abb8699aa066af63ad775d5571750e30e33acb7083156658b69af0d79d65dd7531c1c6112418419a2d78b68ba9a265c6acba9c65599e196728718679124c4d354c1562949b1772ae59c4e56d38c3144ca621494c4ad5f45ec2ee53aae5ada50cf05398f3ac9f86699ea986993f5dc978bbad6b98638ab0af0cb8e32945798e32c59cd35dc14e1522bcd11541a21a2bab5240853831a458cb15e34d6720455b2e1ca2ce2a9c62b2b999e19a13215e5199e32c2bcd34c454cb38cb0ab5653f66c38c66ccb0b70d15e45fcc95d4324c70bcaea6788f8cf15a6984bca718b2dc65a7e32e32e645592e62b4af5a4f1)))
(br 143
(br 171
(k 8 14 0x394c30b8a826583a54117f2da332b9b36028cd125c9b1732be25d1b2dc14e5b59b0c325c3d8b685bae63351b34c2baae8972dcc18da8ba92ea98cdb760d52259966c5b8e55cc5f4b6af64d97e17525c3a5410bf5f425c438b697eaf87b0bf171504a532d7705e5410f366c1a67985d5af62ce5ae6458c88afb322be1ed755ec19aa08334a32b2116d7ae62e6afa362ce5d459c5e575504be95f32ccf19b15a0cb66c569a615d3242a68d98e192678c319b2fc0a717e74aa61d226c5fb3614e5b854c4fb165c4ad0f319e2dc3a57746cd35cc306ae8ad32234215abc9ca13a2fc56b3232e5cc5f874b9ab8a829885f862d5f32c5e46593231660cb994613a192cc9e633657c798a0b0662c2d5735d4eb)
(br 156
(k 8 13 0xbe868ae633c5fd7756460d792da2da1a25b4eb0c78e90c71aa34d2164d731cab98d31561365b8699a23ac5b4cb5dc56424256ada67832c75ada2e62e65b8c8996bb97eaf8ac9730d360c31e548c79a26b57508757c5fad218330c604b6abe196c7824c46cb734c2dccb0d330c32cbf0d51bb30c2e6569bb34c316cb9962822e6bc9a21aa1aa528cb2fcab5dc0fa4486294ad0830cb90d31865686998a1795dcaf8cbb1e65830ccb2fc6b4bc8c190e2f2c79a2b48c997719b17e16d57cbe8cc8e566c8715f4845b42a4ad1a25ccb4b1e15a65c5d4ab0bf5b57762c1a2789690ccaee57c2b59b504b985d4a52fd7b33d67)
(br 141
(k 9 16 0x6a8c91731aa668b99d2183615590336989692bc5b9e61de062ae6579e61965baee11261830c2dcd518ec283145c8559aa3226892e29c2ea112324e930c6895e19330a344c314e1564399616921cc883147b5cc344649465baee7d8b48b49855f418537698afa15e2dc61ad207b2bc5b8d55cd830b763c12e6187b2f2b98c32ea64c1dc61b765786192619618ab99562e66141dcad1a25baee69ace2f62825f5831a55fc2eebf85ec60d750c316ebb97f3ed8556460d6d0bd9c532618ac1862afe4283257f2b460cbf98f0cb0bd94668af22f269aeab4a8e136214314ad0ab17118e5b9691cd0ab44c5189933c28cc55cc1bb5d4790569d22844c87498a136ba96709893e33c5389f89f5d4cd0cd2dd7334c2ac16d65ccf2d216e30d852f2898b686a8e2ada51b2219e376519910c30b533c5188992e34c50b0aba82d49b1961714c4c71711755b4bc9867485d415a508ba96a8999e0b72acd10cf3246987485b9695d4c75cc5cc13f735735d4714778a11d23556d3354154c2d410e658c72b4614548ad34c688c90c913e2ac334b385590e658578c189f614c315930659c615b12ea5baee0499d21b35cc2b59333643b0a15616ac28bb8cdb0a36666d9321c19b5d5852fe4f9962ee18f34ac989d06a93a57b0a31e5d466c9f1675dc325935ccd31772da1932d43c81d4448a13a5a505a8e23a51317527426c32d9321d8530c970ad1672e6334b71a213a1f62acc718a34585056ada3260af504a98a996a2ac64d9b44cac81e44e95e21ce96142a65b8d89563456732c2b4bf80b52dd133545697509715e74b0a1d22756730ca502a5930ad0ad64d8f193156b9a260a15cc68b2256435a5ccccada645751730479a689b162821522fa32c15ac99865a8548af05f31e5686191e698b99b32ea55a26175175284d35658533d5f)
(br 186
(k 9 20 0x2fc62cd30c317e0c718aa98d315330c30ca9ace2f6af92ec286694a17e3ed3f02fa5b8c8956b3af61415ecbb8bdb1eb48618a0af61865ed8557c19eb396f1471790bf3c4cf5ec2947584382849f09730d2131ec285b4b530a63ccf57c63c6155f5a59b0a0866ccf63d6762c18563d8b0c7b0a5e5bb0bf1e21e2c28cf66c0d125cc28cf3c591050ada6155f0d133214a2144d96e294618d7b2614a5096a1711e4775992758517933664cdd9992b4614508a515ae68c299b326da8c784b8ad2dc614ab19ec59910a50ab186c28558c3322448cd97933d6705a9a161456856902b6a82a99960b3b762ceb9ad26ac2d2a9b1616a30a2cebcad2cd8a9969644be85cccdab22ee12e65ace09b2dc25ccb19e13666aa6788376c1af22f630acdace1690c361425cd119eb3ae604b93a6586596a1522d4569a613a688bc99e1a62d4558cf33553504f305dc9fb36c197b0f139ab986e4c88c8af6bb832cf163c31e5ed852daa08c7ae6b389f8c29210c2b22c782ac5f94a2424b86599ecd9e23160f6cd97318b6450f032cd0b6219b7e49d1a163cccb0a14ab386c58531ec59911a15b54154c2946a4cf2e633617f66cab0a532d8516d09b1413227d8ab0cb25c2957b61430c615cd3225b5772745b466d850972f6678d79852ad8f57cd5)
(k 8 14 0x1ab2dc67866a8219ab4aa616954c971412d2698c8ae61ab54cbb8538578cf22d9b0d10ad34d69034d9b5c4bbae6316344568c597130a6597b5056707db0663c5059b07d96e5cd7704b84baee7d98612eb98a512e5b8c70a532c6649112eb98cb173294c30619960a093e658659864bb0aaf8af82bd5f30cbbade025cc326d8509732d4719b4fc16e4b8d598e2e2136b6820ca5316c299643c0a71312d49b15aa09a61a632c1966649718e30d8557d533a42be618cd09896e15f15ebb98664825d8531c3c45dcfb0c2b221f666d7759c07db065b9360d61f61f64e94a25cc319b0af5dcab57c3ed3f35419b565470eb074b36c2abe2cebb96932c26c56832d672d2788c5afa05184299ab495d325733cd7f)))))
(br 137
(br 179
(k 9 14 0x5d55f2fe65869a221a616aafa3614e16a6295f6443ed730fb66c2d57d0a73c42d4cd8ad504cb065b9e2eaa08504b7186789a2978978569aa31429c46caf1562dce3057ad62da38d5f32c7da825ac5ad730d543ccd8504d160c34490abe6183c43ecb712f644d118a11e1865780f27191b2d4b70438b52dc619f66a897897842956578c68618d8a82dc8af91b1732bc852d410a6352f0b7266af9f665b0a5285d8cd15f17610e8795f28461444a8216eb99866a86186a95e6888d855a82344e315f05dabeba857d8305aabe5b855b1e8d95705b91e2ac23ca711b1d22dc0e960cb7224af5acd33e425e65823615eb59a65a8b58d5a5e65afa056a5e658b719a2fa66cd311b1e261b222d61c65ac8d97f5f4c9021d2f12f15e5acc932c5b89798634d730578870af2accb0c79962e6b596e12f32cc90af30c69a82988719111a305b8c368d753540c35d55f064b322bc25e2bcc91972e6615795d48532c2dcd3032cfb12f15e68cc91a642a360d357c57ccb05ba366a82dac79a6888224d51731ad5d436ab9b323322159717931e66cbab0a65866ccb19362c3251b38d2f6e5690af96a16a0deb365790aa085a4a995f3241121a2b990aa0aea30a34c66c63d8b43c32d691851a2a086158f196b98448d315a14215a614b543c5d4b698550430a5aae6b59aa175192af85a8d50f6878ba98d1412ea5082b58d3162ed0f16b1966485a0c95ec192bdad631a2b4bb196218648645751bd5ad0f06495e192ba857857aea5aae60c92bcbaad22ea2dab58b9af21736445d56d0daaeabcb36196196b5b0aa090a9785cd6b0ab0b70cb4bcb557c34d69444cf)
(br 185
(br 198
(k 8 14 0x8887d8678d30c795e65a621311991964f8cf67d8b1d634a63d855ad5d25e3162fe2fd310f90f10ad504618eb1f25f827c5e4b73e50f5ac3ace7072a626647ca5eab8978b722235433ccb0a099e8d88d839ceb056a362369799ed781f4b69aa46cba9f25086142d4f946c354354f911b33c64a5e2da3ad570cf1d619ec2ad639e156d791b64d8b0979aa2fc5b97f3626a9f21aa6156b06a9f232d750d30f92ed1b06a8cb295931753acfb0b515e13e5d83349f0a11125a9a609f34c284af30c34c6592e0b535443c5b8f92ec32ce319a0af2d4c3294e957c0c59921c6d796eab8274b70b75d4cb05d52f0c916a8db5e5accf17518f25ebc96b23616e39c619d2c28bc867a5e19e30a5f9aa18639ce92367c84bcb59ca0569ca1cab59e265866b3225e648b593a1713251b4c553)
(br 209
(k 8 14 0xc283249f21e18a69ad2a385a57f17f3a48891b60c3c56932c64afe3ac6986599763c9f0a70d52dc61a1e1d65a4bf5ac2f24c446cc5062b826aad60b598a66cd3444ba99e0618b73ec5f8c52f2c29492da97851c60cb70f111b3245d93e2d65bcd34c44bdaf02dd0f5ac718bb16b30c314bf3e410f5e4d796e75aae12f6bc325750d7830cd51961aa32c9f3ec67b0a17b33632daf2fca512f30a3a4970bf09f1763065f9aa2d667834c9f1867483a4bb2d62ea30c5d8b59a67d96e7c8ba8e599b2fe4f9572227583ecb72d628e618cf64d5f)
(br 220
(k 8 15 0xaf214cb063c315850c325e64b5e65865865b1ebcaea1994bd6b0d32ea888c78735995a41aae084b9d25e5851752227587299eac8c2a9224269432d8b05b94132c2b4d33a41c62fd851855043265d4cb30c2d6504c991b19366d852da30a48575354a50e68bf3ec5d96b18ac2838c5da5eb69aa31eba82bcd518a5acd381c65bb5ec985b9a72f65ad753a43543322bd8334c34cb70d338d1b3e418b27cba9962d65b9d60c96bc32d110a91f25b835e509769787c8c5b0a17563c64b5e8d8326658bf66462d855accf57c316a08e719964c3adaf05b8b69d2698749862fc2beb69aa1795245249f1cd664bd98a7c8b58a4af26545ad6d4c557)
(br 231
(k 9 17 0x196a98618d298a28e54ccb17962d2f2361f6bf86286299662d5f04bd7d2ea6455f0cb18a0fb664c356406ccb714e978bf2fe7dab21f65b88b13e2bc559aa28e28ea096f32c3a4e30cb1aa0af2d44b9d261abe18a2826586297ea9b0a528af8325af5d462d2f065abec9834a0de64b5eafa361a56156b18525e30ab58a0996bc99e31e61431eb6b4a0e9574a4b2a3627057d1572d6bc8a99851535e4a498f5d43a433d8508daba628b5869aaebc9752140fb5ac74aba1d24bc3a56b18346d5f0bcad6ab93e2be18557d1b0e319e9785f87dabeba82dcc307709f29c57ca395e2be5b9a62fc67ad62d6abbfe15f46c19e31474abe978af91b5fc5b5577a416a698b595e2363067d89b2dc5ac54ce92ae618a996b33c0d562c8b2d61aa4d97ed39f20bf5acc792f28e5bc5ad6d02fd992bac18d4827cd36656b55c5ac8d99e16a3c46185b99a09f3c45f9961495e45258132446ccf54d310a4b060f22fc284a3992315991c617e2ea2eaa993e17e2a65babe0b72fc6644298527d6b04f992504cf32c39c54cbf444eb)
(k 9 15 0xd6ad222219728ecd874b6a2d265ad618a4c55734c4c4b58d896b6148886596b64dab13116b55c6795f27ca987756b504cb16b0fb614d5064ad674869c33ca0996b595764c31463c5accf2be698c29312d25fa221962ec3446a8c915f2dcfb0d1192738738579925accf1852d24c4bf4bd991791416d46c46c5410cb3c5850c50a09a2192a4b5e326bc8a0b0a678314afb6a282c29f20c5614dd9d912f12f6bcc5b6a199714c29d51992a665af2b4aea2ea2dc33eba93e1a6c783255333c27c9786999e2dcc5097ab25783158518f1a5614cf0e364cc1abe8d860d992622d22a6c795f09f55c54d3132c34e32d5f0d355ce90b7ab20b739674abe186abb261a613130c62898b1e57ce71532be5fa2226210a17e668af08532454b321f264cc293a1f664c36ab48e3b26bc8cd8e39f6c285385a9762be7d85b8e75ec192b4996d7aea9782be5bb064bc2ed5346c196af864c32cc9abe52831e69cb757cf90d79aa14254c6ab1eb4aea2de34cc78a997e30aafa2230654c1a6c193e8d8cd98f131236c096d3321ceba8be97557cc98629530f117557d9b6143a4614a55641f66bd331971796bccf9a71af63d750d52bc8dad29782a639d952e225e67d834c5577ec9b)))))
(br 182
(br 116
(k 7 16 0xb516e32c71abe09131457ca099605b9aa30c326c88fb28225ccb57ca50c534d85064a822d4698fb2fa988af81e49d142698698af91ea38b594e39c578ee22427c739360fb5ac34d5f2dc57ce32d416a4d8ba95734cbb1470895ac3524fabe668b597d28204d94a4f81e49b12206b176d49425aabe15e15e5a941224c30b505aabe2049b314f9)
(br 136
(k 7 9 0x1835a417518b22d535a4ab96b2fc62c4b9a75a4664eb19a7596923c694334eb284bf1a72ea152b5866c8f0a908913e6a9426999e0916942b45f99e294c557c3ac315310558a957cb797b33cbe8548d51bb2842a4c52f637233d8b5a4e7)
(k 9 18 0xcc8878ddad2a98678ccb0aaf8214cf2626e56b06792f57d9316b2d2bf8679691a60c7b1ac28c7b265a463ca557d1b033c5fb5e17e7d8c511e0cf342cd8cdb1e6141f643871942c99960c7ad2614cb2b464c32699996326e58d7b065babe1d666c33c1bd372cdb1eb48afb0a65a8e0c962cc783ace7316c88648e709715a5f8cf66c33639d8f1af324c5ad2192af8d798509b09b63d6904dad227c4b9e20bb6bce9abe65aa619b15f504cb5ac0d163d532d634c6140a133dd30cb0a116a678d36bd8f57d1b5d41995ac6855f0c5aa62a6afb5e1af342a9b22ba97d55c0d139dbd0f95d42b4d313109b0772dc1e42149d2fc0fa2848112e549d60429024c4bf15e668ad0758afa92649c619a61862c64aa62eaaf96b33c5a4214a9085274568428a928215231642ad2ba9a29782dd5f1310eb2fcafad62bebf8afaae2be55c971412be5299316b33c2bd6915f0cd9e235a3455f0811a2a09d612157c6899e1ad0fb3455f068936a9ad2ba99615333c7d82bd832a6b48528cf57c4c432d691a22d6698af85b15f2a631e57d692d44b8ab16b2be6999e56a36e28335993161af0b5225850a997b31644b323457517564c54c62d5f16a2bd1b0baabe1f6a3afe33221e4e8c554c54d8b1f6c28b4a5e46cbf81f6c29995a5472ae282b58bf85a862dcf4bc704e4ad631eba97f6155f05bccb0cb2bc71871a366655f2aec994a038d9b57ccb9423325252f0a118a62d6b0af3440b546d5f2d6c9811ec28ad1a2c79495d4cf0478ba99ea982ea69a8e54d691c92d25acbf18f28e5bcc997f2ae5ac2bab5b168785fc27d975ac2dc628b551cfb0bf15e60427d9925e69c62d57068b1614234471b3616ec1871b2616abfa3616a34430cbf5ac3343ec2dca1274302142c7b5e3ecb55d55f3e4d5)))
(k 9 15 0x19ec5aa6ba85bc25ed79850cb1d678aeaa9b36316ab83e497b160f962cb792f0c5aae74b060e735eabaf6be862d6f3065ec4e97d0bd96e15e097614d33a4658c964c66415a72b0218166c60583316438352c6981664c9067992be86a45fb1a60c64d7d3022b43545f8d1186c293a9785d8be98d62c5ec5746c5812fac58bdb32316c19a33ac19675b26ababe1930c35bc3ec758cf5ac74ab233630a3ed1b57437a6643ac68aea32cbf8c28cc9961965d4d15ac60cd78c2b3e1a6c797f46d475a41cf5059b19b28219ed782d4791e2c2aea0d7aea42ad20d132e75875b1a3365d4d79853c435e2fceb0c36146bccf0e30853459143c3242e8ba8c599b38c665bb32e332c290ab4a5e0852ea67825ccb19eb4a361f274aa614134c62c689ce16e5f8cb8e318a2fd7d0b90bf13e6d44b9921362fc6897611e214cd14121e39cd48c197e38cb70b708b0b72fce731425ca0854d412fccb3ac38c688f116a28232c6297e5f4a555d79034d850c2865ad6de856b329785a8cb9a68897f5a439ccb98527c668c319e2fc65862ccb15e0b7afacb9a633c2de7d97ecd8dd865b1e196c286786795acba8231665c34da35a56b5743a4bc8c2831464b2232d6f3c42fc664568568c519242a5e332b58cba36b488d8ad16b18563c33d8b2f265a82a985f8d30c78bf5c4c5862cd35ac196428d3332bca820eb644e755d31))))
(br 152
(k 9 15 0x19ac58136c5ad25ecbb8715695b42fd6b4bc5dc3341ca6284599a788cb066ce322c5d8cb3252f59c0bf59d2f5fc32cf300ad39d8b2fc69b22ab8c5831c796ec4fcb518a08d664b69ad1995742bc6942bd99574a10c593f32259cbfb6a2a6b683398a4099a15a27421c6596a2fa32d6b0abb062e630d6b0b554cbf0678b59532fc5aca727c678ab8c5ad65fada0bf204b897d3157333418b2d5850b7186568b597e186628334e10e10b715e66b761964e8bb8bb97e32cb55f56705f8cf2de0cb93e5f96f54d736443342d65f85cc284bf1c666aa615a2bc618ab59dbb1831672eec585fad643ad26981913ad733061cacd97e3220c55ccbb9572fc2fd696ec5cd970ab97ebf833c5a8e52fc69b16056b062d4c72e634c394c526c15ab985cb22719ce88839ae49672a60e9735815c4314b88c1b0254dad16709f3a419e5184f9d2568cd5741835ac17729c6793eab818a6694ea9ae616e2e630c658e32bc478ef59cd318319915a5cd5717915a5cd7b030ce919aaeaee0ad55c668619d2b8874ada0cd34c558638cf5cc33c19a539a6c5ad60529d23241a6cb979334ef06494e13e668cf5cd5350460c2d432d670ae8f2568718718c515ab390a648428c90c32b430cc50c190e10ebb9532d4d35a417f27c5f5830c35dce93ed1b)
(br 179
(br 95
(br 159
(k 6 8 0x2e631ad599b1994bd8d336b58604c2b723625ab162d612f5acb560d5f08718508916adda762ac66caf97732d69)
(br 124
(k 7 13 0x5cc274d5224af89c92f2e612f3ec19a2ae438f22ee699768782757f0d52ea978e916e31ab5abe5a84bc30c6296d3a4b516d1869c97b5f457c5186397519eb69868795f5ac25e60cb5b0ab99aa0c5355570b9ad65b86642ec9d15e978c327655c2dc314c35ace90c32da1b55d430c62c6eca35dd6d16d60d0f043a5e5ac5babe36ab98b9afa9cb7219e3a4272b6975061ad6c29aa2da25c295b514697a820668a96652f043b769c8dc9bb5d569)
(br 103
(k 8 16 0xd31ca10e5b42ee2ba42a1e3948722d0f2825a95f2e65ed6b0c296a5ecaba426a86a96e18528255cbb8f20855ac8b1ca658d18850991af2148b2ee5043c43368797d18645862c8b504b4b7a0ad152438548d18f25286a99a10e42b320c31c45ac873952f16b16b16b34d730b50a13222d52f0b55ad5f09db221ca6597b5f46656944416a6288d0a32a45a4315772b4504484cc8b690206b5b4a918a3c8569ca528bb8a55e45dcb9034d813165f4b496d4ec4ec4ec65adabb865854adacd8635b52da0b55b5775ac1022a5991ca568b48b595ab990e9c8b689c8d199b6f4c297743c3257d18557c32541032cf15dc30d6b2fa57ca0af618627255871deb5ac2aecd9692ec504b497732d530cd2da31414a879852ee5f52162c3145ad855cd75)
(k 9 16 0x276186196afaea0b21761a24990a32c5c82c8c198b0b56c4852ea4382c9861863c46c4d56346acc74bc45c4bc932762dc634c35fc54c376a98bfabe4ecc18cd95f1535d56d2826a8e90baabe888224cd9732be6a82ed5f2e6659415ac2d464460cb5a1e2d6afb9e10a788355910d52d42e6cd9963c472b1a3223c4c70c75f431c61a829794a22e15e9d85db9e6ab3215ed586893a5d4729261a21aa344728c5aea5d93b21d2f14613b21cb70fb30c1768b866d2f1335d46c5731864399628264460d7f1755b47485ccbb17562c3446a8e30d52ed910d54ec3a4baaf6978258afaea5fccb19b0d52d42d4e916d32ca0ad61853225ed5f09d10e65865ae68885697d1913143322a5b90cb21ec8865afa50478ada0c53c5794e4a5117126499411411ac2bd3b07190e1d2579f6978499a61a616b4ec8719c1f6648498d6bf8ba89d95e518bf856a5e4e4518354ad5ac3ece910f444c30c89aa1aab58a32ac57c558fb16b34cb705b8888c59734bc876cccd9532d6322558c332c895dc5b4dd86499615e1792bdb90d88d56e59908515a15a578b69aabb8c89793165ecbbaea31d2f1790b69122ee978cb3257f06a8a515d2b48718a2a4bc8bcaea9c8b6854b165d418554d756ed111bb05b9128897517722e54ccb34d69))))
(br 101
(k 9 18 0xef5cc64465c29d9b4bc7781fc638c290e5a857992af8af9a60b757c978ef1b115657ae63c4a0864864b322da6d4569855d43bc5785794e0ad3cd6f34c0a721cfb15f34c10e2dcd363c5d45685b90a64a36b49120d988db5a54cb51b34bc64c76d7566c61abe5f42e666c1657d4bcfb17f19b5d4f12822fe21c62c43b0a6ad9b32e978ef0be95e698c908704396a325df0cd9764cd851c6af8f12821de57c66caf11b4bd735dc5dca98c988b86996e3cc79146c78c31794bc15d2b4b98f228cc918b2be17562d2f22212f15ecd8ab1868d90eb492e0bb8a746cbaae662c176698f128218b46cc9abe5b8668af66c16a538af07db360fb2bc3327d94e448cd92e4383196e1ed2f1e65ad3f03549796b2b44bc42b0a54c61848aee5a8488b50d56f4618314c35d45ac6159b2bcf117730a30a78afa0795d45a8f15a43546352f33663d732826782eac2a6607496ec297630a5dc650bb2eab6832297ae6484b699e11b63ce31170b715eaf8cb93f0b757c09946d172bd770a70812425782bc614a766cb996a1972e62b5775f45dd9119b0ad1aa5d5775a52f0bb95e619f6504a5)
(br 125
(k 9 15 0x7795f18645c112638224ab18631c8705a98e5dad62d65b82dc63b5e70c31d9b0c95a42b4c2b22bf86a8af9861aa2be6198e2be5b8af830cd128cbe83155f1a25b9f20ba98a634be8893e43e4e36842f26edbd0b734d694e418e1762bd5f089142619f24fc16e38d7f1860449de61b260b530d6b5dce9025cd50ad324b98c1983644a51f25dc5d5732d26896e04eaee1c6b4992538146438931323225a49096e6885dc89324af1de15a2d24fc61466c5d585356c897b0ba90ab492e6882b4644b49a24b8b735464976089354ba830a6a9123a4baaee1ca1466894a5a4c34bc2b4ba84683daee10e7c8a360c0a75fc38428cd119135421cc93bc5d46495ebb9560970fe5d83c8870509a65b8699763246895e8b8578b99de3725f4c716eb5860cc70d12d630a748ad08915a28c16abe9913a468aee57986049ad25782eec89aa3847186ecd55a45e4d1089324b702d569324a70b718a384644d10b5324bb05386a8d125d911831bb5dd6930d2f0d318e1d26186185c8ad31c8708917d3e41127c8a52742d431c64cc31751c6699120b5354a521cb713f0d12dc6386d4ad5a4c957d1b)
(br 119
(k 8 14 0x2b47192e12e5d8af1562245ec63cbb85d9694bc970c315e5a455912b985cd773529f8cf0428559522ec21caf5a40718f232e38c5590eb4a364b8cf644236bb9695f45ac9c87991b2d61e646cb595abb88d96b61431635662c9727e7996b2a633c61ae62a63769d86286fc4e5771e4af08915629c578a121d1b11b2a6236bb8d562d6934c1855ac0f6889395dcc31533222ee322c5afe2a662cc7a221462d2a9a72062c89355b95acab43c0568a32ad535d4c5865c890529aac2ad655d41)
(k 9 17 0x6a96a09c94a5d8439110d14e4ab43c504ab91103957743c146878c8afe55cbb0b92d4d525c0cd4bc14a979aa458bb8909aa28c8895627215a979412ec5053b2bc3c4a096e2222bc2ee316b4a225b85b9d204c8a921cc19125ccc595e2b4b721e2d247a7215e2dd932ae6989797507486aafe4baee25e5a4b727e6485cd7b17316d2ac2425a8b9156c593b2f66a8558bba422ee57cc896933631656aa6336b993b2f69c85cc428b91923165a9164ed2f05b8ad34c334b995615a43c5085cd8f2ad8b2f68899e097a1e5d80ad4bd0f2ec2edab1e4578d331c1465ccc713f03da5eb496e16e0b73558f05dcb725cc912f097324c757c2b46387084488f21cb7043ad20d521cb704c90e25c7cabe57857a7e69a362d612f6449fa3605d10e3223c8b546d6919e1393e4718ad0f961455c5ad3916b3cc316abb361e65ad3b33c2d62ad3f035aee678af5cc38a316438618f308f2adbb44462cdd9392dc2ad9309fb76ba85588f15e5e46482dcbba7e4383c9868dad26989c82fa9799e2dc698558cf3ccb9b1608f1462accf1e6cd839433d7518635af627e336679735acf10c189d15e30abaa5e2728b856986063438cb990a68d2f33c5d8d366c8b18f33633688814adda22c195616945c7c845a5e2ae2fa9795333d8b12f13930c2d4dc8665734e431ab9b3616d225a11971a20f22a4728b510a56b7a18e16a2b58d10a25e5f45aa22c299e1a617d4e428cb533c24ce93e56b43c33c2ecc198b02a479146678f95ad390c717515a614cf0cf30c2b4b597615ac5a5e1a64bce9504a7)))))
(k 9 15 0x9d877ade2f60cf1d619e6997e26c658e30d32b58b55c0cb62d570aca5e62c32c71aea1d638c65aae2ae32d7f66cf1032ceb54c30a38c75aa60bf5dc2fc285774fc679a6888614bba5e1a61a662a223a559038cbb66c1922ecef17ec58cb14a0e3284538bf0d3314cf1f231675aaeb9830a5e52f5cc39c5dd2f2767485cd7764cc582ee5f959444b997525eb782ee332192ba867af2978e92fd8b1111d27187c9af17534e294d3b5662cd898d5dc75a220ca98131a5f9f217638c0f2cc86393a4db0a97ae6a982ee74ae65757f03e42f29799e10e33c2ea2b4876ecb7aee0eb2ec5e4cf2eea997e33654c21d771ce2fa679c6c585f9750e93162ea5d9f2336c9804f97ecd9cb664bb5dc2dc2dd753ad7355d0f0c28beafe5ecb78b9aee978d50a52ba749f61921a90c090e324ad1af6142bcf14bc6a4cd1d2c5833264d853a41365d85d98a17b2ecd10d12fa6343ada92dc316c29961aa3ac52986979f60d59831765ba5e0b5294759960be99e5a9594442ec618b71851852da5a89092e324cb3a57312f0a12ae1ce2bc478b99423ed2f21cbf8979920cb294e938c1aa33c2fa74aeec5862d7768c7597b2e61aa12e55d210c294a74afe18b55ccb0bdb5e1995ecc1b4618d6ac12e9db3213ac1afe13a2da31abb98532c6c49f9922fa3327596d16d5dc6c5854858b0c2b321d2d5ae69781425d8cd9363ad7317360c69d8b0e935e18d6c476cd89e90832d5fd1b112f634cfb4ec59a321c1d639ac29a11e416ac19cabf8e68b9b1a3165fd6d17f5f416ac5a7e2fe62ceb275112fd5f))))))))
(br 114
(br 174
(br 136
(br 140
(k 9 15 0xb38564448953bc2ccb394e23cc3196065966bb8bb97e059ad646cc31a62dc9face226186b38224d19865fab60ab2ae32aca99d5956b59c8785ad671732cd7d17b3365dd490b32e62eeb398f62c59c59c59cb35dd5b0adace5b99e5683dcb3aee57cc18bf9951855cc6156756430aac8af859ab25ddc91592dc57ccd9852ee524564bbbb21bb5dcc2b92b39c163419ee78b38d317e17e618cb16ebb84885dc1ec5d2444689959c2e6d6912c682e88d16b30ca987baee1aec196718b63c5dc59cc32cd856c44fcd785f8eb16633d8b2ce1662d6b3aee17e17e17eb3aeead8174ac9a6186b3b0ac096a2b21ce61430a1891a6b45659d0950fa26456b2ae487595b0f71664684b89d59c11e7585dc8731e6792a19e22659867ace2cead95acc8468ca92a19e2348989530ac783ac558ad92e468468fa1c2b38c28ea2b45a90e0d6985234610d22d43a966265b13442cebb8bbb1614e2b5730b5859ccf62c658c78c599e196af8c35cd772cc18646857cb3384eb016eb9b2a66cc1a922ee1565ad672fe5cd8d4fc1c2e085b8c30c313e598bb99ecc85986193602895ae085987d091255d95dd9556ccd)
(br 170
(k 8 14 0x2ac2ccd359c2fc184d088b2cc31a655492e218d2fc59c2dcb59572fd776849d0fa17719e25cbf16e0fa5792207b12ed89711670f2d08899221862ac891711712d625da1149177684891225f91a6a89902dc614ab2346849d59c59c950811aa2ac738448c69856c45dda12e24697e688738b79732fa2ceb590e35a354be8b597d68513131089684f71b13a4166878cf098b62c68be9710eb634635315cc2ccd18e91b13423c88d18d265850f734410e5983c99e122c688111a5f85a0eb18f32a98ae60c311a354892cc598ba186468d518666c859aeb386796711a538449ee3a58516734408d30d311663545b84899e5f8de2fe276ab8cb15b2dc354354cb0cb2dc5384c8a717e67ace18617f6b46a9123445f8952cc32c1866597e196688a73dc30c5c4d53a5770eb11215b354be8e71868982249d95f2fc2fd3167c57c1ecb32767b8d09322e26c4e926cb5)
(k 9 16 0x5a9d64fc2fc58ab615a988275af0bf56c2fd310b331e6b96e0ad4c4598daa7e33a16298906332a485f89895b17e1711e53f08333ccd06197e27c6798f22c17e5898f19e7182ca62d830cb5dcbf05daca385834c4ad8cf3347498f2ddcd09f91a4c830ab7a622ce2b65b97e0b713e5f85bace9f8b308995a15a538bf33cb534c2d45dc604362fa8b9b02da96a17ece85a85b8b52fda159c59ce6b0a18d5dcce85f8ce966d08bb82ccd1b06bf869d990b35fc665831af635737347442ee3ac68d7f7246bd856341624490b08d614614b36c4614d185fb1659da12d54957c0cfaca5897f1ad5dc6058356c60444ae619ad082c4c18b356d850558c3274488cc9832d60bac096230656a622ae5aca4898b0a5fc0b75dc7599a67c3358318b2c57303459f2c42cc5b8bf342c182c59934266ab60cd19d60d5b1495fc5257318b0af1621865f86598b2cd7735e56d670658ab59c5f8568d71992fc664c32c42eed0830da12445cce10b29a731eb996e2c4cd4c5e12340e6962ad8b3aeecd83026857718160d5b6bc17ec096731a5c430c5f8ad8adb064ab42d18678605c1342adb160cb33c306c0ab6b986055b5fc66c66d67614634654598c6acebb9a11952b2c2a92067aee0c368467b362ad670d716630c5fb063a429c604d71363025f99530a58a625aa1e0e73ac30c6985a85acad21c29d0b33c5dcb3342b3873819e8789c9a6c7acec28708cb165342384cd1852c42ce568b333c2c462c858c315e569a10ad31635c59b9a10b2c4468598e92ce62cad1a166d8534c35c264c32ee1ae2ccc0889b82589cead80e756c634b37241c4709d60f257dc104d9862ce6985b97ebb8e68e4b0a30a3cb420ca2fccf2d411a5cc5f96e30c558d319e668335c9332254de859867b4e0b335d7f614b10d30d342c618c19ce12e0bf3dc34ce92cc6ec69acebb86bcc5b92c28d395733cad5257d)))
(br 156
(k 8 14 0x698bf5ac6a8c30f931e738589d631e678be85898f0cda2e30d7d614d4abe5cca08b118f342594b50b516215f34c30cbf3157d3e45ac2c5732be3362c54133c07c8cf5f58534c30a65a821a6ceaeeb38384618b319e0b36147585899e89afa2ce5aaf22e628ec28bb83ed8560c3ad7330c34d0b0c7ace5ec17759cb75cccf0cf1993926c4c197f2fabb9a10c319e3326757759d5f47c16e0c296a5bb06b9ab616a2ce558b597e30a59c5dcbf1132ced9874b1e1776c4bc90b5f4316af89d98b31eb39131772fda125c0d52fd6b21639caf889b1e16e30c354558c359c7b8bf5dcb31a1069ace1865faee3460b321cdf89f2fc2fcb72eeb5ab622675831eb3b0a38c6887baee17d16e4a8b52ee5f8bd97317b2fd1f33d55)
(br 141
(br 160
(k 6 10 0x6a81aa74aee5985f8d533c5dc7c84c99e8c857cf71b155474b0a2ee27eb99850b330c2fccf47c5dccb17e334833061c2334588cf62c5dc5f870b0620cad0cd684b584f8c33a531)
(k 9 17 0x3e4b70b733c18323ec596e37867932132c78e314e354b72d642c2dccf2b21675dc9f8f930ac78e69324684f89f96e47c54c2dc6aad65f8cf2b22cec796a2ee5cca48314f92eeb3827cf921616b44ccf0bf23e33cc356c2744c8b38d8a8e56b0abe8a482fd7d27eb3b3619e44c3a45cd1361423ec19af0b75cc6157d067afa2dd8b5245f47c8ceb42615670c0a9216eb997f0b719d30a6786a9674fc306a49673e459c5ecb3b3a615a123415a5cccf1bf6146c4f95f4bf0f917d3422fad4ace2ce34218633d136c5851a92fa30633c7c8acb0ac68bd97d685490618c29aa4b8bbb42226614cf06ab4259a3e5aabe15f59c66857cbf91a67457ce90b5264c317709f2d6598b90b325c5b8b885989f6845b8afa925a9aa1af17344c4c8899aa5a84499a678b385bae609b3557f1de22667826d13264ab0c5ab65ac2be4f8b997d2d6468628d2678ab0b508d314c30cd08d2dc1661c4bd91a61b3a3a419e5b8af8cf5ac2dd5b059ace316af971684d52fd5517d05f4ef5dd672be17e5b86285fd551c408d614b357c3157d1d205f9666295a618468bf05b8bf3149d17217d27c6186295f17457cb72d4f914915b316b982fcf91121f44fc9515a0d0a9247c9f1850b324cb597e2ddcd18514927c5b96aaf859cb717f51c2cebbabe1662dcbbad6aa9aa7d82547515f234654334afaeece85f9772b447ca498116712e2be59aee12ead93215a2fc5dd5b16b1af57c35eaf865aeec59ee2a65ccd18ce97357cb58b598f63513173173614bcab267827c5e53f17933c665772b411218f2dd6719e4a833cad3dc0ef16656aee15aad99a1de16a7b97d2cec2b620ac93ac28bb8bb96b2cd670893345cccf674e11130b996e27c2cc8f0b726c2444494e6689d0b70b333c2dcc504f83799e598a70b71a62e667b3a668ba1c416eb388998a0de678f726417f2f25f42dcb51745c8c56c42dc2ceb58c596e668b9674bf3e519))
(br 171
(k 9 17 0x11f04f846b06e6a1e11a0eb234bf33e59d551ce2ca3e5190b51c212e5c8b985c9a612256c5ca32668b285a859881315831832e4bf1310d3136668678678f92d4204c515b2e4bf67c19e8f87357d56cb11412aa31e1f2b5a32216b9ace2aa1552e4bf06999a38c1ce4e8aaa1e5ccbf2343ac5c833d732ceb5a32ce8ba1551f217e98b16162b988cab611f5cc56c5f4ce8ceb16b9a1e57c5cd410d117e8cb0609d464464b51195f44ecb59192fc684beaaa2d6b9ace388ad88fae65248c8718f90e333d9f0bbae6ac85acada320f935e8c96a5042d5550b55cd6726425c8f8c5a8243c62d7d14116b43cb117b6bd6723e316a48b385257d3357333c47c8c8a097d177464cd0c32fc5acc7ace44cb308fb065ac5ac60cb743c5ac468b566c384628c30b10d8962c19ce1a66688f99e19e5fafa3ea292e28e2aca18b7157935238a5958111711339c708cf5f51956c2d4b58e7062ad662c31e2d56766d0f0b10cf1990c799ecab16b38c30cf3166687158b0cf1862dc692d65fa829895a1310569668599a28242d672b216a2be5f8b5a2615f2242fab9898ad687856a326689908c8b9aee4cab261843816646977232ce85f5772625699a564e102e88d15a4382d45d11a488cd98f2d60992d55516b505670bb98a18a5aab2679960cf5ac47cb70cdace62c6a444cc1b9aad8e68b5316b9a1e0bf2b2b99ce05ecb344c316d097ea4860da147d5f07cb166848fa821996f46655b0dead6635a11b10bbb62ce9953320b32cec58bf0d32ce1125fad6d0b7619e56d9f0bf2b689aaa6a86997d16a50417e8785f86350f0c5654d32d431456c5cc9f34c5fafa292af8b3a827c80eb2dd951f229256d9b2d443c2b65b8d33141f2698c50e698a34c972c418a7c95b0d32c4b55f42fab9abe5042dcad853aeeaaa160b55242d5731b155443d5b0b53e43e541354e9)
(k 9 16 0x7d98609d56cbb8b395b336878c79770d998f2d4acb0aaf8acae62be166a39770e919aadaaa6a82d4c35f416655456caaa1e181614b53549910f0aaab62b6b99aa0c29662ce7c9aa18f3555557c30d7d2325b82dcaf98f0b718557cc794723457c6056714756ca496a6a9192fa568be85dcb70bba1ec787da8e31e5dd5f354cb0988b31c42e65ba160cd29ce10e12ac42c5b93215a29d5b29cfb10253a1e1325a8bf30c1322b4cf50419d33433cbf2b26193e26256cac8f72ce2fcb70c302dd0f6746999a504334ad2b2708ad8ad85a99e4fd6742da30b3b0a2dc758898c2ace2b43444caaa6793f05f8cd43c2d4384cd554a0a62c68b381b559d99594c095a22e42c554cf16e18b33cbf0989192b42ccab3345ccb38993ddb10d31670ab16e668bf43c186668c596e8cb3abb81772fc5898343d5b0cd3061f256d131a137a1f22be598cf1735dc43cafb42ceace4687c8c089f9a92b41a6af99b615671670b35cc604b99f6ad96a032c5faeeed859c899662fc68d5b0891672cc2ccbf5dcd36c402e8712fc89244678b310b0ad8cd2fc8911333c17e22ccd2ccd36843a268d852b6ccaaa0cf1a959567504d50ad9f634c2e665443d812d4af859cb997118539ad898a6057d3e410f0ad5cd812d4d51315042cc5dcd52e26645baaa17d2aa698c284fcb718635d672d416a6b8cb1730af5f4d30b51b12bd5556d0b3a56b)))))
(br 102
(br 190
(br 136
(k 7 13 0x56c6781222c4a715a1168b99e18323c2b44799e61827d6b15a599a62ce2cc5cd5f2ac59c59c32d7330c758538c5ace5accf057cbb96e9985b8cf45d5b43c0c532c479c230c5cc4ec4ecc359cab85b8ad5dd912f65f88f13e61ab657c15b2f627cc32fcafad659811e5fab657c5dc4f859986b9861ad67582b56714e2ce2e659c4f966b58ab96b0b315aad88f0b35ccc333d19)
(k 9 16 0x2e685826c8f966618ad9735dc2dc6186190b0c32eeb59660bf30ceb32c11a8c91750c04797e59986978216346b5ae65b99e1734642fc5dd1955c979f217e2be11a858e12cc2fccf0af8e15dcbc96b05391a67a3211717e29cd30bf9865acbc95f464f946c2322ace11412ca42c28e8c95b2ce2ee3e4b3ae62fd572dc34c33c5dd73062ae67ca32a18b38aaae69783e4719a62aa14e69ae61f256c2f25acb999eaa97e19e3425481a94a3e51946c14e3e5191a615651c5ac7c8538ccad6abae62e65f8678f90f95cc22c53a328d89991726cb7029d732dd2f04bcbf19b464cf1c21472368c8b59172fc699f24785589f0b595b14a8596e0a722ebb821d772ac29d0b384cb6745d0ab0c343c5f8bf9f2c69d6b98ceb32b9ad65ec5cd8b0b31e25ac8bab60b35cd2f0b59732ee8ca860b330c9b0629025cc5ccb58bb89b56cc32fcb70549860c32742aca92cc1568c8d3030a32ad9c209d1e4464e13ac42c1525582ad551171868c8f21a8bf294cb1971360f929c5556b16745cd30b593a0f2528618b719e0b333d6b2a51915b14e45c102628a914a618548b59666797e030c644cf0ba598658bf294a95554146d750789862ae2c50f16b2ac2ace107915f14930cf11562be8c94a11642cd305bace0610cb28259a3243c699c245c0f214127cab12f43c788bf2ccc35dc3162eeb9842d733365ed1f55c55d490bb83c94eb291950caf845d432f6232bb8a097b4bd670bba3244cb3ad6678528cf10b0cf11b2165ac6d30cd308b99e0bf11f55cbd8cb1a408e5ec2cc5293e32c690a23c9861861a4e14640a532d1743c42c0a527c5f88f55cc33c55b2b42e62fcc31d602b46d1667885fabe04d97e102578da69986ad85cd0f0d35ac29cad89b30c5cc61abe50456c6297e7c8bd89b09b56c858554a71f2878bf294e9))
(br 140
(br 186
(k 9 15 0x52b065dc62cbb95b33c3acb58a98cf19d3e5731771f2c582fcb5986ad96e31e32ab5823d1714e32abc99e19e55829ccf29433e63d531532b4ac856aee5cc5cd6b2dd4313f0ce93a13a2a4691592245298605d29c5990e30c5b8690b71e44493a0612742247505b93a3c93e27e634bb9561772ac1175dca98bb956ce8f25281a4b70695ac5295a7099615b294326af96613ebb81bcb58675a114e22c5d2a430c1756b2241e44494a6785989f0b330c1665e495034a82568a533ce1059ab6322b389f8184692b42cca093a708a08c31675dca508b0a51e469ca933cb715b1660a92dcc7b2a2a6bc8bca8215f2ccc7854af2b59f28d84e82958b09d23ccb18a13a598528529560c25b81bcb309b294c33442ac35ca994a33c294b703793a4f8b59660a716652aee1d629414abb966618f2079294ca9a1153052986adb9a0b31c2ad9676b432a62dcd5dc951b91b5634d6833c5988a1d5f5195644674635912b6d0830dcd059674a52a5110950568f222e3223ca7e19d2fc6b9f24e8144872945c85296b2b218617eb59a10bf5649d2243068b82745688945c9f88b8b71552fc5594a5055302fca51362ac56a2e2dd7709515a2b24485b89b3e41362b4790269364494a6189f9431675dcb9865aaa56d6b6ec5dc2f64cd772ae16e16eb98c197ead8b9ab261868d5b1a1554998ad95a2666c57357c554b3a8216757c684afaaa15559cab1a631a555730bbb626859d5acb31b119d2aacc81f555684196bb8aab422ad33044ace2eeaaa2e112c88aa8b92ce1e54163cd5)
(k 9 13 0x17330c2cc9fa22354444cf1f29d82cd11286bb8d0870b2a5bace15a13a6a88d96611a68abe0658b5b42196449862ee7091a0a705296e2accb38433a2d65dcbd94e8d99e2e98f64c64cb32d656d673265fcb595b66457c6756b2ded0812ab5b422e4254cf0b3067859986d0ad644b1a35a50416b2fd1702fd6b224c30b95058d0c30bf0a530c890b9342b5b3abb9aaaa991016661b460b959ca1955112b5b1a04ab422258d6541775ace11672862aeb9852afe18650c295735acb70c30e117333d6b46c2e614abfb4665413a2e4b314a16644ad66ab3a1b52443e8a193a04fcc994ad18f214a68c5cd6b27e4884888d1aa12252aeece83cb2219b4fc598438b31a31449509109156cc519d294c6b2a88ab202dc913e51b03e59d5cc2b6a38ad8f95cd570b71520ab95267b3a0a733ca50cf1a6122674bf3e51b17405cd5b27ea99772dc5d32c2e68d8ce99327ea18bb91b0cf23652ace1c230c644c6827c6d674cf55c7144fc46cb5aa6665f50a56555b2b579))
(br 135
(k 9 17 0xdd8c18b5b165fd9d019d60ca75ac5d5ccac85cd9d64445c68ab61d6384c894eb98b99ae47c14e7597e2e6ad8d10eb14a4daea06196616230d3116733d7914a081112678b11862942b6c89c2ba8bf82fd1756c8988596b59d652b427c538ad0a396b2a4578a50a52b4e115618b45c5cd0b0528eb5cc98ad6131166295572b4b71770ad2b2295730b39556756b30c2ac2629996b2e611742d5b2dc14a448224ad1a43144c4ad204c30579122b42b42dceb1734c44493a0d12ac5694a70aea6580bf45d7f1830ab15abf9861913857559c4ec62d570c32fec9842cc59123857555432c9982dd0b13332d755cc5d4a39332fead8678569a908d0f914a33db9675672fe06197e448b988964c5cccf5545cc4487895a2fd5b5acd50558cf05f9aa6187b0504cf594595772b415ebb996b38b585ad730a519e56acec583c5675fc2dc5d4c30a52b42e661996a482b45cd9d594b88c58c5ad62d6658a0aca282b3859ccc98f5ad735d5310c306794e2fcb705d11a11a448eb1661752162e94a6587085ccbb9c211a619960ba528708bf052ae665870afe5bb3a08930c276449732fc2ace304f9122cccb355554bc089554ad966112b58598599aa56d0b1411312b65b93e0895542aa53a16504a5026cb72d6999712f213e53898a827c9d205f8b359d651496345ccd4858b1a988bb96508d5cc32a3c8c35c45cca9aea2ea5945d45cd655ad317340a56c5331591656748d56c524c597308bb3a525590e10ce91a30ccb59c0a52e6ceaeaca84cd49635b90bbab65c433c2b55b38430c70afe0b74cc2dcd1186b98ad8b33143166795b2a45cc8b95b1674cd3164511)
(br 120
(k 7 15 0x4f9bb11e18d3a45ad754c46ec294205654c4ad052aaa5984083c94abc851ce909f5ac47ab616b2b45cc9f2aa56c479862fc5594a2aa266af9732820bf5556b2ccd509b2dc2822ccd52c42f6618618bf4bc156b395518b26cb705395a1a65b8ab50c50c63c9b17e554d50c305faf25b830cbf3555b45c16b2fcd51792dccf0d516e13f3a45b85d4a71aa67ace08d2cc5548932c3a433d570b732d1f05985b996618b9ad60b75acad56d0b)
(k 9 16 0x2ca5accb12f15a354b5ace2e623c29cb708f16ea182ee29ca528e5ac23498829d0b18652ae63b9960b31dcd50cb0bd99e2ccd538c294d10ba98608d14a9899614a6a86aa864daaa23e0ce9a959567234342354bb8d12354917516b6644695956c2eeb99672b617556d170baae6998baad6dc8528bf91b30c56d3308745d91059ad65e42f653867831ace97b2eab59714c5172dc564b597514a11b2342352f08d5ac408a523c23459852aea5b9863a42945b81865996b1e44cc8b82cd575ac89122d08af9590cb186b599526645d5b032a3c88955cc32d618648aee6aaaa2ca19ea986797755c0a9664bdaea3a4568294408a92b5654c42f25955704a9797757559c18633c1961965b95252aea0795dc5c9aa3a5550ba9552e6595315ad412fc384644b708f22647c5d5670bf22647d9130c354bba2e39a31ad48ba95b6748998b5ac32c6b8b717e3bc6784f8d516b3a433c4fa2223e5b98618618674af22a6216ba8858cb55c5958f28e2e232ab2a222f2444ba8c98d4a7eb28b2aeeb594e0e12fc77ad62dd5b2623e4354cf055c7933c17427d572ca384795d4b71961f2748ab9592d68894e15e14e3c8ab8abaf25682fd6b3542fcb718d2ea88986dc85956b11b1965659d0d10c527c5b84f8bf30d1119d1cd5acd523442c4fd111570b746ccf15b17933c8b1751313a42de9885399e888b730c4444fcab0b32dcd16457309896e13145c5b9c213e22e658e15d442c29ccf05d53119e5396e2e827c810896545b9d20bf19e1a113a5f912618b58cf45cd55545d4174708d52cc15ab8818633c4eb46abaea16e316ab96b595310ba8ba16eb29551d2bc85b854d750bca7e2beb985baeeb2867aaa8d82dc255755ccd51d215a5d45ccc196619ed08618cf4c55747c12a6a85d4b996e5accb1d22b567504d3)))))
(br 190
(br 78
(br 97
(k 9 15 0x1555ad1929d7311935c5cc9b09dafe5ecbf19347c2fc4657519547d5b0b3117232ad97359c44c59c89aae2ae8c85f9131c4226ab868cbbad68c85297ece82d44b88c9733ec5fab615b4644d856c712fca51131191e4b31771555acac8873ad7532c39caf8fb1770996156716b33a1661c4bf0bf5d5550a71665dc0e2ceb0ab9a5e25e1412ee97ace0b35d55b0b122639c5d46983bc59936738b117ead8ad8da11929247d755dd572b429247c4bc650f74642be27c8f88f465c52642fcab95f0bf09f1b464d5f09f46413e369a6ad95a08f3e42a4bf09b1572fcb306ada15543e4fb0ab97e2f289a321674658107c97e59cd30bf26c710512b59d1192921664645f8548b597e52aaa19617e59ace17e57cbf9493e460cd797f1a60bf68d1f16b57c21c8f85497e7dab6baa362b257c2262d65f8af9365284d8c9ae60d25f9572cc2fc658dc98536eb984d966bbaaa0b71a946cbf0dca2e6fc3eca096b3e435c5c94ac28b30bf5dc614ad59d391731772ae2f632eabaaa17e4656b2cc32c1de8c8244abaaa5f90f2cd671191193bc23c6d11926c34c4d96a2fc2fc4d85f81a4bf6fc69cb711e3bc4fa325982fcc516632c5dc9f0b123c4657f25c23c0dabf88f26c5983d9de2fce756c17eab8bf9734642fc6bc5fa32ad8b79570d7b46ad8d1ae65ad553ad11)
(k 9 14 0x1ed7556c9990f17e0b5555955dd1116750425c614ad2e69796e2e62362aa4d857a665ad0f5cc4bcb58b59392d58529443c1d25a9172955b04096a0e92d4a51572cea092e30a2aabb96f16757c27c554a75ccab42c2d67d88ba1e2eea08558a09192aa439730972b5750ada6626655825cbba2e8c9852f2ac9c265859d0b15a2642d442c4bd1725c43c7d9662b62b6aa9d62fcb702725b88daea7d92a1562f28cab22b2759c215a264565770888ad2d44c9395cca195f2ee998fb2cc50c4c85fa5e7583e84d96a2642fcad04aa225b8bc91755d5b39c2320b73acbf55c2368988c97e0993ed4957c46c5f85f8b73a55b0bf13211b17e7d9192dd673e4c509f0fb2d68d93907b16e16e2fccd94a8b9411412c430a749571731d2aa8afa722ae59d410970c296a2b22d6748b5b0a6594a16a588748b9aae5acb743d0b0bc9412b6ab8a18b12649c9ce2be2b60fb4e5672dc45c8c8e750c2dc5f9413a4f935c68c1363d9620d70772dc5696a85822d6b32a5e40b746c953ec2dc4f8b12b4e105696a73847cfb1ce42c50450cb3a2e1962dcfb14e2fd7725c16e8d8589d22ce64c42ccb10b1c28d92ec282dc7907b0b75042823ecb72364f92a2722825b88d97327c56a160c2acea096215a42cab09f0b729c5aa222ae2722b4b5282739662ce29256c5cd672725b82c49f0ba92a59cb711ea18ab8bf2b629233aadabe2be11724cbf59d1b0b5af22bea48d49790b56041624cb32ad9430b759ce93e4d3))
(br 54
(br 98
(k 8 12 0xb3a1e2d5a30de1865f8aa8aa97e1f2b3a721868f8af9361cea18738b355cc30f11ce408e10910d330c2cd131792fc9c99e0c36c459d3915b5e4a1962122216408b14bcad0a70fb10b2d613ebc89334c5f9f210b47c5e4b385789747cd30ad902aa85789f1222f24b84d9667d82b45993e29c4b9e230657cbf30ce90ad5e45697e3a438b625a84685f9024b922b597e1e45a8972cc5cc9c8bc97e2ccc315a2d47909795a4899e0812fc1cc59cc329c56c2fd5f26c19e3c96a7c8254b50953ece10590bf26c32eba92f2ce2b5772ac2fc5ac68c6a5672922cebc9862ea13e7496a699628d826cc322e0d3156a196716a09129d0b1773463899e19e06533cb52c42c443c2c42c4b534c4cce76ec13661858ad685ab60954cc5ac39cc3244588b52cd11)
(br 97
(k 9 16 0xc2ae64c8afa3e17765c33c8f88f614b98bf59c172b38a510f1bb44c0ee528b9aee7d8aa97330a599329788f82c4f90b12e6ad847cb926c2f2ad96b614d311f2940ee272c2a262be4d88f8af9365c9f630a2be5985fd791dc598c68e28987d294ad856ca526cf11572b65f86b8af8859575cd1f1572be8988f9771f2b382c4650af93e4d8b998547c5fab614aaa96a74868d4906530a26c35cd356c34d671672260b135d5b0bf89f1aead8e926c56cb99660bb8ee598599360ee0de6b8ad9363c8d89d2aa96a88838941053a3e23e4d8328952fcd3068c47dcd3766a55b2f211f56d850f90952fcc2ace1d209b2cd11555b10bb98559c33d554e4b508f8b3a5e7d88991f1f657ca495b26c2644a8af9d20e92d4716143765e4a491f2ce2d6604af98356c711492ce554ad9d25f94a8d88f9852925e41f6bbace2be1de2bc5f888a1eb38a4a262163ec8da3e598ab855d4116b43c69ace1668994905cd6755c9c85fa3ebc99e0b146c47cb50e92ea33c1264a8e927c5788d97e69817e60448a3e8d9f62264445897539c3a4898bf0bf2c4f156cad)
(k 8 13 0x4e4748749392e443c73962132598afaaa5296b15527ce9236858758afab6888c288f23670861539173444e72d42ac70822d5714e588ad8588e750c9905a8b338429c709620952d4539f28d858815a6155b28659cb15ad110b50b9a8e1625ad5f3e414e2d42b55b2825acb142ce934c1768c8718878bba32599322324784391128216614e50450d791944a84e57930a719325884786ba222f24c888868d111ec1c45551129c0e23293227246c97966b98d89390d71665ac5ad6744497b0a0e225e4e48f12f0714e4599327196a1620a72c5572364e416aad95f68c464a18ab17737a2ee8cace2b644cb511343d6b1572d619b316c78aba16b38b3af256d171732ca0b16f45cc5599b4e4bb842c694bcba834ad6b3a825699e0488295a331a47c7133c2f2679628d82ae478b133d39047d4111f1c423ea096618b276ab9675e4cf11b56cad15f3a4bf)))
(br 70
(br 133
(k 8 13 0xaf82b4c30ad33c5dc29ccf1c6aa89987187194a1a35dd7306195209c8f22c94ac2aaa65a5e32e16a8889c84cc5dd2f32c8dae62be34d1155559157222588888c30d1858ad68891b60c60cad1115655b11b1572c460d3947c5cc6a46c55b0952b6ec95a1e232c56cad67415a6595f0ad18532ccf5ac0aa94ab9aee14ac28e30970ce8b532d7333c1c414ace9966182dccb10f2942ccc31665046916e20c558c296a57ccf2b52f0538af96aaa85ad850c3674d346c2cc2cc6b96a21e61843cc51b12d49744567)
(br 199
(k 7 10 0x1671bd2cc4e488b0a1674e4ab9f21f211339c7cb2a0eb39c7c9114cc59d173143e4b72be5cd390e71673e4992ae14a8d875a226b8b39111332dc504a50a515f13925e52b0a8b996336226568a0ae6316ab81962b51759cac8594ad44d4317346ccf)
(br 221
(k 8 15 0x15e2a40951c4b51525b85b8619a656830d112c430c698cb3841365dd112867383884783c55711f56c7d9672b4614ad9552ce254588e26186186196e4e45697e0bf1c49c8568d61590e25bcb5b0a5dcada2e65821cac9967094a2723145d8bf0cb0bf4bc9c98619670839cb51962fc618c2962889d615a28e6588796e2fc54aae113314cb15917e2a4ada3625e12f314b70c546c588e222613e8d8ab2e613eab83ba5e43c99173078aaead8abace5acad15706f59cb9a72618aa9652e60ad986caaae266a193939c2ac56d0f0b3aee43c314d788f13ead8b3ae661859c5f93b2ae6185f9735ac1565cc5f98697aaa2d62acd31330c356ce7444b31492ce2ae5ac34d6750c59d2f05f9a68d8b38d317e5cc59d6b4e4f9)
(k 9 15 0x25e15f2ce7c84c9868d8aa84d9869c89c88f2fc30cad15715755446d1f2ce11b5cd2f08dae623ec5a720a7554b3ad667869823c778bf56cc30c33ad110ad0e125c59c2b51f33c7582b4cf059384a532c3ac7c9852e60bf2dc5888b8589862d51119916216e30cbf46d5b02fdb1222ad9430b5555ad067aaa50c55446d7357c4645dd555ad9f05b8c32b42dcb50b52c422e6283c8bf30c444b50c306197e6296e0c36c4a09624b8b988b93b55c45d4319d0ad6156b33c3844e4a18cead667867c56a2e46d8509530a6194a2722dc8d8b13e56716b1de5fc554fb1c62aa3147dae6196162294c317b2d6196b999e18a7cace18aa1a5e3895b2863148c95546c2aab98c8a365b859d1b0ada36236b391ec284bcb70bf0fb314314c315530a59cb515b2c51b12f50c710cf0c32e6979130b999e4645d32c1c233c2a4c346c122628d3037ad66785f922ab8b9a5e2364bca930cb70678e146ca18b58c54bc5d0b58c29863c8a9167384464a532c1966185552f2dc2d6d397346c2266192f0c332ca51c59d08984f91f46cc32861671551dcc34bc59c628ac8a925e6196e12a314b11431734bce712f11932c14c554e31594651b0b550c2268cad6679321ee97ace8d95716b5cc4bd4911315f46d5b08dab68f98615b2d646cc31a6588b59670aface2fd1b25e5b8a192f39c59c57cab98650c2e661a5e2caa08ad85dd191a6b3ad66795a1970cf0c357cbf55433cb3b0a19e19eaaa26177555730cf50c18330d5f0c359c504cf47d390d31671ee173314ab17eb58e7073ab60bf56d7715b2b29d9571832762e617e8c90f68cdface0bf59c5cc5faaab59862be21e314b715616e5f8ad9ce1bf21eb395930d3307398a0c356cb3b0a34cb1444b3))))
(br 86
(k 9 18 0x2e68c8ab95f524bc83ca3e61847cc342c7088f949088885a366987099629461acec283ec6983848b90b34d672be0a722e69aae4b842cb7167294282b39c2658bf0878bf5242fc3ec7d59c59c5d557464c35dc47c23e0de47dad30c30c9c9621a68886994116270ace5241ce7d8b98afa3e618b9ad60a49868791912e21e5a8e10c339d5709daae42ca38d1abe5acd315f0af98689996c98b98baa3e55ca18ab8ab98657d490b702d4cb5ccbd88cad62ac9d847d1946cc307d8b530c699c216e18687a16b3aee5984d8af9a64a8579d20fe4388f8871de34c790af16e5a8f130c4b8578b38e912e21cb744410e5e49b17934c5f97739c38c738c31968587d88c9961f634c30c3ec6996e25d1f254e10bf07087b22c3bd6b0771de619a65885b90b0c5048a66588ab97e738589c22361de08a2ae3497e0bf46d5f46421c898bf0910fe749f61d21d27d96a1622fcf10bb88f444e730cb308f95f13e2263a4f105b3ecc316215730cbf216384a556c2325e4316978c5aea2eacb979525570739175d41915d58f594bca8623e2ea4bda357c50cbc9135ac42c704eca5e11e2ea6595725e6188593b10b66d9519561428666d190cda8655cd345c276abaf227645c4ec7b18f0d2cd8539622ae618ab8d342c316d1a5ede80b15958b11f5ec2c5af55cc281e5bd1bd2f6594b130a978cda72a0887832d0f5e4c2829d0f1a685ad61792d69c868ccb16e23234c5f8871192cd6b4443166596b5d443cb59171c1166a0a5e3360b35ad1916aa1aeeb38384b52ce44c5f859d5f0b595f1a4bf1ce6188c90f1752d62fd7709f0f636210f2cd751572fd772d42fc46cb547c871670e730cb10abace2ce698e70c88c355c8d97ebc855cb515f5ac47c2d5a30b55ac61aea2c50b56ccf)
(br 98
(k 8 13 0xa49f21f62cd6702d511132d1ab647c3ac1e47d87592a618f912f39c7488786190f42ccf5d430d3910f4444bce71393e4748cacb8bb8ad8749d68588f855a2216e47c88ab612e445770b71d27598619659d0b5ac29cab12f30c23e298888a2174b512f3c432c4c91b272bc99e0b716630cfb0e943c559f21320ab444b306f33cad888aee3e4e75cc2f2678b31f21ce11f46c5cce711b33cb331e16546d79264102ba8bb96712a4c96e0e709130c30ca92cc19e48889b7ac7a228c8236619110912dcb30b316e2367c8e956c2dc30c810e93e4971830e744c2dce93ac9b)
(k 9 16 0xaf9411f62b6528ada1e2ac43c0f25295214a152bb95b25c5dc9104e5591d247c38d672942acb31590af94a7485295f21d5b2d50b0ab1e20cb5cd410b3053aee2d6b296e8c8538bb97938c38d6525e2aa465410718d214e505771415945052f5cc990b30ab1ce4a8538558a70a75cca09668c8558a08f121ce30779c61de8c8bb8b717750c88ae62829cace065ad6196a0ae63bc5cce32860bbae6a0966979520a932c2ae3caea2ce9791b2862e85e5774e4e30cb4442cc1bcbc8a538c710438a744419610e29c834442a440aeab981e45d38c652d4cf04b8bbace2b25dc4fae656d0b2e43ac2e44447596a7385b9112cc5282e67596a1962824b8b99490e956c56d672d4a504aa222dce742c0652d47b90214a2ce5b8f20ba488294e32545944b9320e3232b3842d675cca933c2e44e43c96e3a4f935c5cc3ac59a5e0653024c9962e63ac15639c772cd3915b2e6504e923223e5cc8d93915b4442b6438444b315b25c9b0aa87790e888ad8af9668da322722aa39d11196b9aea2be47c1661e464487465110f90b325c644fb2dc9c8cb59c5cc598758cf2e61395ccb355425c67ace979521732a43889b1790eb19e40a7209756c759d203899e6b8aa99626c59a222262bead89c95716e46d673e4b511f0a91324e5551e21e27483dcb33ec2ee788fb16a21e5b87d8ab06792e1e45332c10f68cc68a60973ed1f265730cb0fb2be8d878885abe748af9554e437678ab64d8378b38f212a5d4254991ee05b264bc8ba96639a6c4ce9671c47946d19294c3))))))
(br 198
(br 62
(br 103
(k 9 17 0x15ab586897344c44c3520f642d7359c56a22d18d1a3e2e62b42b46a957345490719aa2a42d6548d55ccba8812361525bae62240baba89117555ce30e21b120455c32c9165c25e21d732a45cc8944401caead7b621c6489aa5a835410e6aa225a9a2aa85a8a9af24c45cc71aaa1734c424c529c69785b8d11c62aa9792a2e67ba821de44c568688ad50c1934457525e44d7339c5ac2cc5baea31e16638c5b8ad5d438cb9a2211116eb9ad6438cb8e3564234554b99aa8982cd8b2260a916a22c5ad0b29c2aa858bbad6658ca966b98294a938c5cc718a710b2b42166588595a38cb519534659ace97a1e1ee56454c294710d12e6b59aa16632c3555955c29c21eb999616a71a5e2f263c59a867885d4b70b331eb285dcb759c5945dd675acac85945ad672dc5cc8f95a565570c78b59663b262c4096a7b859859ad60bb2a45a8ad63d130ad2d62ae4ecb5837ace548b989dace5a90e88844d5f15f5d4aa9650f7226b585555f1735242aa5e4812beba96a1912d4d18995651b0ab96650c1766889916715e2cc712541672861c58f2d4254d11c5332b5a262265ac2dcb5ae65644ec0f65aad62765ad5759c8735519)
(br 97
(k 9 16 0x60c16a3c55f0b59aa55c8d93b2be8cace2ae2362d48cabea48bf96f0e18ab6ec8cad62fe9daaa11925425c55c6a92a5b8bca262d62d6aaa5e1570fb59c5a90e25e3589524c2be5fc3468cace554d51191671e2c8853aaa4cab22aa2eab996b087a5eb3a222ce554234a092a156282554a71de15a5ccfb4bc59c5a85aa1e37678844567644b99552f2898859411bb3ec2e6dd9e27494ac988c8af8fb2327b87d96b222b393b3dc15eaca1edd87d9aa9794e15a77ace1f6aa82d56732c46d1f21c7486582dc87a3e4d865afe14e2aa65ace2ce46c978e93ec9711f17f6ec12aaab2e1d2bc89787d92a3a549068aaa2aa4684496a1d278ace5287d897a1e3a43a59311159c43d6b5cc1f6a48a4b2e5fc1129d96b0f75ed550abb068f8b592f5cc25c344fb15664422277a322365655f0d53c44450f2e6b3966bb844ca496a09946c44c2e56b03796b59c95355191413a4f912f0b523214eaaa2225e658464b72545047d9d27582dc26c8d2d45cc5b9520e955c5cc74aea2aa5ccb71532ce8d8b9a5e528979730a746c5b8e95ac16a24429c358872a5550b390e10eb9a1e888ab9832d611ac885ad2f11116673ae611a7d85d5572d62eab2a82157294f12b531)
(k 9 16 0x13212eaca8616627e14346421d732cc5648d39c2cc4696a10e3dd55444528a19110e74fc2be39d11282598a50aaa224396e27e15625ea08b29f643d310a512f43c5bc16a98a1e5585ac689563162dc4396a15629c5a94aaaa222820438b9a5e5592ebb83c4ab2be504aa85bae65984b84bd5512f43c17743c713a4b50b9952468aaa8252a16658f90972365bc282b7aaa21660caface2be23273aae05ed673bd195ac12e43c8d08d39c43c524e72d4a197339c9d8b996e5ad19073aae2b277863c55d2f6c5735541deac9572ce57c57d6b2e67894110f11f286302e08afa925a85a87d91ac883448d05b99655cb512e3ed551555042ccf1295931963ed1f1f64d8e321e5a8d785a9a255d55155504788344bb0568d12dcfb1410ab344ef11f0fb4ec9b0e93448bace2b27d85ccfb2dc555411592ce879961f6b390e2aeaa9590872dc16a8c94163c2d50b38c9709b16b2ce7d87485aace3c48799617277855850cab25c438af976719122ce46c525571735ac504525193221c6b39732545ac7d9414bc65c8795f0c1ace50d912aaac966bb8b98af16615f59c25cb3a325b9f211a2cc50c3ed672922d60e95255f5ccb514339c25450d590c196b21d67464a0a7e6a844cb51322be464738b58952cc2d42345cd411e21d25a94a1554ecb595f2cd9335429457c295670b5abe2be6aae65a8b9a8212aaa8e742c354878879d22cc5d42d4e93ac9f96e1d22cc3a4b73e4d7)))
(br 70
(br 136
(k 9 15 0x1335bd310b75cc45c345432e6b2868ab2191345570a1a260bf4c4a482dcd10875ac2dcbf186b38b596744d7334c35c1225f85f8b316e6b8d19961962cc559a222e0ab674c99a217eb584b8d10b35ad8534d6708f16617e16e2d4b368d4957c1675dd3b13b5fcb78b785256f2eeddaa635ab98ac85ed592de6842fc42d85166af8449a11855658f2d5a31770c7956362152d097eb3854d670bd97ebbb2216a39cf71bf1c91855934463c1a26589b1672fc2fce35dc5dc6c5672b21a6af98f615170166b3956658224b53542acc3029c77ace4391334c2b2558599a668859861a620c359d770a90a929459c9d912d08eb2fd6b5544bc4bd6b18b2a61d66156b2fc5a8cb26630c6656b29468c9996616a2cc196b5aaac98659330ef1a6b5aeeb382cd2f17e55c59daf15557d7f0bf1966b42ee528c30c32cc5ad8559d7304cccb4bc2ee4b97e0b99652ae61a5e59899ab231633e6b96716658a921564bc3168b9732fc30d330294cb15ab38724c32fd6b16b2ee5bcb99570ad594b14c50f13b11707110e68abe2cec78afae61a22d46584d96e0d60d6b38359552fcc35dc0c35acbf8d7286ac85fb061ce899d62ee5acaf8b58498ab345674fc4ec4ec55d7714960cb99860bf13b59d552ae16760cbbab259468c59d5557c63cafae6688c19772f65cc5cd5f4cc2cee19552be1eeb98c30bb9862acc29552fd6b2cd19)
(br 106
(k 9 14 0x244591225fcb59672e67c83ed81186306309120891855912f1675ac10e8cab21e27b9320d0b22345670f150c1123455f1e2a49411b10fb089644610ac8c28c84b9e11592bec89a20e2184449e2ce85acf70aba3eb98678f944c57c4fd6511363d7f0708892d4688529e225e59417e3dd5f5fc2cd6f3ec2dd73525cd1341434bd652ae14a5243ec3ecb759c14ab9852aceabbae28644c50d1f09facabf9496cc06b5cd1313f326078b62ce8ceb02bbace232a1ad63522268c91f19d5cc44d4363cad1cd2322e6352b399e6645ac59c63db1674e6aee50414ad98b76446c53f07da3e0991e2ceace2e61af795674642945bb22c088dabe2dc2dd673ec112af91930c4c88c9a21f6345730fb3c5490ce99159c3ed4911950d5925431e30d190bbb427d9411af1af63d7f1b32761a13ed8302fd671649310e294244b73ec14a7d8c9a828f8699668d88d88dacec7abe32227668d5f059cfb57c60d1946d59030d5f09d1667da9256445c4ecb51993ecb990f1e260cc7ace5052f15f06ba2662c7dae63926c4c08568c31f615a15a698c357c664d89c95cdb90f918363d190d312278aceb5b0a0872dc13ca52b25ac2bc5a8558b596a2e65291227646c59d57345b105bb6225ec78b5861ab2112438f61732ee978c9ace17ec8aae2d6a08c216b264ac846c61b423c2ac8bbb2217e5cc5acc316ad8912248c59330bf5ac56430c8d8ef0d125e59ad62d621e97ae62d613246cb5aa6b3b0a0c32245ac9916b34426468ae667b320358b23b8d11de16a6b8e305b8d11c49707133c2dc9b038859c9d93a2d643843aee2c94a25cbf24555)
(k 9 16 0x19e2d44bc5f9432aa25e5a96e16e43c7b87255559c30d130b718633cb532c5ac7d8c2abe2ce2cc57cb39f65294116716e8c832d852d657cbb9862dc6794aaaa362d62dc950aa94a1865545ccaa99e8d84a85251b3dc55c8dace5b82dcf7226a19a22c42fc2e698b060b55cc8cace2261562a56b033cbf216b58f72265299611e29c59c87b7629d0f63d551c6282c2a1654871852ae65b838cc297342c6796a65859ccb2ec2dc2e6679965fa5e0b599e6588c96ea1832ca50c29967085ccaf96a678244fb2821191c42ce5f8b2204b52dc1a67092a08f166af9412c461459d0b0b533d5546c5d1811670b70cf59cb9aae4bc39c2cccf50c46c59d19286ac92a0f11f69791b6141621664fc7c92a5b833c952beac83ed1b615490b70858cf18697830d2f2cca9030d2f2dd4909116b345595549906b87b9660c323d2f27445c45ccf07d90f4bc0a75542cd674bd6b049564e10a930ccb08d9862ec11757caaa364bcbf21e3c4085a5e87842c55aaa8b996196678bf174a50cf17312a117186ab97e0cf5cc538e317e26261a5e5484b90f2aa1f27d8f11c4b70950cb1c6978254b730c990bf1ee0b733c33ca51c22aa55cc332c09555cb70f70a1ab267ad64c86851905f89530c67aaa8d9a2ce85cd431492be598a18b34642fc7ba3e2364fc6795711b0cb2363886790e9887d8ab8cf47c33c65a622be55d670cb0b61e2504714bc33c65a1652bae2922622823ed654bc0cf47d1b2922cd5f12f2bebf873870aca33d4314314964c5257711719130ca0a62abb662364c4bf95708babe2ae878f1232b38b9889a32a1b1e19e19e0c366cfb06996633c9fabe1867886f46a4b98d66785f8cf29432d8543d67069ae61860a74bc8999619eaba1e17333c658c350531089ae62eeb3a32167465435acad)))
(br 86
(k 9 16 0x2ee5c42fc6891321e2ee294989f65cd650999ce5cd530cf57c22e2fd5f22238a4448593343c64c5b89f8b7714fb59c2d62c4a71ce0b596e699862f222654c2dd4339c8788591111143d676445acfb08f99e4fd5f19455c4bc44d5711354d31113068b22b295750c14e39c578b597e15244c5f977444a990b59ccf1672263a58f13119e2fcb75ccd31432e627e2dd670cd93f59d6b3ec13f71433c42d3f5ac33cb70cf048b0a224d51173626a5654456709330a346c7868ccf2dd1f1b11aa1743543545d68c74a92af8b38354930c2ace889661d215617e4bace2ce63cb318f0cb2dd1f5dc2cc32c978b5aae08342cc585fad688843b1eb38b5af21968f99e10231e25eb38ba1c22a440b2a071384408b5b1eb2a628796a1ce2942cc1c4b71a66a8b38a51730af59c2cd6b44cc316b2266580e29794a3063660fb47cb70cb63d5f0c307d94a8f9675cc45c52aa6171372b3ad60e2a49aac28748b305f8b3196166b58d335461ace17e166688d306aaea65885aae8f873a86bb83765ad6516e5e41c47494a2d6295531732d632c59d9b55cc315739d313c419360d8517955c1b9614d515f30c64cab99eba8c186782e8d56142dd735d42545f94a3a55309faeab2833c65a3631617746d91067a364bd735940b5152438c8965244cf1ce12a2e6679c223e61862c438bf0ba5b825d7510652996ab83165f99e30d6b4c5410b2843abeba91318f2beb3821d750d52fc2ea4a8df9ee2fd6508fafeaf830c5fa221662dd8f59c1a61de1de599aa0c31a66a97eb3ad6bb86a5432ee286b79912e631eba8438bf55c3dc8997557c166c9ad631e2ee8889d96e1772cc66c9db1ea18c788b956c9862d770c599d665655ac27662d6519b5ad5759c17531ee296755d7933c3ec2dd6b07091166c2dd771775ac21c7d82d5811a6b58bf355674fd19)
(br 140
(k 8 13 0x1862d6384cb1f2ba86b8ab9a61f28d869a221772b27091132c5d1491ee16eb38ba99d068a8673ab2444997742be22eac8990b9abe1d6aa96e2ce2be618b39f28daea0bbacef28599a322eaaa22d68ac855cb717f44439d432e675855ceb222af88889559c30cd08619d6b583856b2be222b3a7e09559c2dc46cbf55cf971463cac85fabe0b392a26cc30952bc266ac9962dc55c4cc30d6b11755c8916e4ec21c5589759cbf5dc5ac184a0aea2ae16b1a36845baeaaa97e156aa98530cbb89516e63d670af96730c332aaad68985a860c8930c4c85dcc28c2998aa9a2ac96604aae6af82d66897e2556706116a265594fc2cc44cc78ba96eaf8b9ad615e2dc1bcd759c2bebf96b09317b16ab58b759cbf3e4d5)
(br 170
(k 9 15 0x1865cd2f2d6292ac816e1569795230c5e4e89a10879962a5b93842b2a4932ee8dc830ccb2a44bc664d08ddab2659c2d6854897865b2e26c4bd7342c0bf2a43bc2fd571c4cb13217e8d855cbf2dcc30449961c4689c252aea0ac99670830832cb725e5482ee7d8ab32c564d33845d0c302ea1e21c2fc2ae878e2618ab08b92e8599609130d1b0fb18608130cbf2dca51dd10e087a1630ca54bc996745cc2e6979771a62adbb32e8b8ca84494a264b510f32e5cd6b32c2e66596e15616eb989b2ec2a4bf032d7717b2ded1b5a17e528bd97705497e328896542b2ca85f9132956b1751955dc9b1495ccc302eeb3b42565ad1596542ac6194a68a2232a16a0711225a88784896a6594a859d205a9413a5c90b50cb2dc44cc3156488978e92b212ee481a287ad60e25f8b395325c25c70a5e2d6bfb320e929237e342b393b2fc711c23ec5592216a2ac61843c66567294ac93b2fc896141c22d6cc9120bf5acd119919957c57cb5967684ac98f614344a083a5412b230b265983a5411a10d113b21e44973384e0bc21413a4504d17242ac344b50b38e25f81c4bf2dc915dcd5)
(k 8 15 0x5bae60b7355670449aa5d44c91130c998889a216b1855ccafaea3a41866995f44443c43cb710f444344619a639d911945ac5acc318535459c5acb746ca99752861312dd5715316ec7855dcd4446a47c96716e2bd6b34d7311139c564bc94906a57525e372c2ace32a54d4914956459c445315adc90bf2ae14a658658bf0cb4c51114926432ce91853546143c3843ecd53065c4345531435659108d86aafe7d897b46097166d1a220b8b9ad19d22226043466a87d8b11d2255c5525730ba8d346c352ba9961f2748244126489a62fec093b614302c2b526a8bb97335227e688b344567052a363a40b76cc75dbf6143ec498b731ee69aa1cd3545b86ab0ad1a3eaf96a11b1770c1b0ac9abe19357c57c708a9986153332dc9aac2aea8f8528b71731ae3a45f8b998632d3155d41))))))
(br 206
(br 70
(br 170
(br 187
(k 8 15 0xef09114e6595e2fcc98cf16e69ad61936851b2224e4356d081a28897ed8b5a17e2226554916b0bb3545b9110d52ae376b597ed8b3e0389860e24449c9965285f89116b45c2dc26c913ecd511b2221ce2fcd507129c9c9a27b82246899638c244ed8599863b6b58c7a2e5588594e1bb1125ccc30cb354fb0d109130c8b8a72fd2f0b38b71ce688e319334c444538ad9862228b97e0b71a28d8993ed9116b1aa3445ac990991aa7d8166b598618a354fb0cb45c4c8f622222e3eccb0fb2dc688488d1264a709d18a1aa4c8d134c68c59d174e559)
(k 9 17 0xc785fd2f0619a232c5d8d359c30cbf2245acb3ab221e34c2feac97eb78664e8ad66b4ca8e8ab266c6c58f5cc244cc8619a638d0b1390c346c88825ec584bd853559933e30a21e85b2625e444858b71aa6158f5ac42c32c5f88895244ade0c344c57cb5ace0b75acbf216bd80e2618e1216658b5a2214e1c46196e0bf1c432c7d0792cc2fc7d8c3224d505b8f20f29c830d851c45ad11315736e432c85842ccb4cc56c27246ca518ac2a2e11717e528979666a8b78d88acb261aacaae622e6557b30c2ce3142acb3384698c29112f6618618d32dc19964cad9962ccd50ccb161aa33261b0a1aabd97eb58708d30a516e6a8b38718b985cd99614cb4bd0f02dd5f2cc5ccc2a1e1de614d330c24c14a6a96e0a53552f17f16b614af8979d656cc3061ab68b97ed183448bab244c6147455317f57c1866fd7f6844bd9521630a64d8f59cab166314618d52162dc738d317e122acade12f2a6362af99b199564c3059a5e16632d0b336998e49a2b9b9e2c8b386658b5ac232598bf0d5286679315bc1c667af6332b98b58acb3233eaf8ccaf61a6b7b0a2262fcc28c28d0b1633d670eb2fe55c978979112fca1ade2b26bc6accc8a99951954bcc79ad6c46c5116144448da62b9b9e075ade5ecb5a222f69c8528c30bf5ed1b067ae62e65bd8517330a3dd6b07597e33c7baf65b830d6f04bd732d6166b3b321225ad6f6142bc5985997e679aadc8de0cc97e122665592f6236332bfb0aaf8ca8898d551c858ccabe63c2fea38c9abe67cc7999565731110f735454cbf1115656f26c2365ccd50d554c3a2bf86aae6618af97333c859470d163d1f))
(br 172
(k 8 13 0x6198a26673856ce73545ccfb04893931430a5f94a1735ac56cb3a663327d9aaaf855ca50658bf18652a220cf17e306598b5aeeb38b996b1f6ad9aa8782fd5b0bba866888b8e3046d5b5dcd10bf5fd5f05dcada66739a315b32a69ae62b627250cbf9737445bdbb15b2ee5ccb33ed911391962dc2dd731660cf1562dc990992ccd114a2dd7314a2bc294c31732cc2cc3b93216668859b461f6bb8a19366a9e21a35fc2eebf911236c18bb8cdace3465dd7f1d137226d7364c5ccb994e6596b33c2ccc346c3142ee528f288807d295831e4d511134414ea191109b3066a932e485dcc1b465acb38b5ae6ab85b8cb0ab9a230655c99354f10529960c3315110889664c832c9933c1e4164d114a5b9221962fc45cb708916b2951107d183654d51950e12225998a22250c6a8d196b55c9960519)
(br 194
(k 8 11 0x18144c8f8a38ddaee66cc1ab65bcb58889ad11b16b56c2fd1f60c18146d1f2d67b83ed1b22e32c88b02bf96b44c34660d4933297abe2f626634cb38b3ad622616eb39f6b98b58709b15acd5196b391318f2a65dcb78b9ad697a1e17e226b5869869ad6b3844cb39f61f62e6cc97e45d1b02b599362b39734bd5f6e40a530d6710b57c2dd730d99aa60cad866c66da13556731ebf8196355676e46e5731735dd6b05bab69c9e21771996e56719616b0bf2eeb38afa2663cd55fc3445fcfb2d62bebd9770cf16eb987c8c31a15fcc799b59d1b0d12e61ee1663dcd117eaf8344f75ac2fc598b713b30d6744519)
(k 9 16 0xbd888b060a56c4ccae63062b65f9312dc4c4a1b1e1c242c60c5cd5b1b15fcb39861a913f6c5b315b2dc7859917f2864bcadb2235ad6b9ac1b626648c857db1332c8a22322c79a213160cad8ccb16306c785b98f5fd1773c14943c5fd5f088b5ab998f6c41a216e7d8ab92f43c444306b394aafb6225e50c57c59c88ae66187d9a22be8bb32f084e4ab8afa5e50cb9b627887d8b3973665191112b62ce3442fd5b6c42325b96731eca8c795b3263a263d6745c2b65b9673ed915dc6a42ce8c90f0cf3c5953321aa16ecab220c30b76651b18315f306bf9aa7da3e0fb1a66ed6710f3321b71bb34de159d735ac2e646457c8c90f32c7114307130c7d9aa1e26548b846cc32fc354fb2b43c445c7d97e9c88b85ccad9862b68b95a1311e4fb0913542be8b90f0538f20d55dcf717e7d94a2722b455cbf25e5496e1732166786a8b71ce7d8a497b322322bb86aae661b661733ec5cc2b4b9ace78832c32d770bf19667ace44c22e5fab68782dd673268cad6dc8525772b65ac0b755c55d0f30c68cc18899a6b5ae622e73844cc1ab67d85cc46d833ecad83e4fb44c8b96b57c56c2ce4c8ad9f66542265dcb39a6b5ae639c306ab8655575ccad865ace1a359d1115b0bbab6b98bbaceb5a1e12f23626d492ce56cbb89c8b71aa8f8ada2e5ad5f7841313262dd732ce14aaf98615b57d1711f2b62b6bb85b8a559cfb6441863549312f12f15a989a12dc226cd8678b72b619ebb8b3a16b9ad60b733c4bc3898625e3dc47d67354a53c40c19733ed1b1175fd5f0bf98644d570d1a26b585cc29d432225aca53dc2b43548b8c306ab2a5694a186355a1052b22684b70c33422f645d774441f2d19775ad6746581))))
(br 86
(br 140
(k 7 11 0x11f16b6e468cc78abb36c7ace1a2594ca9665ad751956045ac594528af98f14a8f85ed1f33d670b294a2ca6789b44d930b594354cc087b8bf57c2d66aace9f8294870a1b2a1756f56504ed576bcb394a23ec999e0baaa6678e74fd7919b0cf0a71a2438b701e565444529861561de618af0499f65b83c99e34cd559c1672dcb5aea2ca8885b96b5fcab865af25f832cb716744433c2dcc346c2ce6057317eb58a191b2d62fc2ce8d96b30dbf3dd77)
(k 9 14 0x2b635417433c34cc326464ca508b13223e5dcb29f66aae62e626cbb9ce17e2cc33cc2a2652414a0b32dc529aa7d8cf47d5f1792b623e3685accf1570e22ccc32940fc2dc59aee1bc28e7da3e6a85dcbf0d519e898679814c4bc865a9247c5d43c1672dcd514e2ee8b8b3852ab65cc21c8130c1aa7d8ad9931675dc98a1eb58af91721ccf6550f1860889868794a2b659cfb05d39c45c618af8afad6698e7032d1759c61a1e16b56c8f8b5ace7d9aac282056532a1f62fc6794a2d61667d83eca5185067ace5cdb15ac711672d6c79aa18673aea2e645c43ccf1cebcb722ee59cb2839d5705b9cead9670fb0c51b5652045e473873a2e0d3595111171ce5b8ba2ea59c57c59d0f30c7d9aa22e17343cad9861867d88787d9aa21e6187dabe2a94a1772fc42d5b0b391117933cc794716e69ae617756c0ded9ace594fb0adae62b6b285baf209933c3784bca531e2b66a885a2232d7759c2b6678979c230d3143c3d0fb10b16743c56cfb2bed1843c42d3f59c30d311bc13145c618d13726646f59421e6042dcfb59c34c7da861ce1667dab6088ab6cc88b8db9f6b387391711743c43c21cb73ede1595771459106188159cad85dcad9322f298aae10210b265775ac5ac858b70e45d41a6abb0228842c9313130c13273b1e1862656b1312dc1bc8f8dcaee28aca06596e34d0b0c539c5d0b99672b612f59c43caba62bb82ceabb7211637a262ae4d9865284d87da3e191594af9734fc1f6c08598ab97e528b39912dc3458f5dc0bf2dca512614ac0ab61675dc5cc5cd776056b0bf0a53626e5b30fb15b57cb71b92eeb58b593f63d7515f16b16e26c2cc74aeead8294c7abe15b3ecb72a68f8ad868abea482f6af95331e66c6f1811b95ad7759d85354f1))
(br 140
(k 9 14 0xd0aae186528bc88baae2e8438f717eb5855ce763ca99772d62e6ac87b96ea18c3264684a983ac5fb46b582ead1ad654ca51755dc2d68995917e5e55704b96e15730ca52ee8b821d750ef16b2ea43aee709960b59676141e579185326ba94a0a5614342b39852cc750875dc2be7d8bb9a25ac5dcc30b39595dc3dcc32cce10c517934c57cba8abaf2618629790a51a6c28bcaeab59f28d87393317317354cc32d61662cec0b420aa9672d6618e72cc30c9b64c1ce68a7e2ce44c54c619a332c30c9b0c32dc32cbb0c32fc564cc9a25286884cd730cdaeab385f97f2e645d8111b0d1565556b42dc5542fd592ce6194abba22052897344478990bb22422e44936ba83bc9d8bb0b335d670999566586584ccb359cb706b8d08d196b604b359c685550d0b5e66469983614c31e422425c1e4b303cb463085987797f68c8930c1aeb593207790e5dc61344326614bb8f660d3356413e618d107932c2949b16b13339c57c57d672d6618b5a8e59a2630a30a332185750af9f645cb5b0218130c99ab24489d8ccad6236af8276a4aee342b38bb9a357c60ca995f5d468c7c8aaaeeb59862ce342aaa2e17f614ba8b3aee565331e45bcba8184732f66458316b30acc85657755cd12fcd5)
(br 170
(k 9 16 0x34c4c4b718539c5d4e11743842e89910b1ce3858568438439c8b8e117559017e408d330c34d0b68c738c28890b73ec991730b996e7d9c219642c314e706f30c5f89b4cc2eeac856d752ded081728d8ba385851754c426c98b328b86585653913939c990d317e1a6738ab444342889c268b5a10207b2ac628d144432c174d342c2225593226267c878d35dcb797b2e688840a721731a2888a21a22249930c0d3174a91022e64c97717e0d3444ab9a2738618b984091f16b5dd672b265834c619122b2688acae68885cd932f69c84bd6b0c9ab2b996e70b2a099a162164ccb595621e2162ad850ab5dd171f66582dd172fc4bc8f86585c8910711e4b72765f859cbf0711e4890a71965589c89d8bf4445b9360ba92f32c2dc5dccb55c710892645cc4da22879861961774bc32cb743c5dcab3842228788895621e6189c861a224bcbf344a51530d157cbd8cc8fb5ccb380fa6596e22661830c9b09b32cab185157344970910d189b372ccb0a30a749f60d122e5ac4f122372cc97e528655731572fc1bc558e71a12fd33073a664c86558516f28ed09f61ce68c684bf2b26885f8d31996e4186ab84c9a6d0ad6598e08d189b0d35d5a116b0bf5d5b932213218626c7b1d22455916b1476b59956c43c2ae448d330c32cb3a2e0d319155cc32fc30c5989b0b734c224bf1d2644fb191342724ac9a21962bc5b86196b2fc915dcd5)
(k 8 14 0x16b2b6bbacea99573165ac2fd5b43c7395f16731e56ced864cadb927756b16b68ccaae62be59ce13ec4bce71f632c8daea2e69c98614a63c4cc43cc3184d508dab621e2956745c5cc17ecc8d357c59c97864d672b66a86a9d25d50f5ac5bcad96b655850c322e56c45c2dd7334c45ce70659c22e65b9110b313356cc28598c35ccd543d592f20bbad616e444c30c35e4d303559b0b9a8e8f8b9aeead9f60758f95cd992b66a42d60fb3551f14acc85ad9956d850fb52406aa263789b0e10b70b751cd547cfb22ec0abe2e65ac1aa8991f57c0d55ad8556c39d571532be17eb593119956c54d493521c2bcaea87b9a1732b6204c31770f273856d731ce5484c4adae611e32cd13842e69985cc4d9867d8d117e528878c31732b67d9aa0444c31312dd7334c5ccad85cd5b2dc5cd673ec73b022ee50c3556707095b43c56cbb9ce9982e6619a6d18c0b2aac84c817595384528e75e591)))))
(br 214
(br 86
(br 178
(k 8 13 0x2c430d771ce4fc21c8c99e42c50c5aace56c8babe15f47cbb9f62fe4bd0f06aafe2ee979433c417f59cd52868c898a82498c98b392f5dc2eeb9919177645950c890f1674657745c22ec8a7e21e3c531167262a0b1e0cf1414fd1f0b9a3e34c588af99111b465773168c95f2824e49799e2829face0fb5cc2ce678bb9ee8ca8623257c3ec60d1f25457d670c32fc6ec599751a959db910f2c45ccc19772fec8ab61415cc4bd0f3229896e3222ee64cadace3169882febb8c1a1ead85ba86738a190f66c654e68628d5b2ac8ae61831664d8cc9670896057746511)
(k 9 17 0xbb85b8cda8e63c2263ed933068d84b9d216e32c51cc35fd8519362d1f068cb35d433d131770689aa5b85d4b714764cb31a323667a3eb98a186a95f1431aa7892627e31664cb99e2216c896e1a316e97a8244465432a67842ccf30c6ccaf9f6c988c8f10d19aa2accb25e50c9c99e1a6232d196e5a8d88795193225cd110f12dcc31b33ed771190f1183464b51773ecafa7e1863c5316045dc2ee63cb51e231e32667a82da8b884cc42da364d5f0cf4fda9078a5e5dccd98f4c5750af977276bf8e91914e4a08bba5e1f611f4e474837a5ea088d8a0a5eb98bf91b57cb70af99134c2eadca1e1a632d410d51622ac859e227267b1e37264cd8822edcb1e322c18618cb316bba1e88b0ab384fcc9a325c4bb8c782dd413529f9712eeb9864d7531e322bbace0caace31ea1aee0b75cd3f604504605734c43164c4a08e95cc4c46044bd5f2e625e87b660d53c58f28231e505b910f445671930e950434c2dc0ba65b62a090f1e2baa3ec2aa6332199734b70d31b93ec878dc96a3362ccf151c1aa8c8d395f16a34ee69d7043933465531536e4ca96ed48272ca8d18a25b8dd89b0bf27660da317739d1117f0e968d4705aa8e2dc34c34cb75cc444bf04c84495e8894716e2ce57c5fa3616ebaa321bb444c997f2ea7385b9e2618af83549c91b2cc65a8e38460cbb94711f3064eca39770873a47b047d5f30c5d5472ee232709664c4b714739cfb6041735dcc19e239c5dcfb0e91915fd0f0d4a36372ba97f57c60c9c8afa3607dabed88b30fb605750b518616a644dc96e74a8e17759c22edc92216a749830b52e630cd31911915dc5ed833361664cd7339d116155b))
(br 170
(k 9 15 0x2e66144bd770bba5ec9868cc35fc47c5b9773aa5cd1b11717739c10e1528b8691325b821c45d5917468c811412ee5b9c22ee0ab3855928e177564464872645c44396e6199616e196dc8dc9862160d1684ac986d1885aee3461a2d08b9b725dce14bc2825b8cb9a119332ea095915b6e456da330c30c614b745d1b5d432c32d0f1f6448f63441123d9362ea5f8a185b85f912ba9a62445fc5d45d4d325e5fc9703ed751e44491b1ec48b0a2fe2feac82663dab2ba8acb321752d5470664d0aea3c8bf1225bab62fe1734bccc97f2362789988f8c7b72cc9a35d434261899ab22ea4a8a3a2650c2647da363d82be7daea50cd32ccd50bf16732c1362ea37aa65fc196688bf276bb85f8d10d1384614c359c97097ace0bf6855f1935dc5dd8f2cc2fc5d425c8facec28618b35dcb70b72ee0b32dcbf0d317f26cbb8d15655b4e416a2dc7118a748ad8ad8339863846a8995dc2164bc51c6ecc9aeec88b38a3aded084d8bf2e6b896a2ee4bc7344bd730a765d7117b326c8986d1850d770ac97122476c186ad912d08970d317e98aea8b8bf84d9ab1ab34439ed597e6ed771770c34c57317709b5c42164bd710c56e57364c5fcc98d11312fecb8dc9bd6ed7b19319356d6f65511)
(k 9 15 0x1d24bc8d8a39aa2fe30a5cc8d8bb8bfb4665aea8c89c8619732eeba85b8186385415d51b614193614b337e1855d5a33551f08898a062a1e888b71aac88bb8d485f97745d5f1431170bfb4661a2211f6fdc546418a68d115cd810c7a32232af9b95d430c5fc97aeed09aa3a41d2c992f2fec78266d096a177684c7a32ba82fe8c9aa1913552f0fb3a416aaf8c7ae631e31e5ab72ba96e3069cb0a25e1961936e45d52f2dc0de4ba720cb42ce96154159c4642fc8f85d497ace87830ca3aea5b8e947c9ca822ce8983426a8cb16ebaa32c28c08e750c3a450d770e4aea6553f1d6b993154c3222fed09aa16a6446457f28e7483ed914e417e888bf9ce57c16e888a3b26b9864c9c9ce57c4451930c176888cb2be2fe46cbf45c16e7151b2861aa2fc2fcb730a9c83554716e749f6c082dd8507d8c087db32e28354fb51c878f21c234c1e50f445cd0604dcabe5b860da9444604c2a8e1361f6bb8c5684b50d19aa26660cd196e11760c45db91a968d110e6a3e68c3465bbaeaf8878b75dc314c2b428caeaad82eead8a19a2888d525e1c15ed3930a0d150d7f19310b34c4cd771c10e73155b12f1a6c2ae635226668d911175fc46c6a8e96141d2d1ae6af8b39770e16441aab3b0a195444baab6878c88bba361861ae314cb1a322ea1aea07098ad184cd5b17b5dcc0b225d51118517530c4c8d11754ccd546559)))
(k 9 17 0xb39b95d42d659c8716b6ed6509d2cec2834cb10bf971654d49750b398f5c4dc96b1b956d8535456cb3859d6b59456c529315d4c33c4262b29572b673838a336529862dc5dcd50d30c34bcbaa16b385b967177355430b7a26226ab8589532f2a19ce306306738baa8e14739d7717728e39ce2af2ad85e46156760c2dc4bda35c4a38295675dcfb6440cf38c1c6bab16ab8abade5ac7143558f2dc9c84394a6ecc998f6142957919b2f2ab84c49d13121c66c4394a336dd867af219e32d8f5d425e294cf0cf097294cb42c4fc598cf5ad670b58b162c4c44fd0b0d49792eadc96b16267865aeeb3aca3065941961b9355851852fd535d462c33c33230c858cf34cb11d22fd7955c043a16658c30bf33c54cd55d462c618cf4e4186988bd95333d5759d1f5041b956cbf92f5dc306ad86e55b44d6b0c796b14aa0863d2f1171c242c6181e4d533d6b6e5671b91b915331e19e32adcad6b3aae3a57915712f12f2945fd8f2aeb38748a39c55e488ab6c8856c618d51672b6a98adad678819630d3119e56cc88adb72525c51673223165ac5ad674c451c644b756c54d4965436230a8f8b5ace389aa0cb362b38aba92372ad991294795d459cc1860d674c4c58c7afe5241022c4f105bb060c359d6b2fe3cb5216726256cf10d4ace186a498f1e44c5415d42fc2d663c30d831e5575e419e316588c596b5dc8fa82ccaca8780cf715572fc38a38ad89b92f2ad8bf95b5dc50c6e55b0a5326bc89f8528b756c67b8a2923226e4c98dcb2abcb66a9832c67af255d8f5d41776cca537230633dc514114ac78678c78c998f6e55317b504295771b3336504644a0b1e11363db93557511b11b336504618a08d183cb1ec89aa31ebbaeacaace05d05b9ee59d7766417745d992823c856d1165438a678e28f2bc8ad862cc9af22f2ad9676e45e5410c98cf2dda91af63d7559519)))))))
(br 106
(br 174
(br 170
(br 103
(k 8 15 0xc585bae60b76151315b15b34d210c6ad6674b484a834d6b3847b8f31b1504166b58b773c8f91a21599615670f72d60d3234778f759d970708b55ac508b7334122698508234b505d284cb0c696a6b9ee1ee46cab99a448878ab1ce15e1e6b396a16a11a659ee6885186999f2ceb586348b39c6685ac50b460de5a86c4b5634428499115dc254484b92dc684bb91b16e669ee5f8518bdaae12134c51890aae499470d30b39a6bb95f2ae5b82e4d30369a648a220b38fa8895e32e51c17ec6abe16abb862d5f2e651d1346ce3)
(br 173
(k 8 12 0x1691676146144e59533a3626485b8ceb56bf85b8e946c6ece08748d367417eceb5a0af7059519d0d30e32bd670b53a417ec58af655b144417e579c62dc73a7217ece9ce30c2fd110e32dc30d9d34c19a69aae46da15dc6145dd951774442221a671aee33ec2b4266465d1b54c19d336d89950e71d26b466ccd6657f2da0fab0a654e91a1335772f6a38bf857a1e087912658b33343465f86ad6732e66d8510f5fcb985ccbfb3a089335950bf1ab1cf62c674d2aeef4995615b13a42dc62c16ec5b62749f613a1a11bf6ad852fe62d210bf75c6c417ed0a42668618bf59c5cc684bf33234d9f3bd6b)
(br 89
(k 8 14 0x1a263c5fad61cf57c799710f355c65c688bf242b785f8d11e6b5b162764446c4bfabe2fe57cbda8e2bed08ccabe3cc6987995eb38d5999342274ef17e48413a6fd990b384c97e368fb02fcaf7a4b56c4e95ac08d0b534ce11c63cc1e43682e96a74874a26d8b1ec28236ca8b99e6b396b17f1975accd226b482365fce31bb3cc15edd9c26685ad8d33a6542143c9bb5ac2fce31ce2fdbb4ec6d04a9a62bc2551b335b116b274634635c932a6754909db6211b1b46689d6744ed396b455c362c59735fd713a45cc62cbd9ab0af2d46849d44415ec79ad08895ec69a14e4bf8e18fb2e62fd6b0b58b513a8882bd6b6ec0f288b3a5a45b8c593b16e9c9a616e126578579e615677a36b38648d0b1631634d571570c90cd2fce90ef34d6b1572d65c57b48577)
(k 9 15 0x558669a63ec1e48d90f38c34cbf9572fc17e13e0da5a9a613e8db62274e90699af78462da11a146c38c186a497e46dbb18b5fc1a632c5fa223a423e3a4b50b52ac51a3623666b621a12fc1fc5f996b585585596e3625f88f85b99617671b4211a274274cb10a69a727b83cd6727654c1b159d1b57c46c67d395ec3627b9b35fc332bfa8e1d75cc1b1674f32feb3b1e0b715e718368859a62bc38d1b0b727455c8d8b9871a36bfae27488d9a11116c444432d1b54c6ac32d533169c97f17f51c38c77a767b82dd390d355c62d7f4842fc799a11730e319642d11316d882bed89c647c2acef46c2dc635ad1c1614222c6b6212162da117363d390c931ebfacebb92e1c61a138c8dace0e344cd31332ce5a8899732bc324508d097f09b4cc26caf2d4f71772e633abd8c5b3e2ee67cb517363c0ef46d7731e15e79ace1925dc51cbb96a11b5dd675fc3dcbf25c0f31c6c787787195ebbace1c612a6485fcb51764d8d10e319263cb93dc2d4899672365acd311b2fc6d1131460c916ab686596a5dd7f13b2ec62cb76bcf716713e8d88d89d96d16d5dcf72fc2fc5fce36642ee658e30f72d61b4bf34c2fcbf85a9ee7d87b9c2448bb877ad618f18f5ada32ee7b8f333569))))
(br 173
(k 9 15 0x5ac43844c74ad64e846c5fc9c85f91f664b760cbb835ee2997272c1b4207791f664d088fa36c1a8e17e4fcb7874afe18e18e5f81d24e93eb7a261a12759f5ada511b1d25acc90e31493a42843bd9d18a27e3bce95ac2cc778778c1a92458749862d5110898c527c5acd397f2dcbb9f6d898133217e858cc8bfb2a2eece96e6a4284274ccb06334ef1a91d2315530e90e96043bc4857f6a56b0b73ec1492dd7733613f2dd832a671992b982dc16ac18c193f7342cc6485f96e2857744573063afe16eb9b4a7385b45b5830599debbb42674d481d268539694d4b0a2722eec298b09cb62c185b4c2b4a336d08c2b52b58dd96b1cd675811a50f95ad7f2bc1d2578a119b39a19257b3a5b45b4bfb4a34ac28bf85fce95ac5fd856a42425dda50275cd67583685bd1113163ea17e55c66b9abb8e6afe1bb5ac302b5b9a1bb30650aae15e734734b10e92fd110ddada5ac66992058a22e6afecd8346b59c5192fa86b4c1a2219f306778cf0bf13e7c8fb5adcd5cc65cbb8e93160faab99d0b72d615e5082fc5bb064685f99a488334b75fc5ac3a57730a2ae30ab5b0617e60c2dd6b5fc192c196b38a2d6a3b3a4eb4acc8734b3b4217724c1ce43992ab8bb98316d32c5dd57302a38bb95715762c55d732dc11664845b9a15a5a8b3b0a5cd110b391e3ec3162bca11811a56145696a324e91a118a62c579deb59a6878bf9a70d32fe69c62c2bc33258b16bf8bf98ac196e382d08c28af1991f6bf8c19a6a38c199231634e6bcbf8bf60c44c1f4c2962578c296a0c19463065fb460e74ccc59621222c4af073b0a428cd6642fc614e733a9f8b68b6b0216634eb6b1615e216c5b0a19ace9a6888334e11a60f935d830d1b325f8fb06298368c63860d8b382588578d3334ef5ac54c0b14fc5f97f38c27cef60c898dd9852163256746d69)
(br 164
(k 9 16 0xbf8b38c1aae5fc1ce9f89f8c585bb5e2cce760c16e468b68668c3734d302458539cca94215a166738d8b0a5aaee888c2ab206c4f346c46d99302c18ab8ef0e35fc9faee0d8a22bb9121ce1de5fc9f9575dcb332573073aee68434ce30bf1a67c85ecf76ccd199b1816acccaee3e57f0e31815fcc90c5b424fdc50b517738c7c86357738a6157f6c45fcbd8bfb16d38738c59a616e5657f0e32fe648bfb4ace87c9991661663e57f27e614e90b31ee30a678b3a7e2ce18a1263dd6d62c3dc5f8b55ec5ed850e317e336c2b06d08ce8c0a7e2e6c285a8b3352bfab216707dae6d5b1a1f6c587daf60f95ccb50f909d2fc62c674f938d830b50f769d852dc18338c38d814fcc946c6741a31e4694b572466d995fc60cb9874966d88bd98b0e32f6b3b4231a60c6c416ed8b1ab98b9b0a9f8b398b0bf5bc16e5a96d0cd694ccae616abd848999362c299e2fe2fe748b98bf85ab06c58c296d33a7497e2feb385f8c917f2d47499617e1bc6685f9ee0de698af38d774455f)
(br 143
(k 8 17 0xb384bb0a11a1ee6148d8f313f335cd1a769459b1e0893a4b71bc2345b98618530c5b942b987482e67b96d16d55d770f761467abe5f83565b85b8d8b0a4babe4fc7982b28d8d89850cb2b2bfaeeaf93f3dcb50b38344f75fd770ce9d946c2d5570b75fc2365d8ab0bf9862fce91de448abada0579e65585fcf71533a4bb0b39e62a674a369f85dcb39e659ae664851c5ccc585fa1632d773a45dd7f43c60c19d3a4c781368d8e957c3dcaf3165baee4fd7316727e1ee4e577342b6851c59d39704d4863d670ab60cef05a8d88c1abe4ba367bb0a31a59cc185ed47306095754d4b422f6b3b0a15e15e1b48da7eb98192bb9a159c33d8562cf350460cbf80ab3dcc1ae662d5f15f0b73dd7f0b9a36b3aee30659cb31734fcfb)
(br 179
(k 9 15 0x216678bb93f0a133d8b30a16619e5095e31416e27ed88ef62d77065aee5784fdd93145ddaf674c91b1185704615811856a4b50ab16e5dc5ac5dc8bafe4fd9b0bfaee649f619b684156778bf9c6bb81bd35d6b6746a4c53e463cc18858bb8cf5acc7ae61a17045ad9d3522da3e5990ab9c6678b59996159b28415a5ad770f96a4d08bb9cf2d6c28c796b342b696a071b365cd773250f18d3022d6634604634ad2d53f18d16abb831ab58d79427c88882ddd1284d1a7e3660b774450a22bb8bb8bf13f0cb5ddd1224f716605d96e34d7738cc96742d646c508698cd0509f61665fa3671834c2ed1b0b3334e33259d68431a9f9770bb867b42508b50b716a7c97e1f2234d1177342604c9067977332888c78c1b422eecda362eebf9c6b680bf5ada133c2dcb58c78b7342ce8378b72d4f9192d48d08d88f74443dcd99423628d97f6155f1bd18f6c4376b697b306d68bdb421ee45c66cc5b1e19962d770cc99b615835fc342578d30d36145dc32cd367415ece8674b315a32cd338460c9d9de04ecc9675a30c316edd82fc3929d992ce8ce996bb9ee8882dcd086bcb718eaf9f633a16e718ef34c564568c513b18ece97e33a1ad57dc515f2dc3bc5f8e2abed0ada0b7376bb9971776845ec7790a31cc91ad0d79c63dd9d0e31de69b1e2bec2a36173324324ad3cd6918b17b6a4b68d4b1e39e36231e17e156bb8c36eda119e3789309d0bf60cbb8d49b163cb761433c5eda155c62cc79a119ece8324b33cc156156698c71863ec43cb698b31e614d715f2cc5f9f21de30d7727e0da2264a8de97b0950dac291221e688c2870a1ecb8ad2e62fccf5ad41)
(k 8 14 0x2dc9b034cad51caf85fd6f19d2feaf9362be589ee3065fc5fc8dabe718a396b16b57c57d692cc2fe54c60cc79eeb4835a7bad2af9121bb0c739d690a3ad254d1b2ae5ada10688bf504698e302859b46c2fd6b57c674e733c66c2fd532ae16a28cc31a52dc284af16a878ab0ce98b504bf0748a117ea09a6b5830d9b16a0d15fc5f8c68d11ab2fd9f0d717ecbad65bcfb0af2365fd690c599b46c3ec3165ab1ebf8d486a49f0bf3dda316ab5abe7c85fccfad662c54ce31ce0e30a11c68dabe142b58e733c46c34caf9d23147d827ca335cc30a30c527cc70c50af93e3797e14255ad62361ae2845fad66781ee5f8b51a631d6b10e2d6678ba0d760c7b99f19eb595773455c3dc67ad6116c7b160b51eeb596d0d8ad63e8b5b3a09f62c508fb46c5ec2ad6b5fd5f04eb3e63c2d6ceabe9987d8bf314b73e573))))))
(br 182
(br 181
(br 124
(k 9 16 0xa144c09f34cb31ae16a3722dd1b07930c294cf84f8c316a8dab634669c638b55ccbf0cf0478d49425a9a616a598c28479a6618ab1a704f84f942458ab1867b97e89abe05a96e30a4fabe0772dc5d8c75cc15f2751317334a519ae0f21864e8619220c32455f15b5cc5cc8d16a5f9f630a05a8c72255b23c0f25d8b704488d6e4d294616e224a104e91213a509866b83a46697535d7308956d732dcd708f116698cf1562e65785586e4791562bc7d31c09d2dcd30af31cb508d34428c1e43d93a61a261463ec6886955b22c344458cf13eb98b509d30cbf43c0f267c57861aea6b8b38614fb0b516e698c708f2be619d21472dc0f22249d30c284af35c35c2dc6b942142678c70a12bd7315f2cc14a2dc9115e2ac5a9a22365cc618af2fc59cc7aca89a8215f1662fc57ccf9862ec2fd8314659c2fd75072c59b32684ba8de6686695e27e664342ccb462bc1462cc9d17e166668af0892eda70c58de2ea186af93a2ea5793e3c96535d19)
(k 9 17 0x10f078b1ab383dc79089089912599e2d083c45a8fb167504ad2e6c982b4f717e3bc2fcf11935cccf19f1a134ac587795f0e91ab2d50f1f61d26945a97e1a678b02ad865cb9aee32ec9843caf91b2fc32e87829445a1e5f8d33bc35c2ea3350f3bc698668e92fd731672ea32e749f6ad8598b11750619122fd6709d03eaced082f6b3b425cccd2cc372ba84e9a51a62bc66b16ad8b3b2677a320b14642be6490f1555cc7d9770c932cc597e3ec294a3831cc92b50f18e2bd971ae3925fae617ed284e9d15555b3a47b88a1732fccf6643ec788464fb0baa322fc7b8455cc192284698fb3a55f6653f062cef5d43c443ce9078b82372664619d233c35c788d32cd5f03a49d2941eecc9227da2634a5d468415a699ab44cba9e215f1c143c9d0274a157c6985dd7332e2b50f6e46e4f10b999743c38287851dbf6a59b175372352c0abe5a8f486a4c096a4eb4a74ab62fe19b2d42d4cc9a937263ccd9eeaf8c78ccaee3360de8499a65a95adc9d2878cb8de9c16acd0a821de5ec089274ef30c5a8fb46423231ed49976e417557da97446e54134215acd9e2b3b0a2be17eaa8cb95f0879de3c4a50898f157ca095a22665c34e6aca5724cfae6c983dcdfabe2823c4cdacec28cf8554bf185504789ee2aa798ef0f15cccf0cf97e5cd3f5c45547d90f23210a638878ab2bc504aa9222b669468465852b325ed19059ccb295552746a428c2ccada262ce44c674ad2bdc905990e7242bcaf8c96846a4ad5d49f89f97e788b39770d73c459c5a9773ec2ceaf97313b18624d7716e5f8a085faaa57c789120488daaa8b38b3a825544896a2ce7899e4fcf7078b3619e8c89f8ef2ac64d733ccd1))
(br 153
(k 9 15 0x57ce30a08c91e25f8f30cb3dc2fcaf9190bf43ce359ca18718a497e1c61ee27671abe3c432c5fa8215e2fc78a323ed670d7993464af8216d5b421c632d8f175444444c7b26b3b0a4b8718ba97e332af83dcbf068abe718f117550438c38d99464464fb59c1de38c88999464694685753323320f76857573c97abe2322321a1465996bc789410c78505d3685756e567614392a48899676ad8d1556f457cd5b4ab88afb0219b2bec0aea167464cd9730718f31dec7aaa0e59d265abe2be7db322ce396332af99f38c6acf11ded0b26528ba87da263821736658f19725e6b489ae2aa9831a939e665850a39ce1f6af8ef1472be78b422eabb822c748af8f1614bb9262dc7897e464970a095f3a4ad064d0f60c60da12ee5046855f30c16e569f615a16e9d8ab12e718ef59cb31de8cb06674cd997316382bf8da34263c675533445fc3bc73b1e66d850c78b3b722b5850e32d5a116240264985077b1edc8d6baa3686741c652b420fa6490a19263cde9ad2d4d15d42b45f8ba9c615639c2ac684e70e76b5753444eca39de1196b4f30deb1e376a3b0a5782bca510a2c4468ad07190a2fc51cafa261669794339c1ce89887ace2fca19220a54bc569f616763c0cb63cddaeaa99de1de244b39e6cc817f66c6ed9d16760ccbb5a368bf91315a3bc1b49b196c786ed11286146bf8bf88a34a34abf85f97f6ec32d8f244bab321676ec3eccdafec285fd5f1923c45f85cc5d55f2d47d85b97e16a5894a196444a192e689eeb48888878cd9ce16e9c943143684694b98f167577056a1e39c2dc889d21694459d1a933217e67c5b9c635e18e879de1694445b84eb420a31b4c939d7554c0c96b59302c5a95d4d091334444439d391756859919b33e64d8557d5b)
(br 125
(br 163
(k 8 18 0x16e0f10ad6656944c3e55f07cae634e66cb4b0a1696b42ccb4b0a3e5830b919238c66d817345a8f107790e508b96142745a9f20c928c3bc87191274d156c1f25549d0a31a73220ee4f8f2285cd1a25546493a2b55b6641668faf6ba8c18b489b2944b93f1855d4bb9ee302173336c28f90b9b520c2c88b9b3216a3223695a38d5b5d4665553a407185a95ac09976b4356d6b225ec6b4c185d5a75cc274bab36226d2b0a01c6df9d2e79a764439a3365093abab3222668ab607196aad9f2226376ba8bf9eeb4a722b616e71818ec19d266d5f1ae2be3065ecd1ad27ba362ee5a52f)
(k 9 16 0xb288d8b49ee68868ab62b669cbbb0a0d356c8d9692825dc3063caca7c8594b39851432cebb8f234a594b396ab888d98514a5dc7ca921676b45cc5d4f1524294b9874abeb88af8a560434c6f4a57a42142b4a313acc85257f25e50c525750ad0bb1ee52897975167294856657713b2be5953f1912ea0bbbd236b5a14a2be42b32b48cc814a4eb3260c30c6d15f2ee68aea50d5b3246b4d289793b17513a46d5f2cc14630657c9d15a0f25a8d11b55b13b25e9f8ba81f57515a5993f17527e6449d17518115f60cafab6645932d23693f6b40fa10a36966a481164fd7f25e5989d5c4c91671674ec979f2063ab62b62c87cad2c185a456b066885a8ad1e2316ad8569a2b2868abe09d2cd4902b47913a59ae25b864c8b897aceb899b27660c6ac9f8c0a3639a326b988d8c9ae2718daaf89d859d9160c4e5650f757c4fd710adb225a5753443c41e40afb923e87793a3cb4a634bab260d11c6c99222be39ac9b02a485c567167236c185fa762ce979753e4a57140ef1eebb86adaf1ee186cdb0611f1de18625d175ed7559c2dc2dd7706158325d1706d13a344c30e7186cdab630635644cc319b3067b864c294d1332cf8c31f230667c61b0abaabe0c28d118638cd1aee0e360cb719b16960d1759c45d5b04d98b1832fca50910b51831265297e2825b9c6afa360f757c3262cd5f55446d3f08d8ef28c16e68d1b2d44b8c193ab3a5e12f59c5fc1565192f1ee2dcd111b26d7750da1))
(br 139
(br 113
(k 9 18 0xb11692aa889470b916e2fc50421cc90d72aa5245994a0d646ca50e72c44bb323e89f9852e40de4d85892e1722ac4399206b25c35d9f0fa46ca51b43246147c85546f524a512f1924d91a5d8cda3255aaa5046d0c92e27384fd712fccc8368e76140da5f9f230a1b50f0bbaaaa49460a31ce12eaf8bf0c797607d59c6f43c615411b4ad01148921c4b8b11670a1286b89720b10a19625c92e3683688da7e4d859c5f92e2225591a1432e44d95a698f20c21755a48d93f1b4cc8aaae215b4fc8d9a252455425cc917e7b82e479171324114b8aaa09fb964bd692364e46d0d10da33e1ee4b86d32446d711f42e4324879a24697613f0da5c862cb911a1b497136284d32142fc28ca18518ab4bc2ac51afe03597e2e94ad0827e739762ae698b906b2ac2851b167236174c995715550c9707b95652b1e21e614af8bfad23445295a1a62cec281b48db5ab481145d0fa14256b322aa2fd4944457caa88da825b85fd5551c910a09690ad57cd10a107bb164d9f25c457d751552bea48568c0a922924b8b48f7344b899209f86d2923e4695717141466b992cf8a18cd95f4bc5fca19ee3362827c9495d41acab72c2fe458af9ee5d45554925c57c57d552828d94a27e2fe7b87ca5e5c428c558a5166ba828c1e4cf9363789f8f72ea1e4a50a314a2fc971b45c4a095f06b8f22946d46c27e2a6978c9975166af97f72c11626c790a532422c7108b1f250b3e30a216359221772beaa94146c2fc325750c93dc97175a105fd1331664d5f0c98cdb16ba8ad59c9783e48b0f95d5572361715554363c17543ccd9462fe2b660ccdaea898bf9eea396a13f2d2cf8b4a22222222b495a13f2ac519921422cc34cb119217e0f23590f29463c5085f99256b320979575559f27eb885f85faaa34c5559b155324316bb99327eafa92033cb5684af85297eaa94146c5c4bf9832b62b6cc97b51ccd)
(k 9 15 0xd715550c899971432b4c2844cb31ae136a1851977306ad8cf97e2262aea195a3780f2a199e3061e55f15ac58d58bb50cb30cf2442841365d962166518b495a33248ab63265dcc18c5abe1a26655b27423c5dcc7a8617560cb31435fc974442b40ad50c9b09d1466b85197e9f82b63cb0642c2165695728630657d5b72cb304d8a356c136ad8bb50c9732417752468aea1a2ad94304fd7f6b4b3a8655ccbae22cec2828c294875d49f9a2d0850da10b2614a48d12dc5a432464aea688bf28464ae2d08bfa7e0b25c46896e17f2ae50cb327e56864459da15d42bc66d755243453f17b316b894ae2812e5dd5533611267a8615ab3816e4491631650c9b35d8f0cd9565fcbd8ba8d156d473c42ce336a98cdafe19a176baabe8c8b38b39868785184e95b30cbf97e232a39f2286166b38d71a123259c59d691710cd5dd55294136345551a60b10d6335433c42bcaaace2aab48b3a32c7815e4b97f2cc2ccbb9691552d25da8605d90e4b99613a2bc518cd35cc928e79827231666d7f236af8518b73161f25a51b0b75fcdd88d8cdb46156dd88d8a32febd86851b2ec2acddb16528bb8bbaea64ace5f86145055359c68d6919b5ec17e2ad5f1693258b04bad21a62ac4b95f0baaa657cbf224316c79531975dcb894a17e2ce6899eaa99618b2720d12959d5a463cc597b16718557ca55d428e336afad2bf859d410bfb3662d5f3e42eab399e8985543456954cb397f073a2232d7750cf7))
(br 160
(k 9 20 0x8d8bd8f22f654c62d6724c16738cb90978bda36718f23bc788b39d25286a5671532ce748b3a5e25e718898e346d8f071a365dc645732f6a38a997734e08f922a9878aea59c38c48a5ed083bcafb4e06bb428db7619b44cc18c6a3607917426c6593aa9bf24e478b723a660cb3ba21c63c5a11b95a5750ba9c6978e881d28dabee096764d8f08dad20e3684c8aea19b5d55f51d850b728e34a69cc7a5e3161720da3c93f46dc50d703caa68f847ce95cc236afa2611357ce30a9992798748e359d9318333e44c615673c57111912f59c2ee9c93f2d2685bb1e669cce87992f0e359d9317b18b19659c798124389c60e3685672d5c92723c4b4aea16763c39d2f0f105796a6782d436967685695d42be789668982dd3b0bf1dea9877b1e1ae38c55a8e0e344c5fabe16a38d6946cd111b1135d417e898c68dcb16376d0aeaa987498b0b738c4e4d7089aeaa9b1e5942ead085ec6f30c6846194a1765b835d9f63d670ba9ab26c31e899971668d97b51cf9)
(br 209
(k 9 19 0x56c684bb8c90931923cc9d5542fd690b712632471abe1462cc798ef0639de1e66b8f92741f24e97e8c828e519c62749d8ef43c28c7b87b95a2765f82b47b9165b93f0c915f2b464456b1e192d0aea7888783dd715dc9f95b2d21d22fe719830bb9c63067cb163065dcc9173173555710bbaaa465497a42aea48c9ae2af825e52838c7933d5521e3c44fc5d55b1390e34bd8b14a49b5a749d25ccd4a92226688a489314942ce30e910b38d7164c4ec24c52b56bf8f757c57cb78baab614a1a2b499e5259b059cd15a424c46cd156cb894960c43cb99693e5c50bf9750974fcf115f04ba1672d752fe71860cc59a757cf70cd9e255460d193cc2be10b57dcb38c87a5e16e1c6bb8bb8f71673cd551a627e5dcbfad28db4233e6b4b88d112e2aa878f107caae4ed190f75a425c3c4ad12f3265d4e310f34408b3c4d14645d45d4d15a4464f959c2fe71939033d1334466d855d4322c297127e7485a57f3dc38cb39f2af859c7ca328d8af9931f23c49f9752d2b9b1e0d7afe55c5fc8f9e68c819e6ba32cd88c9a656c1b573069aae8789f8f73c42e234d5734217165c38d7b46c6b47888db42bfaaa1ee1ab4e4e934e55d5f51cb50e91493dc59c9d9831a53223c43a462b32332a48f72eabb95f2d26485546790f1932ce78ae23e46b5690bfad233d9b07caeaad8294679e21eeb495b0d6ab674abee2817b59c59cbaab65ccef0ad8f75d4a497ebb8b99670ef5a5830f75c45c460d5b2aa74a2219306bc5faee8caf62ee8d92f17f0bf5dd9b59c3cc78aae0d7aea60c5d4bf3bc78ab62fe3c49787caea09d5d4f757da11690f757c878898ab99a8c8b48c8b5a1ee688bbae266446da1554226bf9e219a192554e91e246d5b51cc3)
(k 9 18 0x50c5985788b12e1eed48e219e50c57c3a9665a87bad21990ce42867871b42524e71e6e4873b324585288512e898a310e19e10e4b90a7384b9de3e4af1550af31e5aa722aa46421cc916a3085a8588b50973bcaf07190f16a1c66490a10a73aeab482ac2948b28c294378872bc51c30d5b08b295133c42c4518b54fc25c739ee3e8af8f121e035b22529692b428d552442325a9690ab1471de1467390a0de4d95e3225a42fc644e715f2d4b484398f554af4e4554911e221e0f3294a396a21e39c5aaaa1e62c5691690f32d5191c91755a4c91910e744cf112f0f1324bf22c2d53f0bf89b17eaf9552d2186789ee368358bb0a30599ce428910e315b39cb50a33cc8b0e717e5a4f705995b44cf127e4687b84455b2be25c28e56d912cce70ad97b15331e57c644e75d439d7f1671de79b921de59c59bc21e61cebd84b97b14a778598b39de5d456d5718f3cd91665190599ce17e7b8529de19133273ab6aa8554c593b3bc89828c599cead8f943c9d)))))))
(br 102
(br 160
(k 9 15 0x23e1472d62325299e1c647d9366433c33c7999305599ecc8a56bc322a9a7ebaa3e4649506b8e929571074831e5acd7136cea32ba8c7aca7c83e4cc8fa284674d70f7332e0ad20ef23ebb9a311b326c896b11b31abd8c99775cc1a15ad8d0c7b26b98c9af6173634b58da09509522450b1a6542e447c8911f11f26c5f8ef11b65c9506d5cd9d5ddc115318f5cc336b995f64c64d6b0ce99ebdb321120f26bc44b4a09d4bcab84eb4a1536bccb973664a15c5550e487791b64433d9925433c44ae218d3322f66651b254b89661731735ad9319e5a5131530c6b32aaa321ae464f916547d8b09f9773264a84a82dd99385752d21772f6664b98698b599e2d6bb8c99772956527e4a81c6559c216b33c77c22597232bb843c509c252b323329f8bdb42ba864d651655dcea8bd8e15d43563dd77326e08b2a7e3689f9990649bb1c24aaea3cd696745ec2fc594598d630d9d2e60dd8d623261b3a0c32d6ce97e0c796b2cd9d5cd753e46a43247d5c567)
(br 153
(k 8 14 0x50c12ad699559c6b55505992a2327cb3ab498d0bb859ad24aab22b25dd491592e22e6a48525732be2d62d6b9aaa21e555712cc7c95b0b98ab38474aaa306a4966286525770ef1d2b895b1f24eb9e2921555c4b39490aaae259cac9495cc524b8aee52846487ace15aaf8b99a118d5ac2fed69931c93a571554342b38b3aee19d57cbbae6ac9662ce57cf90bb97b5655b6ac0ceacebf84d8bf2e265cc784489b17ebfaaa1835c5735a47c9ee1f21af59d6907084a8e122471a1e2fd5b1930bf1f2306325ad5a4adae635239aad86e5672b65a59d57c2b65a4708bf25454d490895c5551530bb84f9565cc2555f2cc32ca11492b4e10cfa2e2ce5fd5f2ee5cce30b99f2c181951ed0f1af1bc5faa65acef46575)
(br 139
(k 9 15 0x64d912eeb3aca2866457106b1652b466c5facebf84589b1924fd49061aeaad8b384455b6a45face3c4325cd352ba97111b33a56cbab221932ee718f92b6c58d48e31f217538c78ab65c57f11105f84d96a7c8e11e2c68b382d4a5594166c6afe718e68699c6b8a92af8708b31932ee6845c599029599674c8aea718b29753e4332568788cc9c61c256aeaada1e2224bc6b57f2ea32e38c2fc6b0bf30c3847995ace85fc1c2e699d5d54718617538c7895aad834c34da567c568718f12cc2b4c950d6902e5695fc50c3322cd5b0d350d6915b2fe659c216e13ac796b14a15b23c31ea196b09556caf8c32cc2d2508ad32ce15d42865fd690358c795a4a843a920d66b4a4966ba9e22f654cab95f1435a45242ea6796959cbfb3e1995fd4738d190bf857ad65c5a10a199e69867aea35e26cc59e62d63ccba9995a434c4d85f9e2bb811265aee2d630c6797e3162fccbad27b8658a18ccad651cb3384322d597505296b0b35d4618d651ce156c0bf5fd7717717763cb48c917f2ee5c47b94acf86657f51c2545a58f28e0b212a3c94a2d2136255a11492e25285aa8e448a497128464aea14733cad82cccf5dd1b38d55)
(br 181
(k 9 16 0x1653e433c734f95c41e2e0887b3233a242ce9a62bd993bc74ae6306af8b99e2ac8748e10b53e478aeaad816e8789f9e2ad95f5fc67431ad48bab3aaf827e6983bd770ef1ee9f99227e704f16747c85945a9663e5a95cc1e2e0830cef1e2ce8619f287ace15e316708f90d37041a63e4704c797f3dd7344d690332cead2568b48b50f732478ae6a18ba8c583bc6585b9c2b9b2618b2ea4f8e156d990778f30a132d9917e908cc8f48e11ee4a87b97eb4830d691de2fc2cc3bccb0f7332b48cc99eb985f87b9ded0ae221e34c34ccc8e08599c221665b2612abb8778799963847bad21962fe3bcb34857304a9ae3c4878d32240f75a4c319956cbb97ece8b98166bbb624a834d7748417e4a9216842fd996355504782955532c23cad66430c950c1ab662ca1857cc359c2aac68afb3ab99662fe5cc59cb9aea12a6645d55b0d35dc70463599685551c1175554c58c59a612a665dd0bfb325cd9d5a4ef0599a62b43bc4598d254ba9e2061b3aba868d692e6634d73e519)
(br 97
(k 9 16 0x2fe23eaf87cae22e6ac8788b99772ea8c8cc99318d5fc34d7133aafa92067519664baafeb48c188caea6440b34657557c2e62be3c48caeece864d19635590f10f11f456ae20f9674cc8f71a6b4ace035e5992a3bd195d47881d2bab520f15d59d322b98e699d22234d6956c5fc51c3328cabe2b2b984d8a50d5b5a294ccae6b8b262f65cc9dad20b9966448baa322764bc8d97e678675ab19334c5c51b0952925c5750bf91b5c4b4975735770af9a13365dd751a155c8dab6aa85c4b2ae62ea2e63e51357c5dcb9a321963a46985dd73324ba8f10a9aea8ca921661ee89ad20e11a11120ded78d32be4a9c2325191e2ba8bf8ce9dd1de464464e11e2baae60e6b5e1c2ceaea332bfad2ad8bb9691912b60da1a6448b35dc7c8578708f91e6cc8f75a5ad03242ccf164d6515f5fc3bc5a42ad732cc224bf196bb86490f2322fcb9b22ce82ee8cbba1662b4384c892a2942fc59992ceaea2e63c4469695c41f4489911e212a4683c5a1224342598b98b35dcc90cf1663e519635671a10b989b5c5932ee17165d750b8b265fd991712be5bcb98cf0c997f5cc2fd9156c1a436ad20fa2fc5984d9123a42fcb497525448aeed68a380f747dbb6457715f2ee2bea39a15fc54c54d770891c2ad84494aba851d7f3261eebbae6ce854da10bf15368432c4d8b32dc46c9109b0891f4c95dc1124d94ac6aaad882b6c197f2f61d756d771c259c7caea2e22eaa4852575464f10b31f2878c88cc8f956c1e63dd671673e59d5a42923c4ba91229252855ca4aee598598bbace28eac84649b1673c4a50f11de47ccf64c12ab39992e2b485985face7c8579490ee9d234c7c8e1232ba8a49e2adae61660ee2841e25995b19e3e8bba92b99190f31ee4485997e0b8a8e7892f1ee8985fc5996f1471e2b9b261e25247baee25eb48748f156c9b55595)
(k 8 12 0x56c464b99f2525750a4abe564525672e6c68b395f2e6525711195248d9731f2c68a48e697357d750b98e359d711f42861a65d55b1755cdcd5a417322d710ab9435c4b49a63dc1cd32e55da15c51b07b8bb98f38c6c4e9292d69715d463cc995904491b1b446d496858d5544845cd711f21e2a49192d21f243ca48b89492421f2b4ae61f28c8a4973224524524908f95cc56d0f2d21f28c8fae68e48892d21a63dca12362cd672e219b64ca9ae656c6ac698f75dd49149192c9947292598b899e56cb4b5a1472cc67a42aab2a2e65245255f16764456cd49492e2ba82cc5c478a7e33cadae643c3c519654644a19111ad2bee09715a4ad))))))
(br 198
(br 70
(br 170
(k 9 17 0x1b139e322688688979c68d8952420a12144e8508909723d8664cb0c316a688a10558c322e4eca99ee3bcbf24459c46c6e4f757c5bda117363daf15f25e226b584bcf716b46c77882254c8a822761af1af63c66d9934466cc5a2e0cb63d331f6b384455f15f6cccd87bb1e16e4bd410d14857307babe5657b25c1ee5a85b87b274a08acb3234c8961430a718ef1391393440e2344bf142489ee1962ae1227b97e4e8af12a1de2bd490d302496a7b822e7b8fb61468949274890579de0912fcf74841c65c88b97e2fe504b51a513a7d84d8ef022448a2e7b9c61ee5f89788db5a34cfb1b40b731e489413dc7193b16e504f7192c888dab21925f8a0957274d107b96a22e3ec6893a0711367b8bf07134c85922a489502fe489ee688d31c61e661a424baee0ef28cb98bf92e1992148b96b18610aa095e0ef1f645cb58d12151b0852de5cc18b45cb590ab392134c1676acb98d795ec28b996734c61425ec29c68d8af8798e722cd10af1a646d492d41591ec44cd3322164a0b0a11236838477892a48bd8c2ace0ef6156b2e6cc86196b48439cac92117e6893a5981886c4b586217269b0a3926883ddaf1a6a48c28951a29c9991170d08b3a2ed794161446c4e4f72b2504d10d1664665492141b4a4817c6d0e2524bf16b07b9591c51b3449105ac8b1ee6887b96b2fc698e3484cf)
(br 164
(k 8 11 0x578cf30a34c25eb39772de1e266d653ec16a484789a22e213f60d6768cd11862ce528a193f32446d5319955d952662ce7dae63623060fa2b5672ca306ab96a30acc81a2ceace2b2249810c322eab8689672e6cc93a15e78a321ee5fc34c38c33cf71a625e9f96a1ee30cf168c6c4b53dc46c910f71ce1f24893a1ee1ee4eb324845fcf134464cc595716746c0b338c5fb1616ebfb663321a24e83e967245110c99ce3dc719928b83dc9f96a1834bc9d09f8a54bc9117f6646989f9ab1a6c985f8f716e39a21c910f72751b3ed5f)
(k 9 17 0x38db146c88b0a28233d5303ed5f3dd6b0cf2d6236afb2628204e8f735d6b0b51f68dabe7ca2623634cccaae33a64c19d3dcacaee37ebd9710f75ccb7b0a30a1732e2a0a36a98c9aae8f8465912ca5cc4656b1b103ecc1b9e1f68db0a8f87ba4205fa36c2a32232cc8c192f2422fc7b9f2af8689991133e5575fc2bc8786896a2448c8489573c40de7c8bb9c63dc46cfb192688cb9995c490b2235e3e50f0599a21a2d49e21f28cbca2be43c8c84587bb0655c3c4d89912b242833cf12444e9a2322368b98878f15dc3c4cf48413a7d9193e59d0b50f73c422ece96b0d364c67a42242b895a07b9924646d0b308919e698bb9ee1735acaf3c49516b12f0e35fcb586dd6b2427b8e110b6c55f1770f710e2cc6849d57ccd9f63421f6e78d3362664b5a1e1662bc294c7834ce34446187ba661d96c4c78f90c79ee34cb50b33856b57c1c966469ad626657cb596e332cd9590b5abed09f6186266778d798322c6bcc182acef275ab0c326645caf1110e15acd30778f92759943db906accdb427d8d8871a2e10e2cc4e9f61835fcf757d910b72fe2d633c5b832d6b63c910fb1735ad8319b37a37ac78d799133621e3bdab60c294679ee1ae284679224587d96b0fb2ccd30cb1172d622e59b0634caf3c46bc6c4bf96b2365a84b82fdb146c2ec5aa7ec185d8af6642fe7096b0d1186778cc9e64e84596b3c519615670bbad62d6699331652ae2ca689592e64cce70b719e1af344cd9162bc699733c46b4689991575651917111b0f15dc9faca5ac5dd593ed43)))
(br 62
(br 159
(k 6 9 0xb396a688e31a32156765459da332433a64ad6b98bba2ea198b2fe32ab99ce2be5ac57d7316b1aeb38b9a3e7d8508b75041c6ba868d835640bb274fb1832d5670ef5ad19)
(br 124
(k 6 7 0xb2a326bad65091950413aaf9f61811813dd132d57307bb52af96a16e0d7274a13ec2d44ea32b382cc2748d9f6af846d6746549)
(br 187
(k 9 14 0x2a6664abae6282ce846c2dcf72aeb9b2235a3bd2f07daea438c89ad122518da382798e76ec2bcba9c6077a36e0b2e5cc9508daae1c9504abaea564d104493b1c63687192a16ea996b5043ed3b19d244d10b71c6505733dc1e664c5b9a23bc5ccd796638d215540438ab946688955d5550acb1e2ca564aab5a6657f464324b59331e21ce15739c71a2ec8827517068b32b296b2b28c8c09592e22cacc96b3ec0ba9916bcabb7e6883dce315e1c68da2e5ac236489f6aaa861a20e357cfb0ef1c6344e0a1e199302648d890f1f6e0ae62e60af564d10af704f10719a21a21224bce33ec38d0f0529593ed971c13c42d4788eb9f6325736442243dcd10cb3bc2363ddb11f6b98344cb05592e7787b89d3ec9109138271aaa19e13a7784e8973ec10a5acef664664e31e28cace0f12320d13c4778fb16aaaaea1922d42d5191541a2464ef1f61de0d15fcb98ef2cc7d9ce4e839d551994642dd7315f3a447cb989d96626c659e20d1554ef2bc12e26c22e4849724426c6591216a2457355419232d553c426c45ccb57c224fb3dd49)
(k 9 14 0x5fc8d8e32d459cb28a49c12d42d4c33a55f0b55ad731c12924842745786896a24277b5e12eabaaa19616b2bcef0ef2aa1deb993a15e71a1e1c647c2d5555042145249d1c10b39d2b89492d4fb0b384fa26618ef17312a52430cd116b3bc524ad2bc18690971141345753c45bcb98c7ace226899af2bc7d8f157c57cb3b062ce1de2bd735ac6b45645655518359cd12e22d6555216f4292af9732d60af21c5b861abe5acc7aced58b88a4b7257c5aca4ae631e5ad5515f644c19415d42ce5ad190f32d46bd552be3eca0a36159644b38ab9ce0b515eb385aa920b595e689e2af9410b7aae09d3bc60cf30f363c8bace1e23ec6194957c59c77ad68c86887888d9c6af868d7555c564c795f59c316739af282b788c8ef15924268ad6aab4259887863d415cc156b98122559de3dcd104ba82718b9a1e29250aaa143344b98ba97b17545d55282739190e30e3162368565431432ae718b9a361c65ccaaaea6882be6895e5cd491550d12d68c8ba919524294b5ae61735d457ace798a49552e60c7aaa31eb385557557daf282126489a27b96a1752245cd4908b2b231e10e254715d47b9a22b25ac59cac96b2bc2cca498f5d5193c4cf))))
(br 86
(k 9 16 0x78a4223263cca95f1915c56715f0c91ce34cb51733c457d1952445c952e2789490f1344325210388ba5a897a82b285a8de93aab83c48c9b90f157c2bcd359d6b06450f484488b39490688951c4af1495d4f129416a505730f118f1752945ba828f82cc2ccb55245245d47b9e2528a085a859a825b8788baa8252a3e1492d5110789a22ea46d41226c7abe1e21f657c30c8785f8f145c21c789f6284a575c1665a90f4442e642ccd9e21e245d0f15f0b33c4b563d670fb15f21e1660af2cce907124457cd33c457c6996ab3878a82b5b0a1752dcc98f118b43c69c528a09852421e26896e23664abe55c8c82fd5f2d655c242af8fb2ca8fafe16515745d912e63eca98b9ad6a180b72d478b2a4cd730b74643443457f1b12d4196c58e345d5f524242879911a613a13ab98c8a1e64875c91091284fb0d30b5b0a879910d157c222afa920c08da3456b1927d96a09134c324c796b3dc3ddc10cb2bcf104e96e23e7989d9de3c413a4a9a68cacebb85095f045ce359c50a1e0e30b31c6af8689eeb394311b09134c63cf70712dc3dd6b5cc2be7b8af95e34d492d40a138d135041b4344f30f35251933c0d15ccc914364432459c913ec2e2c888fae61b1614689911f6b38718afae619257d67524b51851995d4c59655043ec3ec77ace1a22d5494653f)
(br 170
(k 9 17 0x5d4bf9730c9abe1de5ccafaea5fdb317f68422e5b8fb59c5ec68d7f13359d5917f1415cc45d67242c78f72d4d719926ca08fb0891ae708cc97e05b97e17e618b596a2d67d9ee488cc9de13343c244b596a2d67d9413a5850fb159664614915243a4c9a422be5ac4887b991504724c89211573cd933442fe1a22fd6b2de59c196559e612270b0a1a21f6c28bf3bda1294286282c5ade5d4b3855ad6232344e10a1aea4b8b597f2be5bcc30d146c5acef1590bdaea46cbf8bd986af877b1e1c163c63d415cc392664e90ab2e6708bf8b39c22fc7d9861a6664749deb5b0a0f332a30ab596a1de998fb16b2b261863d8512a7254116b1c27042247092a9c8359a21863452164cb31c135a22e16745da15242aed09413226885083ece92fc5ac8b9412bc254599861425046493628217eab8b3344282508a08438a555c294f7344504e90c5c91910978878b73a58517e17ee0a82344610b396b0cb16b694d0a82c288bb5a1ee384d10708d159c738ef17e0d330c32d410bf282689eee0a720fb050a3e12a524fb3dc1f6a499616a749120ac956529a216b3dc528ef2fc910749326543cc77986192244d148577)
(k 9 16 0x55c7da8657c0b74fd530b70d754cf90c79810f964d132421ee47d7157d7319927e286ac85f9f28c839c2dd535cc38a2e674889b4213f68d592d42cc7c88d843ae67d87d9861f644942af85fc89abe5d4bb9594654915f0aba863ed910d10f76a41c2c89f61de87ace046cfb0bf5fc3e5a373416e7cb520892d4d157d497944d0325490c959d5f16743c15f524c93ec664908d11f2b98a183422dcfb3e5670f948439aafb025fcbd9752de5dcfb0f930d492841f28b8d117f57c5dc1f2899a357d491b913b306385491993427c8a48f9604392c195f1835dc5dd9931e68ace0c0ae6302b39f2b58724d15651904656b11963cf9326a0b3a0b75242dd730998c35cc2cc2dc773ec16730c3ed733e44b93f2fca107dabe3442ee5b8d1342b395964411763d671a155c5cc73abe2e6b58bf8f31ded08b759c57d492ae5ac2ae689335657716b1f61a277a7e2ce0b3384af9572e6c09493e51917307d9de8c8b9877a329f992326664c893f5049504ed7f46460ccc8658d70b75cc2e65b9a13ed750c58d71413a464c17e52b667d88db1eb9a2617f564724cc9595d40c096a529f6326a09d20975ec8d85aafe1f618646dbf294f747d5f17f0b715923616e3168b8e4b469787b8e92b2bf96a25e5fc46c3dda13eca111b3328cabea483a46a4912ea1d25b8775b3665410b99ee3e5130b5525530ba9c256477835cf90b53a47d91944d6b03e4bf57c4bc5b99b16b57cfb0618619f2b5a1e0d7a7287a6616e34c6a56b16b16b34d9b0b58d63e46e4c09c24ec74866d6b059ad68d97534d5f070ad63a50f2d414a5d4f49f60e13eda164460cc796b19d16b28418635d6b069ad6d0b3270834d6b0b330cef0b59a6c08c79170599deb59813cd1959d85)))))
(br 206
(br 70
(br 144
(k 7 11 0x15b5cc25e77aaa2b6788a38599927985bd5505bace2f6665556142acf121e2b2b98bd8915545549d25d770f30aa93a738c19e2598778bf0e343c78ab6688645670b31c633cc2aaa1e263d6515556ca3a2e1b92860cb43c18a619a61a65fab67784e8af1a63443dc30c7797e6785f966aa8aa9e61a23366ac69ab61a6599e23e56b)
(br 120
(k 8 13 0xab1ab1a6598c09591673dd5b2ce2ce5983b89b22c2dcf77a426c112b5966698ca8458f72b616eb48d37a4ad1411775acaf08b13f1ee3d89f8b32b6c188b9a62bdad25459cc18910a314a5a4f7047c912dc9fab2119594192528cf1692cc244c1b22b38c1ab2146ad916688ac84fd815bc5fd5f0f75ec2b6cd95f07db9a4cd595dc244c19a22ae565950bfb9a654f08bfb62b2a9213f0cb1664fd672b24bc970ab16e2b49f9221664bc7996b1492b6d38ad91327c5ac5ad591af2822cc79acede8ac83c9132ce5b99645811f57cc796e1a2ac85bace1d159cc35fc59d6b3dc2dc196b3a822e6464569415ac504991590b359c4656b2b66195e23e44c32d6734d85)
(br 78
(k 9 17 0x1776957f15b23e5fd5f15f5bc46d1918328e57d732a622606ba1e3bd830ef2fd5b5ac3a225e21e6dd6b6e59908c8c3725a159c1f2ab95b0e71173e47b8c357c34caf9195ac2fe46cf76147c8a49834bd5f15f5bc3e56b3ec57c1b57305fb5a8c8ad96b232c286b96b17e16e7d9f2308226a3a320da648a38c93ec17eaf8fb18346434d855ac996045245aca4b4a4641f2489196a41777344656f725a13445acb38226c2b020fb6045f9f23457316743d9511f2ce6643cc2beccae6b5a821ad5cc56cfb32ac88122184f0aee1ceadb222ae244c8b4216b31eb392f0ef1a2adb32322326ccb5a2de5ed491c91cf0d37240f62d6698f2d5b4250457c3dc77877a5eb5b320b3b923927b94a14acc922c2aaa14a122c281de59b0a7085ccef0b5a1e1a670870a32c28afa92618598ab8c26640c25f88c9552acef08797e489a21ae15b43cb99de99817ed19331855ad5f05f87b614ccaaa2d6699ee1772fe2eead9a26544cd7339d59)
(br 60
(br 124
(k 7 11 0x57cc794744d732921f6b788cad617634c664dca1e2d634cbf56c1e68c85db3e22e8d84ba821f615e6e56b0b75057359c2fc11b2ed5f3ec1667dae62e6878c19130bf16b385671572ce43a321492b67db4ac088c88c95e3dc2ce8ca2e34c46459ad62b645cbf16750569)
(br 164
(k 7 11 0x1672b25944c9c630c798b797b0c35dc2b2999de19e22ebb9eeaa8c097b2de27eb28ccaee2aa7b9f62aa22e3ed7734c2b27d96539c2a62dcbb0b734c2ec5b8a511b2ccfb08916e27e7d87d9927b8599172645ecbf97730d5f)
(br 194
(k 9 17 0x57da10c1ab244ca9ae63dd8f22e51c3ccddad62fcf715e1ee6bdbb0f72265acd36c43dd590d89c663d5316b0f75bc5bcd3685550e70619a639c684fb56489830d1b2d65fab62262d6565192aa4c828e63cd095311b57c44d6b6c5552d2a081c2598de3721f6465771550de69b621ee4c8b5a821af464a09e6b38878af9473eca0a3e02793e5f8628b59a12e4d305face554a50b39131c45048c899aaad095e01225f89b1c5552ce7b96e23214aa08fb47c2be8f8459170d32eed88fb23e2d6a09595545655b08f88f3dc25cfb2dda508b89f0c32acd314a28223e438a50c3071a1e528798f63895e09b29460cc528dbb0cb16e1a6b583ccaf1ee9986596b3762dd1763c504698579c215e718564d325c1dea08e328c79966188176878af232718978529ee5f8979ce3cc0af2fca51193cc384b330c3dc44cd30c343c2946197e46479ad63062b65781563d8b32ed670871832ce599462aa69a2e02fd2f166b997755444cb9ad625eb38b9ad22d279a822c85548f97e39c5acd30f7155695410bb10f17eaa88b9a61ce2e65a4f744c2262d65f9a15554110f1a62d6a08f359c16ea0a3e38813e7b8d730c7387196e1ce2ce47cf72ec30c5d8b916e698b616b2fc5cc5d88d8bb554fb1ce2aa878718e757c46c565995a4236aa91f226a082dd1b11b384d32cc95)
(k 9 14 0xb75dc45d5b1e62b273847cc19f62ec5f82eec19f6b98aaa828d8aa8738b38b3b227d87d9af554554b3a82bb9ee0f32ec26c738c917e7b87ba82b482cd672d22d2a095b177282aa95e1910f75dd552b63265dc2255559c644a196b0c30895ad5b0c32b654cb3ae6c08bb88908956d590ad9735aca08b58b5a868bad26985984d8b59592ca59b7a4fc56cb382dc9b1ec504e315b2fc136779670ef2fc798e32cc59d195a426c518c322445c5585788b9c62cc5ccd716b3bd0f10f2b65548b97e17e43caa9861e638c4ccef0b2ace578bf4642eeb3969504a51bb1926945ad690fb6443ed65784a08a08fb31ec88df8dfaeeb484b86297b28c698de3cd6713350c5a43dc79ad663d55059d4118644a3e4ab3211226c5f864cbfab264456d811911a6aa9f60bf59cb98c8aaa2aa59cb29f6d8856cb3b025a45a45a4d3555170aab563dd330c9119644aa87bab24c8388388bf5a445cc90fb0fb3dc5958327e5a45544cc8905fa6632569664a307d0b35dc6187d8c310c39c50cfb26c7987ba3e5d845ce708f96687859999554af1731471862ce8ba3650cd3255ad))))
(k 9 17 0x15e2ae688c2b521c22e4b98b39736e4d28b5a325944fc7b9a20d15954902c8991ee1db3dcb91a2c2aaa1a21a2aa95b2e6c8b62059b223094907baee524d0b5a3e5e105fad63ec59d41132173294ad8adad6aa826cbb0c528c528adaaa688b58d15647c8314e109b12e28cd10f72641a6508ba0fb1ce6896b565856646141c6cc859cb9615171ad4cc11759d191a67c8324628bb17ecc9a20ef59d415a42947981dca517ecc8cf1133e44bc5fa7e2821f27d87197e8d86282fca52b62c8ad8b599e0b2529a252410f2b4a50f333c8b08b3e4344a0a7e10e2cedd8b9a822ee38d5517e8d9460618ad28c4391343c7387c97e14a2b6aa8acad221e39caa9136145a4aa8bf1b4a48f94cc30ab38659855547ca825788d9411a2b49d11c42223cd696ecc78bb9f6035cbf1673ed852945accf44c3ed4315903ed852955f1992e659d4147c266b49991ab2f60c32fca094a392d28694bf1ae25db105f94acc8b585f986b4b0a0932765f8c301c51b614972d26886899eaa8678d185b9a2af8fb52444c46ca09692d659cbf3e4f71132ce0f71853bc79ad6458990871ee2fc899861ee44c5fa92286226a09f22b660421cb5b0a17e5ad3f2923e4fb34c91)))))
(br 78
(br 170
(k 9 18 0xfb1e4184d10749f6a487d9222e623277859c89a322ad3309b09b3bcc32821e66887795f3ed9910f0e11ee3bcab0991ec32c45c9b1de1e63bd1921e2321ae8785b9363d8f21860f27797e1961533dc3dd6b2765f870a1e4880f23db420915ad993ec1963dc5fb32a083725f88b0de878664793ec4c9413a431ea98baabe2b2cc8d59c93323eca0ae61413dc74af62b22b2ccace2ce32ab9a424b85bcbab4210f1ed591a62442be2be5fcb98c35ac5cc7b97e5285f89992e3455916b16e7a5476648961459cc787856f62c25468ad632e63c68aea1a29085d56b0c3564978979c239c266ac8385d137eb5b322b2664f32821591736e5990bf5ac664fb28274832d6b2ce2b2b98b5af690b0a1a17242e64cd5970468430dc96b41d299899186725850d09f6a48518e4a5e688d989995f1a2ac873a821863bd6b0748ef1ce999412d6c78af9732f65ad476641a23e89b0ef30d2164cb30449ee232a49961225f8559661a62fc9b0b33cc26cef30c1e6d09322922ea112698d09223a5853ec21e658dfa8621e7d8598cb59c55cbf45c07096626c778f611269986265590913c21ee22446daf6846855707795639d593441ee5f8d19bf0bf2443bc73aae68822468bd26b4e086997e7db2212a6842ccf48738f770452b921a248985505771731972e622ec28cc82dc892e6999d22d65ccbf1a2878c9013274b32b59a60b73a4d099112228e37e32e5fdd15acd6b327d8688bb8fb1a62fcc30d31f621e68a8e2fe9d86984a9211b9665730cc9f634c578c36141964389f24214acc8c32fc32cd15acef05fa662ae8b82fd573444cc9139d5b)
(br 172
(k 7 10 0xc91770a5325a35ccaf8b98c28ef1c2bf8bba928c869ab621e2e61675cc73aee1dead9920c88b360cab8c20971e6308ef68d193443243dcad97e16628456cbf090ab614ac9992b98192748bf56c344638bf3bc1de448c959d0f034cc19dec28e10f31852ee309a28cad62b60a15cce707489130adc873ae6142bbb32332d2ab60c2b7accace8785dcc2ae630a60d8146533)
(br 186
(k 9 14 0xca889a8214730a8998f7248ca2651c44d6b66451c5bb52604f957c1668caaeb98605852326e4fb1a2af8afb2233264c6cc12e57ce151d85504aba3e2ae22e2d63e468aa68ca8609999b54c665b9465490c99921864cdb90698999bf665b90d31d2344c957c19268b221a917b142f085dcf73255f05bcf97859b0d09a2c89f6133384b787c8b7b725085acf907cb92485b968432cbb99232ac8a1e0f76840e27c9973e4b996b31e7b8124cb9733e4569c2342eab926140b9b6e785b331e5acf71dd3cc57cb597316b614c788fb265dc224ad3859950450463cb59123021e45dcb58c2166372c2a82141664c8b1e3c2d08519a2708cd9a12ee332c7857ad6798df9a11333ccc78665b95acef465670b59a603e59974547352342dc9f633233212a70ba20f9332998fb22edca1e0f91994cc8ba1e0a39de619a630a524cc8b5b72684fb284344344cc9f6c88322a39a13ec6e533199344e7034468cc33bd73065ad639d0f2be28e0ad1ece73ec4842fc255733ece93255b)
(k 9 16 0x153306226b5ae6cc851cb5b32af857d772dea483268991f236af83ec8d96e6855b0af9f65cc4bd0f59c0c30893bd9943c30d5f19934c332878cc9933ed5b0c19330f944d99090b6eadae6b5b7224215f6854916b0cc9f64cce915f2dea488788b9730ad8f95ad0f665676e4a10bf8dcad66a41f6528b72fea4abe0b717e43d130b591b1427d8a39a61a287b0639c264e956da5079ace15f031d0f3e47b8f359d6b6646651f5041995fd5f0b9a26b5845c5fcfb684294bfb321410619c23bc3bcf3745995ad674646940ef56cb38f2618a1059d173dc56d6b1333a42d6e68a134d5f16717ec8859cca8a55cc6555b02ce52b323063a55b242b9ad617e8b9921673ccbb8b58644d7aee35ed0aced1879855c6f1e6b59320bf2d67c857ce12eeb38f345c44c15f2d6599c235e77ace2fd3346457c45d772e656ce71771a1464c188c87b8e9232c28619f25b860dcd684734a50bf4644fcc952447c7b9770a527e3e4bf1ae31d6757ca184657713f12f6b4c9366064b5a615cd1333e55f08daeec19475cc57cd093f2eeb783255f2e66948c9775ac2d6748a384fad68982fd1b60c2443468db0618e2fe73a26e682e62fc6d3a4c91772e62e6448bf6455b3ed81))))
(br 144
(k 7 10 0x3020ef5ad652ccc28788ba9653466485fcf11b93bd6b05b9e268ab61651655ad5b06496b5d5730b59e2c085ad5b6159b0324ef56c45c08b1b4c356cf10ba9e268b2228e45d5b1b954d752e62ee605670ad9a22ce8baca6140cb3c427c6edb93bd5b5ad0f)
(br 120
(k 8 14 0x1bd14a362645930a0852b22bb8505672cd750b9aca2eab3a7e0b344cc88b5aeaad8295733363062447babe50418e89ad6146adb0a08b12e2ee57ace24459d3f0971227b889a82b48ad96911f2b6c28af9670c956c56dd1167504699411ccbd966b38b5ab60f35051f61456c47c2ce7b8af295b15943dc306ad852ace7d8adad6c083dd671a61a659d131813d2a1ad23884fca515756c5cc47d5f2d63561668991f5042dcb5ab6c28bb95b6443ec52889ad6c087b844c7134d697049515f2ee0d7bd2bbace16669827cd5ad60c36b4c956c13eb5a7e3222266985fa7e2ce50cf75a41ee4fcd117725e7d84d86894a8b8b391f27ea087997718e34d6b5942948f84fc730c32244fca50b35ecc78b59eeb38618b594aadb0a368464d119b45c6c4dc88b8d127e6cc22e30cc717e52b36ba8d8abe0a52326195f60429445d5f61549)
(k 9 14 0xb395b14714a2ce56c6d3ec68b7e51caf96b036aced68898af8c71e6b3b0a2862665ad5b1330fb1b5676ec50cb383ec712dc3ecb383698615e3dd336ec9508994a39c6650f3442bc738d363d690b5aee15e1deb5b0a332b493f1e60e719e89ae62e659c59d6547d412921c515f1412bc99ad2525990618fb6e4a48655675a4a0b0a508998c91f62a616944464b76ad830cc90f30f33dd6930231ec8ace2663bc7d877ace8c86ed5b1ee899430fb59d690fb2d6dc889877ace8c8698a39f6c88b3a82e08c0835ae6b02619652828f8b48a996910f16b5a5bb56c3a541044b6250431d691e60f35a4f759c3727d87495f1e6a0a3ec288995b057a86226adad20c359ca195b059ab62b67d9437341a65988b88b9ee4cd67069a2ea18b282796716ef48a3b5a7dad21c63cc59d1350471057d8130c30c59d411c51f15b2861f6c88b396607dace56d915941a6adb0a14a14a388b31135ac2868995b0fb59cb716763d690b58224bdb0a528b759cb4a821f643c59d412ca57d1f704950c31753ccb28c285b9861a671abe266738c952479)))))
(br 86
(br 214
(br 173
(k 9 16 0xcc8d31532be594b507d96a4cd812d22922e6cca92464e9346b984e9f6c1878b06618788e345c1b4fb6e46e4465495dc6e55f0fb2161835cc5d4bfb36618c993354c1f64cd932365fd5f60446cbf94306898a46575352ca8af97f23650d910c19e21e2ca8fb0f130d651bb2a631438d1b2865fc315911a2b49922be2323247892a3465a8afa66112c09c21e45a84a9e21e23a5215d46047885d5835ccafa922922e675c8caeaca83c8951a21ce4881225fa2e3ec618d13c490aca17f5dcc18788e957c485b9614274788c322e4843c47db0a2ca68b2211b2fe6ec710fb21c254c9166b496e0ef1ce32434ec1838b52788d496a19216addad2ba99105a8e77342cd691f61f634afe17543c38cd317517538cfb0fb3a42d4e706895e30c699e2c28d183246455f3a42bcf130c3a4caafe14644c644e93ec3ed1b0c3036b9a7d9855d58151c46438473b0213360468a1e0749a6618c096a4cd731730749ce5a89c8610f2c8b0a1ce2bc488c31a21ce1ce5796a31454d335a511)
(k 9 16 0x3c495162bf85d5730f1314598bf9f6898b49491494fc654326598fb4fd730b89995dc232c7a2e32627e7db2237616e8b8c95a439c7d9690b4ae25a8b4922ca8c89691692bc2bcb496615e6799912268a86b284fc78b2219e52435ea4aee8c866d1f61423650d771b123ec28b8a7eb983c5912e661462ad2a9846c5dc64d735d51917707dafe2ead1b268f88cb2207d97f47d7162c0618f15d463d9368c60cd10b71667da3e0f147cbfa8ec2862c3a4b51e25fd7118b664c0862cbf85aa365bb0aa4abe1691b446d171691752666c5850b564d5f05fd915dcba99308bb220e12ea3796ac286ece31deb4a1e1a63bc4cc378cf15e79a3230a166459692ea3dc698af3c423e3dcd111f3ec998b8b46af96a0999a31b4b511a8782d4e11e68c87b85995e0bf25c59b0a34c47d3f3c415e46c8713b0f11b4344b52cd691331e20991123687b8af99e244d12d58f24c2244a8599a232a5c4688c3266b988f87896623ebb9f60fb1e2c985a949322345770599e2362c88b531ec293f57c1663c8b50b33ec2cc4a9e2b4862c9d9e21e26884a9f68c96e34630c604c287496a8785f8b506d34d691691de8ca221e243c4bc79ae618eaf8d30f32bc3c464d911733221a6644f15c4ba8b99916042bc77a32bb8af9190fb6453f0d116a1b56932567))
(k 8 15 0x28250c16a7d8504b598f6142ee3cd85644f159c18f2d5675a446417556d85025c4d072bab625a85ab2219209eb483ec9d64428d191846140aa438ba9710610f763c64b22528658b74fc30ad78c2a820e25d569061644b5966b38ba96b08b28d5b0b3b621412cda9594f13442c45ac791c15a41e2a18c89a9071b62645412d23c5675c446459c8cb625a4b88505391675c4b495b64575034c68ccdb06b48b49e22223c591078a2e3ec5a4788e95adb956c5d5411691170c3306c8969336528d36ccf11171173c4294fb6e46ecc984bdb92ea0b324d396cd4108ba1e2d21de9c92f504156439e2c7864c505ab352878a0b36b5acec28da147147346d49772fe5ad5b17105fab6b5b0a30664c186a398356c5d45d4a3ab6bb8ad94354c30a64d675c5911b10f15ac0f15acc197722edcab60d122ead9471a319163d670e354c1d259cc2b72b5aea2b66656543d21))
(br 173
(k 9 17 0xe96a46483448513668ca498a392352c184fb322a657d99136cc9a23ece70ef684524e1254264a49a93151901e47d324325196e430c345831171331ece701668c93e73b3234c324a39f628e7c8cc9c2e6839d170bfaf60af9664a85d517186c19c226677a3211130c445335cc4642365f837977465a105fb065dc5d4c318346cb70c33245d47155f2eeb98449192e6a39f6c083bd1918311b57c5fd7711b51cfb644222b98d497311128e1f25a8344c5325cd0c56e575322ca8d18c30e14cc266344e724434443ce1664322688c33bc698999d2ac87387096a1912b27096e1ce46c1f65aaead089c97317f6842dcafa361f6bab0608bafe878c19393ec57d1b13f39c9113906185a96ed1aea6982bc738448ba8895650f048ab2af96a1125dcb99f6748778ba8bf9de7d87d9ce34c1752bec096a74a8ec285a9171994642feccae622e4d8bf091344614ba8950d1aea65469ab2644714d0959664244d13840fb1ec6998628e598bf1ce266a98bba7677846db92920bf57cb993b28e7d82eaac9472d4ca85ab22d1819357d855645cc4d8bf665333a555)
(k 9 15 0x2a62e65d5190f71a347c1833451f19670864ca496a74abe2fe5ec485931590f75fc9c8f634c1ec3dd5f07b51c57cd35d45cc57ca4b4617e3729ca6628e7d9d2aa8c18e49816546049ca661968b82544496e66c2dd2f276684fb59c17f30cc98d157c4ccafa3217f57c3bcc91ce2b28c8fb5241a28f9432e6a988785f9f61813ec6acbaa1ec28658379f63246450f344614c0999286322c9ae618a344798578fb3bc5fa32b388c9968b88b93613632cc31a61a60d31e4b73ec34cbf04d8e23ec3ecbf3a462c8d8cb2765ecd15545cc8c847d7f15917f2dce10b53a55f15950c1ee5f8d318543c12a5b9f632416e7da32b38a19a67b8d10d11673cccb0d32fc488689c22ea16e489f60a190e3ec4d96a16aca8993a555225770738b564c39d9121e32e1434ccc28f634d1917f0e7236a48998ac96a32673ae60e15cc25e70b0a51cfb0fb3a55f0bb9a11852dcfb0619de8783a42d5756155f117046c9513364d812ea70879b0a16e7d8ba9333bd1959c2864cd7f19959c4ccb3aea316af8688baa6662c69ade28e9997b18f5cc7b1754bc51c2e6798fb1ed1b0e134c5645b95f31e0c89367da8e2b2999d24e5850baa321472ce55b2a2ce39c654e11c2d18891367487491151cb510f1995cc464e11193bc42c6651927273a66156173664e71e668839cb70b70e95cd5f2767db261a21e6618bd9de0b5167654c322e3d8689ce22e698bf9753ec2bc6549b1f6264e95dd552cc2ce8c846d1757c3028d819255aee66caf93b59ca39f6055ace7dae69f8c297517e0b7614c98d0afe16ec0a921262360b72d5a118563d5f05baee614c788b8b52ee4ecaf983605190c51b9614b8a1eb387d85d97b147199464fb0af9833ec61ace65457d332dc6158f5ccf9))))))))
(br 98
(br 102
(br 116
(k 8 13 0x204bf3e45cce117317d3e427c750b30216d8afaba8be96d5ad5b2fcc302047930c68cb3afa5aca510b1862625dc0ea98aea56c1e47582057d0b55ad5b0be96b1d53130cbf0af38427c13e61a1623642ca72955505a97e29c254c89262b64595a23c4d8a705f9f21f23a96a61830caf3cc2b6116b99792ba2b64c44c4915f465079afa0810eaad93130c538a22d40ea5f55b262aa93e698ae85386f2cc2d4eb06507d0ca4f82e8f20a70fa4fafa1731bc4f8bf2dc23c418ba95b1a61665f83c95e4989f2d4f907593129c1e4b515a7085f85cc5716e3c82fcb72169982ea5aceb29c6f2950f1751162bc12a3c8459025b85f8b7023cb32045f5312bc2b61ec758b32043491609895a2bc3d90269842c134b36b4a49715d41a41bc8b040a92ba8a497117e3c82dc792ea4d94a6185791f3ccf1)
(br 136
(k 6 12 0x33d670812924c4cb43c13119e53a1eb986b49132214932c678c35d432c6786192ad8861b3211a48966be833c598c725431cd15a5193846b8bf05bd434fcb384f9690d75cd310b533cd3)
(br 186
(k 8 16 0x2f223212ab996e14e2e6bca5e678cb0599a232cc3065d550b32aab996a2e613a33cbb5e4cf2e65ba860da5682d4cf2f214a68a3613a0af8f25b8ad2ccc34642b4b98b723e56d0f040956179464a10a543c43cb98caa32a4996708618cb34c2866784f84f8bf2d243cb73e4d7061afe21e33c2ccbc97e8982ca5ac26cb517f30d0f0b50f9186b9979464b755c0f25b82acb996e708aa9191195e4cf50c29c43c464c32dc978618f6659d6056a1e6181a68d94e30cbc99e7786b8a48d1b5a2ad730b53442d659c42ccf5f41f25a84599e30d731731865acbcad2344d3035c8145c61840b5a0cf2f2654b5860dd92d4815cc5e4599735242865ccbca7e2cc529a2143735713c4f3)
(k 9 16 0x2d64f9a6b98b98d15a4156698a18b59e6679e22861e2799d61e67788c9f221e5548c96938442c38477a5e1192e6d7a861e219e3bc5fa5e60c659162a6116b9835c792e6aa9e61732dcaa9d62fd571de1f2555430a716e28655832c7946419614a5ba32459c23cd990b10b9a623e423e4599e799a60be97933d191e634c77a3614333c6b4e11f23cc778678eb1f21d65cd431de2867096b1792aa79b560eb465990ef0d116b5ccf334c2d63ac698ef32c5cc5acd33cd5d215b10ab03e4679167995d102708cf1d655ae60f934c9b0e12843845cc7096e4bd0f08b22e65c21633c8b266b99e219e0b91693acb73e450c468a10b7274e10709561c25245494a6580f2679c28da3207596e9791b2fc1c219e16e709d68c8f11a622e1e21027585a59910270ad66585f8708c30812dceb1f21e40813acc30664792dcf91193849d1a6ab867875a7e3e443ce11de9782cc689c23e51b1244642ac384b73ac4642742dd193acf917e21e2fccf1a60812fcef0204d12dc5cc9799e7884d81e4459a6b98b99a211634419e69ae6b48575731a234d553cc8567409f262699862ae8582ee8dafa1950dabe85f4cf196aea321968784fccb25eb49c215e34c5f4cf21e5a4709de0b997d27c30c47c27d732d4cf18f5a4d33ccad))))
(br 174
(br 141
(k 8 13 0x2c45f92627c678d705ac61afe2dcaf9f61f6464d70ab3bc2325cc7db3aac86b85798605cdb131cb557c2ac4995e3bd7708557c57cc31830b357cb73ec2743c85a9776c43bc85325673842fa2c4d309f857a626b89f8f934cbeae61f28c85cc6fc7791f5f4c79a61f22cd190578ad4c43bcb319d16a5a456a7e64ace17334c34d690cf1668cab2798a389f0bf04fdad324f30f927d731671675dc2fcf930aaf8bb8664c91755507c96a5540bf42c6a49f5cc5cd773245aca39f6ca82ee7093e2fc57cc32aa0368ad30c798f217930c2fc53a164884c93a6984e8c0aee3620f35cd814c4c90f309f30c31c30cfb3841a67c9312c452459931324b55f4e9)
(br 156
(k 9 17 0xcf3acb4ae661433c5acc19f60af183664264d30b53a4f905b98560c749c21d667a1e0b996e5885b9d27381c216273b7ac1ad2ad87384698f484748b4b06b6804e96e469ae2d65b435d7f43c699692fa13e1863524ead613abe96e54cd70b596ec78d1074ad663c559a6b99f233c16e459d63062ae54c376c196556ccdaf25ec56ccdafe1a52b2c199b3661f233d8f5cc2e656caf1a6b4855cc2b061f233d731795fd7d39d130b98f934c45c384cf1a130d0f1850d35dc35c748618f334c34c8b98f1e6d49f21ae34ccf5f417d1426b9f22fa70abe08d0f95f47795e34c79ad2b38738738da3cc708909d630a3bc678eb1771e6b389506b916274a306655339d130bb8b739c7597e2e8bb839cbf6842eeb383cd672a615e34d77685850c78799a6b388995eb485f9856648d0614d09c2b39135f45e4c2830a85b623ad7d3327483ad213760eb484950dea425185f8990ad9ce5b8c330a33d131970810bab99991b1614e965555)
(br 171
(k 8 14 0x1c2173316598324e932c30cbf1debb8324e956c1e6748e14c42326b8e11ce1ce7486b97e7c8ad84d9d21d2898ad0738e117d3a4795f45f8cb0e72b4b11f242c5f4ca9ce7496a1213a5a543c3a4738bf66c2f21d6be84db2a748519a21d25faaa15a174292ca9d20eb2dc8d0792422fc654e955417f5dc26d5b1f22b66487397e748ad5f49d042b621f22fa674e10b715a738f28cb7a08c9e639c5f90a32c3cca30e72b439c489d210a1193ac708428bf39cb7173232244f30912b42442ccc93a48b0464a33cc0852c4675674642dd733847785d8898bf2dce705f4c739cad070a1e2fa56cc90bb2fa739d23c85549908998339c5d0e75f4ce8ad0e10ad966738f92aa2fc56cbe8859d6649d20e72fc60c7cb3a1f2b39592349d66417d44c30cef0ef33cad09f09742c09f1626657d192ad864a6273827d733e43e412e27c568bf56c7cafa619d215933c4643e57359c5cd313ccd3)
(k 9 14 0xc2859867a1e2ac5ccc96c4589c2564898ef0618cf3ad210e12b42e62ee306306d699556d0f0bb992aa96e13e2fc1eceb1c23e55f17d2aa3366645ccf92eeaf8aa9622bcd5858b3208126c9d5f460cbb8b515551cb70b33255b27e738738790c18458af56d7d32a5a8b995f324c30aa8b5384604c90cb09d1731e424c2749f34cf92163c93e3e49d16a3327d8adb027087d88595e3bd5b2625dcd330c1b456cc305a9867c97e26264afa36213e69430c85afa554d30c31a53e4fb05a8d48b5274d29f204c99698a1613a2c4eb43c34a2d4f92fc554ad856a6264b2ab59d21655ccbe9672aa0ad29c6b8b384e9ae7c8eb464738699732aa19e19e69869ae6b3832aac969332ec833d732fe30a5dc67aced886795a8cad60b55cc699553a459c2cc9d1665a4384599462d66b8cd99eb3867842ad2aca3213a2ceb499239c3069f85a55934c27e64ace39c2446996904e9f22cd830cf1ae13a2bce159d195cc5cc34c464b30d12326789d59d55674f3))))
(br 182
(br 116
(k 9 15 0x43c738fb16b30c5f84d89317e09751cc31e43e8b9824c9b63c1364e4c08daa38b98c30ee2fd6b2d42d428e3c9865685a8e709b16216a5c9a614726c39cb71e418f4cc7d9cea38fb1f67c96e3cc4f82dcfb2f2738af8e72c4b502dd215e42dd715541362d58f16e5acf17745d07d93630c1864b86195a186538a317e3685a8fa1dd0eb485813220dabc84c5b537ab88b5b322e99216e30c3c5471730fa3260ee7593f09f56cb532419263cba96a51d5f05cd5f28e5b89302fceb27e978b71772be4bca38f60afab63693f27cc915f0b551c56c9f992738245471472b41f456c6d324c33ec102c785697316e15a13a5b90251ce7191444798889861312b63e8bf0b530c25ceb0429025249b06d2bcc94cdad0b71e62c4618524c096a64830c5b9167886197e09730c2d4c91f26987c85a89d554a71432ce1bd2d4cc86d11b15a1925ab260da6196619230ceb10b1ce15a618789c11b55b1f2bc856cd30b51d617364d5b32464ce70e76142e26049d16a7c9f605796a2fc42cf12c434c2e67d8d317e4f82fcd32c4f909896a2fc7c96e15b15a3e4d330c0793ad993256b5f41672be5ad3342c7d88587d13f0c30c3604795c46041e407d27d7309f3ec590592fd992742e63c5330792663e827c97ae67d8aa8f15e5490f12e657c4ec978979cd57cfb15b5ad21324a5)
(br 136
(k 7 11 0x1552acd128c1a66896214a19e344c32fc1835f4d30bf0d159cbaaaa0d12950f5ac4cc2866895e2742bead856d5f15f2b668b7e8988993330c1a25485a4d12bc2a4688fa15b3444cca922c1b49998658816eada665f82145495f2c464457ab65d42bd9921457cd326c598afb0a332569221662b46893a05d2cac89552a51302cca91224584285495a578af97d2746797e8b9ce0cf0cf5f4d30a90c334d691172667382ad5528cf3)
(br 156
(k 8 13 0x60c594d39ce5dc3ec5f8e757c678f30afb322d4eb0859ae3cc30ceb15744cb30a93acb49ce2ce45ccf143028cfb35d673e433d855f426c55ce715a1852e6798f968c3c439d570f159cafa2e14339d3363c56c51817966ce75a46786b9f213363cab9d60c33ed5b44d4708d1e61d61ce3ac8d14a3cc33246c8d33c57cb115f3e443c484f12beb2b1e07894a2d246a261ce57cb151cd106896618652868822c6d2fc372b3b0a6785cd5b17333cef0cf2b61e2c29ae2e67985943ed7d09d0a50a3235b92fa2b65ba1e21e34c28cbf2eab985f96757cd73e42fc2426586657317e678f233643c63c30d995542fd5f22c6e4af9551b9295753ad6b)
(br 206
(k 8 14 0x35c7985ad733ac5ccd30b49a65682b5130f345ce711b1333ac4fce72fc1924cce71e2324ad2e6a197322e8b9692b45a53339c678ef4bc8d8519733cc324214e71de25e5691b2fc2933cd73e43bcc91e61d63ccc316b3c4738648e71f24bcfb12f4cc32c1f664a5e0b748430c799466b8799e212f50c799ce3b83e47d8b739c798f10f90a31744857535c9b0324bea265a4e71e2568fa087946484d71a639c3ec50c2146ec4e96e898f339c788248908ba6b8d326c4846789f9ce5683ecb48a996539c77a5e0e755cb71575f43e497ad646cbf5e45941ce56a262fc15a528f928c2ee5b8758644a33c4b497333c44d651f20bf95a899cea182a4192c99a12d25784693a4fce71f2081644ba87514a2424683248d5a4b29d697846a361e21925a52f3ccd1)
(k 9 16 0x3cc244192ab86496b50c798c33c4186ab8f316a17ebcafa3ecd305284855734cc30619a66485ad732d2679de2b62b6c892f0dea5ebf85a5bd2ae2ae5a4c2afe898f303251366c4fd8f18f2262e2beb22a19ce19e3cc2d279879a86698648f30b2b525c56b3c431e4bd431bd28635e5bd5b1bb34e6656919137a31e5a54364d131bd11350c3327dad2bf8979e673c020ad1e232c28ceb1833cc215a13243e43cc978cb324b505f96a15a1332049d07d214c91e25b82a5551812d25a8b48b51131d664a66c787c8c90e71f6978b151c3bd696657717751cd09965ac16a75a5e37239c79b0a10f66425e738fb0fb5a5857340e75dcc2b4221e242aab1e30a32d5f12f1f23ac79a8e4d8c28d196a15b5adb916b3ec42d335cc2f2d0875ad65f8978b70d751c51c4bcb739c16e2aa979d62d2798649f6d18684c7b46538192569ce3cc50cf145c1694bce71963bc798a39ae99b5a2e8688d71552e679814625d2f0a496a5b99230c554f30b71e630ccb3ac2b65685dcc796ea18689211535e4316a999b2f66b46b468b426481a2aa96a5ec4cdad2e6c78bd8fb336a3a5e162799ce3a85f8c90bf1f66b8a192f01f4cf3245b843c9d30ccb12f2fceb0549927986782e9e62425b8ad3c44844e8644ad3c4d129575)))))
(br 190
(br 78
(br 116
(k 8 13 0xf3254af8b7292614e113e26459caf9f20971d6c0879324167174a516e858f943c698859770bbb02989920c29c239c39cf91e46049917129264861499244b56542b66983789b15b2d4664f91772b64c9ce2940cb55caa96743ce11e609f1cead8eb2ee64af21f22e257c5ccbbb3264864885b32615550988a527c6649897132414a65a1615b31cb39f28783accc9925f8858989e627c649a6b580a557d1f27c2b64f8de23e5b82446149316e2b8690529221a46f17933240aee05bae6ad9851ec3024f8979d608156c7b1810b9977164a3b3252992044d7357c2fc32ab64f92f1492b659cb70ccab6a39f215b5cc5689b39cfb)
(k 9 15 0x15eba91f0af3e56708cad60b5a322ea8796eab8ba89f039ace7c8c909534c2e6b3a6279821e3ec6197308b9325face7c9854e4d711905995b2d48ca222aa50cbb95b5d49c836836b5a6646b57508d99959d850f33e40cb43d854e479157091192302baa3615525c2dd731673e5390b5192798538b34441f266575464950b30c7186ad846487ab62cc988ee0ccab655c5d567464f90b70de0de4f829c6f31c464f30f92b661ae610f2aa9cb0a51830d5b166569c216b32c9c8ad0bf4442d628cfb16b2ee30d0f38434cf30ad2ee2364a92f2222fcc93bc1755dc186ba9192b210f1bca316b44d570c92fcb70c92ea2e630d193cc0f28c8c91460f68999606517e60c5e5573252f3ac4bc5cc3ad7944c3acbc9732fc62ca191345c336a18a19791935fc326a19952f2b99662ae4bca19793ac4bd8556462c978d5afe226b989c8ad3ed5f12f1595dc2e68c8c28b9b26978c98c9911244cc93917f615591192724444c98544cb307992a16e8992f3ac2dc97875aae5faaa3322266754304a986332254332ac93612e0b52bc9b09b30d1345c45cbf16f0c32fc2fc665b944d334445bc665113260da31d7f1192fc45c1b4bf55cad04a8c91024d8a909b784c0a2e30299844d17266cc8bf4442dd431432b57556ce7))
(br 54
(br 141
(k 7 13 0x799923ec5ac5ccf317e3e4cf0ef2f245c1368f9862ce5ccb51f61367c9a611317e47c6a55b30ad88ad8bf5e4c334c17e619921227d82bcc902bd5b34cb10bf30cb53a418523eaf857db15ccb50a30a315f11f30ce96145acafae609f30cad3ec2ceb5979464e1)
(k 9 18 0x1832ca55c39c2fccf15ad88678ad50c30a2d48c8ad174174f118516a2b4713cc39c55456cab9ced88b785fab659c619e25ace90c31e630a708e70bf33c7ca721362c4798e11b13a49ca222225aca1839ce92864bc79b9230a444798c327c738d719e1ae79ae626c5fb621c23a4ad0ad0bf0b339c59cb5986748f31ae0f6679e20e7444978f306197939ce92441ae528e70e717e598c28bf33c3ccea8aab0a758aa9673a47ca72060c5d59db10b99556c4710479c239c614cf0bf3e5390a19ce3bc79a5e14339c7995a2d62fc324b51ce17e25c73986748f2d58778648cf16a7984a86389b44c1c4b11434e4564c19e63064e430d114bc19e4c52f1135a4ad8bf2b4e70798e214616a5fcadab216ab3a222ce5ccc2a721f6569c217e1b1324c314e0e15ac7c857d6b2c42d647cc3324b50ad93939c64af21663e413e9c94a30c2b6409ce11f30cc93ece92bc16b3accf16b0fb192a182c51918f1923c9e61f23ec5fa726b85ccad86b9e61e62b65698f50c9ca661433cc6c4ad2722fe2fc4bd432a42b55b45c7d9ce2723cc50c9ca2e232b58c315a3ece10f90c90bf6c4739863ece90679921920fb2bcc32163e4e91733cc2d2d69910adb5a64447db15cc5687da92708444a49c216b5ccf335c1dc4448f11126cb9957286136978a19e6079524ad12f15a5f8ad9d27396aba8af8fb2f20a3a3e68cc30c31f27d8cd9475e55b074ace0b89d2738c919e1d2618f95e48baae09f1ce42c2ae59c6488f2d42e6d8847ab68598674aea056d0b2ce588898c28bf56cb39861312b6d1967324e95ac2d6748cf22e23d4309b157085867b36d8ace618b38b3a326156b1672868b9e60ef2c4748778d89d2b5850ce745c09b44c749ce15b5acb10cf3ccb5444d3))
(br 62
(k 9 15 0x6b81f28c9e61862c4c187d865992ba8baa5e75861846c951626483257333c569de5481ac8b12a08156426c2cc4da221669ca2619e2cc98a5e2c4af026d5b44422ebaaae22ea18ad899a623cca19392c45682de989552cc5d5731f62e6a1a5e549ce08595e4c4e73a45cc6482e67ca721f21f2ce852aea265190b99e6649ae0ca0cf32c32d7525e878618f304aae626cb704da5e4c9922ea33c6189946419e2a47ca1e9c9d60262b99764a9710b9986a49923e4e91132921733ac7caae3cc9c84bc9cae64c4ada6614326418e2b654932ba85995a4e5171e9382132cc9492e225e56af2186749ce3c82c5112723a439cf90c30e931c658518e93ac6b8ba9491d2222738749f232b2e27215eb89494c4e90b31951d96b4e95d46b8cf03299e798658a311f3cc9c8459d275829c7d95e2ce9c9f21923e479a36b981e45d4a49927581e5ad079524e70a4ab63ac39d313a43a43a4648b13ad710479ce1d6799521622b67491b3e49b0898e90f2738748234b31e43a4c95245488999e3ccad2d44e43a419e658459e6b99396ac14a74842c4c4e73a4b59430710c33a4cb11f3cc9cae65782c5491ad2045286b4f32542d6798cb2a41866b8799ce192748ee192b8aea1a12cc6b8eb0ba9ce97879946186186739d20e91ec4b8eb32c9c9362ea1552ae758b305d33cf34645240a2a498631c56c1d2ada9255cb49ce2d2b88a92b4f1)
(k 9 16 0x4c9661ece708995b45c99a222fc979ce5791b0444e72bc8d9ae02c47b30c45ce744444c9934c2cc13269962464519e618521e2228c94670834c679e61711f2b59d60b34bce7032ceb2cc39c614eb254166399f20f91e66b88c88db0a708e71432d61f22e6b8897b0a4585fb327587382d6c2ace799a62e84c5cd1132b64c57315f10f16b34d672b6c28254eb1de30a70aaa1673e459d9912a614b2b5238b6219e1775aca18464c346ce11191ae33cf308c9ae2fcf912f1e60e2579ce0cf3cc7c9a633225ec288115b3e4eb6740ee0a3614b9a1e708bf0528b5b0a4a856555664eb0b9a1e7c87c8c18b988bb0ab39e6698e74e4791491851e615b2ae2e9361ce5fb621c288826d2f1ce3cc39c6587396e3cca18658b39e650c796c41e433c7092a3e5390e71363cd116ac1c28881ec7117e7387c83cc7cace2aa73b0a9c95e0cf3cc39d1104a9e69c8bf1f62867c9a62e626c5a4d70cf0a33ec3b9c28d96a35225ec28799a61312546997117422cd68654810cf254af0f334c59c34ccb1e6c294967423ec2833d730cf50c950b999e34d674e4f10858f30a330c1e4524ad8a522c14e3c95e08122cc33c448815e64a925a9d210b2c41e24f88b92e14e2d4af32409f08f17e4096b0a711e15eb5ace989d2618cf04f9d230cfb0589220b12cead8cf30cef029c7798633c204b486791f4c49159c14e67962799a61570b550c048b2a5a91755d49143179525652cc52455d7916550ccf17f1f6c28b79434c416a898fb12f5e4a1ad20b51a6488b10648a496689a860810f2245951f6292bc9d22a41e418645d495d432a5a9a637a245990b32a55756ce70879460e71f62d4e910f28c91384ad))))
(br 206
(br 70
(br 120
(k 7 13 0x1595fcc28c1ab611933c33cc2b36645670689e61a2a18b3a5eb4868ad619235c464a195b39c45ccf0ad2caa197317f34490ae69c8b9b0a5b8679961a26156b12f0cf59cf322dab0a715f2ce56d1715b19e3ccc30cf242b595e2ae1675a5391963ccd30d115950c3cd6b0d14bd3f)
(br 78
(k 8 18 0xf31c239c8c8738e11492b659d5f5cd2f2ce3cc34d6b725b90d32323cc73922292d2859cf366421eb395b4e5e916b2de2d6cc93973466456da50f34649903ecc93ac5ccf30b5a323243e48ca2616eaf8648d6b224656709c9f25f9ae0979f6b98e6a327088b85fab62be7d9ce2be4647d8b58fb0f32ae8c9f22e6292af85fab655ce70e71e669932c08c08b5a1e2421f273985192236dcae60e748591654088ab650d3311945ce70eb0eb6544c99214339c39d7335c69832cc922239cef0e71ad464a4999119614e15644bc908911e61ceac8acb3215b615390e7122c89a2173324689111131134e4908bf1214bc50c5dd392222de978ac868b2ab996673856ce735c39c32cccad64bcab9d60d5b0ad09912b20914bd491a2146565993842721e56709c9a25cd2f3cd55)
(k 9 16 0x73870a369c8739e65d811e9c9ce12a708f32bc344b383e4fb46c908709832bc9f94634c0fb6148c9c20de2dc7089b3e47984fd592d2614b9859a3256ce71691733cc7786650f11b5cc2cd19384a31432b69c84da5e292569ce32c67828c664cb164378618fb47ce103b973384739de0c9554739193ccaf079ad62722d27998645c7d85ccf33e445c799ce6985f9732aa1ecc188992f1ab60d851836b45ccad9f215b28655460d6b6ad2127e3225a4aa95911f1e6485731216144d8ac8b72fd990b335a196c2851b328c9d63c8678332879192365188d88c9463587d88c9960de518f270832c21e2c9461f68d9c22fcd71331854e4908bf0812b444c90a862663ed2f0bf143484979764fce70ad0ada226184c9ce6980cf46ca30a32bd191a67992219e0fb2b6464b49851f25d845c791854bc3d88d946658538459466785d9a27085f9a61921a2518518d146445cd33cc484ac85cd854bc2b2a195b45c14345c9785ccfb484af27eca8aa8aa95b45c8b09b1f64c82d289a725642bd2f07950ccca663442b48b9a6738908f90fb61499850cfb132242b5b322ca5bcb98b9b0a5a41ecc18a74cc2e6909855ac2fc5ad216648b0a192f1e6458a33444653f3ac85)))
(br 86
(k 8 16 0x1211e22423443cb5a6e55b0e737259874af24fc3cc15eba9ce0ba992ad986368ea2664845ac7393315b30c6d6043cc26ce70c91cec08a986d5e4678ba05b8d33c406f30c793a41e2ad9ce1ce508eac284cc979ce11139cc30549f6648d316725e77844ce734430c648d13cd690f319e5e41e6698f15a42d256d1339c30c788f30bf0baaae5a51339ca90b33a419278856caba26739a2372152b48a10d13c5851532ae196ad83a5770cf54c5dd5743c0cf39d75465496543243c4c319e0409865f8b59e20c31e4c934c11156cbf2920d133c1f6b9ad22d233c7da862f6a48598ab992122888c756d1339c19eb386794679aca10f0c31b4e900dab2a5e788ef1226894a2d20c928c8c851b2212f655691d2428cc97906d604c293a14219514a7da5e0f68c8e9244e1)
(br 202
(k 8 15 0x32238474ab65bc38464ace0b79791832ae5fa263442ae68a86c89ce1ce2b6648ac98138450ceb0739d61cead839d5b1d64fca10d19a22a4eb2ce4fd75065ab290854af264bb2167324a516714234c73b0a0d996b31ebab7216e3849c9421392842856b604f95cc2a6bc96b1795cca48dc8a109f1ce3a47caf26455b0e918538464ace0eb55cb383c966292ad8649a22942e6529cd12f272509f2baa1e1d21dc39c9b1595cc3ec43ce91563245f8799a252856d73070ae63a585097939384908bf1a21f642ce91cebb8778e10e716e74af64b8858c595b30a326bf8a38c35bc5657339c39cd30c33bc4bc344e73cc204245852e6344e12cc5bc539850c93a45f861aae242b98d13ad55)
(k 9 13 0x1331e63a43cc739d60d3604f90a4b4264845c9c899332c2864d55232ac856d73605e917716b17356d8105fab6302b9abe4642e628ead9193e457c8c8798f95cd995d447c3e4698e70fb3855b175465850baa42704384749751ce34d85555cd050ae619b2eeb999215656c7c8b70973250f0adb3622656c7dae67386b8c09c239ccca32bc83bc25e539e6558689990f25ace11d21a21ae5f8e957c216b99d21d2af87497ecc85f8ef2a43bc708f3344c911f292079192c1ab6614bc8c938477ace30a3247c9d21d2c88778519c23a5553ec9c8e10e145ce692f0cb30c791a12923243a4e686589f16b3a4c96657515b6442d67481e448939614e10eb30c1c2979a2aaa1e1d62dc31c658eb16ea98cc9e60eb3cc56448836946708f60a31227093e1d66182e859c5d604ba9f28c94a073ae659cbf873922132c08a215b5ccc89590f91ce3855f1e44cc8b82e8e1614644b9ab2dc83227d865a1e0e92ea7d8d15cd5b18159c3ac6591b1d23455f11719934559324384758302889ce2445bcb99e614e244e156446d5f0f907991714e3ec5d3856746434c39c9784c8c93a4709f633235c698c29c28b8978a18e925e7d9d617339c708b995956c2a42a4993ac36879b0a99850ce70e74441d6cc9e612e3acc9199384d1555ad))))
(br 214
(br 86
(k 8 15 0x50c192b99693cc286ba88b8c916279847c2bc67ace7991130c7d9a61f625e444798b134411134d6930c29c6199e77817eb98d38b7162ad8b4b06ad97115b5cc6c55305b97322da719764d5b2deb2a2688822c4eab6306594bf2d22c479afe2d2ba889858ab6066c7b2bc69a2623245d751f6b285a8699a20d333289992192baad2a189f97313f54c5cd4914957c192ba9431435fd690b897545d314bce7057ad21f63245a87d8b4992c8ace2d2988ba9855241672865a8da275810648d12d43248508ca924883ccb321e464324fb122369462c4e1030d492cc9f82d57309790b5cc1ec85ae26490f063a66af8648b50989927895f30c16e648c33ed670788649b15cd312662924cc5cd315dc9faa6054d0f186a49730cab06d499257c6a47da8e1866a4325490b5099b52524c91b5810e715f2dc6e511614192368618c94859156ce9)
(k 9 14 0x2aa3ec3ece72363442aa24273873ab2a19321028c8acae6738759863e45dc2e673a860c332ceb14664854c30c7d9967585cd331f67396e46c3247d8b3a1e196af828d772b254d430b746c5d46432d55385751af3060b5324878fb2be345751590bf5540f663ae6153524a1864c7b07b3ad55306ba9ce1670a9a9287aea564af83c891554e14bc30aaa8aaae612f554b3ae22aa39c489191a6ac81d65a8d11ceaa85c531286648d306a5955cd6705bd33166ac8bbace54d195d4f30f313f05d25c2dceb3241e44c9f21815cc57d85384384554b710b087ace326aaa626483e4650ba16e3844c8c91f23c8ad9225ab2a16e2ee3acad84daaa648aa859ae6738b997116e1c22dd7515b2625c4c90f91cec2a1e04d8eb5d4c92fd330b98f22044f89315f51c5245cc5dc975541955b39c24c30a4b8812dce103ad7357c2be5dc1b49f1ceb9ab6649f6748468605731cd2b26440a21a4956051915b3225d5553846985f8b399221e56c32424891554b502fd73325333a42e66195515b344ef074a865cc2aaa38aa874aee1934cd7350cb31a939a4cc2e6bab2a2666545fc915642e6d49cd2b2cc86fd33152c884ccc892a5cc45c6d6055b08bab65cd3f39d11))
(k 8 15 0x3441d2908d16a4988a9a921312a454d496542927894a1e61e2698e91ceb88295670f15ac32c748e156c5c4e761418f6c5752d6704d32e22d6d48738f3344f11c2b28ca85287492f655670f3286a985288d3441435c4ab95b23408995298aae56c56d85054aaeb8b2a738618c92b61d2384a511b51cfb644262ca8f11673443166e465d5b5dc6559b0cf54d490e94843bc708689e252859c598c19b956c988ea0e71c23a55b0e119eb38d112f1573a549655791490e91c2b38708e70b714a74ab6c2825ea49ce1cebc8fb12f1ce788dcb3216a70aca878678c91e61863ccd3056cd130c344c93c428e54d132fe0b132a889751112dcbfab62ca166ca868b325e54339c05aa62408d130a18f215674bc60c43c29567344a3385690152888cca86b28688a9286b48b29952aeba9ce1e216733c79146798b48b138519)))))))
(br 136
(br 140
(k 9 16 0x16a3d84f84faba678ae8498da2ba6785753f2ccb118f09f164368b596616a67ad22ea5b4b48cf2946bc67861863831d69294bbae64fc142b98b995d5accf29c4ed5d3dd1b0de6795abb81bc952ac2ac8d0b59566186784199eb5aee57c5dc6793e2ee5acc35cc2be6797313ec58578bb9172d61751bcb99861776bcb9aba67ab65985dd691692d6678b485298e2cc5ecb997714e67ab218e02cd771bd172d667afaa184388d0d12ac50c18647ab627e2b6cc95d28468c63ad23d85cd8f1735acaf9662ea15b5d5530a998eb48a48a4b3a34577294cb38427c2ee33d6709dace11b59d772cc24465b1614e33c4fc27d770b51422b4cf2cd7308baee31a5a8599a22fab5a8618632c688b305f49105d10a1459957427c59ad256ab6709a616207d2c41965891e35d5d11e0da4d8376ae962508a30831ee5d4a7152b48f610f2be2b6a39621629d85755f2ee4996614715d57cb332459c574575672be2ccb99430b3b1ebfad214ec995615f2a6c98b6ab618b19d45cb68a71a2baaee22eca82a4ccada54c166b6aee0af5b55b6442eece95b56464431c1eca711e2bce1043aea2bccb07b3dd6929459c33eb398b2b68b856d175dc62cbb8b4af62ee5eccdab6ae99e71832cabafe11e13a23cb697e1490fe08f5b49d2fcb356c5d444c2a69996b62d6d16d18f5d4d70cc8d157d7f16950c2fcc30fc13a6384fcd717e29d3b15b28662c29d6d54c5bcc798b2fe5dc5fd5f27c63cbb99e0b495b5fcbb8ba97f5b4bf30c6b0afb62156b489d0bba7ea484f84fb165dc6194915f60d9902be89ad66b5992d2b685fc62d5318b2dc2fcc319ecc82fd834fd5b5746ac2755316b2be5582cd5f09d5dca996e13e2ccc315d15d57c31e57c9f5ac63caf956070b06ae9532be5b84f986cc827d5f2d6306618ce96b54d751690c197f2dcceaba17527c53ad69f863d7514e22629d6b0458a16649faba30ccf5cceb)
(br 135
(k 9 17 0x15f2ce1965b8ba83dace0cb2dd5d0bf5ac574b593e9882fd7716a196ae85f85996a6485a8bf2d64fab62ee32c988858a716ab3899ab65282ec20cba89d5ad3114a0835accf1930ad14a34d0b034d7315a20d0b33c1955d4c719317315a98ad63d86985699e344ab59c10e68ab616e15a8b8b98c72eeb485dc68885ad2b3829d675cc23c5785b9a2ad94a26616eae8c30a12b53132ce11732be16d1965947915e528658ae917664698998cb14e1962ac85aea2665794a0f62bd77191162594594c8a1659ace0ba95d42ccdace0d31575744bcab22eb3b1667808f45ccc8d32ea8b8ba94e2bad8956c5855b062ee156ba8af4cd6713351c5d4c1aae14eb9a620519c22ca678cb5745d45d458b2219238458859acacc8589968b8644b10d3234529a2ad9c61862e6ae8306b98f214e4ead62e61692fa2c5995ac5aaea0b52a65cc68b5617762c57d7315f276bf866d735f4196619651e5991572a6baa9219616e2c44faba0b9afa594b50ce16a16abbb2ad582a6a496aba85747d274274d156ceb)
(br 175
(k 8 13 0x38d930f75a42dc4cd7316a2665acae8ccae65f9d62ba2d4cf0c70c69912d4e118e649a32cce10b533c3dc5accf34d7335211a32cd10aea7e5f8498cf1933a4d70d3064a2e342ae8d1023cd32d2ae9c22ba589660cb2fc6acbda66344a507b2ca5eccf38d670294e92d42e6599c238c5947b8598e3384384a545c2e65f43c93f2d4eb0598e36840bb196b99c219e2fe649c6bb870a7e2ca5f460ccc99227e5a9d6aea9206597e4cceb1a62921a35257d0b98eb5f4b2b825a8be827d7317eb59333a42b4999c60d33845b8bf3455b)
(br 180
(k 8 13 0xb389894e5745797f2ac1d442ca55d422cae92f33c5d42dcae85499e3ca61ab60c36649fa622bab69d609996e33ceb35c38cf705a90b3165ac5fca197326cf308b2fc15e5684ccb99ee664830ab0bb92a27ed18cc93eb98b388b16b1567b8af1674fcad2cc2aca18d1863952346cc95d5cc2ac9898b0a950cad29ce112f2865fc5cc5fc5195b45c28d330dab5a5b4855d4316b385fab62cecab3219d59cb28f7574e30bfaba17f5ad731862d61995ac5fd335cc5fd5b09f5b45ccc30c32665faea2862ba6b8ae97e18b5745a86756b5cd5b4fceb32451c9d96b15b09daee5988f56c64ca70ae94e65b2e2b66882dc6594e2ce59ae613f5cc2d567056ab6478b594e15a65a6216a152538be9950b345c5f56b2b41b4599a213f5dc67ae6a19c25b411eae8bf0a728667850ccf45c23cd138c5cc5acd717731618b26d171bb0cf5cd6b50c15e56ace2ee59cd13ccd3)
(k 9 15 0x15d3261e6524a31362dc4faba54c3cd6b4fc1162542d55d14610b22d6b3cccf2b606797759c9995b65417ea98ad96733d5d38c4bc2b44aa622ee2ea98aae54c64c98ad67345689d2fa67418f725cd5c5315742d4a996b4fc09b674beb5a5246655d56c186a49990abb4ab894a18633256d6b15b5756d3a42cc2fd5b02929faca27eadb2a152152a4aea5a842cc197756da30a318e3324fcba93e19935ccf1992fc54d715ac9984ccc5b6239acc93f1b10cf27e5fd995255d3ac166166548d199529d490ad8baace5482cd5b2a659dad6c416a4cc42ca72a465499b5ac8861861ace17d3264fd675acadb322b615633c2b64f8cf2cdb10b3332538184ad5255d38415e525770ae96e2de2bce103691e26c5f98638d5b0c31c216e568e317e2cc2b45f8e35dd6715b5b42a459cbba2e57456c29cae9c62d616a30d5b15b62c2b655cb5b366642d56750c2d464a92569c23cccf18b2922bc3cc33cb7b4630c68460d995745bc578cf1c615a5fb62b385b8e318638415a708cf2d55b09f020ca9332569c215a798bf5ad3110b1860cb5ac54ca72de30c9f0be98b5bc6642d64fb165259f5742ba3856f56c5dcb31311865f855d5d32214329d6505695d2ce59864d0b14366ca704194e2cd6b384618f71e6678ba80d759cb53cc5dc29d65384adb2a0a91a2ba8a9ae2b5816a5b9d22d62d6538b5996708419493cc5ad715753f5ccd3)))))
(br 116
(br 112
(k 8 16 0xb98b389fa3e4a82551f57c262a09c626205995eadabe2be9f8912b438c5395d5542ce0b330d5f2b425e57c9514c1fc3095a598638bc95a8f8618ad09f2cc770b590b2cc7595b15b574835cc47c2cd5f19911f30c2cd5d5cc27d5522431c31d5f38c2941c685aee4c49f94e648524b51490a72663326199219256d5d5cc0f28fa82332aa9422fa12a7195504e8952cd7304895a04193e5988715e2dd731c65a8b99551c659d411162fa618a08b50ad8ad27c56caf1b42cebea622e65048947c2fa5ad311662ba5cd3f1f2539a632e112578cba3e0a7225670b394a2ba4499614e3bcad05ba661225a851cb565d5b042ccb09d2dd331532d62fa2dcf90ae87592ab5a6209d3aca529c1f25389895b34c29caf2d57301e4932d421cad17529c224af0cc95e29c254555991e4a538d0f)
(br 124
(k 9 15 0xbe95d0524b32b64f8c715b16b294bf07ba262fcb72d414ab38beab617515eb98b9a922eaad85997359c122be8a494a5f96a618634bab2e17d255731b9226b69790790bb3dc578dcadab38372b6ad633a5d45acdcadab38be96d2ce2dd732fd4116d2ba5ac0a48ca4f92242c3b8bf1e44d8ad8b597e4984f8b717e5b4912d42fc2de55cbf1364f95f22d7d0b516e2ae5ac9f29c28e5ad6d2b613609565c57c9b44c24cbf5f42bc53ace6180ad97e4585f986b5856c955f49f09fad6254c782456b30ca394e15e1060791344aafa122b68afb1e4f8b6a8e5a84882244e8ca458c314e0f75f4654792542445e4be92a2fc5b44a88929cb52dd7318b0955cc19d31eafae68982d5c95b4bc82545a96e24d67504d30932f22b62945c4b6a8205394ab6ad62d6ae91216d22444cbf9365cc5fb4e2ea2fe59c31d5b1672b65f92616d2fc5295e2b63264d9a65a8b994106557444c4cd731132e6c597f16b2fc5754969cad816b29d7322669869ab611329256c795d423c1849b2bcb52dc5acae8ba8b595f5cc07d5f45aae6aea262aebc829d6b2ba5045ccb55b42d453a9216b316ab89da925f851cae8bf5f4b69950b32165b5750b55e41f45a8bf5ad5b27d0f)
(br 121
(k 8 15 0x9fa3e090846c9f174b326c448a489091252aaa18b3bc2eeb396d47c2fe35c6f10650c20caf18b2865fc77936aa866457ada6a456afa23e3bc2bc9b0955dc4d8af5545dd49097aee2bd672cc47c16e8f97f574574af0af30c5fd6b4c45d4bf8b78fe47ceb054cd72d42d4af0af5ac0ca579865285a9410bb54c16a8d99d574b5a7eb999216b2cc2d65982e6aaaee449312bc0bf9d6b996e1af2dcb30b32bc5ad3122c7b87582d461b26528255412d698841aeeba866c2dd532cebc8b9967504b5a7e788192b69752ba2d6b3a8216a2da5dd412242d42dcb388daba5ad3f0ef30d7311f2ce1732d53f64c5b4ae8a0ae25dc5d4aeace05d89b5751f0b3a825789f5cc5057d02eab98ad20459d7d1672251f1de618448ad0af5cd6b4c4d3)
(br 133
(k 9 18 0x2822245dc12a575414fcbeace0891a6bb85f966b98418d317e05a8f22f64a89d17eb99d617e5cc1a6538b55dc204b9b5e0f116a2ee69ae6c9912aa8ab85aabe2ea173254908b564c2d577332aa89087b15e38c5ad995b41e478835c65b268786453f3325f88d93f2d5672942aa5f9330beace0791e2b69022554116d2d454c05a97eaeb162e216aaeae6b5863d732de5dc788b516b34c5acbf5540b6aaab58c5991504ae97e2ea5a82fd6b2ea69ace5ba621a61a6ae869c5f96e32d6b09509f91b704a52ba5aab619917d5756b0ca97d2545cd5d2d4c882ea759ae0b535c12a4f96e2d4d73ac5acb795f15e4bcb35cc2bd7715d0a75dcbf0be96a15e2fd5d56d550a9ae6664ae8b89992b62aeaeaaabc8be8ad9591775757315d14a3ac9faf28f8b79532ba2faad86755d5ad310af96610f38c9f94e2ec16b4fc9894e22c4986b90f2ccd317e27e4c42cc2ea9894e2ee5fa1e57c29d7d0b31ae4c45ac6d4ce94ebbae6ee8ad9311663229f8bf2dd67042a825742745e4cc90a2e82bc852d4204ae829c5f99d4c5413725e417eb3ae21934c4ad9576445ac5cdf566445035dc92045a9711754ccb597916b664750b99d656ccc8ccaee2d698afa0a7664a55b4c917714a0952ee2d4b31972ee15ec999522426ccc8bf295731731d62be52a3e1a61e2538b68b6ad65d4bf0a764d670beae623e34c2e2ba91b2fd671730cc9712fd675ac5acb3aba988cd8af1750672bd7309f34c664b98d30813322d6b6aea2d61a6bea365f85d51f16b2bc69c8d8b69835acbf57c5cc204bf040aea32c4d9e22bcb756cc3)
(br 100
(br 182
(k 8 14 0x3c49090a5744c571029d6b43c4cd5f013e42b325c56b5cca0bba29206d6a4b88afaba1ee3c53321461b5a0f12ba484485712143ac9f85d524b50509710d4665490b52ee1427585aab63685aa62be82844daee2be5dc9f1861725a8b927c5d4a11753324d85d93a2ee5f8c33ac2d46b5331995745740bf7d4be93eccad617e1f45981b4930fe5689b30d5b27e1862a6998a9a825acae9714c4450d69712425a8cc9215ac26c4589d2ea3dd3317b2622d42b4b314e16a2e698936618cc9212245c4e4a823a8999790f15c4cc8cc90f5aca087897115b664c31990cc95e2756b484a5)
(k 9 15 0x15b4c5b15d45ccafb522ee5545d5732bea48a484a94a24230c8919506c55f6b4a4986bab3a2622e657c224adb62d68448eb2b65542cc75a92caaba0b390a6755d098b5aaa9b902d47d10a255ad32a2954915d6a58d05299d19d655491c557579061943292cc8cab3a0950eb17b2954905aaee90b2a0734a55ccc31cd5acbdb32aa84fc6655b2626c5c50ceae61d6af95517333257c5cd7b46dad0b9ab652456d551493ad9557459c35a758a0a625dd552a6b99411d638a6b5312ce38aaf8d8aaaae84e8ae85d4c46c59515d4fc30ca55258d0b3b3256c635f51d5061b32524eb2ee56d950c997711b6355528204fb324a8978c3525732947155d5e41d7e41b44a8b304ab629885acbeab6788ca9792ba15d2b64848993eb585ac5f4caab6bb85fc53ad6cd9861d62ea332bcab65ac18675ab2a38b596716b5f4bc9594bd7315b11f0aea62b581f4aead6ad93e04daaeb996b0b52baad85755b5e5470ccaf25253b1331315ac3ad794bd0f0c30575995cd77027ceb5cd1317362c326978c317133abbace1996a55b19905297e56cb9986a4abe2be262ae8ba97d33ab387593f5e541774574554574b98bf56d772820b72d45cc5fd331ec5dd5d11b5055f0bb9732dd6b15b13f2ee50cad8f65053b0b5b2a2865553b09db2a2e65756b56c56caa95d090aaa56d6b5dc5ac47d5d57c1e4cc89d0b509b574b98bf56c1995e55b5dc29ca08b52cc98afa0d75ac4189b2be2f2555411212925a89f9312ee5394a4f8b595f08d9415dcbf8d58f717eb79730a55acccaaa177555792b22924c57d4bc2e65282951357c57d1f17f2e62fc57d1f5dc5cc8f9d611b55d3111308f913255730b71992949b0af9365986555d2245ac57d1b2fd5b30da5))
(k 8 13 0x2eaad8adada3ac2b45c4d4ada5ccb309b09b5245c4a4ada5282e23a912121295731751ee242528a48a546c9b5542b25f4cd96b56c5ac52a622d6bb8bf9730ccaea14a8d890ad6ad8ba95b3ad5f2fc16d0f252a262beb391f052a3ebb8ae9d60ad1b44482846d294b50a99672d6989772fd4104c4ad112408598ce1ec598b59d61664493122c2ccaf6ac7b8d69492622cd751930baaf664c14eb9ad62ea1bd5b44c5fc7b95b2ea4d94a78859d2123e13e2d41948127c5f9420ea242be95a0931364f92a2be5d4891752dc2fc0d6408932b44495e0ad3bc2dc8f0b52bc7b56c2bc2dc51c9f2d62d8874c4d3))))))
(br 86
(br 121
(k 8 15 0x1430af47c2ccb59de0af30d7711f1de9f88d99e26218b3069895747ca19930b398b47ca1aee06195d2dc2ae8f93e98820c2d57547c4fa7e3bc27e5a88f98657816a4fa3e2164199eb99a6062cd332c34d674c44fc16e98859caf4fcc916715d2ce5b4c92cc678b68bb9830b715e325731c554ca3aea2bc675675e53f0be84aaca5b8b395d2bd3116d0835cc5dd8b10b59ccf34c1061a2baa7e2ea9889f2ad1f50450c2ea5b8b507b9561562bcc591664816ac78d166c1c55e57517963c5797d6ec192a095d2ce3458b34d1f5a459c4fd430a52cc3442fa5e5c11a25b54147cf1)
(br 119
(k 8 15 0x28e0d317b5d57755c51c1472ee36afa2fa8c8594d33c55756c978b38b30f11751962cd1956d6b05f4a3aea6588cad6b488f8bb8c355c538b2ad614e8dafa236a09a61775f4a097e5a411227cd309d94e2d6ba8ba2d654c574b16645e4c78baaa65acad94917d29262d5d46d1933c28419661a3211b504464c31bc418a08c32fc2d6b6a1e5285e462d5d15b30ca0b322ee276678594275775741b46554930d5b34ca1830cbb94119eabaea2ce2326794327e5a42e64597718650cb2ab6b585e4ae8aeaa61522facc95d5ad190bcaa62a627d5d17715b54d6b5cc2ea678a9af22ee8fa828d82cab385953f2ee33d792824cc61ae6979922ce14146cc905d49d17529220d9955c2eaab8bb906b58b39531735ac1775746f33d1b46430cab95b43ce1)
(br 113
(k 9 16 0x14e698599692b678869a1e1652fc539162a52f0989654bc5993f26c9d85fab607931c538a9ad24fd4317714115b2ceaf98e28659c5053129c1654fca72a410e5497e8d99209b4bc8d84bd1714e1c845d2f2f25056d0a709b4bd4309b1423248796252824c4c45056516a6493f1493dd2f04fcc913f162294b29e25f51750cab057c29ca0b160f25a9732ad2f2760f2bd85945897743cb9ab62ae56c17729cae992b985d4aea625e4b69655045055f46c2da6481bc690695dc588c95f43257350ccf0b98bc9926b4b88a93329886496616a594cf05b5413253f045a625dc57d992eabeace978b382fd675ccaf8cf46c0d32be67a36ad81e429cd333c2fa34ccf56d571671795942bccb0aface8d843d5b55ca542c46c5dc8d821ccb64cbface19216532432433d4114abaace10f18d5cd675e52f17b14964cbbaae0cc842aeacea5eb48508ba94106d152b48d19415cd2f16546c34c504cf21eab97d067a36aea62067afa3251b56c11734d7d50ce1)
(k 9 15 0x5c4262538ad88914e5baae22ea19a625e5782ccb72162da64aea05ad3134c34c34d6506d5f55b55cc302d653962325431969f86482251915f2cd5b15b5cc2bc46d5f15f56d6714e0648af9668daee15f5d4464525575f55b47c29d690578b34bc1922ad7316655d7515746d3109f0b591e2eaaf8afafa16657ab62be16e5f48f59c16ea084c4b72d42dcc315f1535044c4c323c0da2d55b2e654c5055f27d1f0b7066d5d2ca336be91ead8ba8a0aca26256d792fa8f8b988929d57098afa2b6a989327c68857a2e2325b88c94ebb85d4bca7e2a6bb8b2898aa655ae633256cb997d5ac2ac325530a74ec62d171772ca2dece97d5ad6950cd308596616a26253a5e232216878c697d34c6bd750cea825a41ec4199297ace106ad8a08b38bb2b669a3e1172fa29c5a56b05596ab99a60ab5d45782cd4906f1a64aa2e2925a8698b51b51950c2fa574bca3257c2beae8378ab50573027cb55f54315f0a4aea292ca9652d457c156b9acaa0855d412fa16ab9af28fa366783297d0bca3e15298a822d608929d755a416e27c3451f504ab0b70f641aee5ac1844f9562be524aea7e11620d5b0d12bab485994922422429cab295191690a55045245f4a91024f8408af574a117308313e1d4428ae85d285310be8f6ad85495d102448ba8af0af204a543ccb3841925acd31964bc27c59d190ae9675dc8fabe2d62fabb8a9ae619e5a45dd6b17727e33d534645cc33c69aa62cebe88fad2594c950c57d2f384f7))))
(br 186
(br 121
(k 8 16 0x3457947c5cd6d0830b71aed78549930a95a413e47ca929275ae61662925284f8b73ac9b18f3842dc16697926294d155459ca18d70d75a4778778c596f2865fc77aaa4d9a90ef0859526b89f96916732ad69492d42ce50c42cb36656b1670aa96f2a4d71dea084d986b99921361963ac3ac6584bcb359d415cc166aa85e459a828f9a2558d191f075192aa859d532d662cb6823e3a85ab5a44aaadd9a9054cb2af28f98b2da554d11551572aa988ceace38ab6b2228662c77850dbb31618f5e4c59a28f861811ec79124fcd159d6914902bc9b45d432aa59d7d16731e2ca366b38b51a28fb1e5aca4a7e1ece5863ddb0578b72d53f6bc47c9fb2623e13e2bcb38b3a7ea084f98698827cd71367c82e51f33d7334c2daa48950b69022824a869a92dd8d6b5205e4bfad22945959b47ca4bba14ab69a21862824a862c95186d68d6ada16e689495ccf1)
(br 141
(k 8 16 0x11e67859cb30478b32d4618d134c2aebc88f8ab996b98a99a2a08345672b6af856cc3282179664cb2922825e4950ad9675dc13ea0abe0c359cc59735acb3065a7e156528b318668a32708af829cd30a9146214bf42c2aa326b98ab82d5ad19b2a5551315cca74bc2aaa0abe232504afa7e22e42cbf32455c31cc916757c5051909311e699c22b666c2a45f4cd9a11775b4b52f2aa8bb8a5554295a31af5ecc5aae594b6a822aa51c23d5707b56c2d48534c66cad97e1792aecd864a5e19b594aba822cac7ae62e611eaaabe679c62be11e5cd431af2be2beb9857d1950419eb996716757cd32ccf91552e60cf54c33d6b4644645ac5294e5f85552f12f2a6538851670ccb3aad8d310a2e62fd555acc90a10719422e68c8bf33c232678d32c4098b4662ccf55caa8aaad619eb984295554cc9504ef)
(br 151
(k 8 16 0xa180c959ccf0ab1ad2545bb325250f5cca70650a150455455461ae65a50f32c32eaa9667089897e1c210f384529962fc5a4528b330cd1167059cc596b43ca75cc599f21663c4f70a309b68c262878c58bb0a52ad5538466c5f85f8ce4fcc90bc88b66c28d8b33c62c3dc5a83da661ee4584391726cc913313145c3245b5492d4ab1732da5882958f0a50f62ac98a1e1462acc93848514118b43c3162d2b9a1e2ace132c05499698ae60a71692d593169166295730a333216ab885195298ace859c62aa4c45547185a8aba825ad3162c2d4bcafe32c2fc55d412be29213e1c8b48a097eb6822cbf28c5045f93316a5b85b95264868cb515f504cf44c5a4aaa860b8996cb986758ef)
(k 9 17 0x46412a53ae60b9a1e554a72b62ce2ec17356cc32cd193843c4d115b2fc5ac29c98898ad621678ae61e24c433ab99f2c5868ab6698b5843cbb0b9a1e5f56b16b464f92161a2ad9ae3520cf29c10b22cc916a6bae60ee21654c6cd490b53e4588b95cc47830d732cc3e4d485aae66ba1e28242c9b07c9415cc50531053ae66197e0f90f95aca9ae61666195b0c1ab65fa327586888c9d61193848305aaee54c345172d6788be84656b0b2979102b4955344e10d12d6789a61d60a72a670a320a7464d309b1a27895606bb2a3ac31e9faf2a983e4b131ab5ae616e2d6679530e311933c464eb2ac179464cf067a32708708c91550c9214cf38d9b04fc4f9d61c23256954c5e45e59b31e2a6b599eb9946a1826216757c1e50f10e52852a7e2f2ac94738cb10878224b31e4548b98bba1e588788a1204224bf3bc2fc1e51921e3c45b93e28c8905b97e548b508917e274691491525082dd192be2328796228e5242fd1f204eb02a4eb292b68d11ee529860ca55430d970890af14e27c27cbb857ad24fd9745cb988b8870aa9125b9a26984f8b10b134c2923449d2ac06a275991e45241621d56b32a50461b324485cd9d04f9164188b94157c55949085344a546427c5ac294b9aa651ca709f28e458a09521121a68c8699521196655f45c11454973112618b990218654c14abea2ea49420a7186759310a316e22e51ca703a8b64f85398644830c689d6102449312745585247b0652924f8811312ac5cc3ac65112619422d632e1125255b089102c5a2e4cca08429a252a1e70852822e30c89173275990a5204e12e21625a82aa599313849f8504539c22a4a52ac106214af94a21cbf0e109d0e32a51716a112539a635c5c4f142ccb))))
(br 66
(br 206
(k 9 16 0xf61995644088782049f5cc8c8d15acbb05e5992928c90f29434ca08aea32344a195e14e15d14a8cad6559c209d0af284e11560cca32708554e12bc64a860ab22e3e42accf50c8b0e34fca30539a60a5177574e14645f8d11ee2aa2d23ad1918b0418ab29ce10d114e699335cd4306791750cbf8d13c443c2be459923325f84488b2e650418b5ccd30cc9d634d1929c1a6cc9a2708538d13c5572dc13132c9894e21e65ae614e5796943ce33841c68794133c4c4b997e1c613f13f294989c68b96b2826482ad733e438cf70ab08b88b2fc22ce30af29ccf0bf2dc2f27189b324689e22663442fc1312fd991a289a821920d15ad551795a462d4122c9f9d62aa77a5e15529c234b997e2b6554bd8bd97f1775548c8afae6ae86855d6545cd7932442c524bc992344a511708b5cc14298a8214a8c8ac8d3344e116b0a75ecbb86855d3245ac5e4332adad654cc95cc575190ad8cf5cce10c597e384385730e15ac33ca515d2aa5ac66573325413bc34cf946c0579dea0992554352599e208b912aa82bcef1652da5dd1f0cb1deb3a8223eb49a61c214a1de5c8254ef1412bcb30ef26cc906f0b914162c8b34c2ce22cb596678ae60a52dc146294f15cc16e69ad21a6aa85a4bb1662dd41344f3)
(br 216
(k 9 17 0xcf3243846495e15e558688f10aa9c2b9829cf10f15cc689a62aa3328c8465995cceb2dc0cf26256c1663788594e788539f26982e6459914645f8bc8f27596eab8112bb9310aea321a6aab3270834c2d2cfa3270a860bc95d46459c5595e7081a257489262708ab34c16e8c9d63c47bad61a615e1c229cd35ac71a16658b485dcf734411f3456934c6454116b09b50cb397f1561126987b87b96a34cd155447c5c4c69e2d48a196b0a519eb88ef2f2524c5992192578579565042d6678d13c5ab14915e1162bc689e2e7864864ad61362ccaaaba34423e55a82cc8f7068a3e26c7782551f33cd35ccf30878ef59c5fccca9216538c779475e443ca095f1475a4af0cab560daaeed5ae22822fd991995e47c8648ca9992bd695cc2fe1d6ca97708128e3bc5dd735c5551733824c5650e30b9aaaccad2d684c5553dc38466c5cccf16b4c4f1173067ae6d7aaa50459c3e57357c5540a529ccf3c432c719c2578bc8b99792d60ef5acc91c2aa871abe262a0b3215f38cf76352f)
(br 236
(k 8 15 0x5394706897629d6b0525192ec294a727c332b5850902294a395e2d6559c20aa9c2b58458719561926785cccf1c2578708c94fd4328c1a25a4699552322d6b9a8617316931a8ca8618d46459569282689c20e11922fc69b9e0e14645f8689a6cc86558d1a278aae5b8d498b23e5e42d6d48529a2788ab9650689e2b3b2205aa868f8a19a21a2bf868aceb48449991a6aa81de64ad60ef3255d1a22aa5a8324952aaa089f8468a5344f10176ccaae8f9432d669ae679819271b5a2ee5658d064aba5ac678e3166ae864aaa2ad950e12d5730e30c96a55f07cb1a8c8ae9ad50452438d5f23231aaa8b2a821413cc324ca9c6ae84646b5552bec6857d8d1413256509d9de33c7c8689e6ae892f081a6798699c2b98634e157c1c2c695d32a8c833ce3554910678638ae97e33c2aa4697745cc938c324d314113b2ba0bf55427c835acc9026cc95ccaa9e6294ef1411415e4e16651b)
(k 9 18 0xeb0c90bf1c28cb322e6344d30a71a278845cb12d62dc332758a52621b52aab98d11550cdad256d5d0d15e5195ac14a8c956709961c60f93ac5a46d57931a70a321c63247b8eb1691a270aaa16b3845ad192aa6985b8cf1927883ac7899eb9a861d6504b48f90af3c4384d08a527e788f92d216938ce16d567043ce11e2b3afe0b533c7886accc8c938c9f8664e15a42949f9e23e5675cc33678878ad2a18b98e11ad3c4b4a621c633c5fcc59993ac708709735a55506493a15e5a4e31eeb68679de97857c3065ccb59a61c6afa7e504528a0a62708a0870abe5550b1ee2327789788b97e2b6af88c95515b5ccef0bd9652fc554b99deae82fc5cce34c4f70ef34c2844a9c26482e635ebdae2aa8325555745555f0ae942708b595d062d5516b5b4bf5045b4aa9a62a6316b5ae67799e2827ca3616d1e26985051f18b34ca19361662dc59cb6a826883c4d11a6b482d4529a234d5511f1c213616626cef3245a88f8cb1de26cd30cb1667885a89f96e34cd15ccf3))))
(br 206
(br 36
(k 9 17 0x5f9de57c1d4af0b33dc789862ac85820850573224665191a22e6554a08b988943c688d58d33328caee1994c48cb1a7081d451c8d66417e3a8be91a778f108b93e29c234b59771415f45949888acc82cd1921e17743c5dd19664152a08d134c9d13123234c14e69941224753842cc464f917e1865e45f854a827588c83cafa13a08f275191730cb46479192708224afb465dd7317e26d0f09b50426cc907c93a3ba44a3275b3208d29c1125392a45c29cc31190b314eb99c203a966709a21a2053afa5e4d75ccf934cb755c33c6486493a23245d3f1562bc0eab98b99ae1922e68c9d622e0ea5384d9732346888b9127896e0f91ac45d551e234c8f05dd171562ee5ac114a71a28c9c265a861133ac1c2878bf32c7c8ef0c309893a7084e8ef1f213a708cf23c3ac3845f93a19e7896ed58648790c32822f2156688c319ceb1de10f282cb8e31a25cc346aa8f27084c5550bca82344619d63bc9d66426219632443d771d4e119e18633cf11f257829ccf1d62d25cce31de9f8789ee9785accf17d2822bab98524b30cb19eaea320c3464b9865a82508559a270825419e508a9131232554b994e3d99204888933c34c8f2cc578a9384504378b295d15d33c2ba9d8b999e4bca73242ee64a2e22e504579c2468538bf15b33d0b38c0deae97314e2fc2ba29c57ae613a2d654a3226cc91733846888c97317e0a94c45dd5532419eb99c2a09de2fa5042dc33d732fa50d193e51b)
(k 9 17 0x2751710f2165388b88794e3d85090e2d6559c227c3845cc5cd9909d2ac5cc55916a1864a7e5186985dd0f33228269aae2d6788418d350c13a21e75aae3dc788e10d31e2a1ae60ae9c2598306b99667581735ad573e45acae9d66b8708709691d6ae9968c83e4ae8ae88b3ad572fcb70b3a1e1d61c265b2e1414c4bf065b164cca08b35cc7785f9e20bb973554bc9c21168584493f324e34bc2cc31d191c62dc5242fc7095264838cb999211a5f8166ae9c68c99e22e1bc539a62163dcd70c916b1af575190c599eb98b993e3841526489313ea09de232504f946c5aca085a4a913e698599e2090992b585caba16628c32cab5041124588334c484f15ccf3071a1e19e5f83bd191560a9464cf0508a9324e31193845cc509de2fc464e333c28454992156284549c20e31c254a823682ae718ab5045f8648a91c2b9a622827ca3603da1e262a09191730a1465693844f9960d71de62d41015c8b2de282559660ef31664936b9828254a621762e455ae611f26d6934cf31142a445cb321627c32450ce128c2e6a18699123dc788a19d63321c26980f244b322fceb55cb70bf0e332432c649c21920a75cce12dc3ac4e93f1ee55a5e14e3843bc70a321c2548d317e27c4647b8bf1a65b8f91568d827ca90a09125b85985c8b996e4d84d8b98fa54992173282449e20a926c5c82829f93669956798ea047a822d687949156708524e12dc2ac518464e12e65b82dc6f1568ba86087859224665733847b8ef0aa979282cc94927e718a49e29780c9665410979922fca70c945c679c6141324ef11928270a361361362cd73292292788ab3cc38c3251b0e333c46ca09ae3bc2dc2accb11e1928d9c209b324f32a41065cc5ac75aae5b91b0d725e878bf3e4a5))
(k 9 16 0xb35cc8c82fc5e4b398b464d73e4792fa644649410b9a16aa835d7d14e11e22446aba555191732ba29c33c8b2fceb0a517d2aa708588a996e5dd192162fc2aa106216c5a1e57ce117e3bd6b32c2dc6789f0e11deb485f4f91d638c5dd494641c28b8b9a92465550e322e384ab50c156aa88b16610f65c734c5ae6539553845888794a2aa648b997d33ce30aaa625f8f91551962aa5f9413ac77a5e16209b5cca909b224554555732cc5cc8b94a2aa26cab3cc0ab384778f35ac38c778bf4bc465431192e611916b2ace132c2e27c88588f38c23ce11de9782ad311f22943c489064d6f2eeaa9732ba23ea0936798f217e0bf33c7091e0b3384cb0b99192dc65a860655cc2cc5b8bcae67884d8b350432c4d86b89b554b516f2acf322dab10b18b0b355c478873844f8ab15b15d112ab86582258b29d731190e69aeb996718d62cf91e25b82e6538aa912708cb0cb3c4718ef07c96e47a8615728616e27d734c47c8cf16f1555045a4aa9735ac893ccd30b30b98f1173464b750c2aa599e632cf706d4c9282b982cd5d4640cf2cc2cc8f0b35cce11362fc539a609b3cc2245188f9363dcc917334c1315ccf35045f867a326b813e538b90fa6795b0a494e4485394ab9829d972e614e52aaa64813664a625cd411772b62945e456d5d2d65cccf4645f9de2be16a2b657cbf42c2cc6984c55d2d4bc9c20d096a465772b61555dd5d2ca0b55557904796a2fc0a9684b55557d0bf1a62d5731552e6af99e14a1665cc679161d517f525552e65385cd4914a448979360aaaee14ab3a5e4195f0a71731312eeaaa5e0ca2eeaa8ae9126795b08d10b56cbf28cc938d1b)))))))))))))
(vacT 162)))))))))
(vacT 129))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro c hl hr h0 e129 e131 e154 e122 e142 e134 e158 e162 hne hav
  exact useF (by decide) closedS (by simp [e129, e131, e154, e122, e142, e134, e158, e162]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
