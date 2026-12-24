import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1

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
theorem closedS : ClosedP 4 [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, true)] (rootF 4) :=
(pb 1
(vacF 129)
(pb 2
(pb 3
(brp 141
(vacF 141)
(brp 144
(vacF 144)
(brp 156
(vacF 156)
(brp 138
(up (br 172
(br 174
(br 96
(br 97
(k 8 14 0x1d28f87489f26c55cef6bc3bc4fb365b42e6b783a47390e3291a1ce4e8c88c913a4a8a99ba5b5574d416f2dc23e6e88f92a698c097916f644b99ded38b18cdaf619759465d1f5bd7f025439c8d21d3513a1913424e9de5e55751423cb7839c9d073a6a13a5bd5f28464aae1e21816bcaf91eb18ab8889575bc39d5f0d9324b1b1611a04691643aae15f234c0ac6748bd95f2de59a7a11f58c0f12ec53af6af86bccd93e13a35427cf12faaf8b695eaba7632e05dafa5cd6367c58d5f0c5abe5d4be8beb5e342b999b55c3745cc67d6b47caba662ae19f58ccf5ed43)
(br 137
(k 7 10 0x1e2394394cf15739c2ec69abe4fc9aae6b695f2f61b255cbd91a7298e4fa7e52d5f13619662aae1b2bd84f97b354f317f2f6af8abafe4b96307f2e655d4b16d2bce726451c2ee55dbf0c526a34daf39c39d6b13f2dd3314719713d296af9ce2be798be85faf60a739d5f27e9d8cbaa61e62ae738798b194b39d5f16f54d8916f5ac8b)
(br 142
(k 8 13 0x578cba963160a762d4b1435f5572de32e50cb6aa60c51b634cb90c299147cd506c95eb7a7e2862746986992aa28a1851cb9173274d305c99ea58cb98e15721c6da7e55cdb16e5eca30bda3e6982dcd360455cc727427e52d6516f5cc5796637850ccf18e34c2dc4985998e4a8a198a15633c8d1912e6604ab93a459d2055d3f28e4db0a30a6983554b28e62831cd55b4678c68d1aae514db3dc2da3144897b2ae6a84fd9f1225ecab062c914fcab97b2740fe244315572741fcbd8912ac1225ecc518557cb69aaa58166469635ec254d3514e7)
(k 9 16 0x1ba08d1342145094311a6e83b92ab28b2935286498bc9961433ccd918b1475ec52ca99635fc5fcbdb225dd1f19109d2961e6c8b463226858b17d50c1de46af22a6cb87494331665d9b55c35e9f85b53f3cc2fc27cd50bf39455cbe96336cf72be18b4fc4fcf31aa2ec60c60cbb13f2ccc9879aae17b515632a6739229d81dc458930cb222439a60e915f47c62aee08f06573470c6f1a58909513216b264c5147276c2aa66d86396e18111e70c63847a962769f87785f5572e61bca598a4c9b64f8778789572c6458f702cd1f2ac779110ab594d30888cb1a952c993dd8d0ef514488c98f755cdb03f9b62cc45822c66c5b6345957b0ab5cc5cd3334ce90db3648d0888a12ae778b33541dea188507a31615750cd56441dea18a11d246850cd513e1d22aea1b362ae4690e58c27e27c46b364ecb31911a64e84e99109d62434c36c9d4446c83a49d6042753b0bb9b654d6309a89f604b36bc55c44487157274598a108d1666c888ac64ed5f4f41161d49f026c8b2ae468951e63dccf0c704998e4f8234b1916679d208b0b6176b199e778468a59de08f96ec49431793bc992be0f72356d16314b2c628d4317757c316a19de2f214652c28c63b864e8a59661deb1b122f22cd6d1bc0fe2e62c6a59ee4c89f8b9a96196ab8a59ee58c6f314db0ab16d16e57ca19b67289a5c85b49b08b50c26cb31de1812ac26ccd9aa1aa42833ce516b08b26c50cef1426ab2234843963166738428599aa4f84a87296e19e39c31c9f31439cef03499e395430ab10a33c738c55b44d0a1a8a2dc26a7993e32e7385142289f1ce9a87396e0d21145093631427d432ac16b28e45a863142dc7718e6a9ba18e3741366a87795631c910a71661aa4d88f08f31c990f12542ac892f43543542f29994b18a558a2926738559ee28c11626cf11aa2e42de459566785b4d52cc08b33cf10e52accb234af))))
(br 162
(br 106
(k 8 14 0x9b0a12bc61826c638c32747baf61421864886193a13a639c23322e64e91f34c2bc65cc30489165da866e89f99326630c43ce70bb58c7b827433cf16f433d6318e16e7baf62fe0e2d48cc9a132a4c8caa921e2365793925a4ccae62e65bd492ca2ce64cd9704654b78bc9955fc67af62fe47cbd8665c15cc166e09b25e4b934c0799226795e1a636c1a6d49e61a61e66caf25c865d5730c3c49f9661735ac1367ba765da860af17331cab08b30c32c3ccaf0af30c5b93a1cd684ca92216534c2ac7996b2bc34d792e4ef1f45ec55d6f2fe50c4cc65cd30d318e1a64e8f75ec2ae618d91a61b2599c22aea1b362ee5ec65c698e13645dc5ec5dafe738578bf08713a618bd976ab8bda76d78ea93b5a53d)
(k 9 15 0x3221460cf2bcab16e30263b9a18e6589a122468e489fb026841b44c8856642bc63b224a8578c73026453d19119930254c2845999630dcd0cc98e30cc892a1321772a634d813a4c8a7a4e84c84c81668f9811f44a95630cd30bcb026782e65f8db62cbcb9a64454cc7134332e294d3224a85e5c529a468254851cd3420b3604955349d38450c2fc1165799e26a5ecc7134664d31814f42a6708c08e12dc31c2dc709326d88f98134c9d0458c26f417f645e12fa32ec0b9a070b024ecb9b9acc8c889f1913026d824c450d26993a2761de33c6989d5cda92542bc5e4be98e18eca816ee098ec08c316336c47c24cbd9c134ec08c0aca69834da713e595991f4e92e42864f9530792346646648908117b1a6388e15a432c2dc851763c859ce1605c50c717b0812dcbb0692a66985cc1c4a9b02639c274839ce90e92dc3a4cf0e116e6582a6459c22dcc70872c66186389f8f72ac13e1a58119e5784f8c732c7128417e30d99022d812fcf704ea6a3026594304e93e30cb71352fcaf11f18110a2264e97e2ac214c096e12a579a61c10c3274d316e4d42a62dc6189b7049ab320e09d26657f18162c6056709d5cce104e9c24898e4c9ba09b14234cb30f31665c8e12f20af33c50ca113d12a708b71c430c5ac58d972dc5bc6657f2ee6042cd7307d5e4d3066cb71862ec599a6bd8685cd2f21993422692a0e2b1a4aa7a709321792c6618b19792ec33cb30bc8fa5c84593d06192e3e8578bf18658c705790e72cc9934c26433cb19160b3264d308b1a661af60af0cf15eb18b91666982cccf13e30d43254302e089f89f82e5a934cccb7615e17269af23e865c7d58cb73a4302e6862cbcb420b95ed810798e762cbfb523e862d7b0d799b685790eb6a46a58d2346a427e58c8d735910d31731471672864fdbf38466c34dbf5ec6fc5fdbd65c18646ba2c88bdb1a286316605cd684322b997f6a495534d9))
(br 85
(br 87
(k 9 15 0x2d6878b3b2626659d3f29651c2766287296e1cab68e160c59d730bba960c5072a66bba9ab98c18de97367d4313310f50d6717764d7d19716760c2facba965ac2453f1815dcc7175326314a18c9ace21e276b3887a8651c264dd1aab58c507098e34d674fca5b7618a384314e903c933284d50611c2314658458b99de6a8708d3061354e52e4870234e90b7264dd07d0a11e44c9aa1671843c8a13145aca188893b59cb997714330ce127416d286428c531270818e3289f2742153d09d134274c53a413e4284f9326e8428610f21b4d532599069a9623e2da9f97716d51c9db061a6b38678c350c67cc89c31bf3069f8f75ac6245f57713e0fa6583e9aa19e264698a398a7386a8cb4ed9314b2eeb99e2b393b2d68b8e72ceb98b5b5e1cea58a5aee35e9f9470b908d16e2f45f9ba30c649121675349d834d891de9f8b593f50c4cd4764421ea18a18ef0bd34c3ccc952ca3aca2ee18ec98a193b43c69831cd51ce9f88884098a1325f8c72e61ce5acc4b02998879867084eca6ace5dc5cc8fa96146a39eec58b59470e132235e3163cd3f13d6458916b336cb9790b95b51119147c05bb5ec48ef2da65cc71af4cc32ed7b3e0e532dc35241d2698ef5cd6f)
(br 112
(k 8 14 0xef5ccb78b59534444cc65d4b6641835bcb3a2209d126c4ad62d660cb3aca9f8898a9b2e59c9f89f9652e6b59161aa5bc25433c498cb147664a58f2889651f426643cb9b322cab491a5c8b29921962224f56f3024e8595811655ac2de4e96b0852e51109d39d3f34c2742f23e83e942615110896246a54d08894d284950a109e93a658db1662dc4f4d32642e6bb953087a76c49652e41421758513a35221c264d313f2744888794b22c639791f42753d354e516b1772a62cec4b0231221e5b84f9922f659cbf2e654d3b03e97211a508439793545e485594f7)
(k 9 17 0x18a7389f04eaee78a661de23e9a98e1aa39d0f07789d31d6f19f1115bc6e8b799231636ebb9430c75cc5256f47c1de4496f2f42f473a1e69830cbb8bb9de314e91aa1de9f8798c08e94f428c4990e21d65214a689323e594615e4e91f45a48d09b12623e3097a28e0b6888bb96f5cc5a5650d52f4ef34c2e667818a8f99e5cd7527e2a60fa6245ed751328f84988d29ab98bd34c3bc628990ea2f446996788b497b0d51a652d1f0d51a6594bd0698c51f434cbd09e9a642b0233e5eca5ae67b86989eb125dca985bd695944f43e9962d213d215812f45bc67d7717eb99ca5c86284fcc73bc5dc5ad3f0ef0ef4fc52c9f98a639d208729a628d527e7384c8852d21663c8bd9650a5acab48cb1695ccb90b48be9ce348bdb2627e47ca1baa23e498a6ae618b51d8119662847c9d09d5a427581095214c90e71692e47797a6982965351f2e662847cc534c22c2d25c8b49366d97a29a136264c714967c5257b19f5ccb49aa7ba3a27e0a496e7486598a6382e5650b928e5ac850d539c5acbd1ba6989f84cce73145bcd31735b4f10cf27e2eeb78b4a8e21eb582ee87b124fc9b0c0a1e59cb7a6a0915256d3951302fc749224e8e502d67299618d354c365c65cdb43c09b395890b59367396d4fc2da2a6c489f8bf394b909b08d2a62dc4d993624cb841af66a8dd3dd3b)))
(br 184
(k 8 15 0x14d6a465d9134c6a423d913844f55f0d911e54c66427e708af364c71530e131cc305b9b2061abe2dcd912a6386a4e1664e90e115e1265d8b718654cdd08d2be789422da2ee3a4dd0ab9ba0854f5813ac27c66cb789f214af0c730c6a46181b2a69c2c88c09d64a9921860d94f41b24591a11a5782cce16a4d918633263845af209f65caf0d915e31d3d1f40cb384af18e6e9425b4d51530eb050aee5e4c72a6e28a98c7186888444f31de39c6191e38262d75057c699162ed131861b2579aa0a5af23e846a7a254f12f4169714a6b160c5a8e4fcd96543dcdeafa1425f5810d517b057a8e7396f5fc5ec61a3e16915e8fb2e08bb3e326bb97f52ca6ae6d482e6748579aaa594d0cb95e3dcbeaaebc8bc9955b4c5)
(br 74
(br 228
(k 8 13 0x75992478c91a63144ed89614444dd0c293a708535736a472834d890e12bc72869844b121ce6282bc711a92146651137434ce111d312648709ca4eb16163124a68e2b3233217f664e10e165c1b2ccb020d938585444614276e69851b2ccb12728991b232426472af6224126c495715e364e10892f638a7091d214364166cc8cc9d61b2c28af3851162c5dcc085ccc09d6302699322fe302b9a9a177664c0a2239a4ec6cb12d39722d65dc604cca7a332a48c08c2a22b59a73065ed492ae47d970a10c098969cb31993148fafe1496657314b14d5cd7d088abe39eab8bba663321a68e989222a582dce14fd8b31c11f34d8d30231639ad38beb5e29634d7f62413270818e889c25c8c50e11d6648d966417f65cc4b361de1326289db12385a305e8e51b24d8c518934c3ac8f8e7276cb8c49c2163385116bd8506cb8e4ec3ad736a553)
(br 239
(k 8 15 0x578f119e54c2fa7584e9862fa6795365c132445990c56243aa5b888b32594c68665e15f4c09d2bf8b2a965bcaf0b795ed08af8e160418e70828ce16253f2c63c2be8b18a1bc216e9fb1a1ce302364e10e144443d3b6658b05c85c9c22f6172a39b28886485798618e709333a41e2de9636243643c4e709b2be638ef0c73853f0e69c233c648b393f31c2c66c877b02d3864afaa682e4e909d625356441b20cf3c5a1714635d90e53b2b49bd13b66459d8132232e1c2364364af97b62d910d9665110c717a1b21d62d8e510e5c86e8e12743842bc5bd990f34fcd9181394b309d325894f42dc30d5f0e90eb2f6d78d0abe2beccade0cf1bd2c66cb121d66482ece9664f152427c2e54314330c1533149d0c514b624f139c5f433c778e11ca364b914b16f4fd892a61e652cc7594332638f15245f45f56710f62c2fc3ac9d2c63957b4eda9)
(br 250
(k 8 13 0x4c8d9302e28c68f12de3a20e17141c2cfabec0b16e6854cc99b25256f1722de7889d71462c54cafb4616562c5956f1e2cd89db5ee6b1219754c66c5bd971cd292d7b12de8a197731265cb389d9cd1cd624b289e8b913a709d962cb78d7a92d08cb8f10f162413ec495f31c364648c59432e65fc731bd6244d45fd5f31260cbb9432e64f85fccba2250c4ed8917f60452ca1ae670b9acc8c1850cd918e1732d65fc6f15f36419eb591615e6385fcb930ce966432428e2bed1bba326459d228e888cfa9a3422fec68488b59b25a59f0a3a22ccb7626a26acd983173306a18eab1251db7063870972889ed16b342754e91bf534c4b5ec586186cb121893653f5bd91)
(k 9 18 0x69cd1abee29d90b9166d78638599a627ed7869cb91e2b1869cd1932e8b9a1af7441a665c65cbd98d6bcd1b9ac59530cbb8ad3b020f2b5ed3b7a1436f4604f0b2e0f150d8d5f469c5f8af96e30c65c619a650c62cb98628eb18e3c45c8759922e6708269ed2866c93215f3848f98170d7f1b24ec5fd4913b5cca186c8619ce5cc9d88ea92d39d21721727586388b0639724e9c20bb9c25c9b288b9a38a172889af4f59906998e18eaf8b7af63321d6b78ab8abaf62f6d38c08e73849d869acac59431a716362c27643da7664b7ae6e68738c713219239cf11812ae5ca7ad086c91d0ef1a6758bb9c204fdc56bc34d7d65c2dc5c9ca1dee78758d913f31c1ccd31caaf834cb91e2bd85c95313f31ce126414b69c69d3f31c52c302d3a7e4ecb90d3a9610f52da115f51c9db160abb2ede8e55f469d530509733bc2ca384a130247ca4875a76365970c30f3186d3abecc9d21b254c22cc7153394302de9c21c231c31cdd1b215f364b96651161474474c8fb9a0b7276619bf62c3257d05984e8b33243ac638d32ca23e5cd1d2e46f0b93644744755f069a3a798e72764583ac4bac611f2be5c9a65bcc33a42e431d4d3322ca1922e51d26a3858b2de428c08bf1ba3945e8518cf0e12fc599b22ec638364b90eb1ba4e96f14d31cc3445910c29771a75ec5dd970b99b233e5dd6962cb797d332e2823de109d9732e45248f1492ca63b321ce4ecf10619c22de479531e250cd926462c2cce70f32d69f8cbaa618a30cbd9b20b9595430bb9722ec638c32a6b98bd85d8b943c9fa767485dd7306c9725cda717331c39d7d535a9))))
(br 63
(br 239
(k 8 14 0x645632966582fce116628e659ee33c32c33d63364302af9471932c69d9d61ca2c632cd90cb27c58c4f9963eac63ac5991a1b2628c0911274e10f71813acc90599d21666c8779763dccf66445c2eea599e5ac4fc1c2a5966af857cd9165324629e663852cc717f09f1ee3e9c21813ac7099217f286758e72f470457c33ce75e455d7f0eb50cc51ca18a2fc578c70af50cdd5f40af33ca31662d63846794732c2dc51d4914957ceb02dcb695e648dd0b695e1d6af9b2314f35bc33c3ac898cf09b19e3e865a7a5e82bce531c0932bc5fd1339c658c093b3ac6798a18a3ac314912765e8e719e4d85e95e0a695e6293e18a33ca10bd2642ec39cc50c52f25e91a6c84e84e9d61322bcbd3241892ea5accb2f41f4c98b317a6c85e9921a3604604b333cb93c432c678738cb1753ccd91ba3842e45e44edaf32c5985f8bd33ce519b1c27b86e85f9b22f466c599af0e1284cb0bfb02302599923024ecc53ad53)
(br 228
(k 9 14 0x14b0992ee302bab361c28887588909d16d3847d04d265891770db1d64e93e2eeb991d0d309d38438458cb994b3366d93b3dc20427e4f8fa214d915f2fe3025e59b1815dcb99ca30266c4455f0db5cc312afa761662e65e93e75b4e2e64fc34cf71de0afa7e52d892ee27ce115f2965cceb0f34745dc52daf3361af6fc50abe29266d6b2e6cc98e0c71025e8e51ba3245d4a687993328465c52d77286478cc963264c508fafe19f5357314b336bc836c699131733cd4b0f355d970899c35fd470e10e139c58cbcb129d8628759b618a698dd50c9d0db0276cbae66d8c499b50cf70ef047cf736cc534c4ec3dd4d18518a4e85349f18917713ea698e3e9c214b2765e89d98a758c49ca5cafa0889420c7274c49667082845fcb33ac709921321a6649b22c613ac48a59a63dc5fceb0eb5d4c50f726a26a758b19131af3ad8911d0872cc1ce75936698132629d6284ef2f418a7b8cd94b1a6b19b23e8ab93a708699dec48c48b9afe758c497f3941796044e932e2855cf71812e6728eb5d45b45fceb19e34c6c887869afe728e12143125e82fe698fa274e10d33bd112e553)
(k 8 15 0x16714211f5fcb385fc9f285bb13f2cc6441c13a465234474bb8b323ebf93b2344ed737341b24688708d2cd6d1cacd95f2765cc394870cf9c25985fcc49c2e686cada27c7d2e42bc34c9a8e10e91353222697218eb690a648bf8bfb225cc191444645813124ecb9b9a0baa8ec09111674ecb9b825c84f9ba4e86783e93d0c7274bb98938447c6387596e18e579ba1c22c67589f8b71426387097e0cd96e4c95e1c2599b21d61473ad7523a2ee709893242ca4fce10a39c26c93d2e56f0cf0a113e234d913a3021c36049f23e4ec4c9721a6649e21ba364284659c21b2374222509c20e12144d49d324bf06257f3844d4b69925986657f14b312445970e2b2e655731c113d2fe5b4e09662debc94366c199734bcaea332888851990e1134991114f5af2e553)))
(br 52
(br 228
(k 9 14 0x5c8459b21a69f8698c539c4e8bb0c331c39c18aab9965786397b1a650c4f4c2b122f2b69ca3125fc18a1a68fb0acb83ad9750cca8a198566c29acb9853120eb314c698950daf13b31abb9733064ecafb3e0c56f54319766c4ecbd1ee31472b3e6bccdb12bc8314ef1770e75349d8cb9deb997b0c550da95f42745cb1213229cd51861cae2b3e6542964ed890d31a33955f09d9ca9a85e8a39aa778bab52e986a888875b129e8bab52448638c494328e6996305d9ce4ec679ca5d57b0c18dfb126d8ab8f366c36d7718121e6a479ad62ae604cf28e09b3545782e5af6253b3dd8b0bc91f1892fe7b85f5891a667b2e30a5e450c4f8d365c3bd7f17f3159b05099e50c27cc50a12661d66254b2c6778698e70c71a67ba3ed185b57f0b1afe2fe6a94365da90c72ea39c39cd317528632ec497f3ac5fce50d31aa1a6628e52c677b5ea98a98d90ef3543bcc728652c52d73173354f704e9e6604d30d4ae62f2c09de2ee66caf8c0ae672823ce50e526cd92e439a5c83bcb93157d0bd8b99aa5d862ac61724fce504d8bb18673a1e0d526c43cb99b62e6629ee9d834c5f4c53dca4833cbb39cc0858c9f9ce604d94742ec31ca1172173166378c3312648d913d15f4ecbd15f0e75fcc513d06bc9b4f4b91ba315813ada7)
(br 212
(k 8 13 0x17650cd511a6a98a578314dd1aa4e85d9ca3243dc728ef2e4791530628ef2bcd50d53943542bc7598a4e92223e7847854931c3ac7786a9ce0d54ece55a45ecc48d514308f1430fa4d97a28464a920af142a49960c52bc6194371c0cb234b91433542bc62d4b3151f0c49aa13ebd86a98617a6496d19b2d25f427d7b3153b3c458c7283553b0879634ec1ce3ea961e639d3f6246e93627666c4f8bd9ce5a465cbda96628644a5b125d56d13f15e1632e4cf1d61af65cc350cd9)
(k 9 15 0x5f5971c36fda30cfa962f2cd8628f765db7073975314e7866db724431448b3e2c63dcbaaf6d38488f107b9656dc5bdc378443c5c8c918a21e3c49d122ba8e89b213b65cdf93d605af17d2be286302bc96727ecd84f4b969c69c57cb9336b68cd963163312d7865822cbb33c6cb4e2ee66cd3b9e0c73cc73a7e0b93546e8cf3ddcd6342ec39c6589f5ec534cf09d0d957cc3064af617273af6a6ba23aa4fd89794ab93f2bed184889daf651db70912bed3b9a2f62847489f9aa6e93611a11a5cada17a37472a6a1721726a85c9cd2745e9dec886bcd397f3029e98918a2be3bc27e46b124d5910c90c33545c8638bd8e19af26c9ab226e83c5af0b5b5ed38d7b86302c8a7a315d92daca834ec0af2336bd99735e17a2e4ef26ac099506bcf12f4394d9192c4bca19b6246257f1a71eec5862d89346ba97a5eb1213a6a84e99227e6c8604cba1ebab5e1a37857d05cbc2336c09a75e42f44fcd9635cd16909d18ec09ba2be2be6c857cd962455cf884e8d9192c4b5e13a63477ad213a31c648d906a8c9785af1af1cf57cf16553d1e11e2286458d903c5435f465d3b6242be365570af39d7932a0e769ce6857cb918e33c62c678bc972e6b5ec098ae28c48bcb3e32a6245bcc4878899ace5bd6b67d91067cc55e426d915f428ee189d96b6445f4bc9ce1835e54b68c50cbc8b697d52da70325490bd936bc8ca39af28a48312618c7524bd17b312bc8235792e47d1ba3c2324488d932a0cf3bd814f4136bd8c093d17a7785c8c94d4234dd64464cb397d13b65cba8bcb12604c56bdbd)))
(k 9 17 0xaf96b2c660ccd8a1ae61d538ec48c4b9e0c962557189354ec8898b5a661c2a19732f6dfb161892eacb9731c766c5ac55c738c338457cab8639c2c49d90e55ed8b15f32e5ec5ed6d0e762c8f88791f5ccd570c0c2aa6ab93f0ef21e54c63b2e21e5f4a9afecdb7a2e62c6c289fada5e4bf81973558350c265852da2e65b56b11f5fd9916b23a39c3aad09aa382cd9c51d50d913b302649d57058918308916b385c316b4ccd31ca2cc5d8af1ee3ac678c350cb9b7ec5860cdf9c365c29adeae662c6f4c4b0a111312deaf2beb3e12e2fe728d317323e6385fcd34fc5fca395e1922be4e86497f52c4ed7315f58d990d329670c276728e70d3384444eb57c2fe57869a7e33d9b62c5fcab8df9d629647cc72662e67b96354da317b05daf658c39c8b99b5ccb5b3e2762fa6fd733323c6b188f8dfae6c585cd8b5ac5f4c5b3654d9727e11f5d462cbeb8a1975cd4d5dc704cd97d14d5cc2c6be95347c5f57911f62d7f6a423ea196328e2f662d3b1ce05fcd925c518b916b31d3f0cfafe2d69f9a618614214ec58c0af27086c8bcb024ecb943c43ceb66c65c3857f09fb1665c62ce0afe888c58bf96665ce70d95b426c698c547c2f46aa92a586a8384b318a2dc5e85e986698444d32e439c729760dd444498bd0c30b958d3b1ce7583ccb31861864989e9792f4a491f31d5f0d30d31ee708a5aa60c516630ce131c30c5d9631ee9d8619770c331c739533ac3ac69821e6a9a6a185fcaf8cf13e3e9c211150ce69de0ef534534eb1aa34cba8f73142642ccd55b4b95cda7))))))))
(br 181
(br 97
(br 105
(k 8 17 0x15e5a4a285b8af09d15a09d254af514c88a2b8615e2558d04aa7a5156963c364364af28a332b4afe27a534a4abe05592a12a2e48b33c2fe6798e2fe5245fcbd1b763cef0670f139c524c717aafaf637e13a2b46bc5d17a69c22c749120ad19d91074a8a3542f4ab2bc36a664c5b6e334ef63d331350a29ce478ab18a28ac58c79263649518f28acc8b099918e4d4af6fc1562bc63d8b2f2315bf5c40e67494352463c304b4a865ecbd17f0a75c428a4a95e15e0d9584a292a28a9ab1e173222a1b3217b1129e9752f46bd496a413aa483b91e1125782254951450cbd3359f0634bd65c9882f688ae218b254d91a535222cbd4f460436465caf2554514518f1165ea6a13d1ba2b4d51e2132748c91b21d25b8bd0dd15a66a92b7850c50d6d0a71352e54d19a29a4e9c208f15e6686a9122e44c8b691119a609de1ce6149a866a925682554315e6e8a184e96f54c274b92f50f)
(br 135
(k 8 12 0xa292a2742bc2dc9d19915e4a8a289a8b7274c137454c4a9b21b214d31c8b09558c668222cc98e6149d16112a9aa8a12ac28a28955c428a4c8274dd2559909931caf3845e82dc9d05b93a70854d3516e609b60c69aa33c8d1962925681bc53af60569aa3658d50cbd0578679825ea6a0458bb13a5e9ce1760ba4594d182679360c926ca68ad31cf1028a5854d2bce11453042ec4e8bd36c31c5b4c113a2bc5e94d3542bcb88b08af5242dc579962ea304bd18518231c3054514d5c4a1334ef)
(k 9 15 0x19723c57cc11de47c3644389d5bc11e514a50a69aa2e24d5452842f4609726786786a9c223c5bcef0ef514cd0f10d557c31a789ce38623e6355f07897a28677878a92cf92219e1e2af8e73641e2738669de10617a31e4597a30445936788d509506722cab33d7b09d1aa2e22f65e9e22be4ed995a4292bb8bf9ce31e2921424a850916304cf5ed450f10789aa47826cf133c7789d8afac64d44d57562c3bc3bcbd96518267a8aab97612a5c4a48c4b8618267cc6a6a0e926a16ede91665c778e15143bcb894918d08b245350e19c2a29562ee09eade4589511a7485e98a06a942b889528a708584b728a738739deb18284ef0c09ba304778264e92f270a8a14539c8f053571384628ef3543bcf155caf08b03991e28647c8b36426a7393a0b367c23c8b0ce6089a85e9b226a78ade11623ccd0e90e747cbb09d1731ce608182ccb6e334ab8cdade4584d4f1173334bb3bc3bc5e8950b71ce132708709d23bc524cd04c9c24ea8a177514b98e71cc16e6c8e71d247811c79916173284e1060916cc8218c79e6778bd35418c468c518f09e9324a9c22f4ab2bd33074a6a0e1332304bab2e8f8ef14d1af14d5d4ef5ec35e37867982bf87797567c5c4534a29712bc1bf2b4e91ba33c132579c29a8748679750cf3044e9064d833c8b0a15d4116bc89d304284cd3bd57020d1f4ccbf96e0bd9925d44eaae6655f023b7e2e24d4695492dc6fc5bb1216530430535332bd8ab1353325d55f1af1a566c2ac4193a292af8116deb5e66cafaf2778de89d33237a665350a15c4e15bcc7)))
(br 105
(br 162
(k 8 15 0x3721a52bc584deb36c7b1a31e31ec696f5944f463dcd6041d2e6ad25fc67899070ae62bcd52a65943848d3741c208d6bccb7340fa32d6115eb299a17b2fe65dcd36a6046a5651930cd67d7347462c19f50d8f66cb2b1acc85784d8cb1262bcf1055996668b98d286939ce91c203cb725e4b995a6a85fc9b14d29c2ce33d3d2ccd911304691d6d4450d93024d97919a60ae23362de31ebb8b7aa6658cf8dd1822b57307d13a1326e8ad2bc15a609ce9a8d09951a134a8e9990c78af2f211664c9b2b4f10654f1332694c095a2744c9d21660bb1663e85fcb326c5793215e2dc8d3642dca182b49b1762dce905b932579ba04093645c5388b2b42dc9d11a0678f30ad3bc7d734d533549)
(br 169
(k 6 11 0x63ade2ee5bd0f19b6344d581087b1e336cc9a75e4c599b63463dbf19b3bc66d6f0caade334ccb5e998d989989997f6ccb78c796f19ecbb5eb18bb90f2de63d69)
(br 164
(k 8 13 0x27e58da909e8dd1d56f0ab1aa364e18cfade27e5bcc764c2645e8b7a663546396e16d1bab08c743c2f45d45699ebd93335417a4d8af166468bb83cd333548f0d52745dc14e9f98f5ec11a72a1e4ccab055b5e5e56f3342f43265e82acbd5ecf11891cecc89f9752f6b684cc5b57b354b299a1896f56f4c40e92b4648bd43c5ec6bd331332bc2ad0f63c1a52b5bd1af4f56f17b16eafa2633e18e5fd990c764c6c8364d558cc082f5af19a3ae0f72acc71ce2dc664d54fc29d8f05bb36bf86a8c757d7b0e91325fc648559a567c264d91715ec365655bd1d)
(br 159
(k 8 14 0xc488d191354af078a66286878729912bc3dd7b2e4234e118b15e8e82e4bd199034ac262cbd6242acaf17f0bd0992bcc7475810bd05595e2e4668d231a2b45e8c69a55c42e45c8e1694bd956c29891820cd384b91de2bc668dd0933858d04cb1a6db32468708668c118d3945e83c8c16143bc708ad1ba335992ac654538c736cd5444384384b70f326c1e64da3a112579b231a1c22e58106c97231cbd09b10e1721c26398d2acb19ca0474996bc6cd9b614ad8d498d59cb685c8d931a29d916645b416e4c9ba3041b26648d2e42bc6cd8d2f42ac538b3143366c699ab08b08c6b22b7aca0d53045684c89b2f42e262d9f16d5d4136c8b1a0c15b4628ad664ab18d0892f435456a1e3166c8558d54ccaf0644ab62c17a62d8d1b20d929d9106294ebd97f3551d0d512a2662dc9d384e7)
(k 9 17 0x2bd8d0dfaee0e12ee5798d2e53311d58c33d7b63c43c99ae61561c29997b18d72460a22cc831ebb8c8ac65d4b4b32b2863cbd9561564ccc10c79e2b182ad8d5a470c7898b5d4bd070b923345ccb91c92bcb2831a5caca2bc9510f0cc95e5dc332578bbb1ac7a662ee59569088b3e26c33d775ecab3942fe2e6c898f18f2e2c5ad203556163cc5ae2b197506697f5c4bb8898d963c2fe67d7139c88af62e2585810b09790d909b39da1322bd85789517233463cad634b4863cdc95a5b4c5aea1ce584bbb0272a9a5bc5cc6358f17717515e15eccb1e998ba9ce6046e4738bd302bd96f4d41c73024d8d4ad258d7f2ce2f6af8b48558af3c43556363c1eedc8bb99f31e9982e58f17117136433d11354222e398ebd84cc8f16667c5c4729d2172b3b020cf5ecc7b262be6a4bb8d99712be2e2c78c1355636d434abb98d1811af5fc3a55f22234a58c7bb1ebd8b185ea862f6749812cecfac22ce26663d69063dbf5a4b3b3e33e59c7bb022eec98694182d2b52c79972beb1b161ca31e32c32ce52acad8c58d90af60495182181304bd1131c247431acb91d2bd715bd3d)))))
(br 123
(k 9 15 0x2de63ca1953059836d1f50d9b16c1934fcb319368c11f10c8770c189384b31cc354f316f54cab171199166a294927633ea1ae605e9baa18cb0b7aa655a1e1e631c354df9b628a6353f31ccf8e62bd830db1aa798b2966558384b31e62dc4da7e55c6654518e6d87995e27e47cc08af057a6aa297b2ad9b1932de1960b955cdb0cb31c6f0b7166bd816648a7e08f9c29f88eb026397b2ac3746aa8ad782f5631532ac58c64cab24c172c18bc98b58c2e55317a6d8bb43c515732641c30a754cdb1930b6498cc89a98e15e4d4d997a798578cf2cc3cd5b17b2861b69aa8acd8a29b65b86d93633c578cb0b71e66385786daae09336cc70c732c3cd7b0cb515af13d3322bc5ead2378da94d1495d419aa4aae1aa332a1a8ab98142678dd50c6582f4dd0e517a6596e196176678c724c374658c717a4d85d8cc9722f42349a95a09d9ca2c6cc9491ccb70b717a4d9b6878b78ef23e0e65798113505ba924d57570c312a48a4ade4ed9f15343c18ea487092618e79835eb298e5982f43bd496946059b14918b394ccb12cf849a1e9f8a6859a7ab48d285db2e1ba9aa8a1363cd7b2ac7d0ab9455ccb79931b354c35427e4ecd5314668628990a195e5085795a29c514b70cb274dd3cc514bb05b9c22de6796616e33c5c832e578b950cd519654d0f13f1455cc314669e6316a98334e508723e7096608d1aa3853f16f2bc878e63265cd3b2ac8b)
(br 69
(k 9 16 0x9310f0ab5bc2ccb72be26ce50b713657cd50af37423a558b90c51332dcaf05796e8989f90f26c2dc9305996eaf9d23162e650ce91aa2f97612a2e4871572ca2ca5596f2bc62d531892be595630c98afac64190f2ca4d82bd630af98ebd89e9635bcb333c2de3542a65956f23e4fc5bd5f31cb305ccaf2f6222b790f2ca47c2cc6a9654fcc72ace106084fcd52de5795613f384c50ab31c2944699a2ca2accf0b719e4d9de0d518265d0f18b21e5ed5f0c10615571ccc52bc4cc31e9995e5b8126608c564c0af63c9f98218f2bc9f8c1315331335ec2dc5e8cf43cab11323e08d314195514811e20de6a9b208d244439829f81c29f89b36406d3553f634b4823a660cc9aa70a8a5796627e18a9986789fa7621e578c10c515e2c64d9b27886291d2741223144f0ad16615a5b84fd6326c27e3998a578276d189eaf84d99e11a5349da1e6a858c1bad2b1a3153f21e5ed6109a8b195e6e8879aa35e26cc7af62f6678609dea297673854c314514af39c31d8918f1de6aa6619ebd8628628b730415e5b9b2292668cf09e96e5249a98e38eafade31e3bc1aa5e86a829d6d17a3345caa6514c133c31433cb92ca39c0e6628609de6a9452bc62c1bcaf2de18b5e45794d33c1ccc5abe63aae18235430447c9d9b2354b30dd1b25b8b28ab3363545999a0cda66d998e18a26647463b4a332c88a18c98c2b5e999aa11f2dc6286658d50d9b0de9aac48354638b924c8faca34a3bd6f2bd3f3cc31ec984d8b395e31254c73b1e31e77a6616e384628ef0e747d631630876bc44cc70d516e2e2515af2bc33c43b36b781e66a95e15ea28578c117215e514d533c3851f0cd1822745c8c73bc33ca98629e644d6f55c15e708788c115a384528788bd26ce70b99ca3c41e2899ce9d8bc91323e5bcb714504d9ce354a2b2e19e2dca2b1e2ca32e73b4e5bd6343ccb)
(br 153
(k 8 15 0x3128b847cb31995dcb711f0c8a7e2bcb68bca1e4d9995bc57a6a15e5ba925cce508f86aa7e4d8c4a2617727a9a8d509d624af0a695e629d206aa7e888c08ccaee578ccae633613a6a95347ce12ac2bc5b46c8af6642acf105b8a4956b785b5890b75dc16e50a9a24d0f0d533226ab78c796f0a69725596e578d7aa6729960e92ee638394b7354bb00fe43b5ea98c709d24c578bb06a99666cb73bc3143043646093f1672bcc50d50a118a5789d384b30af1822ccb705b97a13f2bcc50b715e16662982558b683145b95613a315990b316e314d52bc2ac7894a135375452ec354a99450ef0728fe899e22eccb39c5dc3142f57702f4835dcd92bc17abb8ab3345dc1a4af31c3bd530664d92bc31415e4e98d3a4c7196c48658778a196d1cc5e8cb2bc2bc6698e6a8664204d52bc6c8778af304658bd39cf3)
(br 99
(k 9 15 0x514c98cb8cf55c3143ccef26ab786046d8dd4d42f62dce95249d01d24eaf6a48b6a6a13564c3a4ef2f6a2b322ae3a5353a4cd9360f6778b7aca10f65cb796e1de6a8899935dd490ef0b69729aaa6ba84d4b6aae17926c55cbd95a3bc6e8b70915b4244cd524694b4981181113694604b35bc20c5984da26bda7a7285d8c58af18326c1ca5d9061c24996e6249e89eb26748dd18939424ce10cc9933a4694e5183385650a11aa0cd594e12ccab047c732cac189336c1aaaf86a9de31424c35eb295e5b9e69f81135ecb3136678b790f54c1ca4d864d771935bcef0ef1ca9f87798a2a639464c64a7e274e12ac55c10670ade57c9f9b62f65bc5bd9317b3267795f3cca70b7b0638615ed7b260cbb3e26ab78cf64cab0b79d2384b316f54cb995f45c4f44c4bd28a4d43a4778a69c21de79864d452dcaf0e11824e88e86ea1e29244c79af6292b7b322ae34a2f6c095f4f4a4844d7b5341966342dd811669eade7285d88e84daca5b81362dd833a4354ef0d518330ab29c213a354749661c22dab29ca558b68525891995958336c6bcaf99b0c5354b28af0af2dcf34fc99)
(br 135
(k 8 12 0x5e9ca3343bcb70ef2bc36455ada286668bd16e728515652bccf0b19360dd0e65b8568dd1612a64d99a0cd2b45cada7285c8bd364db04e9de15a13a4ecb716d183334ab3942ac5b95e19a1367897a6585e8304e533c44c6099e2f426ccd394ab16e04d9261824c4b78a144ce532c274274c13bca70dd12a1aa334a298b2dcdd64c15a2e53f13a6d8468659e25e85e8cd3bc2bc334ef0e7275730af9355cc7794e1651aa3346c8dd1f5432ec0b93944e96e30458caf1de0a69ca658c9182558bb0c109d8ab3946099615e5e82bcd91aa5d9ce0bd2ec5b59913a17a5b46e9821ba2f43554d13f5b4e536c99)
(k 9 16 0x2c632c6bce70f335e16ecd865ac6a2844c4f4ab5bc73b1a16632c32c79adeb48678514cf15619e9a8f30f36256f1cee180cb20dc333c55877ac63cc284e767c32c5147789a89e9de558599350e11964183e9132accf1452924d4f35bc73b260d79aa5149b06a8e726c6286ea6a514b79e63226786a91732c5bc1aa79996316499deab867ccf1de07d33c67c77956a18af8788e726c39d3b2cc39c142679e251439ca29de2be2dc778988af8d54eca28af39c9905ba8abdaee28ab298933c6d90619a33d5f0cd0cf514ef09d8af29a7882bd3b11a3665b971354b08678b71dea29ce3eac60b1a8a679af0e735e578bdb1e2ee2c6c79dec98df8e71aa1de32c67833c57996728524e711e27a679aac986289914d3c5730c98a6ae67289aaeac58608af1bd18277a8a0991e21aa73b6a2f613b3555f312e198b0cf0594cf6bcef5156355cbb0559ce1aa2be799661722865e8b699a0e66286c9452dc2ac6284199a7795e09d2c22ae244c515f09b55cd50c52c23557b0d29aaa28bd95f1262ccd939cbb0bd0733341fc668738b92be1226f5af2ed9f0c5976ab85c8e7336a2857c8f1632e45d89b364db0ef16616611f2ccc139c62439ca19665b47086c96e2ac7795e09b0951022f4c504d8b35ec2cd892be6c9ce5d82e47f02cce71cc4a86e9ca2f4c11651ce6bc6355f2ec23c5d9b26d9321431761ca599b606a8e618d2da57b2618a5d96624ce729d3f))))))))
(br 153
(br 115
(br 112
(k 7 11 0x59a7a14e0a55c4b35b4534c304094d5c48d1426a8c32bc27c6255354cb3b32459632fc132204b397e30caf3ac142458950c99166a8354a68f26284a986332c495609516666430d7d0952dcaf09a862c9526aa695e628599964e85b49e94d0a15f41844694d62c9112a29a509565f810a509aa156a989d32c2bc2544897e599ca0a2895264579663021ca18b3a495166a686589511f2cd7d274d3)
(k 9 20 0x29a2ecd907799615a9a9820611c4a68f2628cc9d2073314b717e16e728cc8c78c79165d422c71374c10c52f46980e6628c117abe91e0a698ac583c8534c52ec5f8e517abe85e85e9126993a1d211a6085b9b2a287785984e8c13bc730b327c2e2408508811832cc7314d27c2964089f2ec1cc5089f2acc50791020e65596e1ca204d3354af06c9452bc6082dc4735417a5346093e6292215a1567283bcf11566086085797a0e515eb68559221666091a6a817a5b45d9226a8c12dc5f41b4ab0f217d15e5b47313f2a6438a9ac64581ccaf1564b85e8af2446f43c58d03549f2056d2fa5d82963c425459aa6c691a11ab6982628156468c4a7a608af057ada5f4c515a1564fc224af2f4d34c43545586a96626a1773c4514c1234cb0d92dc17a33256aee14e0ab5d57766c5cda734c6cd6716319332eb982e624cc5355572ce5782ee728fe2bc2adcf0b9b7eab97e18229a304c51472ae5f8558c12ce9a8116a38ab314315672bc17abb97b2e651c69d6734daf0bd08b15e5f87897b32c09f354af08b1666c96e1821566ea6a13e29a458af08b1666c8c13146342b54d05b8c55348f0ad0b499173c8f182c4847aea156644af34d8f44c27c1766e95e2f41671664797d67cc513516d374374b71b21cf54c58d4d1475d429a7881fc4ab5ea9b7a6297e1ca0ad4d4dd1451965b8a997a16e6c84e88f34c274478598bf08f13ac48cb0b691ebaaa62bcc563ceb0af1a60ad34c2dc9a9ba12a5f4c527408b314bb11a08f9167484a98a69869982558778699352c62c634c5a4c55c54d0c51a6bb8a48cfab6c48b1aae27a609e215a3641825cc4e9de0991d2568b998269b4e1d22fd7b0a692abba8a18f304bc81b25f48f63c31e458d92fcc50f11b23056d21e09d0e6609de2d212a22c4e8bd47c69cef0c55f4185304ad43cd354cc3))
(br 121
(br 97
(k 8 14 0x65c65cc11a734c25c25d4333ec18cfab61352dac69995e4b697d18966434cc4b02ad831553199625693060bd34c77aea18234cccaf635e1debda86c786a8578cf89b27c5b90613e26cab1890eb5d4bf1432ea2bc6297a31c2fc3644e91e13a578a298b5346381124e91e2bcbd34d770b719b18ad38ef06091611f644cb911292d3854da72f4d30c6ab61ded486992a0872ac8b16e1a6332adafa0e94f4be982c48225491495b49a8b70ada9277aeab78d797731e2eacd8ef19b2bc70c7888b0ef31c4d45d4bd62c2f57d6cc5bccf98f32e1aa57ae20eb2746c8af25447c1bcbc98f3bc2ea5ea8627a3753530557)
(k 9 17 0x2bd4518f5f419ac79d631c304302b382ad4363d7d1432cea29ba2865ec2e56d1af3144fcab9366c8c196713a6ccccace2cecb8d78af3229f98e0a6af69f95718d59cf11572cec597d0ab182b783c42bcc73649f0b70b736465859cb78c69914fcc09726985eafa13e604eb69c09517a698d92e4644eb0b7b225796906c9d64fb1ec482f4c08c72e421cc90953642f45f9d60ef334638d39d62ae5786690e3d98f0eb09b0b92f65c94526d3f0b91d6c798b0eb316b788734c4fcb78699d6638112b78b6b16286c8b1e19a4395e348ab8639b237460c33463aae578639d64fb3602dcc9274628629967584e98e19b2dcd918517a6682dcd90bf31c27c478c097e75aea16f31c3749f3041816444d8cb1126485b8c53a4668224bd19927c50d453742f4b78a1a8a28aa586298e6c95e23e19a5bc558fe2bc1fc25417cb917ab78408bd31608a5595e1d62de5798ecb89e97509553447da7604334205bd0a6902275910b925450cba8cd2f42b45e8cd2245245e8d2a3e23ebeb4e479a6bb88f8609892fc16f3356d1fc47cb6b2e17a55c638e918232c1d65f9ba9a86e8d919a17a6585bceb2ee6386c93e6283245cb12087625bd19732c63c2accd5d462c4d8438eb5bcc7b4e0cb177224b916f3ac11e8f9365e9a630231c2ae4d99617a699dea9826c22c4e9de658a709f9361363bcc109f9de6697e0f24fc47823cad09b2f45f99a21c334a68bd8892f453425cbd3643bc3c9965c9a613f2ae6698e102171204c2aae18a3bc4594363c59c332b399750ca583657155c9f03090209b65c9f5dc51c67c70d5762c292a3b0628eb78abace2ae4f847aee3982e2778ab9672ee4f8c7916cb85089f0da3143148b1e4cb2bcd5))
(br 163
(k 8 14 0x16e2da5f96e2fca98fe72821c9f3145b4c1055ada2dccd16d3646e8b68ab2bc1560af2acd50bf54ce505595e4f8b786a95eb88be96d664e108f0b697b2e6c5a9a19b5ecb99712ded38cd843826d7b66cbaa7e31e5bc8f18b2de5f4af1a45f4322a2857afa62d4d02bd8f1d2558c796f2dd755dc5cc156bdb2a2f6c28cfada2e6be8408e518f5f45cd71292a685346cd850b997215656ada31ebe9ca375753545d55334c2dc1ed6f06916e578514af16e3325f85b87b5bc5b42957366c8d0cd0e107b324af1a632c2da5297e18b5d4be97a31e2fc5d56f2dd77063d751c22eab6870b265f843adea98b985993a28a57870870afacc8bea86286ba8b99712eab693e75854c5f8a338414a5f8b713e668668628cd66c3149f2bc334146669535d4bd04f95e608d50c51e235466822cd5394ba84f8c51733549d08d304294c08b4b2e5b55318f0c55ccc196f2bccb05e89921c5ccc59263164d8af34cef)
(br 169
(k 9 16 0x9b30231a15a5c8bd69c3124d96d09f65cd50d32ae18a26c69b12618334ab17e1fc9a89b16f18d2ea558ad1e45d489334312448559965c9a626a156b68d331ce506997a1a6728cc8e55b4d91ba1262ac23cc0843912698634c51574d431c6eaea32e698628c688f34da730ce90cd0d930c63ce508b2da16355ccd0a5394bf0b3b322ee3328f96f65c222de84eb325288898917d66581088956111294bf394c704aa3e0fe1465f8a70a71e5bb0a71116246c843b1ecb85f58913ac082244c8b912ac68cdb02d39a670855c35e45b7a34e31ec4b3226aba93e06198a0ad30cd363c8f16d2ce09f346abb9e2f258c58c952ce27cbab5e2fa2f464c234670cb25c8708b19611a2546309530d5709d3324f861aeac785d57d0c48c3294ba89f6bc63d815dcbf0cb1c23146989a98618664d9713513530d7518d2b65f46bd3d6242b6336ba90eb6ade7582f57932e1d630c34c61b2ea4852c6e5975bcc099608712e5d458ca32fc1125e89309369cd310f2ea334304449a61b930287b4e61864d7d0609637fdaf1af5d4cb63c33663824d932c665c3ad8f32c32ccd1792ea4f84d9821af3364e8cd18265cc355cef)
(br 139
(k 8 15 0x524ab9de3743341b25c857956658bb17e2ce2cecb8a1b1e156b9855af65bcd302fab9b3e778d91ba3c42bcab97331c9f6fc324634c13322351f3c43a58117a5c8bd96326c2e4ef34c2f44a89f3640ef16e659721965589b394156658b79d20bd1a4224e934c34cef0c7364af0664cb1a6e18332889722fa4e8d965c34d81385890e105199752c60c55b5eb789b1351991ca7086393e658708514e109d314384dd32c32c9b0c72acaf05194a182384cb0e9604bf0af1e25d898847cab1d2394b919a0a6972224748dd2acaf0af1763c4bd0b917e2bc319c269aee17227456c31c950579a6a293212a31c5789d62434c56cab98e30418ea48698c14f56f17e12a2ac468ad3325bc708890e6578608d909731c8f3a416d3648f17e0bd2fcd313e7886685e94904ab225ed8134c335570d31e2275733bcc3)
(br 97
(k 9 14 0xb70ab182c4ade1c2a69750d950c524778b98bda8687b4e1a75bc5bd7367c32e3a5432c65bd1f14d12a335bd22c50c35557157312b795e11651427495312b1850caf312cc82644a9723545584a93a2bcd30a6b4e1352742d24aa9ac584e8a191ebe8c584ea92b782e670963534374ad14d15aa1a8a75816e698c6ade29a14d34d6323c952ea29a5c91e5bcab47c478932b4d309713523c9e8dd2ec1a69e97b0b947c6e9b2458568b7a7a16e6e9822862e2091132459c26a822d732865588f2bce904f9aa3a57b312468c68bd312699350469631a6b8935534ab8634bd1b235e34c8f50cf10cd2ea2bc2c66a8cd43c182ad9a634e1aaa6ae621e21ec68c097e0b87084e9aa2c6274cd3325d44f4c114909527a5e9a62b65e4b6b1a2c85cc69b9e196116274eb14934c60b6e1a619660a1e1461aa60aae378665732ea173514e11895bc664ba89d18265a6a77b1e12a34c2546293a15a3654506c8d3254b909d06993ab78af2f45e4478b70af34cc719909d332a28cc8cc95e6385154d4d418ea6ae215e6245f5110af534644535a7222624abb024a9c20a197a6a8d90c499f2de5e8bf34cf116f33228a19b2dcc72bc28c6384797609931caf34c31a374953045bd753a577)
(k 9 16 0x4d93a74874982142ba826d812bcc706393a1350b4ae6638952e26659719763c52831d4d60414d604c72fcaf38453413a4d84ea6a535491c22de2bc292c49751fc69c5b58923415e509312f24d84f5a731263ce10bf31e2bd4d32ce51490bd31a5f5a70cb2e6634196c7826d3d2daa4b12728a28dd31a4f4e90639961814f589384332332c7b2e0e92bcbb29215e8f87291e18f2e4668af2f54318f065ad25791f1e215e708514639d2c0a9a21e31cc086698f17a262659caba9a618e193181534c72bc5c465c172cba9a4091309d60415ea692a698698a49560a132cbc98b0c75250f034cbcb36a4ade15e1892865d4ab3162eab78624b923cd363c23cbf3940c22224e8770b92b41728f92a2ea579a61c2302878af1a651812a3088d13a29a6395e07734d4904e92a8f95614931c62caf2ec5f9d22ea2bc4f8e7862d892eab784695e69831e4eafa29ac5869a8a08f64d6f2ea5f9d616621e59cbb9ca1cab78354898c49722ce5d4af4fc22287aee292b799b47c8112a9f9991672744fd6f0af5dce108114d5c4748c13642bc2bc70a7e6e85256f0d518b66c66d494fc4fd0f394c70469895bc2fc17e4aadebb8b7b1e7583558f181292b78cd9494fcef60cb7)))))))
(br 139
(br 177
(k 9 16 0x1e20bd14a788a19ca518e10314608a49572f4f11c2519360b33646096133c3857f19723c3156f28c3355f0c52be4b9b60f12cc5bca2aca57826c8e96536c1fc8e8cf28cb705cabe33ca582e4a5b1278976070a8a312a99462ec6d97e03185f946528bd1652dccd14d049976a2949149066a9251828d975954b2e66784b8608bd19a17d5dd5f2ec2ec2deb9965334a336cef0c505292e2be4998233c5f87095e19e3149b14d0af274a483145f9e29d81426c8dd5ec4da8a5d9ce17262cc786c9ce0b796e418ef1ce2c2514e12bc0f12c257a8615e7796f5cc2e25f86c86299e7882fccf050a9a669de09d5f4669c25195f0c7a8652450c7795f3c45142f4ef136314e72ec095534a994936426c364c53c4668629ce1ce6d8a195f3749730c33c4746157711d17d126579cecf8c58cd1c22e55f0b969cb78668bd1c234e54dc919319a62b2e09d2541973a432e74b024a9721e22fa62ae219a2e4e55346ccc48b3ad25bccba6212a664b286d9990bd30d97095332608c4b8617d2543bcdb0ef30c2f4c12ed430619b254c5849d0d2ae2b785e9e2a4830ce12ee65c3c470b1e182385651b234a3c46ea920af2b42b4b31b2304e7514d3)
(br 165
(k 9 15 0x5289b2ca1464798225c2fa19750d652bc364a30b915e22c2bca3304cf11d04d9722ca59b2e156314af0a31531264d8b795f2cc5791e6385c85946c97b2e418e2e51f222214ab65c5f42acb2b2e579a605c9561462ad695946c95e698335732acaf0a9aee2bd79142658698559366385791e15736d5f0bb96550c2b4d301a5650a1234ab2bccf39415a698534cf11f176698730a311f17a5586797631d7b0b31764f97201f45e89528c5999e1666c8bb27c5dcd32bcf10558d32bc142658a499e314a50d32f422c628b985594654ccb0c109d28cdb0be98d4442b4cbaca18a658c99892f4d32e45242946d8a32e652465aee175182bb98b2f450c2bd7319908b2e4a327c29464c5e57528c69aa639a157614c105793e2ec5dc6998b33cad594cd3bc34c6085e82ed9f314678d907318b136d38664beb3eb982ad9f33c0c51fcab65c304a2aee6985d85d4be969274d357d1d0d30e619e34cab1932e6498be98b326598598c560caf39c2bc15eb68cd33c19a5989d36c1264e8539ca29403eb2e5bd536644e8cc89d624b315e63854c8b0b8b065ccaf0a139454ccd072afa15ec2857a8a4e8234b29892bc5146393a599961ca1163944e98e04f93abe95e19931c11e4695e17272ada1995c4728a295e614cd28c64c5b4c68578b95942cd532ee3c85c8598a72dea98b9911196bb8bb95e12a515651112e65944ab12cb8e734ce1)
(br 171
(k 9 18 0x1460a130ce131c18a3bcc339c788518c31b6374cd0cf1de5f8e735e738bf1af62db309717e14273b4617e39d9f0e71460e15148b63c385c32de61877b2619e3463143159339c77976145384cb02b4f10ef1c21c2e1b16179284459ce35e39d771c35bcc313b28c25d4373caf0a69de1363845298e39c3645185ecc731e5bcc30618c7384cd22c27450ca29de5d8a28384c35bcbe9730793741866396f3a428a619ce57b7a1861430a3186c699e19ebe9e228a54c6299633454c4f45688d30c5f8e713531ce90a29ce6c85d84d421c8d1cc4e98631cdd0b794612e478c293a17614527447926738c736c0f128a5199e36c28d7d19a0cf2fc36c831cec985f4bb1ce22caf9862fab985199354cef304304346a997d0c162ccd0cf18e5f4e917d0a33345f4bb18e6d8d90c33745ec284bd98678830ca12fa54ce75d432c9e93b1b612e32c31c5c93b0892ca579764985c8c71b6b982bccf12e57c2ec57cb936d430b7916a98ef93b2ee0fe6bc5fb2619e29a6392a19ea185f9af54c26454d7918d234c114d18254d7328ce5)
(k 9 16 0xdd23a5f45e9de33d5315359cbb93d0ef50d6906fd4316523aa3ad2578a183bc67ad2a9b1a2d254d811532e65dcc71530cd0af3c45dc33d532ca709a639d450b39895ccab23465d7717330d4311d51c62c658da98b5cc3ca9a055b2e1773c5bd50ca3aea1565a45f466abe078a9ac7ace5d82f56914d59ce714713d59d810cb94919759c5246c856ace5d9815dc73873b165fc32e46a8ea29a6cf85357f14d57ca28335430558d950cf10c339c0cd33d4339430673ace1ca39c5d54d57c09d60c619ce9d9760708b762c6318b13617a2ed9f28a31650c50c9b28ab28b3b1211f2e4c0aee1752868f8a39de3751d0cf334ab14d08ea9a5148d0731361de8ea8e29ac48535815ddb30444ef2eccb95f1432f4c30c109d30ca696728a739a6bd83846691d312594db11d2e6624cf19f19f384cb0ab043b5e7782aca51ca3347099ebb89a8ef1490c15ccf11c2618b987099e1651e2394cf2ac386c98518ef2ac275831895cccb0f105c99e709663060e62ad3d14970ca286e92e1deb9986578598625110ab35ea4b262be27ac085259f70c524b360cb98c08af0b7524c30e151420c3157754cc7078a923045248e9772ac12aa497130c2b460a8a1af2fabbaa627a0af36478b863864f5691493862bcab0e12a63c5710c33043c427a6c9c2a28c61e23946691d15e0d2b7e6348d0e15942ad7717754df51611566185dce11e254d711820b93c4584e1070ae2594a4b2e32e61a8a3c8b299f31623a30c2ad892e23053d14754c4745e8cd52415e6e89d19a2e43bcc15158134d6f))))
(br 188
(br 69
(br 175
(k 8 15 0x1c90f15343661e2cd8c4b92a69a61a334233dd53945240cf3554934d1d18f2224ed8d0bb30450c2f465d890e550d8d11d5256303854d186e7830db339a698cd1ca1ca5358d2c629a8eb020d52f64d4354e5535750790792ec5c4d916339cbb1c233c6c87999ac586a9ca2ea635611e1392be87286aa761d219ea1986608b98a49e630cc755c4d56f0d318d1b35ecb199e2f62f6cd8d53cc226c58d2af631a5f5a317d31acb9ce0c719e7988713644c9f0c711f18d39cb33854b)
(k 9 16 0x62d4b1c9354608ab1863c57b28a62d3b0c09755345edbd2fab986353b1732c65357b0af0e158c89a9673865861ae64d433c4386c95e1a63166787995ea287991d2daa48ba94526a61b361c10cb2e6cb8d39755247058134c514be9c22ea44466d495b4292b68c13021826058d4d5535bc38454d0f14331619638466a76bd8d3aea1a654d4b1490749a60e930ce154d6f0cbaa6b1a3e1ce3cc33c3dc634b79932bc758d366c34ccd91f2ca605a705f9d643c6cd631a6304c986a95a73a8a1d62dea28b7b2635eb198154c604c683dc7593e0d53dcbf5ec47c6258d35e5f5634ed670bd8a2ae617ac587b9891710d51892bd4b315af0c70c733c27caf1827782f4a2b7a056a8a3557108f3958d23a292b68c98e532e5157d39c19eb88608d91c2738a2a9261b662e61e65f4304e199e39c5f57365c1c233d7321e1cacbb6609b33da3065cd9a960d9b7aa5b86678bf64c39ca58785cd0b91b2de98d6243946694b18d514e16bd5305d9ce0bd39c7b8e50eb19705fac65d9ce3dcc514517e17e73af60fe514be9c2d78609530d51d630d450304a71766a8c339dbf0a19aa31672861597384b1844db318262d7b43d3b55c39ea696d32a18b29aa18e7a76ea8cd943634524c68625e14d56f14d316634758a4ade7b8788d9a9a0d569ca69894ec3aca4ade29a50d8d6f40f14ecd796f634b681aa9daf6de97d64c31abd93529ac0830c7998d3543146bce154ca48e18798b8b6a62daf5343841c2e198b302a6b221bd0d56350f0bb70d43062a761e61e69db663920e570db350c50cc15f557074b6a17b6d4b79a60d52c266869ccd5bcabb9a3660cf73d7b05fa7633cab9ee3367358153464c7bafa1cf5c58d03e9aa081354ad0d52e4474469b23842ae5ed71535bd13537a60a8a2f621ec58799d608721e698879d63dd530e19560c14d43acd354d6f0ef14d6bd575d58f))
(br 97
(k 9 15 0x17a4d4c286ab7a30a788af98e1ce2bea48a4a862f4d309d2e21560d369cc4b4aa4857a6ab7857c2e2cbade50cd363431e1e29d97a4d4b6877865a6ab798209aaf64e8b7b7a1a719a5354934c4ecc160431ebd88799f2bc23a635cf5bc0a195aa495ede8b7887a6a19abd98226aad9490ef63cbf85f9435cc39c9a97129256b3e31aa98668304e947c2b46695e3656f14914963c73af669a8a13b034b2aa197a514a68648bd6f4525851b30d5099385450a11de0f13143541e5bd3bc63a9ab88bd06f58f2ee77a9237a31a87a863925153b2bc2f42765e9361e2a18a997d30a514ef0778ad514be96d5c4c155c2bea682f55715f3ac182778f143c17363cbd336bda8628619e3e89d15a788d943c354b70eb1de66837a559deb78668c95b54915361454c32d6f2f69aaea32e2eea98be8eb057cf16cc57c78982a185c8e72b6364354ad9893c4234c14ecbd28a2fa1ce5cc37a43db954da72c20bb8cf3bc6cd971c2a2aaeb88778b71aa2a6354354f104ca1e6c97a28a3c443cbd192365bd06a9de5d4cd52563)
(br 76
(k 9 19 0x276eab2a6140f762d3b1e2bd80f74ecb1b2a4d57b72458c5ed5f2eed286a8cb1eeca985784316d9b4a276248f11432c66c86953b724614614614d54ecc155c594354b0b4a7242c255cafbaac28c152c304caade27632ea9b020c126c628e105f98a7b84d8e13942ec2bcc90f736c6285e982a181aa9d89d9b639c36c9d982312a997a2be624a9b0a0cb4ece558c3c4cf9655dce764caf8dcb2e1962fe73b3e0af6cd5715f36a728b29571ca60bc20d33aa172c28e11cacf8728abb12314c2b26e4855c878c28bd67de115757c1b4628abb0a2f5c90bd305a552c0c4bc2e087897a30472a96b781f5c15157d0c4a920c16dd570beaaecf86c95764c15a355490d9704794558d98ab6d4e50579ca60a961c15dcaf83953b5eca48d98d555c5256f182d28d29571b9292a5b92b68578e086393575436c73a8a1731464eaaecf8a294926ac086993b0d329273af61b63841c29daf6524c094b2ae7b82dae4af61d5276bd95a1c25f4b68b915aab855cad604e55343dc275a515e1a52be698f75ec1aaab953286c9857cc298e2f4a9b02292b7834aa49a632c2927498e0c2568b9149355451490ef54ca2ac68e82ec579362dc2ed431b634c63869a9615e04d9965686a9769d8b686995aa58da1562b54d0ad17432c7083095e16e2ecd90578ca6091a06aa760cb4ecf158c3c5430490569a6788d952c3c43546da7650cf70a59720fe1aa56a7672839d4b27657823c2bcd54eca58a50f118e989825e82762f4db3dc7487b9c20793145e8a9b02698468bd3045ecb79ca9a85dd4b1ca58c3055714b4c458ccb8cba96a99356158d)
(k 9 17 0x1b231e43ccf724354534e54ec3cc9db7a0c7b663646d4728c799b31269b92a6869a3aaf84edbd1435b450ccd3042f4b68c49bd524d297d055bc26943ca6a36426a89982b786a94313b63cbf89dabe26a44d6f634156a497b087a765bca9b7a32ebe866d8f2fe262b7b1ac983ad3516f0738f373c39cd35342e53b182bdb022f63549a8b98e7312354e507bb1e31e1d69aa1e1d64d57f54c0cd34c75867a1ec78c7b2e1a63ad5f50c63454c0ab32d6d66d49182b7aea0db53439e6cc899a35357717529212672abe0af1caa489d2fa738b8863a922e2be9933cc5cc6553154c6085c87b9922bc36ccd19e2e62eaaf9760cf3c46c97a2be33ce5028cbd33cc150c35439c5e95e2fa354f70a98c4afa355b33943cc394e73053b55c304384af17f3945fcd30b31a644d6f06351319f5f42b460926ab99b0d98c1156898b31a6cb8598709a6bf9ce19309d1cacf8ba8f75bc738b7b2ecd9b62f61a667839caf2fe778b697b2aecf86797f65c5b4beade798c68c68e1444a48e71b217a5b4be8cd3041ce608738d35342de708c15b5cf16d2fa222c686cd7d39c6c8c1394142334d9aae47d7557c3161d6292b6b261973949ab1abf836e75b2e62c19e43d936cc31a5099318d32e66b46ab85d59b226624d1889b2eb7aa6066b4afc8b68cf062ada3c4eb0e55f5930e6b125bcde859473afa72478b26535d50395b534a2bce0bc23dc728c15f59330a34a34ad9b160c15b5a155c2ec312de9cd2da788da9aa1a6b78de8559ca30455d855f59f0729111aab68c119f534669b215e17a5c8698f215e788d90798e717434c7395a334c106daae7b852873956284e56357752c2ec1e414d36c568f27b8578a13bccd17209d08d2e54d079334e105c9ee3c4d50e11a66c84d43bc69634be8cd30545))))
(br 97
(br 202
(k 9 16 0x286c7aa6ba8a1a8a0b996956cd31435d4276b48c757d9f07595b2745149d83a467916274779761992ec3549750d8f1a72fe50cd309d9d604bab64587593acc8a498e0d94f4d357c50d755ec31e7257b2fe664558292665c9156bda8617a4d43665c57b6645ecd357c4ed8119731e57cb89355d40eb5d45d4779462ea4e88b1a66358f1355fcc0aa62fe2fe2b5732c232ea1a8a8785e8c78e797a9e8458c71a614631cba8d354c5e9560c7664698cc8d34d4baab60dea7a458af13d34c9a9755c43364d4af09d34d455bc2de286d99c92f4724c09ed3740f12f57b30235eb7a7a17b4f49ab0a17321c17a6a97318537ea993a17abe85eadede8a489a8e1275450d910e54d710c7a861432f53b03749f17a4e88f0bd3c4274c72de9a94904c8ad4d5451bd0e94d5712bc39a5844ea860bd21c54d8f19227535065a6ae0971078b2ea4aeaab8be878856cf126c2e4788579aa6297a2fecc8b88ef136788bb1111d26c85e9462de57d9969c63c2f57158462cd78d7b0a6657f0af97b2f5574f41996cce4b1e23e3665eabe65d431573321b55cc3357158418f6653d199374e91a732256a8a1433746c8e918f5ecbf86c8a19ba1165e8d299ab082ec579226a8d789b32e3bd5310f3123bc43cad0ad34c284458bd166469e21e25c55f52563)
(br 177
(k 9 15 0x6a8b90709493145b8e15c58f0b7126d78278b8976af91e32e56c6f15f5fc2e257d3d28a34a57d495bc3026995b2de2b67597e27618f4ed850d2b1e31ed7a922a65255704ed8961427a60b32292ababe2ea57ca9ade2be52434e3853d63c39e1e2cbb1e47cd9a9a1b334c70a8a1c265d535c48b28aa294655c515612621829eb1e69c27abfb32057b2ea68514cd2facc86f5714f5770cb89334c32eb8946a98ccabe2fe54c4f58f15757d853bc31419e62a9a1c2648a6969146748c114d0bf3242bc47d7d3846e8c12742ee2ee779765fc1c24e8478ef2ed8f0c556c3645d99eb0825caf9d23841c23a56914d28cd313d19119f3858f2be55ceb0a118b0bf69c7555f2eea69b21112ca55d770bb63c5f51f50c50c628e90479d670a765c8c789eb4e57d6f17315e37450cd905ba7616e11e65c5fcbb34c34caf63c5cc69aee34e4b9d22ee70a8a17e1466791f067afac48698c13bc635972dea992a2862fa34c34cc7a862fa5bd5f3bc584e70e727a0d328c759dea99491530c139d3b17d1822ee0bb3555f1de2c269a7a1de65d531310cf17e5095f52465c22c698af9b2478ef0c114655ccf50c644af3c4bd)
(k 9 16 0x5fca184e8af5142fa4ecbfa7a2bea685dc5e9a6a185cd8f0cca861b265cb8a9a23ebe9815dd4567c2b67580bd6d5772becfa86ba8c697d2e62fa6357f2da2ee0e1372c5ac21776ec2dcafb323766988a32412a88b3e3acc0b322bc5e8cb27437add9cf0c5b9eb0b1e9e8708604d3704182b8b2e3825c57f070b1e2e2d2ac2a28608d30bd584304749452bd3508b1cd285750eb1812ea34e5fcbab2e63cd318f0deb1ebab4a17a15e748f11d69a8d2abe156b6a92b785d49f0d33bc638514eb09d66460afe17627c2ac6999ea18a68758ad99f34d490e797518234c9d04b916789ce14d364c70c899f53463ae618227475a76af81829eb4a1a664833288a7a1de5e93a2e69a822c63b322be6989d5256f5ecbd9a51c1624bf8d2b0212a6fd6f4f41c24aa9a2de34a36abd96f74ccf94d4d44c46fc4ca7a2c24ab0a2f629a1426e9d6a285e99a19b33c11eeb89a8e170c62ce1b36c78e714531e58466d6f142302614a6aee16d2dec78c2aee39dbf7843542f4f128a5953b2bc31c2e245857adec78779111853549d057845b6ab88c886cae2a2a9ade89e8a197a614af84d89e9de5142f65ea864e9710cf1b609d2dec79ba9a89d85d9363bc2ed4308b11a2753513b0e7634d2ada2289d84aa7a27a375352da50cc93042744d55f2a613a524a1b1e3822f4b89850c7b1aa98b7a925084d4a10f15c54d0dab8254c5c54d09b524cd5d557)))
(br 162
(k 7 12 0xbd9911713324d459ae61731f4509b21c24c8b8859af66aa7a17631c6a8af374354cd7040e12ae6e8cd5ccc88332709353757f47c3345cd1f5842e28f8bfa924d4ad0f0a7a5f431e9e8dd18f2b57114727e585990489ba9ab162e619a5edbf2a632e5ec9fb3631eb08c9867af6b29691995f543)
(br 184
(k 7 9 0xbd96f1471eeab869855dc336d3f13f1a63c475abe06da6aab8b7a7a18e55caf8f14fd9b16f15f364a48b6aae0e157c78834ce13653f0d32f61b29f86c8f119aaba8e6a8bd8a3aea524d92c25f478aae1752f6a39a615e34d3f39c1c23dd572ea5a553)
(br 85
(k 6 8 0x989eec797554c2ec1eec7a760e550d975ec2a6b48cd8c0aca39d7b51c19b2ca698e70e74ed7b4fd812266653154c34c40a7a28e5e8a38a9a2662ce50b9aa69a8c9831d8b10e699134fd6f)
(k 9 16 0x149078a92bd95f0c914711339c39d3b1e6bd85ed3b28e4fc5bc39d3f15ecd98a0eb44c7997557c54c7b8a315e4fcef2f45bc6059b1535d4afa6a33627c2ea5cd571496043956954c15aa49e21ca525610ba8e551c3955f1e61caa9ade18d1c2af9472a62263ccd19535bc5fcb7b261cf51c66ca9adeb9b320b7a7ecd889abe336798bd8afaae7383acb30eb3cc55d1351c57c2e57b4ec64c5fcc49755bc4c56954ddf1fc66ca994706a8eb4ecc78f30d551d7b0cdaf6c081ca4c84f90a3544ed892eabd99f57c63caf93b04e9caa1ad20f16241c2cdb161e24f8286deb365d57d0bd13a2daba8cd54c2bcba9ceab86d89f0c757c1e231d5f6242ea5b55f2fe6a83156d39d3f0db1e64ec7888f9430ef1733acb915f28e788c766c57c3dc7597228e57d9913b0eb50d7d15f3c49f1930d918a7888f8c5274e70b9aae2aec999708713a5d57f54c7f02747b89da7ebd98904e8d55ec77ae627eaf97a2e6bdabe5a49f9aada85ecbd3c45a44fd7b62c37aab97b5f45a5536145cc7349e8ad1ba3357b0cd5b5490a497a54c355430d55b5750f12ae3165ed7317360462ca9aea9a8d2e4861487aa651c67ca1abe1133543c44ecd539cc984e872a7627a69afe0e71a6788214eb2e46aa8e1ee395895ec50c26a87875a86c78c6afe0e72a67599f51c1e273af6286afaea2f6069af6c59ce06c9ce43cb310f1b663c39cb728e69afe0d539c64581059b0262d6107399b6058518f5d42cc1aa5b9a6bdabe9f87b9e11536f46f47bafa3165f57513b0f350c0f35ecc0a7a13e6293a2fe5f454ca1ae6de8c5875a8658498aea27a2d2a19ee2269f97a0bd54c31cd917515a788dd1533345ccb69753543356152430237462ac22c24e836cf762c13ab98f754c33cf11531e2baa6a2fa26a1b69d875a8ec582356d0b92b42b58d4c45f4a1075a7624c2763347597a13a5c8c79766d8cf50ce555db3))))))))))
(br 164
(br 162
(br 154
(k 8 17 0x738cd987674214ef0e70cb13e578738c334c34cdb0af3dcad0a10664ad055b0ed8a86b68cd8dc98713631d871a62bd9b5b4bd843c678af52cc799b1876057705fd8119e4d8c315eb5b3a19d5ad9505795a2857117717755cad96b2de1620c35fcbd9772de5adcd030d375dcbd95b0cf5ac67d6f0eb15ec7b3a3e832a5793263c58a8602ecc332628d772f6356b796b6742bc61a864eac26e8302ce9ce15a0fa34c59856af2738f75b4b5011f584ce96233a5488d32c52cb999e0cd8fa5ad610af214d319d2c268ada78817b63c5ecb130c1bd284c35c433a588bfae2b58589611715ad9537430e5d8c70cb98e33d532d62bc2a666cbbab65acd35e4e9)
(br 169
(br 161
(k 6 9 0x5bc1995cd8f336b697730e0eb1a61ee598599b6c399307b9a63ad775a434c34ce92e647b0e618d32da6c98f2de6998712e3dcd50a523a6882dae88e6aca102ca95a32a6a8b48a31a761d9d33579)
(k 9 16 0xbb96b674c783acad0d947436ccd5e415763c22ccf5e4bf9876544f4b19875c42fe604529992f21a26d96b2b46accc83ad991ee3c4cdba232edcaf2336c097f6cc334618d136cb5b3a0f73c422c789a23741a27b9b6d886e40cd58db9674a963c5fc4596b18e3dc5bc7b8c736c664b18f763cd55b45e43ac6b4ce856aca6188eaf20c32c44c8eb10ec085a4f315621ccd63c1b2354a716515a2a44e9865e4354cd36c344618c9ad61792b42ccbc9aa1ba354354cd6758f5b415b64d9b0db1b109b3a473a1e5acbfb0e2e66785957f08eafe67466af2d78b686bd7932a5c5872e65fcc0b4e33219a6757916b23ec98b8887af2c38c3973605770438439627585a45fd6325c23cbcb0e2f26748b21e61821cdb3358f6cc33c0e95bc8719eb58679871a71121b2b29024d843b1e04ccb121d8f3ac3a4478cf16f0972dec78de47cc30990b8952748dd02c6b899369ce92b413a558b3354689b60ad36c61d6b3359734c5b45b59d09309739c64c64d7934cad14a0ad6b458c18656b1e2ee61c9d6745fc58d875c458c30ecead21775a59311d2859506395ab28bf898b2e63c31cc35b4079474b519316ab68ce99527418e8e8c32857935418e5486394a186b68699710c09a6ce8c71935e51d34409b34c61c9309d2ac34cbf14a5a82444dad663863826cb534d330b29623545a8bc8698a363c2a5632b458ca50c7284c33a45945ad6d03cb72bc99518f1cd1a26d8d7ad631e0cf1b654af233264cc7ada0cf2a5af23c186b58b1102294a12b46cc19ebc85691e69865daf0d35e44e8f730eb5834432ca95e4db6c418615240ad20cb27c61b0e2c416f69c5bc8934c2c50f0f3186c3ad60a913a69832d8f1862e8816cc20c61ca9068aee30c2f25ddb91c161ca58fa569b614b5b415aa5af22f2c389d2959d334ef))
(br 157
(k 9 15 0xd91a2b18658d12b4668b1857ad632ab98d0af2ae8c38878f727eb5843cb5866a7e1eed7b0e0c39d63c866a7e10257afeb285e4eb1eeb485fc5fd9d3261eeb5aca1d2ca86a8bfb2a6857931eb1843c654879ce196759871eebc8654d0ac61a158d872f2ae875d630ca9af58cd5aee2eec9859887ac6c38ce8e9074ac66acc332619a598a35fd6565cb713f19d2fe684b58cd5e439c4fc4fda71ee5f93f6bc6751f0eb64c356758bb5fcb70d11ba365a10f31ee1ce5fcbb5ad650b71c51a2d0861cd791f2dcbb8618d16859d0eb0bb16e5e59d2fec78bfad6b487b8eb1b21763ac8f8c39ee5b96b5757b1790f3334688619ba05eda13648fbda3749906d99a17939c7b9a2375b116317b64c4fc2f2d29b161c57afe5cccd87baee27e5e56b1631762d67bb1e6a83cc6d85d96e17f3ccaf17716361cf73540f25b8b1152758b59e21ce61c2dcf734461c4fc2bd7f26c16e2ed3f21e5fd6b18763c61cb58bfb4263d630bfb4258c6e56b2a4dd6756d016ed79eebb9930af2f22eecf88797765d631770c367d730b59aa2ee354b719a186354f11693a42d66a9e60b75a4335a12ee7585d85acbb2c6cf9b6c38cf816e669ee8faf621e1b63556363d43)
(br 181
(br 116
(k 9 15 0x2bc2646797615636cc70bc99edc8638af30c588b191d5c42669f8f3027a4da7e5d9ce152618b184d91667af616a619165089d0c324c30cb1136638274458c331cab0f30ab126638b28ae96a6195e1865d8528619526d8285630bb22c6399e778598bb0ef30c5ec8799e08b3cc22cca9862c66795ea1864c5c463a662d487b0e19e14326630d87154bb0c39de43c67867861b0eb791611d264588dd1b6133126d39764e8cb97f1de33cb790f58c30ed796f08e98e2e26e8cf17130c58b7a18e186378379aa5a8c390f17634ab786eac6b295e0d52bc5ecd917b2fe5da7e5b826c61b0e33c9f8c7ade09d15a27a5ab0223a15256ae218616ae9ad21d70c34f58717165c2d58f07398f61d9519e4586c56f27e3325a434a568dd6c587595eb1631632bc35e594cb95ec38c08b2ad2b78d399e10e30c1cd870dea6658caf1650c369d6f5fc2cabf9870af6053f2dc39c574b51620b72c4dd06795e15eb29a50ab13236c678b126cad43c22c5bc3996e44c2d44fc5d99739c5593613616ebf96f30c2fe4d99ebd8c085a96f5a40b75bd696942ca2d56965c594bd8695652b6c39776542ee5483e9622b4cf64cd3)
(br 120
(k 8 14 0x695af0d79ce2cd7b0659ce15e69af20f750c32cef6e5691796545485e4d516939c5884598669858b02ce864c5c4ef6541862bcd35a461d436b4ad061d7b5c434d8f17165c6b43646a8d48e2b261b165c8b34d7134ad78cb865cc9ae2d7b2a1a616259b021c55ecca9420dcaee6987bafe32ec3861af60b13bcbdac20b334c77b02cea7a32e32a33c654c35eca1aba0cf50c31e08b23457b7e6a4d5196352698c799edc8372cd9a533cbfb3a1ee43d7919b5c56d)
(br 119
(k 9 16 0xb70af162798589a614a0d232cd395234e48869c9b2040c730c65b4e34e679421e69f82dd691e616eb28c38690926191217634c658c094258b3a2ca23c7983e9860c32c4318810c31ec32c871712942eccf2840d334231e3cc8f5dd690c38c3aeedcada30e1e6204488fab283c96d2c41126196330250b3a0cf20c9985dc7910f2842eeb18d2618679a63cc31c528db1e6b9af21735dc594b119d1e65dd691775e5432b450c7984799e1a653850cb119e5a83483491e14ea181ac892bcc358430c2c4cb0cb5cc32c6182845b57130c284589962c62c64599926d3317312228424cb98f25785587995e26d3f2d42d46193a12630c4d87989b89d30c9117716e57861881664c70639160c361d3327e186186b995e6681bd630b736c2bcab2867b858858b0eb19a518e5e49b04db265382c4870b126c449561266182d24d962162204b50b4962558499864e8c988f1931368e83c9865685a8b10d216a3c95e06d91e33c23cc31165684d9621b64e830c8929c5ccaf334d335415e23a5299616e33c8f12615a2c4d30c9a3a574ab06395a584c30478af1aa8e8474a90852bc7d14a16e1f44799a152694b48638b6aee4795ace8548cd33a1162bc2ec578c31ee34d7710a56863adabc86188e8cd14ab088516932a588c38f719534d7750cd1)
(k 9 17 0x892863f82ee4795a224d30892dc32c9b11a6682dc6dac65cc2b4ce9790cf26c29c5b85699e669a61325e458d872e6b68568b71872bc34ccf50cd51a621c6786991e30cad14a2bc15e9f8cf26c598186569a610257822c618cf08b2bcad08b2accd09931c4fcb335419e698b8a7e19e579521962b419e458c715e13633c5ed6f15e63cd3354b108d09b19ebd8678c78811362ccaf50c18f22c588990cd204d50ad19a26cbdb5e19aa18b68b799abc9a65a8548af1af2f6dd853b1e16e31c13630d9d34c1aa2cace9a657b4a1a6478638af1930996744d9a633266af216e59831cb30b363c2ccaf0d55e56d099b1e5bc30c57b0e27e59a866c9e613624c2c64d843c9b19a5bb3a15a26c224cd09b1560792c4b70b13347d34c2de6d8cf50c2c6ce8bb97350c5ccab2bc16ed284d8c317b2c4d3021c4d9620f25b8b798669822cb71366c8694ad15666b3a0d319ace95216e116b695e0b734c12a2a4b72bc1165798618f2bcb799a2f667a867986049316550ca137415a2ccb52f616ab6856859ada5782c6bf88f5dc5fd611772b4b49a616e15e5489f8c305d1425482bc61b3a5b856ada5d9ba1761763444fc8b2bc2ca1665a8b72bc2ca579761312ec5fc5995e9fada1764fd7b03e95a27e4d82ccb52bc11623cad0af27e13667b262ee5b90227e2bc9d1930b51663785a91e2bc990cf08767c26d3f15e589a66a8152459862cc5b8678679365d858cb70599764da7e2f267413f26c811a25b8a92bc2a45fc990d293207d2d4d52f2538578c32541cc63d6115e598c38d3b3e2c62ccd7afe35e9f97926cd3364e7))))
(br 178
(br 109
(k 7 13 0x24461c2de3c9a617634d6330c1464c8c318716330d6d03c89b26431e3c986698bb96f31ea19ba16d34a5bcb719631c5b4c316d27e5d8fa4c850c99234d905b4b334c568970699326387b922226244bb0569a62ecc335430e488ad0791a64fc891ab19d15ab1856ade1de34d8730c29d7905d84895ab18448ad34d173341322b4d306191d34c2dccd6942b5432da0cd5dca585dd9d19d334910b099a448853bcd1)
(k 9 14 0x3cc2daa5b0e1873cd7f24c618bf85d93f3546c91a35a704b0afec3861cb50af3445d9de16108d52c6ed6361c5c42057f65469cd88d6afeb9830ed3b26bc9a61793645a8d11bf61c4fcd35ece70f70d13bc758559a61762f2698699a273aee15615630c5dcb78588569aab1a2e778dd1d618727e58cbd9aa12a0d15b4ae9320f227e458bb8c315e6895a6985ed63374e705998709b4fcbf85e4509762cd6339c34d1706756339d770d3286619b2091674244ad2da2de61cd9162374669e6d0815e3dc79ada6a8d90bb2da6e8758af1862f6d8b2a5696939cd10f32c210a1763e8dd674d919322630cd50bc95a2645a8c39ba748cd34c4fc748474e919a698799b217b30c5d9ba0bbb5e5cc6998675a860b54745b45b4af3542bc678871562446a8698d130cad0589a67485d858c579628b8cc9863cccd3bd8f16f037656da53cdbf1a50e91d630d6f66cb1b0e336336c38e75ec3ccbd81b27999b5bd870f34fca186682ec234d939da758c3ac374d31e61a2a19790d79a261c61ac62c66c8758d94dd7768434a64d5b28606999758ce769c8b89b96316350cc9aeeeb85ec2f269afe0bd9a62cc6cb2a9f85c4b50b51b2bc8879a2b1858d1d1635b46eb0e7385ed5b0cd1b261d3f3cc33a1aa3bc66af23456326e61d776cc39c5a8f310acea3a0b53bcd102d4f302047d264eb3656d0e715e15e5dcd31ee56827c699322541711e4d30c32ec34caf2b4e9077a8634c0de674b695eb19131631a6619aa10e68c79857b662f61bb34d6f30c2bc69b2650c674618e958c39c22c584748f2618b794e284a19d66e85884faee0ad2bcef1b21d67b8ce9ba069986569e61ee6a85dd950f361c618d1584cd63cb7))
(k 9 16 0x16f2ae32eb18c98c303658758461ccb9933556333630e30d7f0599ce3bc6d9790db58c0ad2c2355b315657b26a5ada30e2f2b199a3740af64cd30cf63c5b4c30b099e528618b1867a96cb852c26d631d4d305595e34c58cb4b2ec99ce18f34c34e698cb354354b50529691695b4af3446bc9b8d08cb0bb1966da961b11b61b6ce976c385295e15a3546d9a6669debb8e2877aae6843546e8698caa8653877a2e32a32a2c6cc9aa5a869823daf0c7b0ece9de68ac233a714c38b182d5633bd170db655690d30d913a264e905d8d09632ddcd3543bcd1074b8223e3a59736d5d1733261e66ccb99a13346886a8db1b96cd6316f0e70a533c6e4b71b6b1b2e32e32a6e466ac61d258c58c991a25b85bab66986d8cf2c6a1af222e61c6cc5e5170bca2e778689b61ba7395a0db5e45e5953545e4e969c64c326d29aa34674b1eb18c3afe1a55bcb9b620b53cc738c314a63c1ce36d970c7af67495219a2ee142362bc99a568bc8793626a8638c7986749deab8da8da8e93bd615c51d))))))
(br 117
(br 183
(br 97
(k 9 19 0xd6b029a8ba8ba9814d55316357c4455d13d34a16ecb97b2be07311eb2a8623a11eb29a630a166c09314d42eecb8d0abe50c5dd895749518305f86696534d692ca2dd971a63bc4457b312d79375dc13acb96d2f22dab2b3617b2744dd65306c78f7997306624cda3a2ea32e54854b1235e3123b9a62d266d6d0d322217e529dea98d58d0ac636458cbd0bd34c4c4c08c7ac634abe15f6642bc648d36042a6df9770d8b02afb561af5dcc199b17732d750d7aee17aafb3e1af5dcc795333ede82f4c1aa617aafa6219218e6eada9ab3a30247454dbd17715f2a6c08a988923cd30bb8479c163cd30d365c22c69af64d447498abed18bb8c7aca54d751532ea6f5331a32beb183357715f58c8e8a9b7abcae21a62e263d1d1ab302af9630bca6a33aafaeead86146fd9d2ea6255311d2c650cd28ef2dac1877aca064a7a584674b0b7ec096d4d426acd85b56560cb7058c77acad28d3165624a18c0a6a1bb2c2b2adac785e8c7a3a16ac08475ab27ab09632daaf8ba857a862dc382889653bc5d49e88f6242f4674dd1613769e85ab5a0fa65874b7a9a95f19d2865e56d5dd87)
(k 9 17 0x5a95d09997a266648a51322d4bf1332e6658c08b114a5385e85899a32c34c34cb30d32fc4442d4d35e426a5b44c97e0cd4ccb30d311e5a99232e32e779891c1312bc8bb9814d46756d32d5316d286ae90e1790cd2d48757c3029a8398b5594ae88e8c48c4b0e475431610b54745ed3134c35aae9872f2b18c396d06eac6aeb060b561d8157c2c40cdafe8eb86aea8e1111dec18a11ccd1993264285630c9306a1847499196bc86594304e8966999b1431ec34c730d91a6334a303c8e628d832d42441a632c7d0d33a46b4a10d326e51b2e1a6478d6b06ae8674cb9352dacd8d689126a5b58726e99aee5b82da6495a2a6668af97a16e2f466a3a1922a4658c70f72f57715f064a6ac08478f707d08f334d31432bd770cd18f34c2dc668c79a6bca3a08b2dc5786695210e69ada5a8b68a98ce96d5dc5b4bbabe0c75b469aca2be63d1d2641bc638cb17e2bc23cd30afa3a5941cca1ada5b847aee5a8698509ba2ca374b708111631cbd29d8714331234c5a4b706ea6ac08bb8a99a66686e8a199ad483345b8c7196ba8ce9162ee33aa98cea8e699875b5330b706c96e2f464aee35e57d470c90c923d650d90bd6851d574f302fcc90690735e4ad03faee302bc97ace8d29ba15a2247bb5a1ee61d6d0b30912da5baca0b72f4668bb93518137e1debbaa62a65e51d08157c1de2f57750d8708f594a70b196d57c3a46c8cb9ba31c6f4bf0bf32457cbd5dc3246c8a197a8e865c2dd3718e5e8d90b332565574db))
(br 120
(k 9 18 0x5882257f14e2cd3d29a16661c225331f4b10b1274d314a07d1165885298e5684996a2ec2666997e0508fa54829cd32c44e8b515f31e294ad30c2f651cd32f417e15f39cbb20463cb509f51c2ec5a92629414e8798f17e14e32a2944996aaf853aee31214a22d5f27c5e4aea761a650d472f429a57d431521522f45b45494d295890b694d2a44985994ab89866c8b682b5791662842c607d5c56d30ca963c31217a6246f2a415234d7f31e4984f86183c8c361c5a926778bf858b1eb6aa60b1b1e5a4ae9529d81265689f4cc32a3e96d2c43bc698a72f42a55d0b115e5aa8e2da1c45845cd311571575d4ad97118f5847d2f42b65ccba8c7ae25e9521750875846054d67459859ada58a6a6582bc0872cd535b56316d4f42bcad08f15ec384d93a15f27c2da57d3b15f3cd8933660ca68afaee13e5dd4757430ea694313a2b42fc4e8ad2a42be569a66180f25b55313a51d9303f99631c618ad1352fc754ccc9)
(br 155
(k 9 17 0x24c2ba5e9b62fe58ca99ce26636cc92f617b39c2f4db5dca38674c297f06eabab9a760b55e4e7674db186ae94d2eabb98f0c35c42bd4717917932ab198f2e2a986d873a9a17e17eb18bc9975fd531790c9654c395d2e69d8619332ea27639c618deb42ae8b55dc0c34755763d8915d0bf5dc30ce731e51d7b2a461c4ccc99872f60c317ebda762662bcbda8eae85fd5d0878bf44c63ca319717661af6b285ecc98594ca95d2f2ceb2e32ec48bc9651ab2d465cc35fd3b2e217621ebd88785ed5d19d5949916acb8625d361c65cc3266bbac65b82f4bdac22f661863cba98130c5d4b99b616a30ce755c1eebaaf29a823d531b615a15a488a91752a6639863942a65e458d5d08930cdb18e284bd0870cbaa617555c23d6163c5d454d6336cc317b2c65b947334ef1791861925a85a82d579655ab0b894e1cebc853a261ce14e5b96632a61af606685bb9eca8e55ec664b517b17f66472af21662ddab6042dc2cc6acb7324165655970ef11e5d98608e9b24c8ad1ab5ec594c918616e30c5e96a15a66af2b18302498b36ac5e46546c8db1926059d0c916536d7f58c112594db0b32dce55755f)
(br 169
(br 153
(k 8 13 0x17555cc7987654c09790988675af5dca965c2f25d5af624b693e31e3342d4669a647861ccb0b30b310e658ba9122d4d317114b5dcb1b12197064b2ac39524f85487f13e2f2638668e529c1fcd3040b3659adabf8c39af17a0872f4444c334c624352c4aee654625632a455c5e57f08f5dcc7ada19d614d78ca9931776a5751955e463d6d179605352fc2d4658dc8810b117ea38b194d0a75d4a533430e728b531c1423358730c2626598119a34c335630c09265e4c72f4ef)
(br 97
(k 8 13 0x1770e99ab6550f2fe0e9177334ef0ef4d4654d30479836554361c35687ada31211e6acd332e1522d55f0d5a1e61cbc9deb1863c335873bccb96d2be21e1cc5a9a6c084784488f6ad8f1ab43cd32ee286cb81a4d30932c4b88c957c34d6d087a865b463d970c957ca90538ad14d2a45a89d08f24d871872f4638538bd43cef5a411ed58d5b0e2be43ca70c3b2acb830a3cb560b557cca94361cb1836d872c6cb8ce985185624142cbb2a4e8b6aea54830ad5aee654325811ab5b414a8788f5d5351ab1422f42fcbc84e852b1e2be47b5665ccd3bd57)
(k 9 13 0xca8b9b022ae1eec0aee09aaeeab84fabec282fcbd16232c598dd584b282ca499a61522f4599b61de3dcbf0ef32d630cb18e0bf27ccd0d917e0c7aca4085f9ee698cb18e5e85b469b625f8c917732c32cbd1eeb181b22b56d52c8eb3233a2942a45ea62475870659920e5294c70f72fc196ce9951ee5eaae26a2f4af96d604995e41e45281a4a936c6986699619a5f86697a1de5fcaf84c9ca1526698e1962f4669b232665cbb8bcafe21e1ee32c2fcef5a4162b48cd34d8f1ab57c5fcc78cbabec085a50f0ef26250d7305093e43c7793166c33472abeabb2a1620a1364bf0e532c36cc70c71422fca19ba0fe222548ef0a5222a1855d430892caaf8479de6d99a13621e9a84db2e1695944eabe1b677852a865eb0e538af857c8b1c44e8c916d1692a58f17f047b1eb49a60de146478bf58c34c2b669b1e366cc82ccbd3dc2f49d0af9a664857ccd18e2dac786593a2d27b8274c7325570cb09334c73810ece9a63bc54b1e21e10f2cc8f325636543348e85488897ace96d15f32432c6f46259d22c3249d08b5b42fcf755c15f1deceb322da334f70cd34d4b16d13232455d5f26ac08668af90f3240bf13ad9b3a192c49112f5635e404d9262ccbd1e669831c930b327c23c879a6648378bf32c27a17e8eabe6242f48e9a650cd90c90811924444d93e294cd61cb5)))
(k 9 15 0x27c52a6aab99b02a46997e7989996d27c5b8335571de61aee296296bbb061ca13229c2f4c327c27455c8b08b16e6996a14a179604b714e2ec3345e8d330d7b57c5cc26630d69099992aeaee1a636d6519b0b75dcb297f56c23a29d6508114e30d690dd0b7187594c95744c44e9690e95742dcd32e6334b509f1792945d8ceb0230d7b57d991430d5abeb482be2749b1de50cc7b3aab89e84097a19d5b4b28b4a8e6c8cb02dc9d3a4c715f11e27ca1879840a8e0bd5a55f654cd2d41e652d9d17b0f30b719ad19c36755f09f0b6abe6d82f4db1bf2dd770dd3cd4308e92623a528638389e6588798d927c17a668af9b213a58ce92dc34c5b4d939cb50bd15f14b2c657cbd6742be5e9661b632a6ca862ca5dc2745e9ce2865b9ca13a474e906d8f31a6ce8e90bf17aaf94316323a5b9ba4cb0e069aeea186746cb563a40b7474b69956ad6957c50d7514311e2bc2866693a32abaaae29a60c50ccaaeeb186c94d143334639630cb26a3c9ba264caa6a57c8e912286588b508b2f49d15f2cc6548e98114a7486c89d14a1b219abb98350c5886696a2c6474e923d8730c2f461d4d0d32da2d46d86549d16a5b8d919d2f57719b18350d4757561)))))
(br 142
(br 123
(k 9 18 0x2255d14e09714e2ac7d0a72b44d952342624b092205196a9b99e0a736cc716132c2de2648f12a2cca98b585ad6954c54cab0b71162ac58cbb96923c4a8b35bcb08fa099584a393669816f54cc394b2a42a57336c5597b05689d36c559a62dc20c2b42ac8134c3bd612d42a651c4fd6b34c8b3341a60ad34ccd29cc934ac499316b60cbf9712b652cc38498b59e6ab8b6aba32660d690cf58c51c798cf5ec2d461c930b51b6136bdac62ee56c64d472d616a36d632deb496e0892d41692c47d14222d6b2ba2642baa38ae9695ac2d23e891142b98b798754cab0ab17329cae9b67785684e82b59d5a431cb11f42741f48f1262c61e49b09b21cb516f0b707911656ad611616e4e8931365aaf216a20464aba10209d102648b16641a45bc47992b494e13f2de23d6b11617b26cf316354c2d4aea8e16a1362490e4c9a66a8b495716954c1a6bb8c78b73cc9d9530549e62ac58cb713616e63cd32642dcbd942c38bd815234c6f0cb1fc6389f8638fe5b8fad785b81f597312d795e15e0bda7e55b3212634cbf8af31c2bd610af1529b9530c70732c65b85b8d32ac57adece85b8b79692f6558d518e54d1f5acdd)
(br 121
(k 9 15 0x9fad65dcd316a2d2594cd05b9af2dcaf1666c8bf0a330c28ccf0c33742d65595636c5a56b31ebb84790e1b22acc306f1b62dc730870e615e1ccb716b5ec2dcb596a409a61790d330cad05991611656ad608163c5dd790d315eb5b3a66ade0a53a45bcb48b5af61d263c9934c5a823c63c8134cbd0b79a633a5a8ab8d330ccd58417710e36d6f0c9ad22dec3ad6698116618cf16a32e659b20cf22cb599aab94b54c09b2f4599161169f82aec79165accd0a5b0e2e25b53f0458932d6c393f3bc27eb59365a85acb505ab125ac2d6499deab8b69571575754329616b3bd6f2bc2b4658a70a58b8a7ed9829d6f2d22debcad616f23cb48a7126c796a08f2d4538af36463c26c812d62d6204a75ecd33542945dc0a1364730b79b2bb8b59d2c38b595d4fc2fec396f30c3a4af2a43a46693f30e1423a466952af861cbd8a68c3af2ab85aa7ed9861d6b0cd1165298614abb85dc3f8a72deb58a694a24caf3bc2be0d957c8b2ee2eeadb0e2bc5dc458594e92bd6f14d4fcb70b7aee2d61775bc5b2bc2eebda9a2f60b52bd6f5e414e4084c95a2c40b72bd6b0995dce90af96f264539b2398116c38d4adeb58568952dcc334cc7)
(br 119
(k 9 15 0x14630e4dc4e9764fc6740fa2d48f186b78558b590e04096ab4aa6c98ce85948f64d6134c156c995e0935ac34cc316e638ce82d59d15a698bb9b613a6181864e94658c2c45396b0b12d4619a6a9858d170b29465a8b195716318755c9b08b15e589861161575c4c306dac655ca35e5370c30911cc408ce99502c48d30d8723c5945ad9d32aa1ac203296216a488528b58ba5088330cc73341932a622d6b16b2dc61c9331c15a2a622c61d6b284c715e6189b83eaba5846399e0fa18e2d2a9861858916b795a2d22d25889f9461cc8d0408b169c3993a07f18e5693216f1cc28c63b4e54858832622d6b28e5595abd9a6748146a6961334584604bd1892d4351570b8aa6b18b2ade5686d8d3051ade558c18c31772ec2bd931ed58d370b595630c5b98e2caa98fa14a2f661d7b0e628c5aac6b084082dc8128c0b651956b78ab8a354c16ca698e0ab34d772de2dc678c315f24cc709f96b2ac15657ade58d991572c631d531f464c28d3f2a61a632a33c51ac2b18618a32c633d6f23d9d0cf18617758c64d570c331c31d7b4dc31cb1b321875ecab0c754c36c638a98cf1b62a655aeeb7af219e2c460cae8bbade1995dd7b2ac15eb78b79a631e5dd7b0af55c654d5ac6b08519872aea9a86688b58cb0b1a2e29c9716316324c186186c7aae2d6c9861af60c79865ad5761cb79165a82c26196a28e6595e2d616a578cd4fc1835acab0c9ad6499530af16f6641225b95314d2ba274498a75ad8730cc70932d65bc20457c932d65bc5acc49714fc5dcc796b2de2d69f8f25a85bd6b31c132d885ab321792d47957439c2de55ad62ee2ba4da8e1366784c98618653af637210e1263e8cd20424c24c795c424c5a9470810f21a49d1cc658204b50ab5ac618a75ec2d6658b586756b1f4b52c56934cd5)
(br 116
(k 9 16 0x30c6a8b799e5b85bccf1aaa1827cd50b19435acdb19e15d33c8b1320d550c30ea1ac22c2af98608b08b2b422c91354678990d530c9b2ec5bc5ac458b588b4dc4c97615e619520972dc5984d9762bc61cb189715e2ae5098617b1862ec9b264116678c30a315e5bade1760b1ae261cc317e4685d8bc99e30e0debd9861762de619872d6c48618678c31f55d2a4146b78265770c33756316b4fc2ecb1b0e5ba6e1660cbb0eab822d5f58cc354cd9051855aa60ab54c51aee13236cb5a2622e36cb58e609361cb597b30c1bc4095e548b58c3a2e2d64c8c39772b65ac5ad5716b64c2653f62461c9fabe1325ad7b06716b192af97b30c0c357d6b19e459361860379c722d6f061b0e57ad62dec98b28c3ad6bf85ad6f56c2de61af61ab179192c39862cd5f0d9ad69f851aee5b98e1172a657c812d619e2ac619895bc47caf9261564fc9d5bc4c89331c59ad615358cb29611a537ab78b2ad28b836cc78d95bc2a56330c3368f8d0843b36b78b7b4e043ad655a7e2d22cab7b1e458b78a9575eb1a70b09632ba34ab7b4e09361cb18d3afe312b78e60c72de568b1595171321a756ca9828c93192b185486f2a659464ade6184996f3366cca9916ea86196b28e0ae9666a8c339c1695bd6b19251cab5ec56c186bdabe15e9f8b28bb8ab5ed9917916345c71c1f5772c6ae8579631b14f438eb2ad21695dd7b5ac1791f45c4ad12a63986b785896913a15f162458ae93abd9aa1632c4b486195d5ec31c30d7b265612dc126a982bd6933e1169f97b04e9b62ac4584f47d2dd6f5ac1772d6624a91aa3eaba1652b45b8b10b12bc594870b59472bcbb857b3e2a651cbf2fe3125ad6f1cd170d2ad62ba32ab5b4e16f1cd770b7ad6bd839aa61992acb095319907d364c75949964cd3)
(k 8 16 0x22417b4fd6b2a4578654569a66884fcb70ad34c175892965a857c5b8bf82dc59afe4c8bf8b598f21cb534cd10bb2c62c60922ad7b2d20b32045596a6985b95e5eac215e1666993a1b22fc58c9f9660d94fc57822c5aac615a488af2ecb715703c9669f8b484fd831228f8bf58c8116b2cc58cb709116a4997611f1665d93a0ae976b192e1164fc166574bc82fad6408b196e24cbb36427c2da9f96a1b2a589114b5a45ac5aaae579360e613215e399b232c56c2645689b126b185ac9b2bac3849a9613628e574b308129d3f2d422c4c89f95f08147c679362be5e4ae837ad65985a85a9b253af6037ae211e40999081584b507d17b204bd0bd8d24ead2699aa2961aa9f85c4c32961669f9b231e27430d570bd9b2cc8ca95d09b5ad3f16e11a1baaf89b13f2dc2d66e8fe2fc67ac65d8b595d2c627e364654b595d2a42d46895d52c63c26d6b55d8917f1764fcb72bd37)))))
(br 152
(br 182
(k 9 18 0x2b4a99e61e61631a62ae61b3a266798db0db3dd530ba8d088116e11e588db0b130d9d3bc55ade171122204528b13bcc73347382c46d0599369f8b71cc24c5b9a65a8b192213313652cab93f1653122ac912d48b04689b2d45b89125c24464cb59361635ad3b09b2d44fc58d5f32e61c26d6b31e45858c9f9225b97613e5945a95e0914ec54c9d845a8e34a5a58f1571475a4a9b2a5c4b50ab2763257913b08b63d873dc27e3dc9119a31cdb16b26630c27c659652bc22cc39ee27e6385ec8b19a19a998afad2699e619334c1a622c6d2c45a4af0f72442d636891162638408930b89162bd4709364c64c58c63dbf61d6b2d413322c7b93f2d4244af18e5b8538b715e1025a82496916b32cb10c3244cd3bcd518721e15a2445d9aa54c1565998e2f654ca90678d3196a9855ade1661665898e056962b58913548b0f70cf0b13355718952c2c4196889a11122c4ab6642acc3854aa6b7821ccd1620ab61c91354354588a531ca70449aa28e5aca99a628e30e5cd6b2de156a99961995ac2ad5331d333942ac2340fe4487939ca3864ce716b2acd30cb2fc638c32b42f6ba98933c2d6234690cf03ead665b122b46195216b61c62563163312458624f705d96b20452d8921c624a518930c5ad6315e6796a32457c204b513f5ac2be5acb563ca38c489b2440499025aabe18f2d5530c71162bc61cb51996256b18f0af27e5ed6b2441a45585aba2a3b7e0bb18e23ec48ef15eb58b5b1e32a6255364c2bc44885053b263684d96a64863cb18f75a45a4c30469b9312b1855a7e5a84f8bf5ed3b354f1)
(br 206
(br 86
(k 9 15 0x28e0cf39436cbb10f1866987299a4fd6b1991ee0b557c9a8619652ea5c5a70b116616637e4eb4eb59d20bb93a162ccad67298e1e62d630eaf97b1eebd8f72f25c45a96958cb70492d232c39479af62c6488748992d451cf726c5d42ea2496e2ea594af861ac648b4e2f616a5e55f2ea624a39710490492d43e8b88c322434ad2175125a734c5a41c8b1040ba2624490e50e71ee2494216e2d26995f0b562489049265993540612bcb70db28e33c578690b51460f2649866982bcc30c32d45acd34d436c619521474cc18931c5b95615631ccf10f13a31cdb08b34c624d55ac1e4698a929ce50c3aca51cf75bc312728b8993116394669a60a7394cf03249b3a41563a56f2ae34d35152638638e50459d26994335434c5187298e6d8c38bc8cd4cca595708b31cf308b1572d499861cc9ad258cd339c5a49a8d330e7baa60af30c3f8312204ab14a27cc7081312738c319618e30cc926c196739520b7aee15e739895ac5ad5309b57c22cc334cf1)
(br 94
(k 9 14 0x1362dc9a96a2bc54816ab49aa2d2479a61a61226a95619a23d17204cd28c186b588134c5accb0cd13a1f4a913a2dec98cd34d53061d6910f21d6b22e30d6f34cab069af254c54c6693a638668b50c312e704b516a4db264b89d28e669a6b484c98e18e4884895e6a9de1a65bcbb99a30c4b95316f1866991e0d35bcab034d175bc4c8879864e84b8bb1226a8c736c4cc22ccd0850b59225a428e4ba66668af3545ac55d790bd986af8c3aa62eab2969192639e60891a723c589896d457dd116308955cb4869a66a982662d6669121a5691226a8998b5933312b782a4cb116a98999892245393a2f20de1a49d31ce502e93b26c5ac409221029a8409421aa19e30c5d1421a640822ccf1a62d661826c91354354a15ec6587219654cef5a45a57b08116b5a4d316f1a6c085ec8b1a629c61abe1a69a86191704ebbab5aea2a60cf43d6b16b26ac0b123489a8850509022e8ba82ead61975ac63dc55a46916b065ad62eb125482bccf324f1)
(k 9 19 0x116c3858cb72d46d829cdb1532ac342745772be372a9ade2deb2854c9131c29c07d5ac9b28434c8935426631d6b067b1e21ca72c4e50699332aea98588ab933284488d3354639e61992946d86d8c30c32c430c58aa6372cc91e1462dc34cb11b60d32d5530db2a62e9022d62c44098e1a625c5a8418bf16a25c2d912186488b8857ad615e409426a9de0b7312b584daa6136af97b2c5972deb585896e2eec485ba8e162af82dd7728e16eaf9aa10e10e5aaa669816a63abe09b31d6b2ec31c4a8654c496a4d9922c65a445c5aabe5f8c48c70b7ad62ee638b78cb54cab0b5ade31cb716b16e588558b72a632cd50caad2126af82ad890b72c41165888916e6aad613321c21cab54cd33942a434c5d8c75ac18eb59d209b31c5b845ce95a4489aa32413f4456b334db1691ca2d2a984eca736cf706397b13e588bb8d32d45b8bb16f18e5dcbf1b628e30a2d45dcc398eb5869abe18ea98b1953069b4eaf84cad6bc8b584c83b912cc953624224224cabba1121a4408b16b569354196a39530b59aa57ca992618e54ca50699534ccb10d518e5b9ca28e2844cc811171b630cb195f74434e5bd8516f605a10d31022944f8db186a999a77824c9a9962d632d891921891265dc54c812be6a84d8a7324d30ab8d2112c48a9196324c33c49d)))
(br 102
(k 8 12 0x798c70b595672af61ee64cc3aa61ca1aa35216ec39cae6ade0b51a61a6459aa153266d98459561332dd87063b2e5ec33c558d31a157c8b5ac5a5b3444244d530e2dc1e4ab29ce517b0afaa6067abe508bd902244d522c2d254cd34ccf361436661d5316f18eb28b58d296961c5ac26d8718608161c30c911421cb0a35a61c50af25c4d53bc13351dad0d50d3133354f30cb18e77ad62eee88e696f0bd9aac38b79562de1deb58c931d6505bd170d55acef5c575)
(br 94
(k 9 14 0xd304e8d318e10e5d5895bcc2956b58558c759461c18eabad61892a579266a99ca0c35bc5bd7116f13518e26a35e63b122ea5c59b6d56b063b0ab28c98b597955c30d6f30230ab1aa6778a59332ae738c38c4ac65bcba854d872f6153325810c92b432ec28bd9af19561db51852546fc65d952b5891852de372bdaf20d21871f434cad624648c48c730d755acf10b595f6146d58107798e4883bc224d56d4a99855a430eb58c2abe196b18b5963192c086189f5a4192569852c6c49e212219e32cb19e20f132d690cb2d25dcc75d424430e116c99a6b4acad685cc5ed7931caf9de2d6729a67798e395531531893949d0c9aa65ecab15f3921de57cc713e2d4910915edb13558501c56b6242f26255754c1aab59572f2e4b2a0c3312b5877aee14234e27c912c66aaea1a60e51e6c386c53f1b15ad7b2ea639535943941567286256b32d750e50e526abaaf22a62a62be72b0ec28638af1a60c7244e51b6b2ade16b5dcc48c2abe09932a7798954c196baadec086cdc516b6b49ab627241866995a2d61965ecd306394264cef355850c3ad66141c45ed356f5891c560430e62434c77b020cb1a6568d530ebdad6302625576540c34d5570d318933c77ce734e15221e349960cf1a6c48539aa30c66cc4b2abd8c95ad753c5cd)
(k 8 13 0x37e5956b05b8ab162b59ca1850c76245b94331234d6b594a39ca28e312b585a8c71a622ed29710d361d653a56f0698c70c73956b1895bd990e50c49ca654a9286266324d354c0bab1265826cab1866985e58931c654c95ac30a69aa67880ab214f13241695d4999a6186638269e228e57c6596b1862a6c48618f115e2d6639dec2829d692a67b9aa09f98761469cc75acaf86dac61a627d690c716e1a68b86a91622eb1aea748a98c988b34c6d13a16926cbb1221952f2b49ee2be639aa2d60c74fc65d332c6d39774ccc386985898eb583c986264af9636641935a4d30d34cd533a450c354a18cb5ac30e6a84d98eaf857c9b1165ac45caf34c21e558d330cf12b5ad)))))
(br 137
(br 116
(k 9 15 0x28eaf8b30b12bc2ccab0b12d56b34c16ab08699aa5b8db17628e36cc90cb95654c4f8b731c9d0cf16eb48cf34d815ac34d331891925a85d8c71162bc548d330c31c619221a631c648648c71a62a6c09322be5d457d572de34cc3266e88678789a619e67c8798e2ae1aabd9320c75ec22cd32ae6185acc716369cbda6606198ec38d50d534cb196aca86984d4c709934c7309130c4f848aca1951044896ad682dcc71a62ca5bcc30789a636c5945898e15e61863af61cab78bd8b79a61866399eb5b7a56831c34cd50618fa1aa5b9422f62dc6991a2f62dcaf93a26e27caf95218e2be6996aca8ca826eca97b1f46548d2a44a8d504dd952dc362caad65ab120b70c70e509bae667b422d56b1772eaa3831d372deb2b2e061aded08b596ebd833c6384a857ad626e5b9b23e85488d2442dc18e3e88d5acb5625bd1891a61325b85d8b757c34c618c72d58157430c9985a5330b0ac65a56b2ba5e5e5054af62946ac6998658cba8698c74cdd10bdaae2f6998ba833d7b31d6b0c36246842ee9bb12ae8ae863aae19e31d7b5e5bd0cf18e2c25b82d6788b5ac2589a612a15e4fcc713a34cc96054d)
(br 121
(k 7 13 0xd91aa45845aea16b364669892da6c9355bc3124d9aa5785b56f19e518549350b7b125b55764c25c3f8bf0d51422d6b795ec38354afaaebd82bcd918715e6585795f3542bccf15f33457d5d52c33c33cab95261c36c2f66259d2ea2f6ae96d2a56f05eade9a8b731c2ca5786c8595892be5eaba04d9aa578b71921aa57c649665a86c98e2be594355953342dc6389936d3f)
(br 120
(k 8 15 0x17b13615326c578931aa4dad62a4c708f18e18e538af3645ac1a47d5b422d4d15e0d6568a981f57727c24c61ad663952688b796b16b2f65bc469865981529d84f936619760c326c30ca92fc08f2ec4bb0e22d5f19d0c48a395e3e95229659859abe2be2cc5ac57936344bd0d9abe0b526caf35455c51d332fc0a115a2344db2e29c49a1e2bc999867383e8bcad61bd32adc8348b78de0d24fb1e2c42c6b5ae215d27d470af13e64854d8f087b2a5742f456b3ab594d624a90e703945e48b03fb2a548bc91a879ceb585d9972ba2fcc7a7637a4ec9f5ec534a99472d609d95327c49b1e3241fc30c5595eb5b3a0a92e2c7824c468b543d6b0a9325795b4cb18f0e713314ec78539972bc62429c55b52186c0adeb580fab7956156478b7986bb833eb596f0ab575af0ae96b5bcb351c3241027396b16b30c8b57cd3)
(br 114
(br 188
(k 8 15 0x3a2057cd5724715812f4c4b2a19a265850dcad6196a99895d419a6c4bdba219acaaca05d19e548cc94a1a72a4d097b087b4eaf834a6a4e854ccb17631c9a8d326443c2e867af6156658cd135654d08922f64d4afba2354a1189364c08c089d1aa023c7d2a5e1392605d1264bd6740bd6242f4e75ac65c69aee1b90bd62466952a9831d7b595bd09313b32e176af9b62bec0aba0a131c54c6397b2ea528d506995633c6d99aa682fc55ccb19ea9816b43ccb2a663c9934e26ab795619e14a54cab1b663867cb789d95e57c993556d)
(br 206
(k 9 15 0x668679660733446393219a588d299b16b61ca50b598e568574539b62fc5d8cf57c31c13330e10eb795a3e9566597b15d2da6246889b89d3120d1624669562ee5d454d6f2d6de8ba17e39836d871a24ccb5b4e14639d7b0a395303ea1eb59563365ac2ad535bccb2a4574b58678db2aca98a98999575ac5ac61d5358d890c493b28e54c7d32c43c9faca3121875ad6118e1964fcd516b69c5ad531872d6b2ada1aa1aa6d8cd17e33c5dabe14a1650a131ccf5acaf83989d1aa73af64d861c3eaca2eec782bab78a7594db0af11e0de378de688379523e86917a21ed38cd2ac2b45bcc98b7b0e34ecf96611e669b612a31c6a8548cd23ccf5ac33c1ccb28cd36d5f08f181116274c98bd5841f4b2828d9317a265771621a4ab177326654d50999aa66a8e69852cbbaea1b61b654cc75bc56ca582b4ab5bcd1043ccb19eb78c08b13125d4c71812ea69ad616f2ac13ab59962d65d4b698e9982d6624c733c7389d5ed35)
(k 9 16 0x55867af631c32c2f4c08c75bc2accf4d4574c0abe26e5745849d17b3666a887aa631eb58c48955bc4d419e9aaa66381812d2b59a64d56f0d3296679561a219ab595d57c0d326ab798f2acaf89f853abe2d657c7f36c57ce761cb316516f624a39530c098f34d6b0ca95d0a73358557c5085bcb317633c63a6a478c095f0b08b7a6ac38b096f2d2d48638d36053d5ac2f66256116b6054d32a352ae85846aabe19e4ed7b16b6258513f31e57c51d6f0ab54c2acca96b6cc6382bd6b0d557d875b4b305bc5bd895ac585351850cd5ad5f2ba3122c2739531aa1125883545d8db2246393214e5ada75b4b323de51952ca5bc30655aba16d5bc9ab0e0b69aac3abe1ce2ac5746a99e31ca117731e654c18a6b122b6c383341b6b69aac3abe0b7b62b68b6b7a1b66699559432aaf8bbaca51cc196d5748f7042d2738ab01fcdb27654c9a98561cc094d2644cd950c718933c5bcd317b0a15d42ea509962f6b28548b1059ade08b5bc8f08b54d896f431caf2f426a624c718133c5bc5bd8134d3d1972ca5ecb4863b02a68654559651f434c8b3356b0d9a9a2ac3e86999a6885ad9905bcb332eb594734c26ecb9891475bca90bf1763555f031d6b33d7b575af)))
(k 8 13 0xae82a4b48fa0fa698a689934c34cab073156578fab0b3a15e2c25a96616d5dca5af205791617b574a92f23e8b34dc081152ce8b190f5b4b554c2be4586788f34c34c9d26e1562c64ccaba6e2744795e0ab9165a854ac6a997a1331f42dcaf15726630e67c2d58f05aad6ab95eb685795f2742ee11ea3b3e16a15e11ed4a6632a15eb6ad25ed8f0bdad610e5a84094e678458538b52dd5f34c16e4f85a446a6611a5796a489aa0c798734d6b2be1222bc69ca758cb71cc7d073254c79630e6c48b69325a84d8b70e65286986996e5ec34d5f2059d057d632da8797513d33a57c2fd6d09b65d5718752d5313d18709967431e87aa6b6b3216e60c31eb595f55c5ad330cf52c4cd7b4dc1f4468b715726c1b423cb50992cc07d204b529cd308d08b06f2ccb507d2f45095e16e2bc91354d9)))))
(br 157
(br 159
(k 7 13 0x16615eae96d364f30654b30c4ad65d8549a2789ce2da334db064857d89364f11b64786d93a1e62f616d2be7996a29ccd05d8ad14216a5f8a72342ec2ac831af053ad6559ee041b4ab595d10a29cdb2dc9106c9661955740916555d6244b96e2bc61cab16b2ec59ada166bd8fa1b22da578ca843ad624c649764c88f94e2d639cb18b596615e30e5acb33ccb526cd5)
(k 9 16 0x6a96b0a35dc9b89bae616a0b72d64d84dada136a1867ca193e1568f9862861e261abe5d8cf85ad892865b4d50b5b3e11a6c8b53c430d372bd87065ad65b462464d6b286cc851aee57cb98624b99b69b8b58789ce374c343c5b410f1e4cd162344e51ce3a42dc64d770bf5b4386b6b1e28626c30cb71431361364f84d97e09f16b3cd432bc5b9ee19a30d5f61cd50d4b0e19630c3250f05db0ec782d4d531e1aa689eeb68618245ad61d5f3c40bcb1e6d8c797eb686d8c343c0f130d0f61d535a42cc738c304e8d502f81161cdb361c8116e6a936294e70aea6e57c30e4f9aa39cc32ec16b2ec20c9b10f2cc529ce3cc2da294ae9765f863c9a8c927c3444f92e2d6364664d59a219d3446589a96b39d8715a87986186519e21561963749b0668ab16e8f83cc9b2fcd50bb1ba3342fcd51432dc913dd7b0bf1a231e61cf70970d114a599ce0b5624b69962da624af98616e2bcb5833e8f8b588b97e409362dc594af2ec25c2dcaf17e39ccb0cd0912ecdb0bdb5e61c65831e5b88d2ec36c9b23c26cbf0689221a2b48b52bcf705b95e619aa14613230cbb0bf96e624af0bb10f65caf9ca1892cc13226c5bb9216e2946d99f15e2d59d1891fc5f97673826c5e4a3176c48ce97e7ba6e0579aa3445b51f354478b495e3456b31e2946497617a057ad64d9aa23e6896615f2da624649362a4bf0b10738cba1e1623785895eb58c926ccb046ada33ac48ce86cadaa18688a196d2bc2bc8b0bf84d8ad6559743d6b1890a9344a516d13633a2b4a9324c33c563))
(br 102
(br 177
(k 8 14 0x5bd6503488711e54aa66d85b8cf04d9aa6984d83549b2ee568a91666d82a4db16123cd15ac2d65b9532d417a2d6589a60bb14d4cd7716f1a158427e3c9aa2c56b2be5b8a983e8234d517b4dcbb08b15269ad6678b685b553122ce9752c211e6a887aca6d9ca2d60549025e8b534c5185a94a1a663c4585ed3717715a69834c7d26d6b33c5a4d998f05a9aab59430ad1aabc8bb14a31e51a2e33a0e6a9828d530a523c6ab1e153295610a52c2d090f15e5dc468cf4dc19e47ade17f30e5bcc7a1e11e69aa60ba1765bd6127419c5788b2e26aad6618588c317711a28c61a6e0b132cd50bb861ad6ce828d7750d612dc15aa989b09b59426cd505ad6f43c5d8a994650cc314b2c2146bb8a58a98a98a323d770a35859d16150cd10ad0893545dd3728616f28c8f45c2b42dcd51372a626c5a4d55ac32c43c7930c11e568a517707f54ca33457936cef)
(br 182
(k 9 18 0xab54c34ca991f5ac54d430d32e250ca985b94e16e28645ad61925ad793545e4b28bf887179296bbaa618e43cb98a730e2a6abad609115aa988788f2a41a49f05689f54d7715315323d6f344db17704199e57cb58c331c2041a64095a5d5530c78638695e4ad2ea0296349b6bc8c32b553069aa661d4d23c36c204d30569a615a14b2b57109b2dc5c4af1e5790d395a29c69354b0834c810d333c51ca516e06934cc19b6306618518589a6146c18b795f30c5ed6b5841a2204831f4db0db26c33c33c8134c528529961025f86996221e11e69986a988b9710d32d46184f8b70723624cca593f5c489023cad224690c32442bc998b520416a698658af4ccb1354594bb85bad657ca981a48330cc767434c5acb1034d6f2c42de69aee408b785929614630cb123c12e112539a62dc578c335430e478a51620896545358708f2c4a70c7b2a5a82c48713e14a618db0c395e5b9a215eb5ac2a19de1561b23553f0ad156698af0af55c63831ebd9a62f62cd3f1b22bc2bd570ad1666383557109b204568a92debc9162de2de3659d19d31c32416f34d53204ad063cd32042de69a8e324578ab847d5761d6b0af1b29f9aa1020592c440b3a50c15e40966b096a1de2bec385a97b34c15e34c63aca222325532beb78458459aa5846756f0d52bc63aae6187793f0b115a30c638bf0659622d25a95e15e4f9aa2ac34c35a5dd9d51d6f09b0fe3367786189b22c32d4b0cb16b192449a6a9a6679858858a2216634c1a60d25990e6aa8e0b351ca516516f23c594b598e0795ac489aa0d35bd5f0bb17b34c344a30a31a6b79335dcb70ba869af6b58528a92a6bc99e1aa594a98c70d50d54fc29cc715355d6b0a914ebc9b614d2eec3823c5493f14a2c429c9167429d435ac5ac8b0c72de54d3316516f14aa98c7ad60a94cd775e40911fc5b8a99523e85b8d31ac478c194707354cb30b150cd12ace5)
(k 9 15 0x5382f45385eb5eb59871695e4d3069b2e26cb50ab14e33a5aaf613e6886989b0d32dd43055aa629ab984d8ad0ad3440b6b494e698ab96f1690ba94ecf96f5ac54cd150cdb09d11216965cba9521a6bd8684d32dc15669a862c46d9a617934db330e5ec2c45095616f34cb702ed8736c55a865383557b05ad6f11e558b599754c354b596e6985b98e9981464196e156bd82a4479566994334429c29c5b9a6af9ca1932f630d6b19718e355331611aa5a8d785a9ee55cbd85d56f4cc2d54b50c52c2ea52d534cc16b2045c4a92d42f2112ba98520421c4795299ade0ce9aa19d47cc7aa65a96100d52b4811525ab3ab78c35a428c5589b17ebd9a6047b0e5bcbd89b34c63abe798b58614810f35adb116b5d426eba8c713a6183cd6b0c730cd5079b622cae08b49aa38245c30e63dc130d752c24785ec664b595ab29cd5bc9bb0e54c61db55a4c08caae2d88c78b795745c5ed6b16f2ae61b0a18317b5ac36c5bd6b54c7d1b345c176b58a9ae261aea18730c5aac2d786a8caac266430eca86b595354b0ad21aa61c61d6f18732ab0aeaa189b8d516965436c2a6d9987302d88568d555cb5b0abc8db97b17167c352da9652e2c39791532f628581061a6e54c19f6ccc398318f54daf19f2f6a1b6aba8cd98f0a354d5753431cc98d30c718718ea9ad21963cc23c4e9a6b785daae28634c79af6342c085795330650c5bca58c7b0e31cf314628e10210279b1e0bd23d6b08116b3548734cb505b07961ca586d9761620f2679a617e66c6994b28ca70c19462bc28cc191e0ad36cd3023d8f10ec98578cd88128d4308f34d6109f0a714634cdb196a985198e6885d89b98f28c09b5a4539aa10e29c51ade69a2e17655c43d7b0b09763984e94614a176b595e17b5ac5a89d10663808f43cdb5bc2242de449b6b497b34cc3674ef)))
(br 182
(k 9 16 0x4ccb795715e61c24c7907d34c4c96a15a0fa5a9162442b44895e31c1a46389121e174358638a929434c5bcaf1222ec5344998e0af23c34d53091354534a998e238fa68b3a1560ab5bcd3176156584af0b79572bc998559a934cd550c2ac2ad530ab2a45280e4ad083116348369990924c8a931c31c126638d3264d50792d62dcb55e443cab9651522f213354c8f34c0a516a54d9d2f22c2598e60b18fa22455c9914ab08b091a479b216954c1f4479a621e4ccaf2ace70ad08909931c34cb50912bc2d4c9354266a984f9aa31c61d6f05b98e599b2798a19531435ac2c64ccb31531eb58d9d1332f6a1b1e33a50c54ccda6ab786385aae2af82d65dcbd9de2ee4d59f16363d4302ed8706894a2d53318758c5d0bfaa65dc9a863d875ac7d67433aa9aded485a4b98ce0ce0676748f16b2cc1b233a86c38c38b495f2aece8c3a865d82b4a68f25181925ad9d382c398e18f50ca98c7ad657c57cc72f618f286a995f5bc8b1692ae116b795edf81762d55761c61cc72de2d6bdaf231216644822ca915e2d66599e14d14d2946758f5c437acead60a526c2d62e9522f246b126c82cd8913515f2e24d45d2a458ca189aaea286b0828d8f0ba2a65c4af9662a6b1b3a52821cb18fa2665ed432f2b59a20dcad62a45ad772be50cd12b42b4548b53250f3c416b264439636742d68f9432ac365531aa31cdd)
(br 120
(k 8 14 0x15a5d45fcc39950ad17f534d490f6246243bd871a6a98c4b0619d6545898157c19d43d5317f2a6a685788b10f534cf14d57c5694ad98a18688a92be3a868a1e6485347d07d5c461cb897b6546755f0659751a42becaae25084595f294675772a677877a9a33ac48d30a698925c534ce916af8a6a8632a6597b7ac07d344ef19d29a0a5535712a453461d5f2cca1a1e2a661454cd519d584675892e2d4b1e0af133625bd3021b26044d9a614363c1a45783e91a57595302c39de19631ebd8b533c30e2c4d1b2aaf86053d19eb79161b226e6787789b1b21de45899ae20ae8fa234cf2ed950488d92a4a195e19e654a50589dec09420d53bc2c29e8bbb0a30e5855d1715d5af16f6246254316f15d2ee778b495e19e4d867a861a20bd67c9b34d9d6a40fa2845784691e6c824cef14208b126ce95202bb2e739362bccb08d152116234cb02e9164d99e1521225e9a206b344ad43d6b)
(k 9 14 0x878bd0d128c23c5eade0bb5e457851aba1765e8ab99e9b8878b79a64e851854c8f34cb502de69ad654cb8b5e30222448b3a345610b50e622c2ba5a8f232a4c8ae8af2842ee5793a04449b1f41f4932d456826da91e41f4ca9326982665a94222c913543025acb116b3645b8ae96a29a4f4a50bb98765cd288d0b51a716a69ac20d35bc69cd92dc34d5f23c5b9a61b4458458d36544b89e846847916ca96a18f22cbb0d916e25c26cbb2445943643e9420fa5a8912bcd519717f1465dcaf1710cf5aca90ad16e16e46b120b597667af60ad2ec5a9de06c9165486c92e1623464b96aafa6e1de57c32a604b51955a4d30458d357cd90b51a734ca906788f65c77946a99d20d316e6c82dcd92940fa6983654d2dcd10bb37434cbd19d0caad65c53d17a5a97b015ab2ad211e999a61a64b822c9b0a6abe548d336417aaf84788f9362b4d32d5530778b71572f6679761de2be2345b9b2458398b71de5787788b2be1b24689b16e5aa6e17a132698b5274e7))))))))))
(br 162
(br 180
(br 112
(br 84
(k 9 16 0x714ae8a198f654dd13a0d09951536c5b5375dd09d95328edd9795b48e90a1b12fa0d0b2e18b685ab1a163cc386cc4cd8f30e685e56c5d55e465034434cc38d2e28e29b24a9a564427436649899a8e2e2b58d232e346bf86db162fe51cb396368466cd08b761c6cc1cec397f6857975461ca98a99474cc2f222c791ce23ca71735ac34c31c9315e6890a0ba2140d336d872665e48d08d19ab5830cdb2d64a9b2da89986caf2344684e091a1ab1c134c6adb55e4345b11ab0e734cb18d1684851b32fa63cf4b0eb6a9a067902244196be9126e86ea3a1d458c5f51f0688ea6599a22e266658739a630c9d09d04ab1e2f2e2847b72344d0863aba1696d17728e54c2756b05f94e19639ca9916345bb0bb9a62d6cc8af30ec78d08b5b2ab19ba428998c33ac458ab11ec786198e5e454c5acc72cc5e4c78aead60875dc73a8e16b3745cc954745dc5988716f39ec78c7b0e262bcaa6698be9950b308b1a62cc3acbf1cce70731e451c9785aaa647b5616b54ca38474b511f3344a8a99333758f06fdc514637edc88f63cbcaee37e6ec438b50b539cbcafacc8be88eb1e45c21e73a76112b58d99a131e97865ccd5dc5ac8b8598a32d42d4bf23d630cb0c334c668638d319639c4110f18e34c952745d0a7063ad64a824ccb0bb8e734cb718631c9d05f8892146844cc30d8718423c63ce77a430c63ad62ee30ed0aba4a8ba045ae6228890791220f223c31d6b174350e08f26885b93a66a9ace84e82bd771165cc2fd3b574374274bbb3a04e96ebba9a29a7382cce754d3302bd8f10f39d330cb9ce61cb78cf1ba45ad60698baa68a698f474be9862ba1a64ed3d2d4e9)
(br 108
(k 7 13 0xf2ce81668e8bb9ad34cb729c59a3ace86982e96608239cd697eb696a0ca1aab693d2e45ad4d2042d69eae20b690a5c84f4d516b28e2ccb2b3a2d6b08712d4534b693d2355d0b5b8a17e38a51c6845d2cd9d11a2662661664991615e34c63ad618e34c5f833c8b2cc50c4596727657aba15d3ac998c708f34c5789d85f88f22d8730d4d0bf16619d29c31e5ad9d2cc5a8ba5853d2542342284ccbf1662bc28cb5204cd)
(br 92
(k 7 15 0x8d0a76b48527a08f34c2bcb6845b6a61cb58bb9534cc8553434cd516d27a5a85791d2d611634c23d8f34c9d18e32299823e18e4991e61b0e18e2bd6b5346b4a69d232222ed6845a9a4282ce42b5a4f4be96a4a8b584ec4bca3ac23556d2340af0d37946390a3545a9022c24aa3a0b52557d66428c6981e95e0f26a8698a3214d1064ccdb025adc535a16551d910c0ad65dcd089d8a38e9594d0b224a8c093b4f46849d8d55b55d)
(br 116
(k 7 13 0x6f2544cd7739c8f96e1ce0812dd332bcd30c09735745345ba6623ea998e4e8ce859a8ece8ceaa617e9d8d8acaae816634dad5ad3d0a396b31e9eae216b0e71b53d18ebe84e8931ad165574d319d5f4952d40b58f24ec48a7a09f1342bcb316b2fa4a891574b51126181ce5aae213d2d46d0cb96f34c578b52545ac5ad9d16b374a6a6611d29a2441548b1a631c950ea0932fa698af1b41b4b530cb1)
(k 9 17 0x24c34cc30c788b5346e8a390a1b4af2546b42da57902668578374af0c7354669560af29a6885599a28cc30d12cc9104ec6f1a61a6538a311f166558af1c516b53447d7d31c950ab14e1a61bc2d6698e21a62bcd52cc4cccd14d32c6184996b09310a5ac5ad4d31c6d82ccab1866992ad686989d84a89334c5798615e2fa5ad8131c33a4f4b32ce65aba4e823ca399a15e428ce8910c30e24e8618c753434cd10c71a24292a29a31e8b8c32d60c7254be96d166688da0d15346e8da99a1a2428d55c4b101565accb2bc534c32c4534368cb16130c143254a33dcd10be9472d62d630cb30cb1565b95e4e8274c30ae93a659d611708bad65785995619647cb716b30c9d14d09209318c6d1650b332c6c4a68552bd6b10a5882146d29a0ab1b41b43895e15e4292a689a629a0bf11f34c57a2e4082cc28c579a68b828cdb30c28c578c22c22cc4d8b15ac6d0654af51cb5832d472d623e14665892ce816e579532ca698cb1c42c432c2bcc31471a6588b71954d344cd2245a85a81c4b119a19630c2dc38aba4e8b57147545e44bca3adacc8684579ba688b59775756106680ba409a65395d1245745d1756b574d6ae67045196619a5749b2d4334911623820e719630d5d714186aeb42196102574496b49d0d311f2b62c2c78c798631e6796a4a8b28b99a1057a8e38ab5ac2668950b114e28c579ba0d32d4853459d015eae9660d3574c30ceaba6593a24414634c52c50ca318f1ce6995e68823c5793a2c275823d8f28cc315d0eb30cb32541b4b10658b711e16ee084789f22423e6d922688da96516732d713354d09b19a0c32d5330cb43c7b85a8c31360b889a1c4b506f30c1bc388c3274b303893a6585f56d344274274cb374af05796616a4784f4ce9664e8599120712bc32d3d0816749b09d374d335479)))))
(br 184
(k 9 19 0xcf1f5b553427cad14d344f109f334534618a69d66c8db16737429ac881566e90a534cb15d29a6883adb12d458c688dd2b4e70db19e31e5f46d98632227cc70619b25a9d22c664c534568e963c6ac3a4af5fc1a27b8e95bcb5858cb51a21e6364748d59ba99ace1d62ce6e8b50e70e75346e9a205d9ce09b39c39cad1ba578f26a84f8aeb225945a9d215e15ea39870d6b26b396f2d614d2a45a96b58cd965cb70798eb5fc6a8bf84cd7f2dce91476ec575c50a3ae66454d17f09b51cc78eb2d6cc8c796b61c61c5b9172ee6ccc796b58c354344cd3dd7b05ab5a335330e75f5470bea66c785a94729c51cc79336fc618569a23826cccdb0e45c51c51d7b382ae84f4ad04495a6e8a90af186688b50c098f59cb2856ae6668f28ad27a6a8a38be9472ba5a86e95d594e96c40b3714d903e95228e5a9d23766e83e9aa16a5dc2d54731e54da30dd262ca8a99b332ec38e08569e28b82b4e734593062cdca7a36abf9b232e2f6bf9ce2f6c086d5975cc6d5a531eb583642a4e91f4c88d119a19757465c30cae967644d91652c41a515273b226892a1aa3a46895a1b10d51d22bd332b42b4cd0619ce6885486189995a748bd8cb1333a4b10891d26a86599a0b139c31e378b71b6549a23eb8215e39c7883cc738db2d66c92a1d211a3a4e71735ac0ba7498609517439c39cb71b62feb58fa6c9522ce3a45cd6b2c415e1f4569ce17b39cc334466b6aa69a630e18632c73831c7d3542b41163ea9a13d5acd52c432c1f463d3d354b502babf94d2bc7d3441732c6a68fa29ac899ad7816a2bd3d355310579a20b590a5785dc5195e5ec9503e962162da9e21ce0a930cd12b54d0b123a382569aa2ee5f4618b714d5accd62c2a48e85345cd5d2a49504297615630c5cc39d7b2c4b29a60e72a4cf18e3e8b59aa0a68fa99861b6207930c4f4a68fac384f4c8b1e4bc8b32a2f6b595a16b1815f47d35a2b41a6c08e74f4b53a4ef)
(br 88
(k 9 18 0xaf266a1832ccd30229c5eca1ad61366184d8952d4d30b59a631c1a63e8b55941e45c95e18e4c45796b32c34c5d8c31995ac2dcb58cea62658b28d20da204c78bb902a6869a8e8b823d473cc618ccad65783cd4d18608b2dccb2a4cd3bc0b5704a1afa09b5f59911d16a2742047d6745acad06d05aa765dca6b0eb685b4d50d319651cb516e16611accad616a4099a7b86541612dc45664cb01c8ef32ca93ac26c5acbb16e04096a3e80de4d8b24e81363eafa368ad34c0d23e95e7381b411ac396314d28e3e8af2a4b5996032c7d2a54d30c58429a5ac8d0da4285ad3d16b234950a390a5f40de32ca9102a68f4ad63e9a612a29a29a579526784f43bc4d8fa408ea87049b5b46d35434c4a8812b4f114305a956778b70b72ec2a6594b59de2d6548b296b16e534af31c5ec58d6b33c674be84f4b56b45ec4f463c7d095274b505a93a32a2b43eb3a99a8e0fa47c39c9d54c5ad1d0ad0fa5ec1525ec7d30c2bcd6ad6a683e8ccad6b29a67486986996d1d21a62bd9d51c1a64cd8f29c6659504d9768b87486992a1125b8569610953a59930c15ea18cb8748892bc39d7b6656b0999ce36245c710a18e2b582bd950d32f6b588b3a4a93741debe86983557d2bc1aabe9de3e83e8cb95e15eb686996e0698a32147d2c610251c6756b11633a7057d044ad65b95e18e34c1f4af30cef534594388b70a351c6196b0a32e6674cb33419624d4d0e2186738498cb1ceb695a1731f41f4d50ef1a6568368e094d1f4b68a32bc669ee0cb3dc50c5b95e10e698a9374d1)
(br 64
(br 104
(k 7 9 0x5b85b95e7394305795e594ad39c2b4b71b6374d31652a6a18569a66d8569263546d8b915a16e51a869d8055354bb1462dd432bcf702154d2e46b4c78d55bcb598f28eb286a89f156bb95e0638852e54d0ab2bd7306939cef)
(br 108
(k 8 14 0xa183e93627636c738cf18e1365f85955d1ce759660e72cc9b17e1ce5d9a60fa2d61ce69aba1a6a695e4a81f4e92dc22618f29ceb1741667385acbb3745749e85b9ba388fa176759ba5b42ccaea7a26c6541059d474850a9a660bc8facd851d9d6555d0698cf374aead674830e3eb6a6944744d8678e905196e758face825e758fad099153416ea68a68e72fc5791a548644950e291a9e8a689a29a29a5b89e9d23e8a696b6b429c748b58fa8e834c850853ac6a8e91ad5355d09f35a2665746857929a799615b4b904596e18e2d65b82a5792cc2dc26caf4ccf33341c417750caf23a16d2bcb90a195e598b591d1472d6579a6798b708d0479524f8698898d32fcb70b728eb09d623a0aeaf65f9d61663e84789507d1d6539a608f34c3895e37e4ecd68538b32bd6d39cb5)
(k 9 15 0xb59ce2acd31530b731c33c33a3e9a631d6b0d31ce9994d18e9989997618e2f673ad62fc4ecdb04298e6746745ece734d5d14d17b5ac33a3eaba679527482dce71ee2761ce5f9d617e2dcd318e2d645c47ca194e5684eceb13320d8f5ccb59332ec5ad6339c5ccd319e2e6639526e82dc498b289313e6383e96533c8b0c8a9a9995d2e433a4ec57b3216e3cc26d1f0f32bc8b0bb95308f2bcf316b3bd330d315a2bc5958f45ccd03cc4f95e15e594559a66683b8a18772dc698af126758c71ce15e3bc58cf114b39ccf2d45cc675651b92fa1ee5ecbeacabc834ce745c51c0e92bd4729a54c2bd776740f351caf63c674a6ae69982bd7d17d4ecbb8674739a6a982b459b3a1b6668dd595870f711714e2ca5a8ee5b41ee9d8b5674428ce85cada1769dae611d34c4682fa9e972a189b0ceae67796d24c34c2cc538ad0b71365d93a0e61f4b539c5acbe9650dc95a15a8e8b508bb8a9e9650b55f4790ad06f4f4b90e71472765cada57b3227a13a2ec578bd96f2b59d18732e5ede505787992615a739a60af4f48d0892dc6743ccaf3bcb506996a05d9362869d8b24e8448e099150c3499d2b451cb5a7a5382d49db0eb6828e77b3a28eb985a82dd9d2da579ce99b5a2f62869d9a113b1ce342b28fa05da76bd9431432bc1ce4e85a95e26cd36742ec4d9ba2ee4ed6d574d5)))
(br 208
(k 9 17 0x1f447d5d0cb2ba4689d16d2b415a6892a1b6344568c39431a67894724c579de688fa19a5748d13a1de4aa9a35a3446d90a11a2f22bab29a616534cf30930b58d11f4cb3dc21c498f71e6579aa5c8710344db1aa39c6e8b22542ec5c8d11baae9220cb27419d2755d2bc0fa658a6aba594b901365b93a13a5784e986ae9ba2545681ccb70a697728e5acaf3bc0b595a618af39cd314d09f2bc6a8913dc584dd3445b416d584e283bd6d6b4591a2ed8cc8a686d95a688688ad675c1334790c308a2445b429ab6b5a5c8b699d1611aa5b4b95742ce2c262c61af62f6c8839cd365c644bdaba30e3ac61a86a68f695d2866e8c385ac61936bd8d30a35759d2541ce12a69a9a689b203e90a5ac50d5d3746886e99a186334b68739953746895a1873ac374e723e2da59c59d3d17d2babc996179179574ccaee23ea386e8f159c59d8f30e4fb62186146778a38a33ac58c519ba1770e55d117117039574dd30ee08186569ce6880ba24cad1d434c393c59d15d23a2ee47434d4714763c5ecbb98f58c58c788aeb0eb5b3a23a389b20f318669847b5636c6aceb03e8cea3a234619a62bcd90ef0bf98f2f67396b3656308b1d619a254d49913ca25e27c478e71f439c37b6a6c8ef61c62ce09d50b691a6c9720d91a62ba5acb199e30c8d097996364618fa2c634c23426c3e99611a1d43e9867395a78839c1a673878986378b71f424c2bce72b439c8501bc7339cd903e9a66d8578e73bcd1534a9)
(br 220
(br 52
(k 7 16 0xf49432f6a693d3646e816b2c65d8cb674639b13745f54d03e90a2f26196b0de51c7d067af64aa9a2f26d48d1434f4674dd0c307d21463d4d5b4d90f30d351c30c34cf307d3bc5d16d6c4cd2a41b617932cef1e614e6e86d9725495a29a2b45b45699ad68b69e533a2b4d5)
(br 16
(k 9 16 0xb503796b2d4d508d3342d48501f4d69792b42b4748e09aa5a8f21aa19630c2bcd32d41966a8699b6669123686596111a2b439c658b695a6a86d8d316e3bc658bf1861de698b72d45d86599a13132cf7354890ad13d15a6a9d20592341862dc8b05b8f24f8478d5234b5364354448ad0699aa5ac758659de3a47d0b69b6428b093d097b1e51d6d234b966413b1ce2bcc316a7481854d0db1a69e9b211a6e92a17351c51d8f0dd27a5b47f5951795f43c43646f28e36d4d1796c5ab0bca9a196778a68cd5b4334534cb0dd39d7d08994e0d927cc336c3356b13b2d65bb0e29a08d2bd770af47415ea69862d428ebb9532d6534d90c79d223c3a4b50b52b4e714714753447d7d16e5ad7b0f31792dc739966983347498645c2ee0e917478a9a6192f0c339d8f18f2ee5f4b7073a2e6d8334c31ceb58568e91a9535d558c5f439c6ca7a5b41b15b48f95a6681863e96b16a748cd08911f0b59de668fa39c1dc9510a0f31de6696a2c663c5dc9519a6c8ba1862a611ec799a0cb3356b2b59d664a9)
(k 9 15 0x2d42d41222d5c13542d419a5ab82568f20d32d41f41965a8bb5b4569aa3746b4cd22416a6a8dd19a0b91b29e8a18668d95356d08e96a3359d6b4590cd0af0fa2b4d51b1061b626693363cd316623cb50ef25c5d8f70569de2dccd3548904d86a8852ccb53645847941ee46ada1de428778fa6a8ad2e599030ca315e1a6599b222474833d3d1d25a8a685a9d25c92a1862bc5cc2dcb5af27996d0bca9a126569e21792dc619d61966d89e8b18bd95ace9ce0618ba1ce3e8cd674d915322e5acdd16b63cbd8dd1873359d0cb97b6754d0ceab6be8d297d4f42b579078b1eb68bc845d7b2ee19d73d8f34c2862ac5ba9a2d66db0e2d65e45ed952fa073a66a696b63d6384453461d6b16d51c1a6ce97963db17f4266c78c78bb94717763ca9a6630c5dca6a2e698bb85dd3363c1ced2a2ed58da96d0e297b5358f0c7b8a8eaf22a6077b1ea9977675870cd29a0e730c5a85ab5674afae082d56d13d14337456b8a0873bc6e83e8cd0e722e6e8ba0e626c5ac999ba42b3a33a375b1664a9)))
(k 9 17 0xcd1e46c83e97258409136ccd13a0d31e48f1125a8bb04496a234a70cd0855b4910ef2764e9aa16a16ab68cd3640d95b43bc7d27a6a8c3a9a5c8b2027d9d2f21c4d92d4322a69723324f41de3c8d9112ce96d3555d06d8d299f15e77a9a5b41de579aa16b3bc584b7334428ce8cd2d4d10b71ce08f39cd302bd4d1e4498853bc29a7785a9ceb695a0674c89de39d4d15a68834a6895a32236d4d2e4950b688d3540bdb8a32ea6aba3ba50d9d3649505edc5574be8c7a9a1b63c5b10ef18f29a31e4f8b5af617b2cccd3642d63bccd0cd1f436c9d32c51cc78a19b65683e9e2ce8714d90c7a9a66b2215a19a50c778778d910a2b57b1e2ceb2a19115d6745ad4371430e5ac99b3a6c57d0c884f973675971675ec67543654dd2a427a5b4d512a0e24e85c88d364568b699ad6861cc79aa53415a3ddad344be8186a68ad1724a8739a219a3443dd4d5b5b319d18711d16330ca996b28e69b661babe95211a0d9644534d325465426d3351c1b24aad612abe82cd4716b2e4beaba31e0d351c97b2a31e1c563d915346757d0bc9ceb595230e58c7b8619a668af60ab0c35741f4b93544a8a915a0bc9965499a1532a4a396535a13e36ccd0b915a2d651ca919aa683eafa3165f454c2a57d28eceada689de12a2e4548654ce95e1aa698b999e2a42a4cd0d315e688549ba2de0f3675873656b0568c33446e8579aa3782ac698c31ee6882bcf33645cc3225c9e2364cf05b4b95743dcd115a6a8548bb374930d92d647c67d3b2fa35a5ad6536d437a469)))))))
(br 188
(br 84
(br 112
(k 9 20 0x5c9b16341a91a2748e868843ca72343645d0478ba5accd0b90a996629c294b90db1a6428f21662dce704599a15e429a233e6ccbdad60ea9ada832c32c539261746d8ca8639631a6b8869ad618755db14744e90a10f296468658c699a08d5cdd5173295870a70cb22c54d330a524c39c1746d99a61b56030c6f235571572942356b2bd6b5acc30c329c30c9b0c32e4558b596e2d6578659d615332c6199a1d630cdb0a52d66393a11e22c32c4687391e348d598708b59dd534c2a6116498b5a66658b71b62666385397e0cf22c7387394e116b59a63448553436c17e342ab9737546ac196ea93ad898d53430c67ccb0ba37236afa29a21455db1474990459a629431c9d186748ca10a2fc5acaf1b934c2e2429b923466816433cc796b1a48d1ab1911ab15355c8b1e961c68b7a2ce4ec46b6242852dab0bbb2233cd89a636ac399aa6ada1d15dca9842a9a19132c32cd318e1351b33365f5532d64ecb30a996b34c638a329c31c9b2d410e55c8f1ce5f8598c71961ce32cd30999ce5f8ea1662fc518c72956d15314a5ac23e598af34c1ce6996e30c174cb09b0ba31c659424e836c40b56102c381648b1a25285093a0d2204d308b1632cc4d8bf0b50c31b632c791566645904d99e21ecc84098e5084d88f1965acb99a62e8b19991a605d23c43b4e07f175730d42c62c62c6459422e8d328ccd03c885534b582e8e910af48d10cd1e9215994759d)
(br 116
(k 9 14 0xc311656834c4595a1063697d08b474750a9a6a2dc4d4b599e1ce53439d5319f5ac579a60d347c739b63e83e94a0b19861b154cd31f422c4d493116a993b30c5b834d8d0cf58c1a62bc7d6f56b2b433c63854d6f2c669a3a15e2a65acd31b62a655ccf534396e42cc5b8ab84d8c347c47c9d15e6386389a95e13e31c579865685697b2fc09b1bc26ca9a1e738a990a14d2b4be87d0ada9a0fa1b55326c2fad397b4751f0e72bcd314d03788f30e2bd4d2ba3e9b24c84c9772a6558db1e615eb598e18e5b84f8db2e45744e8a51ce18e5697e0874744986d8ab1720b92ac5ba3a8f8b5855aee578b582bd6b6745dcb5a3a574a99ce698528bb9531995ac22c578a99a6a68fa29a54d5d36413e2c62bd6b1f41362948b1a62bd4d17729a33aa9aba6790208b1942151d0c32fa36839c8b1571575ac2d6c689354c0baab88b07524d4d30cad2ba0738b734cad2d430c55c54cab96b16e5091f09f1e65acaf31c1d4535b909b1532c661a3e2cec7873ae61862ecaf0ae90e429a613e1774d55d030d976acde8739a614255d7b5342de698af2c65ed1d0a698615ede95a67854c6ad971b361cde86f56b5ed4d0b7574d91f571)
(br 120
(k 8 12 0x356d45acd88d8ae2328305715b4ae85096b5ccab8af1a60356d4b69b25c83789332d4d0c69821b2535b533a1b219e6094d5b4186469a62e86e56d0a55346d13b16b5b46c57d0b1ad66843d21bc529a234c204cf5f59d0c71720d91bc528af30c296458c79ab5ec5799e1ab16d32ec38de174cb0d90d933c578559960de739a61162bc15632d8715e33c6f0a515ebe869ad668a9a3e816326ce72d665843c21e7392626643c6f0ba659861ce0d0b3a1c83a8de619a215e30c2bd6b2a6136136498bfad62d65782356b30ce734cad)
(br 117
(k 8 13 0x23a5b88571434c5f8cb2da4682dc8d07d474b693205b5b91021a8a123434cd5832c9f16d2a69797f61c55caf1f54d0772957b16e5b5876d4408db16e372b6b5634d4d04590229a5bb62668d0832c6f1861a66d82bd4d1631469796e3e82bc7d2a6528528b714d204cd6741022dc1b63e82dc7d2f64088514a0811a62bc7d2da469b2a69721b92dc9d8538d20b1b725b8722764095a14a2b658cb7038838aa60fab88d37141634bc812a6ce9b2264b5)
(k 9 19 0x26d5314a0ab972284cf1b616d5accb2ba4686d93a19e5ac1a6c798636cad0cb0659571e4c30438698f261b1e1732ae32c55c8b15e618d35ac142679020f25ac5dcb5828ccb30d5736c2de2d6ad9965b8674a6ada5299a054cad24c5287d1a419ab68b88378a51a47d0db19e0de4f83a96e24cad07d14a429962e663caf0930cb2942948e99e03499a0d28e95a172429b629a1f40d23795a24cc355c1962bc499861b630c36c5295332c5799a1860d22d6d0996214578a694a3e856831c6955c22c31c698fa658a695e8eb3a6881dc19e3287317e5283996622653ada061830d6d1cc350692e2116898c31164cd130cf30c5dada3299623c2a66186f093634b309d86a17e32aba2ba734a1234574164685136745293a01bc8b1944983493a618af2b434c59869a261164d8a68a130c578534b6966528a68a71a61764d8b595d0bd91634d4d15329ab69661a658cb707116d534af1f4d90d311605722d0f06507534caf1b108b08b34225cc36742bc2bdab09a95ea5861b0e15e6997b53430cad0670c334c579323e86785796e2b4850ad10a1865acd316b2bc6d07d055a962a69997b534a50af02c6378875fc8f9a62bc7d0b1afe2bcad474d107d2da2da2943e82656b1a255d1d6745696a7382a62a64e88d264569b618633c2954b0b694a275330c32b4579ce1532e42e56b0b59ce6182e8ad26cd30c711d2ba2860a51cebd8faa6b0e2ba1575ecc3a3a0cf55d4d1575ac8b14b1ab3d2644d48528b96e5875b42ee54d8705ba262ae6191608b55c9b6741cc53454c8f2e423d6b0b5972618a69366982da1a91a26453427c8114a2dcb582dccb2647d2bcd914b0a555c6d88b14d2bc6656b0c8845996a688f08f54c5796b34c1661c48b15e0a35b461d7b534d9334f3)))))
(br 116
(br 154
(k 8 13 0x992ecdb0eb16b30c30d1f0f32d65798e0c7a3e618ceaee1261722de61a3ea98ad8ce9862bce734c1ce36c0992d4d330c678b998ea9b9a56825cb52d61730af09f5ccb531c16aad98615e678248a996a39c4c9a63e8c15f423e698c78925ec47c7934c6395a1d62ec63b0e1672b4af0c30af184991e12842ec384af2954d0e11320c7384a10a9ae60af2659d19d1ce2e6638b98bbb3a15e9d98670866cc30bb5dc674e734cb506d8af18e5c8458b9102698991423e826c853055d)
(k 9 15 0x384850fa5c88e86d98f34a6d4ca8578c715334c6db9a7093a0af1f45081f5c12657d06949947405798652a9a1c24e830254cd32641dea98bda9a2a669b725681264c95a19e52a3ae08284295b90638fa4cb8213a2945a9c2be8da2ee7442e434ce10699a51c24c9aa0b33849d4741168e94a0578bb1a52e4d914a8e8fa38a0d35cc9d86994b595bd16b73459434cb9ad61aa9d89d9651655ad1d6940c71b6b2b4a08b594d32a60cf0cf595a55ad9d2b43542cc508b909d264e114abe8132f29b54740b91a6428b29b28eb9a1325daca284b7364364b929a0cf534a51f44e86985ccd32aea699514d7346c4cc8d30f2b295a0ad06995ab29160c75947d13a2ae2841e565535bd07d14a2757d704810bd8e09a61861a6458509a62dc79165305c10a11821575ac79695bd2b45ec709b51b20cf534ad29434cb50509de2dc69830d7b36426c2ecdb0619de678c707934c34c2843cb82a683c96e568b51f40793bc5acd311f34c758af19e3c96e5688502eccf2b433c8b2945ab1a19e16e6c86c9861a5124428690458b2986d28f2568a98e70cf294176528ef30c5bcb70ef08b3858f063b7ab59428e8708388639420b733ca51f460afab887047d13a2d43823e9de03e9866a8a996a3041f4cf50c07d54cbbb822e65f4bb9713bc61c5bc3545aa3e4ed7d50cbdb8a2fa2fa4e99d3842d42844caee171177264d90f32fa5dcb91e92d47d14d1773849d0a31d62bc87a765b81f44d93a36431ce106999b1f4bb97d02647d34d651651321323e90a1325f49d157276594e12e4274c136d5d))
(br 108
(k 9 16 0x5744ec2ec5c8c74744ed4d0f33348108129429a408c316a3043348e94ab888e837850a9a0cf2ec534c318232ca55c413e9d827d3b3cd5d13b19e2fc574e70679727990246839d990679ce4cc2e2204e72ec8d5ac2d6b885d93233430e2bc2bc5db324085d8a71962fd71234ae82e8a986d9362e47391a60839c669a22042049b1535759d079b0e6ac1fc235bd08b0cd6ac9b2941cebd9a2a6ada1672d65dcc70bfad6998c385353339d7b2de04b9aa6751d0b892ec68b296b25eb686895eb18ce82eeb3963474669022c6b88b8ac25b417b61cb3ae2a685949d9161025796d574eb2dc33c4082e4810a530c9d94d584a699a4085949db42ae8a52d65781025c95e5b8a5966798a59b6187474132ce8c799d0b9a3a4c902585991a12deae9d6172132619a2a1830c5d15d15d16d54cb59320538f32056d2d42042655d1652d654cd16747d05b9c1264344344ae9537147d15d2e22e2b59aa2ca132bb96b1a25c4b54740af39cd12e22046a86890aa68d096d1320cf59424d1714d1326d8b6aa60db264e29a15dd5d054c7d2d653854cf31aa5c83cda15348102bc7594e5a8bf136b891a698da9cd19d05bb3a42828c5d1e59d0d321417e1a9325a85b88114a2ee54cb2942668b582e4850993551d16b585cd16b14a16a099674854758d1cd37a1cd1346a9610cac691acc8698e896b2ca05a8bae8b3accada53416b6348e96a08131e5a8b72d6b68a506db6a2954d054cd529af2942b8836dcd2da3542da4693216e2641b6269a12da5c90a13b2dcb5574e1)
(br 92
(k 9 18 0x9d9d636c594579de0bb6c56d13223a428329b91421deb28214c70792bc392429a670a9a16d1842ca308fa1e40c21e5652b4d50811322862a6699e607d34c2156b16b474d30698faa181f4cd23a5b88d3dc569aa3ac5ac2d6b99020fabe9533bc714214a98794851aab38bb8b9ad6b0a3a5f4e10e10b5b42658bb97d47c3853b302b682047d081081182b699a6f48e8362b699a6f4ad595990798a6849aa6789a609db425f4f11d62fa6d96550c6849daf6046b42b297d2a65dc3e9de0f314336c594ef0f72dc5f4bb8e6acad08fa6a82dc2765b8cd9b6a69530e296e65d770db594be8b08856844d3846c56d57425e4996b0215a133c4c8c31a11a129432c991fc09915332c578fa5581f4c324cd33c45b823c991262ca428cd0be8b99655347d19a29a52a860a7126408992b419eb29c95b410ab28b2a765b9b614d08f04924cad1a415e288668d23c86586591608b2b45a926156578ea3422b4850594390971a4529962bc1bcb292625e2bc5a9aa34242828c658c599f24cf709334c6046056d61c2dc5ac932bd4d1f431c5a8790610cd55c690b715657823cad214813bc0d321418e5284bd811a64289aa6826a3a2d4e134411a8f8cf18e36c5749d0a991a274ae9610cb5b40fac0a9a29a2a6c08cb2b4ef1d61ab32219f2f6dab926054d2ba0b55844e8e48684c893a215815344d38535)
(br 52
(k 9 15 0x2da11a7783bc810e23926c56d2b41c446942b884d82b45ad7b234be822ccb15ab695d39c574a185995d15ab69b608d33436cb5ada1b6186b586388f142528b599a26630d6d2b4ae8de95d5f4ef026c6194ab684ec9b1660c35b4cb2344e8778619e66987a56d14e2ba4e91644c618a12ba1962cd6d23457832d6d294e70d30ad9a66185dcb896d2de5acc336cad4d4c102864c96d1826d83e9435f55d0e48b68bb18e33457902568668c71ee50826c77ada3ea46982b89aa0558b30ca196da85adb10ca64422db530c6c57d0af196558b32b66382accb1666984d8b330c30263942cea6a19b15e24c2bd771b665828457b365dcc306753565c36c54d35604c72faae93a13233a4e9aa1b13ca6d4b6ae2669c20af0c10c30b32bcad4d4e72860568c1294f736c023c792b4c305690a578c139cd302bd6119a30e2bc668a31eea68c129428c578c121430c334b29530cd1a68e9b6063b5e47ad64d41a6619260ab0ab1cc479821467b86599a52830ca506124cb5824cc35fc5188b9631815acb2b2a5795a7784284589a4742cc6d384d1)
(br 76
(k 9 18 0x9a88509a95d5b415b4d4f72349b0a9a6a528ae8aea6a4e9b60ca90224d430871566982ba578ad14b2cd430af2bab68408af34cf30f70c726cdb3542a6304a53442da468b70c118f1bc3996b11f0de4d8b1a3a6a854d0f21cb334c274204499631a609f26c7d354469760369a638216669aca6a89f2bc1a64d847c5d9362bc6d2b42fa2dc468ad05d0b20591a6be8ad11a6aadacc8569022faae96a0852dc15a6181e5652bc59458d1d2d62b447cc316b2c657afe0af5fc8532a15aa99a6304d139c7585b4cb1a616aae8ae836afa5ac5757b0beaba2ba4ecb58af2cd431b92bab69aa1a604d9760af574d31f426cad056b82b69aa4081cea68c3073afeb595334c34cad14d5ec34c7ba8614650ca5344f1063a9a57419934d1d2ba0bf2facc835063dc1332598be96b31c2bcbf5b46d3542fc6396d0bf1f90cea6ac098ea694a39226ad886658147431e598bf6742dcbb95303cabbb021869d89a9a9651b15f55d199071135276594b59662fa5fb621814d41869a9662fc5d0bba6aaeada5a8ae8b695d6646d91a33e47439a1b44989a1b11957d33acc8be99d5740b396b6c4ae9a57941dd9d135350409810791e56053516716b6744d5530b7276e68369355f45f55d6644d2cc20429a9a8ca5393a0da0b31342dabe8da5788b0be96d1b4a501352fc579a128d3b2ca54d5d1530a331c5b85dcb734c1e4af5348509304d2bd1d344e1)
(k 9 17 0x13630c6595d4d45b8ae9a6342ce97d14a14e0a517446996b682ec176529962b661861ada9a8459a6569ce14a13630cd309b2ba11a618a533c1866989a99e569de1ce15a5282b434cb7ab69a856ae261861aba6d840829c56881664db05a8ad5946642d4814ec342cc996102509d617320429a36857902e09de04f95a15a618a518d304ef2da0ad5341d636c15cef2b446b1a29ab69960d5a9a758f359422e2c2c78cb13e5ccef1ee57819e30cad3bca15c4cd040a8615e4d8d30af0af34cad05b96a1365d85695e1660ad234af0810b30af22cb526c60ada1664742b411e4096a5785f4b511620422cad26cd339c2b4668c11766d8204cd0cb2bc2d45b8db08d15a458459024d8a13dc16b1575c49b03a9366585b57124c1f4b595e5a85a8af1024e8c10675a15744083eae2508dc8578d3204ad3bcd50d08ef1f42bc468a995615e6a86a97607396b34d7130c1b4b59965682145b48d5c456982294f105ac1cc3e8af474ef0af0af05ba26498ab1f4368698b7474e72d466830c63ccb5c42bc510618d315eb8811e619a6289ce0d315e7382d623cd31652bce7146618721de1ce5790205b95e30cef1766a85d8739a66d86d85d9aa7b82b6f497130c30ca18d36843425c4c35ac39c813c4ad344156578cb11d354133134af11f08f0de2bcb334c2842bc4d0af194cb0579aa67426a32a9a29aae8578a3284c32742cc6591a34422c13e5b44695e6594a0812941866a99d1612959914d3aa2dacc91a0658ca5b4a55c453440816652c8b14e116be8bacc8a68d55c4a11a266863cb31de1c44d4ae87115e0e2558850ce9422cca333c39c474850458739662eb3a1564d9a6136284ae8b309b16611650a6a6180cf63d1d6749a9651b55c44d45dd9d575611331531364ccef0c79b92cab699d2cc5c4ae9426a828cda8e25b4134d5067ac2093474a367428c4ecb7214d12d4e1)))))))
(br 176
(br 116
(k 9 15 0xdc9474f59913d5dcb2870ae24d4c683d2b287a46c92a1b2d4a9a14d6957761cca8286ca8286dfa3a1a69eaee1ba6356561ca3b3206ea5e5dd874d49919d2f63025c8608d311d187594b91bac683e8dd33c31c5d8af2741b25b93230422c22ce12c4dd0ef04c9ba385a52f6ce86085c8c3916264d30e75ec5945798e8eb321732c4664da98d5ec5ecef16a1a631c5a9c20a5535a55c461c2c4d30d339c18e2e587063932304dd2de57a6ab5825e50c699bac78bd8e11a63228e98759434cb186c8bfb52c386e5876046057b1c2a6850c63cd31655ec5ec5cad62d670a3a17b4bc63430ec7af610e69aca6e8698779431c2c38c396b58cbda9af48b996b15b0ef34ab594361c6746958f58c63c3656b05dad673af630e5ac2d6a1ac618750cbf96e0b75942ece75ec2c6579c29785b8588993757766432ab18609652dc52a3a5ac9e94d0956357b0a692a4f4ef02dca5534c6b4a08eb621b49516a70ae223e2f6588c394a18739cdd08b1622ed5706d0731845889109516e0ca4598214aa695e9a98630231a60439c61d7318d50dc50e733a6057b5ac33a2d4715813854702cc274d373d472d6ca85c8c082bc63b024e98d322708b599150c1326c86cad6bda9a1c20e75ad7b5c45ccc38c334e15eb58e49b1173665770d317e0d32d4b995e15e60834caf186d58644b918e2d460aaecd834cb50c1254e74d55d)
(br 108
(k 9 16 0x50c63d650b1af634d4d14d38463c6e565039c99694765a11436a54d0dca5e594e161c34c15e675772ca70a2e24ce708d3cc6d862c8d1c2528cd18b2dc4a91a29af693d18b5b431e9e8b1adad48a6963366ec98615e294634e145c36a6ccbda7a33461ca382bd171868f88bb16b696a0fa1631c96856d3522f6e298d62da31b52c60d39a6d2a9a3343724d85fc67a9a334b35ec5ecdd0c58d2b92599a95b47258d5ac1c29e8cd1bacaae21ce744b882dc12a6996d2bce70b69ce52a9a3345ecdd344316d097116329a30266cc5a8e708b1aee16719b1e65ba9a5dd7b16330e5b45b839cb32da2f6b19a62f670ad631a674d486356b2f60b93ccd38dfad666d87534caa86ae84f563081081594b89d61e608f91ac3b1e45c4f48bae21a53746358f18f366ceaca0bb3756b5ec08d11f5c58f4bcbb85fd4b1d6a38dc84d8cf67439d8b5ac62c8fb421b9102ce85b8c791ac5acab68a39712ee19d5b56b0a744c5acc31673ac5dc099316b58fab68950b6a8e5ac8d06192a136409bad286756b58c61c1365a857902254594b5932739666985ac578eb63c5ad9509fad6b2829ceb0335953ac51b1ebba8617f51cbb97118f16b6fc63d672ba468b5b3a17234a58c598da8b35c4b51322d616a59abab6830c8d0791665a85a902224cd38599)
(br 92
(k 9 15 0x5ac698604b5384bb83cc7097b3aac8a3a534950c689e9a6b5869a3a1815accaaba534ea8b585b9aa29a978b69e20b68cd5348e91e779a20344db2551d0a18d31de68a9a33436c77ada23a535d5595a90cd98f50c15630cd319edc9a10cb16b18633c60b724685ec66c619a62d665b72a68ca99b0b59863cc51ceb26461cbdb42ae89d4d414d1815ac6058d384bb91d2545342cca194766c6056b18b5dd5d15d2da12f3bccd18f070b42bb96b474d117314322e2f6b5a9a2745dccd85ed9b68415e708c093ac8aba9ab9216528e698978b9ad6a1869868ac650cb716b28e6d56b26a5dc2ac8b8c7aee57a8660415645c34d472bc8f19611a28666aca778a396d06a91d3dc659815ac2348e83e99ab293536c1de63cbd96d4bc0d52bc474b698b34d8f18b0af50cb68ef5ccc0ad60409a63bccd0d35acaea8e4d44fcb687d23a0b6ad62dc7d335653cc7585a8af059ae6b58d88b55945dc2cd47034d8f50c2d4b35ac2d6698eb15eb2ada2ee196a38c59670956056b57432c3c8a316b18f2543282491a16b63c8534c63863c8f965254b54742cc5dca38c347c4a82cd815749d38599)
(k 9 17 0x34c619aa3040ef50cb6926688cd0d30d3344618cd16670834cd505399a30e24cc33bc5acdd06199a758698d119a70aca14705aa8e7989f16b30c609de3ac13a619c210a33a19ac7851ccd59458ccea3a778709ee688589350fa59c2d658a861a2709ba578ce8d30da851b3a7095d0eb0cd3856d0d54f4b30cd2e22c43dcd51a23e9961aa32a1a68b8cd1631a6619c21952d4619e619d384d147c2d613630c39d1d304d313d36c143354bdad6ae834ab292a22e5acae9a62d6b69ba0fa2342d66585ad9d604c58c596b06b5ccaf0af18132c63ace6e8b54d41babd8594bd82dc7d2ba2caa6afe0faca9ce374d316b1ee53535286356146a1ada6889a96511a1e630cd311d11d14a30d7b16e14a18646ada738b585fccaad6594d334a1e65954316518f1e636ada2ca39c8d35434a5b88e96534c695cd2ba5b9815acb295d34c2cad28b5af6ce8fa16b6942bcd359c18e2047d5b45dcb58ce8675d32d6658b59732bc7d4d451cbb96b27e15e1ee146b296ed28a398f1655ad6d0b595e356b9a6a16e39d7b62c2dc5cc5ad652bc618b5b1ea19ba15e5b432a0fa8e9a6739a22d66545ac61a6a15ebb8196c790a1665ccb534218b166ee8f2b62b2ada2d64bd8d0b995e32a15ed2858b1e699630579d61652dc0da499622ce579a60792bcc31ac34c2bcc316528d4337416e5dcb2b2a32aa38638f71a6b587585dcb5bae698ca95ec7873859a8e4bc1a668b1e30dab0c7af62cd7f0a1b1e51ca347439a1812cd5d0b36744d0cb18e32831c65ace50c1342bd4330cdd27411f2cc5f9a623e618698b332c5182da5989534c618a397e5a8a396b2bc8d3859909a8bd8b70b115e15e618738af2dd8b0d3146ce85ac579a6a183698ecc9ba2d437446834d1d17b18f50cdd25439c39c8d1433756d08d1ba9a98206d34c27acc845ada4d88d35421428c599ab1b428c2d6698c350cdd1652ee2eea3a3a059ada5a8dd234e16e499))))
(br 152
(k 9 17 0x28e196a98578b19aa14b0b53556d0d558c2fab6ad6659de0c312a27415e439622b4d316b334f316d2e27588b96b1826d83346a86ab62be832db10d56756d3841ce6093509d0f30d339c7f4362e68b992aa988bac62e6b58b5b3a70afa16b36c2341745939c33a0e734cb30b32c66182e97e5a8ce90a234e15b5991650af1ee057acea396b05f90ea99a60b246839c7bada32608f9a6738db5f56326c2a663c58c31eb6aa6be8166b6afaa386e57d5ac6d04d274e1664d526408d5c4c104e982ce98d09d0db0a99de9e8ad5c40cb0cb1759d04a8da4cafa234e108504c9ce54c6182099e17d54cbf0cb294429c22e8ad674385b15b5991992ce052b32ceac65ac05d38454cb5996ce8af182b6856877982b899a548549ad0d6a8e5ac2d6d0b1ecc835ac7a5e31a63d530d8b3255d470304cb2e6ccad6dc82d634db90c336cc10fa2b5350d31de5bc34d732ae27ab396d6043846084cb320658cd5b454cb18fa0f754d730d30b53dc70ace2e6b5b326aafa16b334354669022543acad594b90d684f4bdad669ace2e61a6c389b54c022ca96556b0b5b7a618698d52d4d695a30e32a366c39ce32e6056b0a92c6c7a7ab88a98b98c0ace18e59d1f0d32ee57854cd339cb50a996ab186f4ccae615ec0865cd339c39d635ac1c2b78c395358c58cc3ae22c6b5986be81b633cb728608b5acd30c15c45ac812b46c57d594e9)
(br 192
(br 116
(br 112
(k 8 12 0x266266574af1b61532fc679462ba12ab784585192aab8575332ae27a1b4af2d4c308b04f46d5f45f55d2d4574af594ad9732ba116cc823c8b61c194af25410a5c89d36c284c385a8a122c374ae90a27651caf2fceb17d1b315d5f45f4a6986bb861a5e30e29a618b554c366a98c31b361c930b715e0de678d98af3324fc54c9d2ac55c56c999b32e6c3986b585dd7312227e61c54cb593a4c84a9866d98e12a1b408b47424cdd1543a854ca38bdad64a8da588558b12140c8aba2692a4f4b906d857a8e13273aba54c254a69534cc2cc2e4a9b321725fc952bab593a39a2fa5ac49aba0da5742dc498389ce2a65892a4e80c756dad5acae8b797f54d3d2d4d3)
(k 9 15 0x26655cae83057f332b58be8b392a5bcb8830d711dd6656513b18736cbe97113f1d6a3aba1650c759c991650b582aaca638b52649517f2ce5ac5ad4d5c5a515b1952b6cc9330c106c8b159d995ac32ab2ae20996ac4eababd96e0b551c664558e72743e9624f459265992d4332b9b4ea994d1b505ab5a35a4e8b3164265a52f6b580d26195a18651cb509b15eb586b56b17759c30c5f8b30c310e26cb554c99057ace2d6a682d47754c4cd472c46d05959443c63c63d331472d454d8756c54d6f1ad18754d670bf8d2b22d1817261b2254cbfb0eb28534275ad2e45944cb4a1a569cb299e5ec2d46a4cc932bfad64a86549998754c21cc318d186b28c3a9a32a6945357f27a5ed6b5c4166a3839cb51530db2d6382beacadd85b8b35ec32e4aa9a4c82ccb50a6b2e4aae20af1532d4990992d6bd93aae9a61572d40e715324cd32d46dab60fab281a69e96a55ca6ae216a14d2e48e89b61c578c3aca16a116b2b5a34a2d5711715ec2ca5ecb16656b0beab61ad3322c4b515e5ed6b0be8fa1621a4ad5942b46ed535c416b2b4d302b4d31a45892a16261d711652bd4d0beb0eab98616b30c9e83e8b5a7a5a854cb58595a91f4429720be9726d93a5c469574ef))
(br 108
(k 8 13 0xae868459abace97129a1ce688bbab654cb284cd6d5345913325467430ea6ada254ccad62da30ea6ae21476ac3056d5749b132bbb3ab38d12de5b459c5fcd15ac345651d9060b4a182c3ace5b5710a51a2a6822ceb079982bd96d0cd8b30af4dd472d6ce85ec7d5355d2dc54c9e91d1ba095594a996b23a0b35acb3a7a2a65acdd7641f42541ce4a9661d151dcd5742544c9bae28bb84aad61d125553051dd124c5b9772d65a86d8598b3af6b58b99d151c665771472d6d2932ce85c828c578b73445c8fa059936738399652bc23c579d607536c678932e495534d30b3a7a3323324282cd6b0c312651c590e88b351cb5aba5a8a51e935a2a63a2a3aba5ac956746740bb96b2544d2646ec9b90aae80d351cccb3aae8ba2e266b8a0a573466861ca567435ace873c57b3aae99109d8c3916b98575ab5ec61c69ad6f492a30e5c56d534e1)
(k 9 16 0x2da136474a39a61a6b28b69e21b60b396254cd33c4594a9838824b4af49ba4a82765acb296e6e84a8b296b17b5f5bb0dd2a64e94d34c6856d1e201ccb339c619a63acb55741a63e8df82fee297366c59da12faae85f8d318e30d530f75acdd16a9a831c33ab69863e8bf9ce15e5b8b28578b392abf9531e214d08eafea396b17f594e70e754c7d34c2da34c7d3dc14a7b9b610a2bc7b8d3374d10e71652d618759c6956b2ca574b71472d6b682bc638c3574b5a6a6e81f4a99ce474574675530af59c16ebf96715e54d6b2ca6e8b387589b54cb295a2d4d306d0369ba575c104ed9356cbb8adae65adcd17311d11d2d56708b95359cdd065dbb54d5b17d23a3756b0f4aa618e745771776b45fd6b57418432c574b31349d67454c6e91d09d147195474dd11d54d672ca04eace56d9d5f5d93842946185984d26c5acb38b5a6a2ca44c61ada1424d9ba3441b64d84d89513a7982e98669830cd30954741ccdd0850ba2956d39cc1664274428990fa5b43bc58ad6132be849aa6376b29a61de2ba599b64a8cd29a2ca0fa214d307d3c49f9872a615e31d6b19a5f4ae8fa778535c15b4d10a696d09929aae8fa275350991572a6568beada1a64f44e8ad2549a82dc995740fa9a95d535c904ca7a18715334cb58faa682551f2b45b4cd6e42549e82a64284a9660beb9a6444d285b15745ac0c715ee69422cd5d0c315b7341d6508c8966ae859ad62b61422cd5d2d61864593a4a842adaa6855cad92adc9c209d16d27a2ba5ac6193a6d8c58a13bcc10ef1c21b63849d0fa0e1264b3afa13a66b8a2ce344ad664b9)))
(br 116
(k 9 18 0x2f6678cbaa665463d6f1730dd654a98b19732f6678cb97b365b517b1631b2cb98f4f433c5daae0e75f434ade95e4742a4e48d91a565d4d1a50c715e1b6528789622ae54a9a1626e8698c71528e829a549a665cbd9b2da8b185d8739a66c97b31e9e8fa1ba31c608d505dd373743759127a548608549b20e71b2598c11352bda919123e5b92a19915e2dc5d9422f631c4a9b228e2dcbe84fcb58b5ae66386d97616b2ece717b23e316739632dda90b595e9e9523e8b98c131614b2c6d38be9355cccb9ce1ce1ce608cb97b33c5bcb766c382beaa61975cc2bd3d5ac8b5742dc2ac9b15e16e638d50e715331c70afa3821361aa579a62a65acc7069b52165704ad6f47d0698af0b726c6a95a5ad8d09f02ccd351cb5863a6a578b28799770d351cb59632bcb71651ce704bf99126c12a51d913855d0af0cb97b16e0c38ea599c26a824c4dad62bcd339c34c578a516b26c1f4a93653d2d453427ac7ad62ce18f2bd6b2dc3741a6b3b1e1aa6ca8e1b25acb3870cb129a2ce6ab1e798708c71b265d530a916a2fc59c374731c20ab374aeb2615ab58d5a9a32e9e95e0af5743654d6443545481166a95e2a4b70b736415e6e95d305130ad0d94f46094a73a6619930e182c898b1c15dc61d7f5945ec708d35cc5ecbb88f9655bd5d18f0cf2662bac3ae6b58152778e1027ca96a5970e12cd8718b2fe9996f54c35669cb71b6655a51955ec6adb32ee34e34e6eb1ec88b2861cb72fa9798f62c6a4da92f5cc5bcc7b2e35262c5dc352d1b1ec88c78b9b46cb95d15361d4d0c7b2eb5ac60a11c21de3e89a95ab998f1735f41426e8c115abf8182b9b7e3361b268cc3b66182b598f22c5346c5d55fdb51352ba0e16fc37e78b0e2a4aea9a26a6e8de9955f59155cc3)
(br 108
(k 9 15 0x16b5ec234634e719e6987583acdd59c468b52d65b82ce5ad3d2542ceda85fa7a2d6ec91a708c38f3167384cd0e722616e16ec39d61363acb5af61d659cb58678599d6a98374a9234d311d0e726c5b8ae85bafe758b3226738b709b3cc51ceb14abd8bf8b58b326c39c67a261472dceb34dd91b523a574e12da4280e62bc8b3745796b2dc5189f2345a88f94a08b62ca716b2f64a8ae88f8e26949b16608d44c2d4af04a91a6184694a26630c30d630a7142b585095e294b739cc108d1a52ba0599a626d5d09b28434cbd91ad48fa0fa66829c4699a2ba1f49b16606994e5784088b0bf24ce108b30c6586984099a59862d47166166b58b726cb55b426c47815eb5936116698b70a711624c4d8479867096a09328e708cb96d5acc78c116e5981165789994b15e598b598e30ce10e117b5ac9b0e12dca10b71a6166708a159d3d3541331d661d97069b0e1d6cbb4a08d61c5cc5ad676941533ad872c6cb9523e8384308c32859117b0c5af64d84d9a62f634c28ebdaba7583acc30b999739c30ceb34da90599bf26645845aba28e50967384950384bd85397b62c8d3341146888d0c5af665c23e469c21a9521524286894a0725970e747d73059b2ebf81cecbb52b381e6d49e96cd8b2a40e722c66b5e5ac39d8b5ec65c5ad671af62cb71f472434c2d6709862d679b6618635e73859967385970738e158cb5870aced28738b33162feb5af64ab6a3426e4478bf18b2247a4708b71b96441164fdb926c30c30c5d94e8f8cb0c59877a43e9665288bace0cd1872f63ebda13f0c361db57a47a5a10bf322684694c39b92cde506191a26639c39cc31f51f1a91a945d672a46a4d15b54d)
(k 9 16 0xef2bc5b4698ef0fa658a12b42ce2bc5091f2b42b48537457461c9996b16530c59ccb16b334f311f36c62c509de6085b8ef3446946197b0b98cd1f458d9127a778b398b0c347d6d1a519a26cf73542ba428d50598cd6c56d3841421cec5819e45b2eb3843a3e32ec78578a534459c61d3d322e28c591f38a0c7b1a5b5b16d454cb191d0a9b7658d8d764e121437410e6eaa65ac375630b9ad6345672b431a284ad2da668578659de1863bc6e96d5cc8f823e6184f4c32848d0af21459c2d6469426e811a3295e16b58cc32b416b59db547447471430a7a529ce6088e86bd735340da428b3ada1875fc11e4a87d1a434c85534e707783ad671631f4cb18f2854d2da6681a6a99472d615ec78a99675b46890a7881f42299624c0b132c678ab1f4e7196579a233c63ace33432ce28fa34839cb5ace19739d8b069956c790a0b5976738a998e50842a3e2e663c8f96b174dd05ac8514a7391d0a115323a42aba2ce39c4751f039284dd0508c799e34c6d8ef4f4186ae92a1ce5751d0870e615eae9ba46836c850ba47c4ccb58c323459cb59bab68b699a60b521b10ab96d3342cd5361c18f334659de39d17055d8f28e2dccd1e639cb50b69ceb585091f374ad0708dd7a42d69e8a99ba3e8708ad2d41a6b58dd6c41ce374f6b16b690a0c22a6316b59570c330e37eb595ac6858ca99864ccb58c5b62b697d0e74742d6509571b666850873b166e9822d639c2bc5289315a6183e8b307d1667383e8ad2bcd30b68fa658658509d62e623c644619421e651c50b16778db3354d6e4a9))))))))
(br 152
(br 169
(br 180
(br 182
(k 8 12 0x19e4582e4f1152348e71e2458625853ac614c70459d631e998af98ed6b66152354648e10ef1c2d6b3a11619636d9316f0c7384a30cb19d5e54b0cb0c73843845485498673a660b31fc979790449332cc2d466af263d9d3ad990cf1c21460ef68ceb19d3125498618f68cce8bcb325a8778e71c28b87585f9c22fa778598c796732c619ce99ac60b5324224cd1e92b4214c287796f32c6546599d2a42e44447258933a549c234865832ccd2c43ccc916a1722c439cb53847f17733a1776c58b31217732c888db5bc39ccf32618a32c604b53bcab34c2b4548ce9891792b45e4d50cd324a7075a7647c6e4ca8385b166463d89134112385996741c15f59d1e4cb9812d4f70ad1522e464c354f706a9ee34c8905cb2a7082a59532ca70bf08734cb78c71115e434d6345c354638e715628e156c78e732c17e548b305499a558b11892e4e14cce5)
(br 190
(k 9 17 0x2ee708db44444ccb1930b79c2888cb31c2740b5445b35e54b088af236e619d611131cce8cb98607d384cb1de1c273873911314196778c73553306689d3bc444bb8a70a7594e10c09267485396531a3a650d790e09de19d24d5f2863ae53b7e2be5e44454360c2f473b2e75830d1117a18330c539d631265ade1de18f3bc738e16cc675970ef6253361c36c2fce10c33bc30ce91b63c55f04e986778ceb2e30e37661d9d38461d890e131235ecb8ef64cc70d99c2366628ef18b33aaf88998b68d4b0738c9b2e366c498a30e32c30d8f19d65cef0e70cd18e8f8ef0e72fce14cc0c519645b2a0c522c3c8a930c3bc65d8f4cc316af86b4ef63d870b532475488888862b6650dc533abc86c53b0ef32c2f465b3a3a42a42a4bd35a8893a75b562ee1874bc61cef31e33a67b6630a36ab3b120f130c2cc6196a2f275abeb182a4e7054a22222222618c690e2de59d813a461c8f95f0871f46a89b39c0ab2a4c39de5e85e8931ce7596a3261ab2f277b0e5dc2a56723e1d66256f32c2f40ef4447496ace82d58b47c61c8f95f39c6cccb22416a36a8899d57c27453ade2fc156d88cbb26254274c5b12112cea3e23e382b799670865d931a358c30cb5ade1de33457dd71792fd87594d3034c53992112668e16743825a93b0a732cd509d8cb3026c4b5624f7)
(br 206
(k 9 16 0x738eb065ac6324f10e7192c38b28539b631c659ca1521e2658c905f90a1d6348c959410e47842aca16a408cb224d30788851a4408639220ef2d43bc7292e10e2c64d9a6449aa5e8af97331e17ac087485e9b61366a8cb075abe196549921927a42d6659522d47b9a6ca8b998f05d12616b32c639ca36c6488109314e47c5cccb61595384654d99111974ccc3899b1e11f2deb58c396f4443558f22c2a430e7599232c5acdb1aa1b61c2639d23947503259529c384b515745c6ad874ed890779430cb34c7b9aa1965e84cc7b9873545e8e9704704699920892f457cd51d263c1a66189b1d6648c79dec48b59170c730c23e254c34cc18e888c910a539c2d693a28e36c408492d63e87505f8ab174952a4095594d30a931ce90eb1ee34cc90d306792a20451c408c7926548c3881324e12d41026997a0ef31c7b8e10b516216a5e9a66aa3a0b558cc389d09d35661c6486dac6548f707d394196549160c92a47f0a91861866d85491f31c3947b99e0e533c7f65c3c4738618c73ac3acdb03c94e72abe16a1926d8e51aa1ee67a8632e57cb797916f16a1d6448eeaca32c3acf76fc5bd930b19122a4bf02beb19864494716b112408790c32a48b34cad0e51b62222f4eb0e505eabe30e889d61d6b895222211209b3945f902b284396a3dc659a62de55c594205c535a758c39eea1815626cb50b50b52cc7291e3c8810bc8f24e81028f96632c5f91205d224659110b1a2232d712a4e1081162274b28c795213e2d4548408699aa4489d2f4274cb3bccd)
(k 9 15 0x2ae32e34c77a662665a8b193330c34d1761457c6fd871de2bec485891f0c74bcc7b66628c7b12186274588b90f2779961d652c31475b0e1de9993e0a5b562f27593a32e57cd305193ab183549d61ce11970c0b0e539ee0eb08d3944299618f2f2116619d608b3153307318932c619a6568539433dc1de7289b32c32c7310e30cd30bba3e196998a33843bc6ac4bd73384c70db19630c588c91c2192c49d627622cf72759506c4c9b0a5e4d5069b0a888d8864c2c4d3614d52f41867594318e3dc57cc399334cad595ad16b3663bcc3870b2e1c25a8658c905a90a709d60b565cc99a60cb316629791c22f27785391f65cf70eb3621963627b9a63627787b8d30b93bcd5034c71196d8863ad670817a29ceb1b6d9875abe17acb95a1865acc38e29b13ac61cd33a5850c90e090a708588d31727482e4639d2c28758af9a61a62f5970d3704ad5951d1c515a0f23a416ac29793bdb91572c43a4e10d318e1de50dc50628e122c5bcd319e31ce90cd18e394699b328656ad61c239465832cf72c6395a317361c19e64c698c765cb9ad6c48d98ab8e2b2663cef1c20b53846385a85a96b0b561c639c2628d33a418a18abcb66568b3861d6763d8915750c9318908d14e1523946995a2f5950f7186385790d35acdb06582d4ab225b5034ce96146d4c29523945882d4ab2f48d0e10eb2865a811e5a8f22acd30eeb2e1945c5b52a4cd08b3321c2c38cd0b534c36c668e72a4c50e90d318418a33461664ad05a99a1ad334e118a2f5794458d))))
(br 178
(k 8 13 0xc11aa1dea38619b61b1384c90b31b1324ce9d61c2b58698791ee394778708c93ada90a333a2d628cce8b534c6057d0d363434cc38c38d330cc09d674831cd31ee305b15f4ca8354b361c1a68b9874443dc698c132461d8f0639a66356b6241661de658c31b64b86bd793123aa2f57d3026346342d58961cd31712f22da6257d28c2343a4604c3b726a4c498630e604d48af987624b51f90bd784c0af275ac631a6c4335790e51b15e4608cd3bca182b4e5056b7a60864b3a635890c10c13a45ac6d8e9146dd8d8b1e1865ad890f73259b1950e50bd0b9395790db0c719222cc3305b11b3072b62cd9956055f03bc394778e76f5796cc26d970cd57c3345e55f312c78748eb324634615b133a334e161d57)
(br 182
(k 9 15 0x2ee699c3061a3e5cc196d89ee5a8649ca66992d888b30c8bb121826c59905f51332c5f5115e4a31c32ee5cc5f5790cb44c47cc331c18939cb51793323462d66ed99199624ce96abeac62fa2be6186753b2fa4457906659d5f4625730bcb862f2cba22b79d63323ac336bc8cdb32b7b260c322647c6c4c4ae633688adec68d88325b932c3bc788eb2e61963ac77b3acc834ce147cc48376cc9160e6624c11a63665f56339c66cc68d88d8aeed5993089ade5fc2d452aeece86747f15f32659c6757d3725a8eb39c66475cd9b1a1ca518cb87297f26cc598e17d2642b4518cd6b45f4a96c51f0778c69ce6082b4e70cb08b385b134c28ce51b1332264c70ad172264eb4457952c30a5c8e50c36643ac5a9172d6b18b18f71a33acc91ad0eb66d79604604d894b1710c9655731bd1c21866085a9ee1b616a7b99216b3026f59b63c5ace5197356b1b1217265422c32a728c11ee5c90e19630dbb2c63025ad8f0c11ee58cc96e433aa58c4b7a0a364c33d8d2be31adcae20c49b65c8cf17e304ca8cb3957955c22c47cd30b923e5fc658b78b791634cc7384312658a71662ac2e4c739434cf315722233ab789f3ac51cab9de1b159c3bd9339c3120e1624bf22c17ec49ca1aa39430ce7304334d58559cabc86497931a5bcc49a628e0fe64c60afe1933058f6659b16f2c6193784b1af22c663ccb96f2f2de8699bd624325810708d89564c8d9b121d62a5110c708b11f34cab35432e6aae20708cb376548fa16a6ecd50e12959d0f31de31e738d5305995f533)
(br 184
(k 9 14 0x5f45f5993121c264877b1a1b561c749a961d7d03a4e761d850c9674c48599a366461cc4b1a5a8bb9851b31b36f59330e0d7ae666b3233ad686655f5f46cc625776357905e8619965486196b624444635775e42a4d3444c685e5110c334ca3088952639c20cd6646085e8538c3384d336c5dcf70c30ab1662fc30c6048734cb511115f604c70bb96ac69d20bc986192c3a221c2624649961525e9d6b78c29791791161ce1b6778e93046ad891ee6059d30e2f216a2f26686cd793bd9d064cce952bc8c962417a384a930e15a64b2ade861d973720cd6743adc5222d98c13142eee79873bc18633c6d982385891b330e366d7b2ebc8356618c72d4c39d2c6aae1c22de698c4b326345bc2957f3bc6ac65c6346359734d1f1935fccc8c6aae0c36f45ad8d069986ceadecd8d999908fb325bcc98c13021996743ad936ad975f46cce79891925e4384384c31d6b78624c90409d6698cd1aa0be93e30d112ae654e10c08c34f4e95fc5f45e4cd05497d1aabc8c13125e9813bd874cc47c62874b1a61c11130daf18519d635b312f1b32fd873846cc5e4c69b330cb594b088af2366c2b0e7785dcb7af22cec3b1233a16ac696b0eab3a1b6c698631a1a677b0ecb89e8335171d619a17aeaaf2ce861b5aaf8dd96b32635e5bd9d5f563)
(k 9 16 0xab8ce8c49de704cb8cc8c94d56f0c90c71ee2de75b12366366b18bf0c911130d6f34c22230d632d663cef61c39cd58ea85ab325ad6316b64c332b1b1a2be0d32cce71de32c2d469ac62c67b8658b19a6324619d631d870d8b12192758c705abc269b7218930c70b628881892d5b12f44458d6a43c4385a91d65081d261a2233c6d85a9aacc8624cc9de312182cca6a1d6708b591715669996b78698ce9351d21d6c48d499d3323a4c49deb7b021aa0bd3ad890634f344417a7796a30e1deb18bface5bc3cd7732cd30ef39c1872a5a91b16242fc38288ade698d4ac670a66be834d330e10325111d2dcbc226ad8865d116656f02d4999873bd9958c3bc3ac77864888ade5acd30d33a58760461c6656f0b558d5f019661b5666475ade2de99b12c286c5ad0c10384d36c438599182888bf9963aa1ced597abe82d4cf0e75fd8d1871871c297ae60ef2d47584e8ad17a6984e8bd31c18d33d775cd9d0d31b13943bc5dce51c21b644ddb6340d32f4ef30c16a5e8cb3ac1d631c648658c316619630cef3849d1821320a32a4e50a71967597a09d18631ce117a50831ce50c917a7595ace81867599633c3acd30cb17a778664d894232c33a4e8ccbaa889c217a60afab7839475b361de3ac274bd09d3259d60579)))))
(br 163
(br 153
(k 8 16 0x5f4355991953a418b6b4eb1aa152d4834cc11d635472b320d31aa5cdad3a57559c0a12f5751c930a6699d302ab86a8ab1a62ccbd96f0cb1ce2bd77079996bf85c8a915e2ace11e63ad111a539cc08e18e763d670d536215615e6a8cb67460afa102394675991992a5c918b1e264875832d9938422cd30d33c42e4e519a1ce1de66982dcada0ad0af09d0ef5ecd3354112da97a0c915a6586a8cb1925e8d33c466b5a32a15ed6863cab3942ac2adbf664664b90598cb1926a8ad157654dc9e21924442ac2adc36556f5b432c3bc25c5f8ef34c32c7785f9a6728798e51de668384e92bcd50668668b313a698cb2c42fc7482accb385770ca8e109d3a4d31de6aadece8136ce84db561a6758ce98f5d417e69aee5e86983559d3bc34ceb1c25786adb105893ace97519d16b3bc2bd8f354cb0d31aa3840d2388e11aa5782bcd32f4e75f569)
(k 9 19 0x69847cd35ec5ec5ed993acb281c2dc8eb5945cd995bc17a7285c8cf9aa3c4226458b75bc5cc2759d64c0fa628739522757d34c3145c89d2fa162604594db5bceb0728ef5bcc98b79d657ad219e32c6d872b160af13ab49aa3c44c8479131723c4a90f132557032cb90e719619639dbb0ef33439da5664384c90b955d6d0d30b69a634ab886993f39d9957c5f45c8709921a65f4e95942acce85192a4a9562e44d88f08f24cd308989b34c8b03557d34caf384658579e219b28c578931a61a61cc4d870c6a9815bcaf2acef0790af14624c8f09b34cc09ee0ab044b4a0e24d9aa698a595e55ce75a45b4b8869abe35244c7497b59457c167664d35b4384d4aca9f8b2b02065b923256d3025c55716f0d32a42a51d047875a26b68699cecc97117a1c222654b3a102156698c9870b3ac2874b321a62bc7597a326b8afab4b2a5a86a8ab0e72be598b295f36c3322ace72d40ab0cc956b4a865795f5bc14e33a749a967c5ccdc9810d55c41723c47f5d416d16ac0972b2a7e2223622f472acab7866877b26372788cf94319f65d7d11104e9de0cb5f45f4b53523359f674b9b3210e444654bea865956f5a4d30598a70b79963987785e99e4d8beaca2de3257734d7b06a8ef0d539caf0f133c5a4b78f132c6daaeb582fe438e18ceb320b9664ab2bc2ac5e9b33c4bead22d2b28d591f1c32d62d6cc82f4d55f46957f16b3c56917557c324b4b02cf819b1e457d6b0bd604d316636c65b3e06aae25a96d2cac58599650e1ace5ac5958134c778cb0e11810e1674b59a632c32c2c4d33bc34d6d5a4af5bc0d52fa4d8ba83324d9c3354b7ad22a4274b9394394b2b162d21aa4d8b491f2ac3164daca13a5c9d216b354324b90b797d5a49d384789a6bd85a43a4a30af33c67cdb5bcc58f155d17))
(br 165
(k 9 16 0x11f2e22d2c18b89571713062d26657d5b45f56339c5bc15e31ce119d3ac778559ceb681ce65d99312b6afa978b48739d61ce678cc96d0935a458ccf17d39cbb1690eb24c67c5f4d539cd316306a9265f4739a6b8abe1b358c2fa1635f4e72d455ae23cc3926653d1996b439c765710b39ce47cbf99733accafa0e72ae33e49a7ac48e49996155f08e8c957c5cd895d41c2204222bb9350c2b62beb725c8af870a5e12f384a71320cd6e4f332422239dbf0e71aab888f8e70e767439c6e42659d6fcf30e70d54bd115f43cc2645a9ce674264c723eaf8d28f35dd990d51522e422c38472a5e59888b2618e3ad7d0f11c2648df824ccb17d47cb98369924d5b12ae1c22958d2645cc6585ccab1aa739572d5895b5870679c23ac3325f4e11aa2da609ce14e798332b485eafa53828ce119618e79ada1ce5aaee2e2c18e89b935a6ccd09773125f418e8f99d18b0a5222cc9c23166644457d3bc674f30cb222324eb0c59822e26a86a8c55f4e75b435a1c288aee1d62f4658d519d3cc2f4659de16a3545e9cebead29781c2888c995622217225ecc99663818e2e4e14458b5b4274362b68549ce708c49110cb31213288ada6284e9821e639cbd1895cd7d0ce8ab5dc2f4db25eb7a6a09f2f43c4799d6384b48758629c2cc8c11692f5110d51e2738354c49b13851f5f447cab8cc8eb18e1d639d7d1e24f8624a919a22c24c739a614a639c2b68798728789a636c70a3e2642f4264f139dad09f1c22f418e5a4bd5f414e6dade102304508349163324c8599c26a86083045e91654899142324f167408b384cf18e1c21268f9a61a65e85e9cd0bd1a6ce9573ac166679e21822f4788d539cb557d79023dbf2fec489f1871b359c366b39875f4224d539c39c182739561ce69b4e0af15673b361cec184787495e1a6738bb19631c3849f5dd33)
(br 171
(br 120
(k 7 11 0xb699e0ef4f4cb8648a92f23956d5ac30e5d96b62433c19e548b497a61831cbb4fc2d4395694f55f06746596a33ab5826c54b3a61861b1ab48408739522d672ada19d2f439d6d0cb395794ec0bd72575064b72b682a4cb39c728cf192b689d1cd2f41f59d62535)
(k 9 16 0xd88c10b5b0a3945ac729825c86d881312e482bcf30c15acaf9920bb15ec28c795f16d2bec2b0e0c957c186afb1ece84ed9d1ab1eec2b2a30a32657cc48ceb0e9e9955ad6916b1e6b88538c32e226629d6b5d467429d6d19d2daaf9890b69cab59715e432e9e8c3b124d432464d6926abb868d6957c1c561cc4a7a1ca2f46555f3121cab5b3a6a8408c91222058719239460b722ee2d64d5b931c30aca8caabe192bbad218e63c548de86ab92c29350b18c1354c79cac4ada0e083056d3958911d3a4b49aaba85e85396b16a31c74a7eb882ea5e98515f16d4ece52e26aaf2da8758e11d226a1b64757562427a1c23acc90c336d892d605fa766db2a1c22766da3ab48bb8cdb0207597a475756243347b8cf1e621e30ca96244eca338457ceb0d99b6334609cab6863c30d9b32a2da395894ec2d47b8e14746148e8b69851ca4f58932aaf86dad6b497223a2d2af83256b62462435ec4ad630d35030d693849a9755dcc703356d57c2747285c8c315e2fce11ce9d8c75e41b63a47282bcbd0db3946446792aa184a8e53043cd872e5650af8b95b432a61c64aca2da2da72aee5adb90728c95b5910e51822cace93d19d2f5890648c13122760d2c4b92b6b0a0f336a2be9e8ceaca5e861d3b064b3aaf98919d63c30eceacae084f4bb0c7976b699d0a1a2e5acdb3942ca57d8715f09b4ec77b3ac2ad22ca5a43bd6b5d42f46d86d9ca1652f460a76bc9aac585b4749892ca186b8b1e18616a1d261b4644c659332f2bb82da5c5ab18f5a4ba8c78c9304c3226186bcabe020caf116708ba88b3a4c30b998667857c3a53530c7298e0bba6a729968b8304ba8c493a618618e1841b26518972e68b8304c350c57d7936c18e6d8cf1351bf3a4c35ad6f))
(br 161
(br 175
(k 8 13 0x3ccb287496d0b51175b4b585b4c361d990e519933c68dab6241aacc8eb0bb4ec3ac888c49cad5af21a53aabc98959563075b321a6bc8759b662433c33cd30a736d6d0be97a5b4c30c35956f0d31861a6bc829d913ac67c244bb0b343c43cc306d94e322619d6c78788c910f1925e9996745e4698699d219e728699e636c34cc30a713e75ae61d6b2aea0f16b433c778789863cd7d072a1e61cd31761de879aa19a5d8d321e77afa18619143ccf19134cf167436c674c35bc5f464830c5a93ace9d60cd43c3a4bb0f10b10bb68d7d3ac67cdb4ec6546656f0e51d633e6d8e10cf1b6b78cc85884d912244e53559d0cc9c23bc2ee699b63cc664bb066952089274bd0cd162cc9d6bea220c309517a75afa2fa6b56319517d30d6f59569)
(k 9 16 0x1995dc9d875a5e3aa634878678d54bcb78b7aee6184eceb1c234c6a861b421a6ccb0e4cc31ad085a9330f1635a90b531adcad61b644461c5e42ed875dd2f0cf97a2ee3bc5dccf1b66cd1117917a11130d874bd7d02ed8710f05db0e9798636d7d074986bba7633218ac686bcbb4ec43c578ef0ef2ec3c4878af33c1debe8d50679aa728f134c2ee699b6cead6b48618b599e45c38472a5e1aa0bb3ac72a5e1c22a419e70b3236c72ad68888b92f5cc0a9384c31ca19a324619d636d3b5b43ac5e4c7a5e19e199674c7afa2fab9a2e17d45c99aee16921e618679a610f33c699e219e748db16931272ad6ba8b18bc96b43cc98609ad27e5ad7b07f1163cc778b5982698e55ec58c779462f27b868d633ac29cbd8b54fcb90ea96a25e758698c315664d0f10f0f712e2e443cab0c16bd2f1af5dc176b9855a1e6bd8f5ec3a42b4dc972c683261ca5cb1a568b58354e5382cb86aaeecead2c5868cd697564c5a5ab0d30bb9a6748879c23ac7baf60b4972304950bb99a63dad0265791775a4ef2f5635f42dc6787795617a6998f0db0db2f436cd519e16a6485ead2ca8558608579d22ee23db12542d24797a6185c9690d50ab1862e4d319a37a748b49b6f485a4ab0b92d2698db3956b5bd65))
(k 9 15 0x61bb234d7b0eb1b53a4b7ae21a62f463c0d36d5714446ad3b5ed8903ada330619e162698c79aa4ed7b5f4444b79875c59905ab323220e72d46ab32be86a8c35c40d316a30d995f430c73ae2c385b5c95ad630c311717d5ac5b93a10e6a85aafa4484e952324d331e1865f45f56b58c30c34cef0c33ac2c64998f395870b3069afa0bb624d530c25c5bce518e8b830cd31d65ab5616a1622f4d585dcb534d7d05aad621e5d8d98bead6b19aa17e0d37142ed6b354c797d61ce70b19875ac1927596a176176bd85db0e43c3c4be9d661a76b48664e70d3604b286385b870a22698699ce0855b44484ed6d2ca1b62e672aea5c870843c63adacc9752a4126698e71b622236cc71e2c4863992ca94e32a6746653d0b7b122e474aca0936c44ec195224d539cc7b32b696a32a16a2ed992de2e6638cc8cd3122225e87499939cc79735d431c6443a5a7332bab0218e9e8698a716a1ce5d89d9812e41e66a8d31927882ec8782cdbf2d4d50549c22d4b96643943257331d6d5ad3f))))))
(br 154
(br 157
(br 188
(k 8 14 0x3ad6d316a6875ace069c34ed49d26db0e186739760c54dcbd9ab1f30db19613a648d38a9b325f8708c34ddbf61c19c6282a6ce8b931497062b7617218a74b4e37e37e70b3ac38c3af6af8c98cc9724dcaf0e4afa2fa578744bb26ec385f9ca1ca3845a85a89d324146ce98acc85f88d23c1fcbf13e6d80fe32999274c9028c9d23cc50e12bc72972cf9d613a32c54c2a454ce761c6746db321ce5798a03f9723149d17d2bc33a4e8c5664c90af3445f42e4628cb1372bdcf0bf15e13a1865a8991741f5b10bf11688b320539862fd5317233a30c22d112d40bf29d53054a9a16a888852e4eb193286156ce95ec39c20a90a99891f4b90712cc5f9b61323060feb99992e4be996196689ca878579324cb3e21e5489928c4f9c26d8b50409462a4bf0a92f4608be8ab32c14233a5f8c5384385532da1c26d9920878af2accb1c27284dc314db384d13dd5d)
(k 9 18 0x5acad86d8579c23ad4d2da07b99262cb5a9a18729a708e5062a9a3056d0758bb9536745098b17730cb3a7a17254c78ada64aaec09991871a222e1b6192ce86d91e2a6b3830d6b62d810c5864b36a9830e759925fd7d0cb1920fa688659ca78861ceb0d118678861ceb32c6e8e563d6d059d8754c68ca31e611e314798f10ad96d2a4e703156d3c4459a20af5dce930d4d55d890e91c20c93ac13ae4afa304b90ab9c236c79b161b613a1865c84a9922fc658e543c0b32e57330613abb85c96d3243247344a972be9d6cc87b8e09ab5f45f5530f71d64e8e50bd98730c658e53c416d2fc1d6a9a6e2ccb513a32d9d3843acdb182137173274eb07b84dd9d3acb519d274e1314304e56641d64c82d4e11af33233261cb33ad110e530418a75a9a1caec81a5c50a1384384728878b561c664729933ac99075b0e0af3850f535a92e437428c799ee10a0bb9465589baa67b86d8af2742ae518b71662bcb538413e2ee30c8f19d57c9d0af93aa98d789906293a2559d09d2159905993e579d664b020cfa6e488e531a31a67cf11ce2d41d2618f309d39c2757d1721d29b870cf10af39c6d91e0db3a46586d9e626e54ce727c5f41cadfada5faae2ee37a61cbbb2e1c365d6716760c2fccc85f8b395e15e274c93c49bb7e0c93c4352a19772cebe8bbb320c3326bba6ecf9d60bf374099274dd26e1567295e11e2ac9b8c136c374344a332411e3257d08f6bc9b9d67b8c8867459875ace4f9e21eec58d78bf1ee9b8488c913a8f8c385f9e23cc748e52e57b0a313619d2fa54cdd16613a2f4b90c1a86192cb96d314eb17d1e26582cc61c2ecaf0c9166cb98330c28cf73c4d11531530c526cf71720c3a6ebb97d274cc9b6089b165b45993d2a43168faa67380b762cb936c5f8559a22da2cccb3950f6255d))
(br 137
(br 165
(k 8 14 0xb79d65e85bd5332c0a9574e533c07f33d5316715e15d59d0f0d116743caeb2e2ee59d9f17d61cab08b15e5d53739c11e2fa57b0e1ce33cb516d5bcf30b981c2cc8c15cc7299e0cf2de7082dece95672996bb81c24f8bd31c1772fe379ca27c5dc5dd6f3accb0ce8e55cc156729963a4cf54c196b781264fae6748cf3cc5f4a9abe17a30462c67c87aee5598a7496a34c2bcd117a15e2d4cf0a530456d7f1b133a3055f5f419e70a6e1ab0ab5dd0f32e61c17ace8ce99eaf82ccb5196bfaa673af22be0e92ac67cbe9ce9989b87095633c39d5f0c13cd790e90738693a4c50c7142708b98678f331c156bb99619e32ce72a434cc481169b9ce5497a1ce60aba19f21e4dce734571)
(k 9 15 0x73a6e18963caeab62b62b6c4af603acdb1e61ca2f59d575895bc2ee4c8b96040b96055d0e70c5aba72b12b5862c73861cb3604384c4b3aaeac20e76655f0beaee2fe3ac32c6a4bf98eb0824c36c4997edf857c993ad810eb625870eb6ac39c33a738d48b09c261d735e46f4c38e762439c60c674265995e461cb93841265c8679422f4e56050f15d05c9962fc6a4b398a32579017a6e5a9302bc8b99816258712f6acc70e50609cec48344508b9395791ab37413a36c64af275a1eba8ce861ceb3245c832cc706d8b32f46784c98e728e915d19675973624604604c71810c31b128c604c7384798654a33a4a10e50e560430272b4e2d4bd18117a758608559c228c33a2ac8719e1561564c98e2da142c092e2e6459ca0fe13a4385fa5e116ba9873accb5e56f54c67cb58d49990cc9cecfaba17217a32c5f862ae2ae9d615d67c33226e578c59932e55d19275b022c216d33ab0865aba2d4574eb6640eb2d4b5b321d664b022ba74ade19f5c4b78c0afa2de5f43ac384b96055d4cd4718121e34417287af215613abe855ae65845c9810549ce0db2e4584cb3950f0e52ec394336a39730e95acd32bc0cfae6bc9c21795ccc09723a4c75743a40a939da7314658c9039cc515e32ca90b318a2a4e10af3a424c4f96115f604d584f95e32cb9574eb06057931ca11811676accb384678d11e6052af25d9d21966982f25099e7286290f09d34ce75ec2d6302bb8e931c2fe63d7916b3a4d305ca8e75831ebbaf27285e434d8b18b2bcab179274e74cd4d))
(br 117
(br 192
(k 9 17 0x9d2be0c318a538d69b32cd5304eac21c29b85d4c50cb18a4e852986a9814a27ccb1a630d532b413a7096a3caf20628e130cc4b1e5dc314f30ba98609d384a709d27cdb1950c2214bc85d47510a17a26ed492aae861cbaafa31e31e27d335b431659870a6e34eaf89f57464cb684fac25d5791f4444d497530a59c59c352628628e113edfabab08629ad1c2445792745e4ad54c5dc316aeaa65bc36c54d8b55c30e34d8959d3d09f16a09f574b30b34cc3841de3e9b6c5899ace12a2bcca9333154709995d23c2ba4a9660ae9532be5ec9d79454d6d5e424c12622ce12ae618384932ae2bcc71a92f26d8bc9963e86d8116d986992a498e65ec15f0a2ae93a30eab9c225e5781f479077ae64bc9d04eaa6bc99662a9a5c8534c48cea5e6345e99d30ebcade5dc332d69895cc69cc397d59d5305eaf25355f065a9ab082cc5c87d12a708c506758b2ee64c1b69bb4e26ecb9de352352314ef0ef26e2cd990628315a9326cc9debcb0e1ee1e56a4675c961c24d993061875e57743c3563157912a126cc8e1b3a2f2c3abea9aba1a66640af2e5c90c56646642e49bb524a8c595333257c665376755d199655470b695d29ac387995e39426c5b4c51b32ce658314f717a27cdb0f31ba5786d9cac4aae4c82eabc98757c59c1912f24e84eb3a17262abea68bb9731ab57d375742de5b53307b2ee1e24fabaa3830e4984e89f74c6596f30c32c56834cad0cb274c30995b45eaf231e2ce4f8cd9875bd3305bc8789f25e5696d5e4be811eb7b0e9e96a1c92fad582fc2c88f18a4e84c9eedf834c850853dc5aa1eaeaa62da28e57c17edf95f54c2649f15eae857c9d13e18e7b8af2d42bc5f8c515359c4789f4cc08f61c5d49f1e42541d4be85192a4782398e37e175644b9afa4f93a2bcc355cc9)
(br 197
(k 9 15 0x1bd5f5576442a41ec619922e56f5bce11921c22fd7732a14727ab79772e599038573192cc8b97242a413a5dc3eb925c85c9993a5a157461c3255715f193266a5854987575995b4724a38a9b32322535b9352ba822239d7b1115bd3d2ce1992be888a6aee2f4b98549ceae839c3145e9e2ae85eade1e239d3351c39c68c34ce72d40dd2eca918e1ce628bd192ae873a66a5ae20d5ba6a996f29616d1a32faba986ab8374b6aaeca8b38a5ada53454c5d45799230c314e755c52d711715bd330ef0cbaa63cc6bd7755c2eeab95e2de30caf2cec185e9e6296bb8cdaae54c59c936742dc2865bb0618e5bc254548c9274274b936c5bc274c928652cab9e61de43d534442f42ae59cbb93a548629e215e9b95339d5d6246243846396a6c4664478638d32d56f0d35ec2e5750bbaa629abd857ade16f22c5785ca1e5d4356d8afaab9861731533365dd57724725752de1ab55c186d2a7a534e91772a6535a90e719d2e6b7b32c385785dae62e633654c68577166e497235e61c28e4459b186e18bb3a41a65a8b917ac4854d111c351cbb9736646645e9ceaeac215f574575870d597331e4455f5ecba8394cc8e4b0e1922f5ab0bd18a152709ce392b9aba1111cd2f4648e769c7baeaa98735612ba54c5dcd98bb95361d7316f30e5ec72472587575111610f3574af50c3bcb78698c51c2738af1732f4dc870870870b0e4bc384d32e4294568b69c2648bd0c717a3245696a5ed1152d79)
(br 187
(k 9 17 0x59cc717518639299afa5bc5d45d55f17556c23c748264649c2ceaba07d3845c836847a86674c915363d6d6645ec5d45d430d5729a6294316d265871872d5c90c5574b397232a2de618a1b0e286bd85c873a6e2655d66413d5bcab98626eae89e95d18e34cb51752ba30e5755716a5d9d2b08628f10b9aba6d459c64864b3a7883255d4dcb0b52196384568dd03e8dd1e2ce9523246748f14719262b320b51868895715e2c26a55d15d0c9444c7973664e95c40888b52dc61abeb798f2e631a13215e5489b99209d444b91331866585798a1372a4e75754d18f33219d6bcbe8bd1af32d6f16f64c2fc14ed68cb5bd871af0b51a735a5ca2265c172d68c3b52b982fca939c1ce325a92f55d54c34c18e88a5e0539c2889b60ad9932e41724e992888a998e4f8b795e04c9761724f8538c7384db5cc35ea982de43aa6ce97332c34ca99cea5af20bc94aa98be814aa197ab08324af5745754d17909d36d4b17932e575536745342ea43aa6c78998c3ab6266be86757d15d3a4392c3af205caf2ae9756bd53099aa6b38a9ac21611a6b7a860d354c574bc9b6a5a222ba35ea98d78d7a665bd7918717d54cc514d2a6b38bc8b789f54d4b32c30e4f9335cc2fc3dcc515331c36cc90e906293a6498610f2fa618638af15b2664f89909d2d4c904e9866d94a32630c36d0f0478ef15e43cc32ba4cd7d2ed570ab9612b659c9d06593e2fd530bd4dc7888f16716729a7888798f54c43c5f8af3142bd370af17e18a698b523ca906293a18a395530c54dd7939d89)
(k 9 15 0x2de19d061987315b93c455cc75c4a916f0f10c36c45f478a66b895d3245c816663859aa603eaa60fa56b3a2a6a19521662be638a991e648998a1b0e30eae972888a9b1ecc85745998731ecc8ae872557199352ae98a18734c6d8c3183575432e56102d4c39921926daae2ea2bc3255763c25e629672e6197314b3aa60baa9a5c95363ccb16716718a549ce0a998a5cd3317361c30e9797318739d4b0a599654d6f18f50c15ecb822cc539c64aaedc8478a928637430ca995d3244cd6717288859d532de2644ccae8b50d32244c91e2962a69995d14d55cc7021c528c32a4588991f4f11871870af30d572de18eae992ceb122be1c95ecbaa9a25e09b1722b4c90b9385110649e6658549cea585bc64b3a042972708cb992888196b7b62634bab7205f9752e4cb0cb3258f06594a1b91026295218a568ce8792d42d4214a92ba709cea9af2056d716757b1991995c42f5895bc5c5670619d2b08c18888c93cc325836246bd995bc5bd7b0ceb12b38b38bd952738b899957d5d05e9115bc4441b62f5891836756f2fa30ecc8c88c35cd5d02f4c305eaf2ceade186b98749a91866242959961c2f4d3973306aeac2a18b89331995741d2c892f2e2b7860d5d0c1abacc8574e9332b7ac2a385e5930f084c9ee2d4bd12f19d784cb1732f2c4ade61c187295733560b91925e8c79960bd67443d731242f47645299654af205e8cb5e417abcb522f261952224e75d432e32d6f5745b45bd730ba9ce5cd796641720cb2e5b92f2ba9b115d64c17a5c95d312c38b6873abaccac2a98392be8629af0c3674b3ae2648beb722de1c92d40929b97d30c1164f88d1865483e9e2b89d22fa234ae86396a18f2e42e4a514e1d25ab7230e14adc8bb264ecac21861752a4f10af17e9b82ea9b8b966c1eecdac25bcdb0438b6b7eb78b695d13a5d4f11ab1ee33ac3ac20a93c4e73cc192b68b9aea266b39970d7b3a5d56f54d8955d95))))
(br 112
(br 192
(k 9 16 0x34c9d15630d875ac5f5770d32daa98c3ace2daa38a9830d5319b62c9d14d5cc5aca984ea9ac387b8618af275370c384e98aa6afaae85ac392775bf0cb795531dd15e9e82bcf751d5d5845844cd530bb9ee34c57c306b08d6b3a638f726618b4441469bb3a87aa6aeb3255c3624f4b0aa655db904cd535b4724b6aae0b52daa9869b8a3ca51c54dc9061cc754c87b32b08c89c52c2ababa0d4b0e34c2bd6f2f60a9b72c3aaeb08574950abb0e1163e96a116518af0c5aa6698316ae98e34c9d2ce88a7a051867c7f5fc4cdb30c23e81f4c58c591e4992a316428ae83fad6266c397b274d306296b5ec5755702cd91254ab93d2dac388f8c50fa9985cca9a6617f2ee998e533eb58999772e6316a9b0ed498e1472665ac4d0793144289993a55caf534b90d32ee146142639860ef61d330264d31ca28cd8b361a631c4cb3a57d6d19d09934d8d1d10c3b522be16a2fd87444274274996c5e50b55b426431cea8f7584c50658c32746289b8698cc9324d84caee116264c32d43dcbf899899664a16755d0e50a998e99860c794ceaa66393315ec384e9ee0499b31c5184b91f4428cf9330c7116a993a6982dc6198e22c2e50f0c728c7b81f4c334c36663942bda9abc88889904455d43c61d330bc93a13aae98e14609d6c42ac855745a9ee33a05591e8896a1722cc2e49d264574950b699d5744e90a69aa615d2ee2dea99a61b11422144eaba7b8ae97709baba4f95ea384784795e05095e6198e12a142574c70a31965793a2ba14e6d86296a1466386d93a7baae132674bc8851370a55f462c852bc18aab861c4a855942ae850aae14226c2ad6b4ccc727418e598a99462a64e9ee33a31623e6192a0b75e467c8f274d3534c9)
(br 187
(k 9 15 0xd30e4aae1d2bda9a5b450c33c638ae9b613a658b695b34d4b069861a1eae8ae8d34cc5b4999462ba274c754c574c7b1a614266575532be19d15d4b13356d7d66417231c52d535b431d4d6a44dc5758b07397352ca6859c5ed5b173574a931c15257a6ed48b79330ceaba6354b0a5b3ab6b321335749b96f15d32e638ae8c6a96cc9d2b888796f0d318e33a734b6ade43c9918f5ec4f46acc3aae53455cb58638d361c9d3322ae6655d2e42ba578aeaae0af30c39cd32d45acc70c72bacc9d22862ce0c9946578578d134d9d18714d34c87ae621e73abad4ac22de0ab43c30d1143ca317331c2228797334cd586d8c319d0cb575af08894631c31ccb1b134d7d5bc5f431e55adec98274c306b49f5cc1ceb09937555d0ab186d8b0e11f6c48899d30e16a5cc2d4e719639461c7b98aaeb1a0ab2fa658bf04e9566385084f96a21e518c730c1ceae843b3a63413ad8851b3abe9a60d393aceb0e99aa618e54c1cec38e5073b3e21ece9b134c34ca30b9a1e578f70af1ab183675b10c3ae65498e1ca34e698cb98e62c33e699ab5f46ac6c58b2bd3357433a54c2945498e2e5330a56d4266638f73158d53419e34c62b322faa68638c527431c33d7d0a92fa0a314acc8cc9ca558ad97d2759d1335bc30e4f8cf0a30a913e638d36755332c0c2638e50c50c72e464b3213a2a6439a61ca34c638b90d36644d99e0a32e42e45398e6d87257d1b154c2e4a98508a531d9932d110cb0af18a32d3308f05a91e5489d34ce70cc85598b0ab665cd18a1023526b5996755d0cfa6e1caa98d35346646755d29a54c9d0e4a9a392ce9935f57352d79)
(k 9 15 0xc38af4cd4d0c3a9aab96f0a919f28e55c55cb598730c73b92ae82d4509d20d3575470d3192af8116738d32d4638d895e1a664a960c725e30cc9534634c31ce1a6a38af2e6ae96f2ce57c0d339cdca7a3b239cdcb3a26e1ce33cab18ed4a9654ae206d94b16f30c57cbfaa68889995317f2e2a58a9a1e73aba6159917d06c473abebea962860b554c61c629935cce90d3156274a9b6218e2ac0ab2d44d7944e84585ab9aa982ace7186332156d8aa63ea22ae8a58b9862aa618a73abac6818eafa961cd18ab989983e89d34ce757418eafaf6a6af21d26a4bc8bd92227a2faab830ccd8e755ca9b0ee4828cbd9871a6749796c40c71a69e8244dd34a674af3a4bcade0c316b3756f6642d6cd85acc33a468448861cc37245aca3b32888b599b29ab9843d7354c2ccbc97b0a743ce70beb92ababab08c59872b66c4d485783245998e39428e3695e4c85f86394a1b415654cd315332c618fa548c58a98a99a608716654a9615334ca31f4b96642ae2bc6999330e548ceb323925745ec62d4b2ba54839ca5a8e296adb3255852ca92ba2ae6c5b915729ae48ceb3263ae219f2f6588cc973061a86b7861af64c8638a19a6186b78b98c3b922de18e59b32ae97218661c5787955d610af2220f0afa6586599b1114bd9919d25e578444ab39d4b0c69ab67463488a96186b785fc879ce4455d17d065b66a5872a2214b674856655316f0c90e72a54b032c7d0e72d46490aa98af85495d54c1f54b08faa64446d265b10628990658fa54873bc20af675c952c1116c4c75ed4d5e56d)))
(k 8 15 0x30e344ad264c50f28797218a54c9334c534c71812d421ea98aeaf256cc11962de5745d54d2bc624608c4a9aab82fa998699a2a68549750d318f2a4182c796a65d3354c152a6af6152ab9ce324584a99ba2ae30467854ca91321125a9a60d315e4c9ba16a28c47ca6a6632cab97215e64811e649a6639e615707d6046597218119655cb90d3265c916119626599087aa631ea1b520bd9873154d3162aece9995c45f4678314d163c55c2e699860aae689261a2132a695e1875cc50caf34c0b563ccba6655c2a4aba9a73887851ade10f3155732d890c5324f1)))))
(br 158
(br 180
(br 112
(br 183
(k 8 14 0xae8c49775ac6e4cd9895859d0710b53a46aa8e28e1465dd9b1335f45dcc304e986af836ce55ad570a30698a3b3660d172d62acaf30e4cc356ab986c78a398107d67428e5985baee4e8605173064cd6732c0d31ca40834c598fa479522346e4bb8d495f66c97b161922fd7771463c699864a84096a0b331e3794b0b331c5bb6214e0c592a63ad62d43166056b2cc30d8f0c311e2bcc90478e52a45a96ec4861859ad62d43958f58436c2cce52ba5c830c6385acb534ca70b9166244af354d9)
(br 197
(k 8 13 0xb38aead61775fc45c5a96b1866786db1e08f30c75861916af85197eab956bf9862bac095715733cc185b85b98615d30d6b5dc67434d610b352caba2e2ae266b18b18b75ad8f16329a9795e11a2ba618498a688b30c23caf9b65c858cb315e08f34cb933c394ae84a94d2e4bf1612dc1f461cb595232448832577167116af8535bf2be64d6b25e4a98e0bb95f31e5389334c2045995e31cd5364574558db08b0d52bcc34ec30c204ae9660d31b44084d8a596657424c52cb3204d52c20beac220479254b507591e354354d32c42bc6994b2ac3ac9985595e11e534af9a6156174749025483ac999662d429a618ae8c32ccaf0af2665b8478bb899a9a30263d6b2bc13c2258757cd3274e7)
(k 9 16 0xa72ae11d6842bc72b66378698b320425e408698c757c575a15b45b5470d315e32c2bcc30d32cd6b18f2661a619e6a4b35ac36457986b18658b59863dd3b0998d930ebb823cc9aeeab8bb9570e56056b15706c986bbabe17767457cd927606c9a6af9ca1caa3832ce555c1ceaf93b2ae58d850b196ab89aada858c9d3061cebb8c098f2ac53444d572665382bec389da86539165897717758c659b90b96049982cccb31c13ac09ee181534bb9472bc67474aaeb58ab98109d147354a1851aae5784e8b361c2e46a9ca11d2bc7398134d170b10da16629a3693a13a2ae638d315e09d61c638d308f0f257a9a4a8a68ab0bba9a15e50d632ae4e8c72a4c3047986354638cf1570618f22a59d1472ae748409aa4980f26aa8e28e749430c32d6ab95e04eaae11eb19861d25783acb191e5f85f9ee3553b19d05798608f1b4d31ab5c4e912a20423c51cad95f2ee58cd32a4e72d57d0b68ceb021d53124e9c55dd5d0758b56ccb185c8b55dc58cbb83c96a5784485b8f23725a9ce2fa51c61d4d6042d61ce3c8c398f0eb39c58caf2ae618892742be50d7d2d417d6bcc6b0250cb38c096a11723caf2e5e90b399d5dcc0aba1871a663d7730258cd925450cce8588449ce32c6c86c97731c31e5c95eb58c08d318128c578b3b3e18e34d7745c342b58c4aee7155d39561)))
(br 142
(k 9 15 0x89844c32d6339c758af8b731e6986755f1a6648cc96f3162e4d92d40933ac5d8739a6af833a34ce719d3bcd50d5364354354699ce08b3545c9b22be5fb160a934c738b79b26755f31e56c3dccea8e4ecab87b8ef58cd50af9d66491e5ab461ce4ecad89d8e71d62facf8354d934c364c757cb78458f4b1611e3553b55c57c7384e8639d617a778d60d53bc738fa1920c71a65e9de39c8f0b918358c2c66cabe2e2a68698d91522bd8f089324e961c2e42e2cc9b25f4588759874ec63d6f2c21723a45f4a955db130c1762bc102af9a61a6599aa0d335434d612f434cd92faaf86ca9661c30d6f2ae224518ab8d30895bcaf0e72ae4f8364d35ec364bd9812ae639d215e55c28c57851d6f34cbd1573a4ef45c1962aeb795e0ceabebe98b2c25d865c39d5f1de5d8b095eb18126c39d21d27798e0bd6bc6bd811812f67485a99130263d8b067d5b0b757cd502a4ef2f4748d95bc2d464afa09b2c62ccbd5859d34c17a3e86d8b18d335464b3a2cc34d8b3dd6b)
(k 9 16 0xaf82be679760d52eec798134c2dccb1b6b58a6a661573522e56b0548d92e4355ad0d55c54d0b50e91b25cabe6183c4b785eac2bb8684bd62c534d91970c3a9a6c830d5f336ab861a5e2ae4ccae8cb97a29a6caee498f32ee30cbe94d19251d9f0bb9864bd632e41ca364648b95345846759351da90c38bfa6630ec5a9a5743c547604eb0b71ba36418e5b9922b653432458a8e698c486496e1ce6996a0d50b5186afaae312c08c09b22dc91047b021861866daae1aa23cc49b214d34c5b92f0d957d8b0aead6302a395f2ccb90d306cd9119669ad628e29ad8b2e32eae8b58d32d416f5acb35eda944c0c917abe8ab0c58c9274558ad95d2dd89061afa2ba7884d956bdb020b53ac15e798ae8f32dcc49b212a3ac2ec5a96313e5ece930c728bd85b966624cb0a18c3abecc82be7590f6658910f176c58ae9ee6d8bd8f717b07d3dcb717b23430c798b59872ba7ba861e63955f354b91b929a3425aca38ae99258d7b0dc8f33547586a98616a574c91b6a1b529d8ab95f0e74cc51d5d1332cc57c59b0e2be5c815d7054744c2e54d2bc39c3644bcc92d41ad364584b757c13ea6aee2c23c4e70b929a6d85a992c38d08c90c96255d3ac55c62c6485a9ce3126cabe0a9192e0a9a1ab57cb0963163534b30d93321e25495d15724c574af35aa198602a4cb17e728dd2ac3258b15d0cb3942cca69b25c8324c30cb6c4ae9e2089b162c6b387ba862cd870e745c32450dad166ae8cc95d30cd54ed6d)))
(br 176
(br 92
(k 9 16 0x19e5a888824cb561ce10c396f444eb04996aab823c9d31c5bcab9467098608896a468b188b16a3023e9c26c808f2dec3b1634ce1047aae34d773028b8788d315736c7585a87916b0d7afaab8b317d59d811634441e423c8bb022c6b595e70bd24a81b63eac630c7587b8f11d6598bd8b59ee1a658cf105b8fa2cceb62c16b34cab9de58c7b8f11d614e58cd950c45d672f461cbd83658750c15361ceb2cc1a63a5810d34446a8cb2643bc2c6c79893024987794a0d365547077b1e40827ceb444b522e1633ac0caa5e8895358c57d6f3642daa991160465986cc8624db0995dc44cb18d88d93022ace154c143384d92aeaf84c8659c297834c5786c8d3604659c219644d7b0af1432f434a6d9b232d635ac18134d670a315e478aba860d934c57b168b9ca1813842c6c38c4879b92664655636bd1113703644e8d338430e7099f2cd8918730d810db0b361c578e48c334cb1a22b582cd6d19150c7246c9913523bac08c0b2a70a8e2c63a4634604c3b2a7085dc604e910f62c6acb336c604c5a2230e3dd6b624a18bf94314b62d6d54d5d)
(br 116
(k 7 12 0xc4b022ec27c604b72d45c4b10b72945ec2bc2957b5c4c095d1532ba177665432f614a1a6d98ef0d96557158cc305284fd632ee698c32d43925a95e3c858b62b898101e4d317731c9d0e715e31c1e57726416b31c9d6046547a581073b92b886056b624b5574e10810d31027385788b8c33057130255d1d)
(br 108
(k 9 17 0x10f29a2cc34c5ac62d6d26d631632d6a18b18b1aba5b82cd6d14d34c574b760434a17abdac63325758b286bb80fa0fa6396632c0e23165389b34c2c6a593f0d51ce204d31865996a14632c89029c4d88f2ce58c409a65a8af235710d486a4b3b8ad898d62c22cc6ac615334c2a6638c09a6c38c30d315ebb86785ab0e15e28cc358dd52542940d32dc29454cb331c4bcaf61c991873022cc34d430b7069a9ac38a9966c594e1324fc4fcb7196136166cf98b2ee6382dd3f0cb58caf5ace50a3b5273cbd93f16e39ed4ae21a6b5b163a2c08a396b65460454c62cc0ad659b120a36bc6bcd35dc28cc48579862cd370b716b6a563574e115f2a628e54cafb2a30c51d5d0c098e34d6b1b917f25e51cb593618e52c9f9c25ec51cd31472dde50cc95d1ca63cb5b122d6bd82d4b5995294655d157c624bb95f34c1662d6638699864a8698638d32cc9909528c5b8598810a3aba4a96a18e529c2ce8186458a318e708b69a534c574b71890e161cca99957c2ba699635ad8b44c36cc08bd32a2e20bd54d8957418738511286222478bd0a736c50cb316e618332ca94e05b8b3186af95329c5e853ae2c394a1260935c55f0a985e936c0858d712ba708574e120423c40b2a8881cdb3102528228539025745e96e2e2664ae94309f2cd472d4eb)
(k 8 13 0x2e273982354bb29655c5797a8e8738578ab9ce5ea26226ae88885749d2f4588b53ac5741a6b5a26728728ce8529666591d0599966185b4c496a89b0e0d52d51d14b14b3051716d57423a5a8eb65421e6098673b321961ca489c2448f77a4c70c730ce11b611e384474ea9262bce1604d30e73c418e709ba1de44cbd878a861a660431e609815ed1d2f45b45ed130910c31a6738ce996604e1574154bd8658598cb0e72c4d3059d8132cc738416632ce12865796d39444c39c1241ce6096b634bd474374474bd6041ce89aba15319d5ad5d0af2ae13f5ad5d604e10af9665ac5ad5d0cb12215e31cb586596e36c5ac8b95334d81384e56241961ce16ac79aa3751d065986ca843d8b1964456d06e986c086194a0d5474b195e0e72cc51d6d16e296af8ce95f34c39c57cd362d1366499))))
(br 184
(br 112
(br 108
(k 9 16 0xceb9e5f8d315d62451daf0eb16616e30cd357c34c6d8c3312c38e299d2c623a379a31636e4810db19ea582c82ca9a2cc5348105296614a5ad4d2a42bcc933a64c62da93025dc5ac8b574a6845ab608b0c334d8b57cb392a2b6574a68bdad6166af942638ae851a7e27e5b8a69862d412a5f8b758c12a16e47aba534b195e27e326352ae92a0925a8b595d58c2dca52cc2bc9f868cb58fa4cd63187534a14dc2bad58afa962223126382d44697e998538cb13ea5b0e0cf22c325870a130d6f0810c38c4b26c5840aee59c950a92342fc738cf18630e4996a69857cd319633c6182d44596b33cb7845abe14261b3a1a3266d98c3a9a5fac6a980fa52c6796632c619162a652c7316b31c52c2d6b1947134af03e88129c2048f071045a7e2965794215e4785793e15e1f4932cc34c28e24cb31e40d31bcb31c49b09b0598f2458459426196a04986f17e5991630c17e998e644830c8b0b598657829c4d88f34cb5234d5)
(k 9 17 0x3165bc9f861ac62ee1e56c56d2c6a5a2215e29452c2945b9ce29ad586985bcd332d9d31e0b7b16458c70cb16617e23d5331e698a58558c75753f4441112cd5d2ce2cea695e549816241871336ad4d09fa9ac78a685999663d890a9ade56ca688ba965ed9d16b29ab18b78d308f0c34dd632f617754d8714d2c69f8c705a8ab2a66984793f2da63a968885b85d0bf19624aba54b5233a1862bc1d63c96a18e266548b54fc59c478c59666982ccb505996a2a4ae91eb1a2218e2bc2494232c29a3dcc71d61d634c9506389b12426cda8c72fa8896a29a578a1604c90ae8d52bc648c30c32d469834c4594b0498479561895f34c5ac8f0d33245f8c7125111332c6c783c95e5a82ccaf19e146618be9d631ca10b51d652b9232a2840af94b22cb115e73852cae95e15e7585798e50b16d889f96313f0eb30c67a222c6498738a98e714b23d8b0bd9cebe85b8bf11eb7852c8f24cd30759865084dd4d2960812355d14a57834d1107b4fcc72a43ac186458ad9532ba5acc728424cd315e3242bca50b185f8c361d5316334c2fab793756c28444450aa66385f8c7574b5604e9))
(br 142
(k 8 14 0x609b63326e83324d9ce27e778739822d6664f709b2ecd522457cb18eb0c336c6e85eb1e296658b18a59672c66e9ce1a60e62acdd304a909fab62f63ad5f0d1abeb186994e28459abe56c2be538af8799365aa7e0b7142b5ac66a8142c39aa2946da9613f5acc7061ac6a985b8c316b29c5acb3195362624eb5bcd90c10e734c2ec459b2116638cb95e18f0a15f463d6f56ca9834c2a4c73655f0eb0a91a614a31a654b58b72a55f3645184dcd95ed6330c30c5ecc095f31c5785ec7389357cd30d918e2bd4b45ce9)
(k 9 15 0xbfb165dcad8c599f18b43c6ad5f5745758710f0f14ccb32f618215a6a40bad4b3a7882da479ce0a130434cad3c46e8ce9aacc89793708f5342a42d45eb3a7889b98215f284698b59366a9b232422c234998888af28cef0ef0b534c6bca304796e6cb2e08b4bc678ef5ec0973659557c6546a4d916a1ce33c2dcb79b21b2af8af1f42faa994a549d2b18a68b7aa617b0b79b26998706cb16ccb2aaf8af8ce8d358c54ccb1d23256329462d6d15315358d810d919234c69ab61a6a98ccabe2b657ca994ab782dc529b22be64ac6ca8604af8d928eb794b6c452c57d631ce444648e92943bc69b52356ca981312a9b0e5a86c9370c0a6ead845865ca954c192a99a60a532a6c8cc8cab62d5abeb78ca8c085b9b23248f0e914d61c3a57d1927881f4568579d22f657ca13c42d42dcd919247b46b198617756cb781e2c39ce5dd632ce2da39d4b0b3b0e3025bcd318719530269afe1522de5f4d311e27d970c918134c5fada0a932c5e9dea9a663320c72f436ca38e76a47895205eb2a5485796e08f54cd31475ecaf888ada648624c917a0bd57c57c2bd972a4c48d21a6598bb204789890c323c57d371372dc7d0bf95f54d6d364332ca8a395e0bb2a427cb51372dcd905b96ac082d581324e9574eb05b45ad7b14b266608428ad182699ce14732c2b46595d17e739d619e0e76a4f119534cbd0d497a6d8998739166e9521a615a758db18f3745340de599963744ccb698216634c6e857cd335429cb6933305990d5aba5eca58dd624e7057839c7d34d8914a152d497a44834cc314d4ccc909f8cab0e6755f28e2be52d5315b0bb08f34d5f30c6ac58d5f0d528ecb97b0ceabe1b157d9515f66436d891f4c08a3ada2be5baba4cc08f3c4b79a62f6638ae96d2bd6b36513)))
(br 192
(br 112
(br 116
(k 7 11 0x16f18b2deab8c3ab658c1d631c5a8d693ac3aa61860fa638d309d858c931cea9b5a5f4b516461c4ccbe8998d330cc3ab62665f5670b598e2de16f5ddd10eeb0ea996ac28618d316b31ca99d6c398e34c30d5b15eb78a9ace3464cc69d8758c34c63a9ad68da0a14dc6385a8c71a661d530a38b216a126638b19a63e8638b52842d4792e43421892ad6b2a66385dcc73ac2fe7593f36c54cd32755d)
(k 9 15 0x2a631c2d4b395b2c6f49ad275850c75346c40b31349d15b5f5111632d65f54d1b456c28cc3051986a98be95334c56cc70e5534951872de1ad25447ab62fa54ce50a99a6b389995b53431c7285f9b632c704c355d890bb93a2eed08a985a8bf86eb1618e9b93ab5830c9b8c7275a16255d2640fab18bea222223e8bea9a624951caab83e9110932ee4ec2ee9b91ec4aba29a35a132729855ac58d531111a75ac15eb5b12312a9aba5987584a98e39415329a2a98e2bc31ce516a4c94204a85f8c36249955c28e4c834c4fcd798e4dd895ad5d0c2aae58c6242ac73dc966cc3aba888c39ad2d63954d62c312d78a9831c956c42a6c4bb24457d15d18e312a9b0eb39721372a65a8a98b38a996a4c85a95e23c6d15315b0b518eab834d8754d1133ac28a105a8f227e35a578da528132b39ba06e86d265d96140ba639424e81b631c9d62ca984fc1576bcb923cb393a1af274c38af2658904904797254d110c71724e826d891c42cc23c598b9624992d41d44c82bc9b27450b3aae83c8be95334c1a64c95d31c18e888758d306931c8f2ce0c318ea69420c74455d2742c65749931214633c2a65748f3ac6393f4441863acc491eab8558d309331d672d49532462c3164a84f9771f55d0539ca2665ac9553407d5758b29ac48618c48b956c5dd475bc2ae5c9332de18632c1166189f172294eb0bf4cc254598b517269b0ea9828c9fab655c6b563058ca344455caf1531d156cabb3a6245dcb5a9a4fc9514d2d67289f89fb122ee51cb5b3aaea6e27e55c30ea9ade14236d5b13359c5dd5d0590d6b0e34c5789f96659c9530a1891724aaba15d624ab95329a7283954d2856b31cd9))
(k 9 16 0x15364c5f475ade2fac38c3869cb95aca98b5875aa6ae9662d654c31c264dd5f56707593f56c54c70454ce55f40e74dd9d13b62c72ad6ab87449bb42324172bba2215e44d6b5741110e93253b574be83dc4dceb5754715d5ac27e3dd6b1caa68394574eb6741d630d7d3a55b5ec54cab99330e2d651ca99662ba22255c6e553364cc85995d62431230e5cb5a3954d1572ba534c962d6d0284cb4ec33d6b18619e3a52f0e92ba5ac26eb59b273825ec39665f56d58c9b04f97b3a42e4758b92fd670e53a57d10f10f17d61cb923c5f4ab17d31c3a44bceb12a2f45ece54dc25e7583a4eb266bb8638d912a6196b5bc5f41b25aace5ad471af30e1373ac4dd7b51c15e0f75ec3dd892e5af03ada7189394b90b92f674a1e2da21e365891772c6d7b3221ec5a7617262c5ed375ad5d16b0c305c93272ac6a696e2225f42faada9a23a2b689ad659c162b58a69ce18b534be9860db4443954d5dd630c30c362433a35ec4b32bbaba0ae9d65acb7aee2c48ea8e21e3661b630d871b35f56318717259c6742ccc5b0e3a4b3afe16a5746258743c6c4c38e0b3a1874446c8bd6256f3ac5bd1d54cd3054c7899908f305630a395334d1d2642d6b18b5aba5c830d572a62a655d6f068c528da2a6cc98530c99854cc32d5631852f617b16ad6ac63956b1532d60db5dc2e5473ad5d3a4ef))
(br 196
(br 166
(k 7 10 0x7497b1c9325333857d2be2aebd86757b30ccf8bdb16afbd254899861c469c22a662cd92a56d031670aaeaf8d92540d952d6d1e10e95dcd88d961c61c9fabe18b63cadaf6d685b44c8eb276c388baf630e62d5716d0ab62ca98c5aae2fa32c23ce70d3196c78ad96ebba6672817e5ed3b61d67)
(br 174
(k 9 18 0xe762c61caba862cc6485998b18b0c589d31c33a5ed8b34d1105ab162dce7063a7e31645822d8b34c33ac5ace3165b9b2af8a989b89f9330ab34cb39934444cccf9ce0af5fc31d6f1ee67d9d0db55d8b5ac54c638fe6998715e4cd116bc659570a99a673834cdd8c96bcd90cb3161b24455315736d4b0a998e1ce3645b9a61b261abe16b2bd375dce114b0255af32599079a9643d8b19961c6b4cbade05a9b216a88ade2f43766c8b31871a613e11a59b32889572e432a888bd1772e432a88ade1ba3845e888b5624cab8ca8619c273b164e8664b91ab65416a888d934c2e4b7b0e64abe3329b861cb91ce1724dcd919507d5dcbd0bb8f755cce8cb1b2648324e2b2a5b49308b16d43cc998b445533ac55c3645e8cb2aeb78ab93706ab2a2f614e6ab161b6b7b3a18b55c8f1570d962cb957c1ce34c5ace116e0ba2d64a8ca96b16e3e89136418eb58e72a59d2cc19957d8b26ebb861c16672a1e18e2f45c9d61d65bdab2ae6d8166b795731d6b54d13030c648db0912fd57156322156d79ee2ee2ad0f62c0e543c7b9b613a36cbb15e15f36cbdb8a2cc59cc3926176888cf9c35ac16a579926a83ac61d0f5dc43c2f45a9d63255f54c3ac3a4bf064b0ecf855d8b6443ac64861c649d6b39570f32ce7b96b0bf5edaf18b32e2f6c38c5aee19274a1e0e543cd59871863cc16e729870c92cecc9d6af97221e1cebd85ecc396e2f6d08db17b324eb1875ac5acf74dd3b)
(k 9 15 0x738f089930e2a42de6498f6e5570c915218660a2237656c354ad89dabec78afaa61116ed4b0d5324d90dcade63c5bd8d3262dea593f30e5ac1aa73870a2263c9dabe5988885c8c2a1e2d672aae67ccc9932661c239caba7e1ca3626ad0f326a98998698e51ce2bd1752d8b0444c7ade152ababe6b463ce506aaae22e61d1152c1874454b31e4ed990c91955bcc7aa6a1861c9998f38461ca9aae1534cceb276b3861c999c2664898c3aeee485dce14cc44c8eade664222b791e23a4ece956c196b79ab326266adada31a61ccf832ce123ab797b5ac6647096f30e5ed670e123a5b430c898738d33843853b0bb1ce34d1d5ed5f117061db1184af1ee4e8c976c62dc70c367ca93846ac635873c21eed88ce9432a51d18f5b41972ce5b5871d2f08d9830ce14ec4ccc3aee1c2c596d2a43845496d6c5c10759725e88e96d04e9721822551d0f7385e10bb98b45c45d6d266d5b0a08f0b9152f08b3b1a36661db1384b69caab87091d2da16d39c474db0498b367c6751357c2aebbaa6c387098b0d316f3ad771e62a673a661823a461c57c889a611e61c8898e32c2a4e53841c2b695e2223165b5572e51752d7d)))
(k 8 13 0x2a41336a4a92ee316b182c65dcc593a54895324e10759572deca9a90c9075b922a46d972b182bd332de356ab9a927439c274c358c34c4cd632d4a93857d0d387584e8c915270b16e4aba35202956f2fa70a8662ca95b45ac70459aba5ad8b0c59a6af9c231625eb78c596f57ceb0aeaf661caba76382bb8ae8a1834ec3a7657d5d2e5631af15d2cd8505b4c72942769b95215f62c61d772c64a850ca9023c7595246b161333ac8516b276316b1977254b9534d90cba1e30c7983655d18b5bc2cebb812ac598757c13acbaeeae9721921875dd5d2de15f5756717b56d953ac0e91f4c31871d6346749720b91aa30c5aa8616aaf85a952ca8172cb95f4ec172afaa60b95fcce9975dd5d58c16f43c5f56316f56cae9864ec15330c14a61b2a61c2a642aba648a9859c5b2c630ea197214a64830ca992f2e4b3364eb5b599))))))
(br 166
(br 188
(br 112
(br 171
(k 9 14 0x14e6daee13a618b989d57c5ac8989318f0932bcb59866a8674d89c93821ce99aee0af5b45b4afb562dac38d59c32e6cf98618631c1ee6d8344a930c72aeed98704e1854b2e61a7619a0db335ab17731c31ce544d7d0db1460a12bcc08de9812ba4e9860c31b64e8c71ca898548eb22614e31468cbf09f36ca30d11521b627c9d1a361cc34ed370e50e506f4a9274634bb9ee1b32e4e56c58f0635b36bd87089b66366c48528eb9af5c4c48fb9d3392beaee177625872265fa76428daada1926cd7717735ede8afb1a31a5dd8763dab18f1e51895dcb6b56634c084598106d8c31464e9af63dbd18937a2ee345b31b33129d98161c3cabb8c6abe63cc4987795b33020931b633db36f4b69cad186348b03ad8f79581072b668985498115d31463cbfa26de8be9870a36bd3b1bd0d8a9651adacb9325acbe8db14a2742745c4a5324142b895d3143444598609d08b1f4c319e2da658bb8f713a639521321ee3948118f1b632485181294bf07b9922da528bbafa1cac784eca51cac486d98f1d15f4c0b2e1ca4e946ceaa60a736cc38334a905493a6398630e7b85085098614e30e54afa2fa6385399a3665f9d62be31c2be61b660a930d871ce1d639ca70619725f8cf22c15d23c688bf09d284574c530caf0c328d8b)
(br 189
(k 8 14 0xae98a2e6c7b7ab995219e699811ca89816e6c9a68e84bdb130eb68728c30a71662fc619733ac518f74ec47404eb4e97a26d98dab3e3061b2978c35b434cb98c32ca2be9796d60433c3d91d18159434cc35acc70c3061b5634cb9b663dc34c275bd1ca085142d998e898c886cd672d6d88da98f5a4265c95b42d663da767c30c7b8659b29d9aa19e0c3334638c79d639c9d15d1d69d86195d05b9d6d5b020c719e39d811d61cecf875a767285cd3b16e2ac1d69d986c38b285ccab1469d9ee9b8458d998f34c4e8e51711a28e839d9d2ba1ee132728af9a6688668e563d815841862fcd31ee2dc7380e531ccf6ccc384e88b30c6cc618e706c9112cac396e69abe197356758759162e661cd59810d59166c98e1467ba5e4ed8b)
(br 153
(k 8 12 0x10f65cbf8cd9971876cc54d8334ec08ad8274c3ab6c0b1e31e6059f1811976356b1af2fd532d25cc738c0ad617d0ab5a5530cb986b5a3e0af2accfb1e2d2c3b161d62a48117e69b1e31e72aa630654d4b2fe67c39d8717f31e61d815b42dc4dcaf1532fc5ad9d5a4af0b5ae6508c3b025586c9113025b98e2d62d215eb585acaf21d7d16934e1ca5746896b5f4b705f9ca31ec3aa66586398b1aa3165f463cbeb3a0be19666ae62d28f9812ac43c1928f956a99a609d1d65b87597e05097e7287293a5581ca528628d12dcab2bc2a42dc9d34ce703cb0e31c31caf15d27431d710af344194be89d17d1bc274c92d62e261cb708d2bca930d77)
(br 165
(k 8 14 0x812cc362cd82ac1964599ecdace5fc6ad9754c3065fcd599754cc71691832a66582a51f6c457861db144433e548eb15e738729e93a26c45fca31537259d5f466c31d1f069a221a68f8369a2578c7146c19b333c0b360caf1d634ce70cf3621cec3867b2e5fc15631d9747d5302e4a718e75864833cc708f1166c97269834c75987444284c708b36461ce72cd5f0c71b23565186c8b998e3ac364a320431c579731b23ac5cca329431c598d91d664a5ec58192294cf28c31cd31ce17230ed48cd36c2e45085a5652bc7395633a1962bcd335631a6accf9b15cc34ce75f4204559aa0deb3e1b633dab05595ed8875b0eb98e49b10a3345834dc0ab3bc679720b918a6d86d98e8886397314ace82acc719e50865c7f0c727c678a732c34ce70e515f61c699b2a9aee17354c698cb032dab54c9f0a939c2a665afe15234c21e558c7394cf19d57d13)
(k 9 16 0x274408459ca102688498d11865482e4e508b1ca4e86b4b994e40872872ad65f461b3e17361c558b598e0d230c73afa17ea99522ee18654cbb972049afa31ca90618fa5dc42972cf9a26984084093a0fa5c84f8698e529c34c729561ca5189d861aee4eaa61ca605610811cabe8738d998f4ec63d7718e1ab54cc78b95b436e724c3ada276d989d8e767c30c65dd5146bbafa54a1e023ca72765c90a1a63e8cd0a731412629cb939416e3c85c91618a0f25393b2049d09d2e627639d7d18e2ee25edb887b1e21e1263499d25ed58be849b66c38c954ca93ac1a43342ac6923422c5389d98a4e8c907d07d18a458409ca5c85f49d89d92f62ca718b22c17e9d845926a99520cd0ba548d509d952172518fa314d13dc1866055f1835dc6b465dbd2ee674d48afb02a98186a98db73d7305faee62cbf9811532ee5f47f58b57c1ce2e66dab6126af8bbace0fa5dd7d67cd3031d8b18a18e2dc62b02af8af1771dedb8c195b15f2fa2faad9376ac6ad975fc2a660cbe9813161b262abe15f18ac09de2ee6a49db121dea1b0e09d30c364c192630619b5cda936c57d6716139c5dc5ca761774eca18c3abe1422a44c9cebeb3e758c1836d7f0db61d531530b934c628e198eaf8625611565f465ca913a6d8eb1612fa69ae60db2fa65d7315b68ca319d34ec18888d91ce172c0aa619e1b22bd8313765cc35dc14e2fc33665c7d2e5731733145cca119d32cb28508c56051317304eb9ebb861b2e0fabe861832c6d89a7297209d1ce3245b86c85c9526d8bf73c2e54332ec38be9aa32e5dc4582e4a99b22fa57b0e28c2d2c38af274c54ed0f0a9b1618762d731730bf9cf36cc399754d810af2a65f577056ca313629c689b615627c5385dcdb13e5198a152153316bb9465f85cd8b2bc69c6a98b2dd3b3dd5d)))))
(br 117
(br 114
(k 7 11 0x19a17214226457d8131c3bccb24c2fd3b17d3022f6595a72e53b13b4dcc58c08bdabeb085c8ad95d4cc5f453ad22d2b09815dcb70ad1b22a66586597d5b432c364b717e529ce16e2d22faabb2231e7b856aca0812e55d0b92da234594ad264db)
(br 174
(k 8 14 0xc306047d276378779266582045b8bb18636c7d09f0db26424c24cd313e2ca604b709d18727c549b63e9721b6469d219754c9b89b95f5dc6a58b13b0db13e14327d3b2e41a58b0c3a86d493a09a18e2a4a10c3abe62c55cbdafe0ca4c90a8e865ca99a62ea13a69abe1a615f31c9d5ed810a98618d26049d674c90a917b0d4b0ee691d234ce8698699721892e55f0b9116172698cb0b92bc2bcbb234684af9420d336ca91610af4dcaf96e3e9b20cb2645082a4e713b37a4989911a2046a410e61aee3529d9923486a467d3b68430c4cafa1ce1895dcd90c4a1e9d8ef19d57c7b9b6132364b71f454c1bdbf3cc6db56186b9843cdb4ec13a9d9921b25b85cc9db2e276c4aee2aeaf97217e2ae778648db16e36473afe2e62dd5f0bf15e9da3a13a172d0861942142274b709d15f2dc57cdb264274c9604c5)
(br 84
(k 9 16 0x31e3242e66488eb1e508b696731e356afbfa2e6dc8738cb13a18666830cc3ada788c718f1b624c27c8109f12630db311d325530f49b2644b98f762d690693126e46a454d1d19ab48996342a64f8499ce18a6d8cd04f8c5274578a99960a523aa997361c54cf72642e454cc519a4586f4c52da36c638b91923357d0c3b4630ed5a76c495f1ab37a276a9b2e0315875c5531bf2be63d376cc30e2bd3709b9924e8b91e25f59f1bd19233418a788c72941e4b906294a4eaee17154cc89871535f463ada618af97d0e72ee5f4c7b7a192ea9910a7334334f762d570498a70a7364731ee176324638cd27c24c528db1a6738498a519265a9604f8f218955c63d872742fcd31692dc4dcaf5dc44c5c4c562c2bc2e463d53364314e7078b1e31ea98b49755fccf996b6a662ae15f0d95b4294b3a76d39721e62ae192509861b2978e762c63c30d8b0f35b4738ab96d4ec27c810c33240ee648e71b2529e2186192af8529ce2be5b93b4dd7b)
(k 9 13 0xf2284cd0a109b3249d05399a73422222ccd316b697208d5b4649e20b9214468a50a51692356d3641266188b0b91e218b22cd92342e4ba8c72843346c94a08b39c5285396936c6493a0df93ac0932628c930ca515a08d30ce954c30c6d8c94dc2b45298e1b25b4648528c9604f10ad26e3646489b91a284cd0348cb24c4ec2853317530c276bd83caea4594a36657c57ca531ec086c9b6324c50529b631c2a6a189d09d2663f8d332429439cd33c40adb72528f217530cc931414a9b9112fa324cd7046d0c70d90d94ecb70cd27c62cf30cd1b2314c58c786cb724456d5d45b4314294d95ec990cd2a6b484ecc50b91693143685b57b2d2468ba94a6c94e0a154c668b74cc2e45b84f8c51652dc5298e157314ba96936c2dc4f8509570a15ec8b2d2668b9862aae362b2992e09021de5b41e6bf8c3866aee53869b3ea58629336341420f126e3c9ce6283c89b986668639d22c21ce9b9b23257b0529b232462873a6e08b3ccc706298d6ccc496d16d65d5355d71))))
(br 137
(k 9 15 0xa10599a64c819e699520b5952879161524e85c4398f21562769b9525798a2c21374cc2954b2ae579a215d31445a6e548c339c6483e94b33caf054aae0579523e99e5d855c8113a2657330262855caf2a43062eab595e60427d5765c2ea5089d5ecc705593231e1712cce73026284e9922ba5c82ace72a4d33a45741a21324e8a939c429a633430c4c9762ea594c70314bb5d44e82ece92a463aae6d82a4116d7861afe2fd5731c126284b698e2a54b0ae971314c58b90d508b3a45c8cd192a582ae4098a2dcc718b2a4af3cc0fa25e5798e15261821e25c7913a2ba578878baada2da4584594a2bca9314e70bd91607913245ada1024e85c56d2ba579aa2da0855d44cc8b2a42a439c9dada6042a4a53145b4b594b04faae6295e68818a548ab07d2cc5798139c57cbd986699e20cf334af80cb334a965cc08ab89a26652c2a5576cde518173418f2ad6b165196bb95f19e1527389934c2a414b1d4ab972f288d13229655ca562414e678529cebd82cd4b09b19ebd8d30996241a43c4a519a274a967436c5ecab94a15654c6695214a688cf85d8c755c31d7b15f604995b4e5)
(br 142
(k 9 15 0xcd1735ac5ad690d160413a6485cd5b192d4aba2e6344658629ce2ba1aa458b49867486c47f0c56342caa98c9152b49a61a616922cf33343cc5b84b84094e264d51521721e654aa60c52e42e4d51ce5a4bb3644dcb08ef15d2c26995e18154cce9651810c495f6ac57d812caae97103e997364ce95274818ad98538a957cc484f8af65dab0d9604ce9653ccc761c30c1166c86c98613ac09d2316594c096b3cc1b2af8539e6af8c796b3bc67b7e0d51867496e33e354e705b9ce0c396e26d5f3658b0f3334d30d30cf3a4799461421a616e24ae22a4e7314648d11aa18e59467c6185bb16739d21d263d3b0c31322946785b9ce1326a8b9364bb5ec1e6c3874abe2d6778b985d8c530c18ab99ce142334579de0790a13644b8b598e335713ccd505c5873143a55f0619e619a6db2e30e32e33cc73bd530ef17339c3145f8cf22ca91ce09f2be7497631c3442a4e92bc2846689d0cd2a45acc715e779861de4eca313b36d37063b662ec2be5d879a76c387999a28d8b55c55c2763c862992294568538c52a41f44ed572d2204538a92e4db0c534c3bc69834cef22ccd06cd735a4c68b486d29c5cd7b1321922ae4cb820f2b881f4b91323155d354f7)
(br 157
(k 8 13 0x36c87a862fe1e218639cbb61c32ce55b417272829cdb33462811629cbb50c2e4e098a6a82bc5ca861aa629a27b8315731c3306c485c8f150c1362e4d519732c6482dcb93445a468827c27cb967cdb314f7062862972b985c9c360c35461a8618356c30c5caa61b62fa5c828c5c9b6628c95dd8943d5d0e50b932c32cd51e60e930c09f30c529e26c85b8bf14327c689ee14a5ace718f14a5fce52ec16e728d91ce35429ccd0325872d66c8e730d0f5ec3946d84dcdb28c39c63c62b9e0e75f5ab0d1952c398a3a47d1aa6c868837952788e08d12945cb120d13c56d0e71aa13a12ec39e2bd9860e536db30e518f14e31e519ee39c3143956d32c13a116c3b1261830cf11ca22c7b87b9462fe6bcdb65d530a31ee172152658bf09f3155d0cd31e3548b0db19a4081724f98a1ce09362cd92a44085f55d354af3cd57)
(k 9 17 0x1a61a635455ca90a92e45d42bd870cb4cc31c69af630e18e5f48b55cd13bc15e314ab10f54ce70b90b718e54ca915739cd90cb1ce054996abb565a4de8d30378e734c638c8ad218f5ed87171063db361cbb146abb7e1575f4af056cb5af6c798722c19639dad1872a4234d917b15761d712ea2e257a1e7881912a465a66699810d9a66c38698658b49a62d25ba660579a6a195f61c54d81394176728b29a632c32cd90678a7394658d936d4b0658d11a6b49ee2beab86590f0cb3dc29c5d89d0cf39436cf755c15e618399962ca698bb61c2aedcb0215e1e6ab9650a532c32cdb52cef15326644457902604b297b62c5ed71047cab9025c8c93541566a88b8d24baca5b9652dc8110e196604b29565c85dcb72a42dc5591a2a631ca50791655ec5495733ce50594b92ac548a53441a629c32d4b2ae729b633a15329cc39750e522d1f0a72a61e6459961925ed650b960432c79aae344f71770c331c6a8294c71aa658354af63c5ed653021862ee30d7d0f754c19630c79355570f32d61bd6458f1c11572bc5184696b16e65b72362b286db025c9de29617254ca918715eb88458b928cd95b4cd))))))
(br 180
(br 176
(k 9 15 0x6c98b3847491d0e12c5870469d65ecd898f1a423d870f211ec3b1660461d63364e10bdac6748384e92c4c304f97b3a46041c2c3a3e1a630e302d89c26c9865c8b591f08f8a330d8105798614e4590f2fa28cc30459862fab59663485b8af0b7186698f22a607d166c09861868f9724e87090f2be0afb023497b6c417d30ce10bb16eb183acc30eb5ccb1b0231a16ecea3ac3830e73a3a23a698af17215331c2bcf72c670ad662bd24a8698db0674e12ee5b457b0e2be15ea19533343d23356d2e42bec394333ad194e02e6b697211a13a5c9c23665dc8929d876c4226f286c92a3340893849d091112668708cd2c59d0e10ca153384952e56b394156728444e55b47785b83f87b96e34c778d50a336cb90658f72e410a5c9ca39cb158c2c45b84f8b73bc55833d430f72dc2c4d31432c6779725782444a8588b93bc2bc364e73142e4f158c34c73834c893bc5ecc55b4c30b18fe15612a739a62dd130ab15e1265ac7b81f46d34c47ca399a0da334b595e5882acc718618a5987b9464882bc0da55b0e63851ac63dc1862ac588da6992a0b316d2bd4b0e5146b1812a558da1242c4850851f4d30bf23e2bc599ee1a6186578399966691218b39424cf70f728ce72da60c11e519ee68cb595e3423dd7b0b59862cc51ac60e71562ee6195ec3816e738519864a82bcab2c4d31e41666385995e28c2daa187288547c2bcb313461c32c1251f10a6985fcd32c6518698a33dc7d2e4e13446a45ecd498a2ee5ccb917b44c31251ceb6042f6628b90b3b42c4a3a3125ac186df8b5a8660c62cce97d31233ac0aa6c3844d9b316b38cf9832fa1a6c0a8e1ab6a461ce7b022a651cd5b3a3626757b1ab625773855d)
(br 197
(br 182
(k 8 15 0xbd87585dcaf3342bce10f31c2558579ce999171a322e22e0e14ccab1a15f41f4f16741a45597b17b45c97855a660cd1c2beb0ed887b87398f5edb90cbb7e2aca9855963266d1861b62197322d98ce9b95f5870ef45de9066a66186788998856cc97873a2e2ea0e14ccd31ee55b82548d18dcaf619a3845b85f9561c273a661b65ec2bcab2766442ec2dc559a636cb945ce508bb3e1caaf85985595e186788db1ca34c3345c8ab3bc890d98d36acb198305bb1e99869b7ec88738cb99d1e919ada912644156668c36fd870cd05db7e61c6da767b83c4e70e744c6687ba76bd82fd7d366266ee9a51775dcd359de52cec397b6fc7b862b2e2fa2f6df8a9b66d5855b06d8836e68d7d784c48df8889564bc57cc1bd2d8b6a1331a6558d50a931c34c8568421434cc91121ce2bc7b8d333e06991ece8ab68c2bd331e5c104d0d31f4b9384d1)
(br 224
(k 8 13 0x2bc5d4314af2a55712f1ce5c4eb0bb1a6bd8618e71a615a72897aa6d18fa6981759d3947b83285190a314af38455c1c23e9ee9d86d8890ef2e434c2dcbb95e36c77b46668126518559a6698b315618a578699cea5873af67087097b4edbf3444741c2bb8af1f4474c098a06398a192428d5384384628579aa4886ab5215f386708758e1324385a90eaabe6fc9d9a96849d6744746285b97f385715740e952d1d2ae1cebd93b45c2e42e4eb0eb6a444d8105c4f3156578ef1d66682bc5ccc7857a3e55aee15763c5f4c7857b3abb98635617e69aa61d634c5782acaf274e738533)
(br 206
(k 9 15 0x5b83646d952186ea8f498a394ae8b73ac3943c4d118a89abeafb0e276cf98a649d661dd30c51d67b87b95e0c5192af8d30ab9d6e99862bec883dd3b5ec6846ed7d58c2dcaf8bf9a689b0209d2ba759650d10c9574f718722e2e2b58dcb1eb18b595d2ca89b521330c53ad7109b23e1864cceb1912bc3acd90c39d66d9523dc18a579de16e09b2742a43c95a0d24788945c2ec578d315615e5984595a1b644ad61622a43c94e728558f70b73bc23c779b66899a14e63cb1957059b1e1a6f49ee32eb88fe9e92a633e36c978bf0bbb46c88214bf54c5eceaae653b0e1120fa1d64e83e9561366395217d22cb186395e2a62be639a62ac7542d663bd25f455b0e1a615e2eec399f3ac37e2e6ea8d22a4c72749530c09d63caf0d330e2ee57829c579a6c795623e638bb831d7130d7f18f0a754cef0d52ee2fa63d531025fa6612a1623e8c797728c17e998a317711f63cd30bba9630e63c62a66334af2ac22c7b87b9460bf28c7b99a08f47caf8548812fcd354c559163944299e214af8c524c1cc478850952be499521564888f822d731a47d04888b2ac5190210a6498e0b115663891354d10931ee548d92543c85591218e2bc5590a18e0ab34c34cc72a47d0cf17e2ee2eedf96b2be638dfaa64083e9aa1023dc5dcaf1aa62873dbf32e0758d36c5bf57c6a5771ab37e36d8915f71461caf8af6849d574e10d883bd172d6409d52a413b2047092a3245ac67cab8c36c43bd1716b61ca91aaf48b18cf9ab2c68b96b5c51d)
(br 200
(k 8 15 0xee9b10c91b139435427470aba22e1a6b5870989574b9134172ae952352b88728d28559c2268269aa2ca669a2f286686685dcc39672acbd8bdae2fe9520a90c3274e1061c8d6fcb905acc32a4cd7a457c519131e211f2ac778d93343bc70972085384d5345b50c32ce1ded48364911bf604575a93ac3dc6ca762d64cc4e8b58c397b34cc3b7e4ecc30c316e99bd215e28c28c3d3447742ced8972172d4aba18657c302e196e1734cc5ad8725ed48b58b725e45868ace638c396b26617e30c5cc9996731caf05ccaf5acbb82bd3363cd31873dcab3843a4172f489d95f574e1474950779e9334334335b13942a5710cd0c78b758c6693b2e4d10d11920d272b02474ad)
(br 218
(k 9 14 0x1bf16e0c33ac778f72e454c39ca9b0e11f34cd59632ae18e3ad8713b364c315715361d333842d65c8afb460f73347096b384d18f76a4d0b0e59c61c7393b5ec2e67b8c396b14368c7b9c259c4ed7b2ac30e7091f2be708ab30e222bd9862be6cccb96b2faa9878830c9511e54ce10be9c234870956738d9b12f49522660f1684d48c961c3246913315f3ac778f73344cc4ec30d5f2a65dc478e761ce118723e2768b8c3873aee9995617b2441126497b1ee5c874cbd9d66c8b18c71b355c784f48f0afa17330da10892e6d8b0e0b75dc558e70ef23ea9a667092aea8758759de3dc366186b98e761c73cbfa66386b59c22221c2b98708f4a222d6b9b6666899b120c30af4ccb18c38d35ace11eecb8708e72eebdae22a62447893b0f11733bcb90f144c3bccd08b05dcab30c5995e28c2bcd58db58c2e4738bb8bba3e5582fd8754cd31871661266989d9467b822c851572be2bec39262ae2e6b5840a5e214af05798661c69a3e12a324254a9444c7384d1)
(k 8 13 0x172bb96b384364e98d99fd1332ac6cd872d6708c39ee54819734cc39c23341c2f28709e565cd99523eae21aa0a3214e113b1ee12f2e4668ab3bc2a4d31ee478d509331c28c6388f9a65c8a599f30e31cab3847d3443dcf28c905ddc573ccb8be96b0679a6558fa3cab88d593b2e650ccbb0e70aba156156cb89d34a1a2778e52ac6d8c91a62746c9121a6224b90a185acb93bd6318e2c66985c95d3ad650c9153276689ee2c65ac58cb58fa1ab30db105595e5dc5f85bafe99816ee79335dc2bd972feae82e4d91d539c54d8127625e5dd7361c2225785798f34c63d3330e1a61267baa60d27145cded31c50c3c83d0c708f34c7d2e434c63d6318f4cc4ecf717728c63afa689c24a87d5750eb71458c739a20d9b0ee282acc70af2540d2579460ab25479069334489a2708cb8b99331d63643acb9b0e70aba13b0a331e579a22e64ed5d16b0af345713dcc5))))))
(br 169
(k 9 15 0x61c32e3258131e31e9db82157634cb875b1e1d64edb56cc70436cd9b120d138262b1a1eec78335c1356cbaee0e14ec19634cf75dcb191713b61d670bb9131d6cb9873a4e097732e0fa65daf19747ce10eb0639af61c758fa778574b58d15dc3bc1d6d999a17731c5dcc31d6708548f74743dd3b61cc50e7a1e1a63bd8763c3dcdf91719761d676a41c2688362bb9a2cb8bbb7e2c6c38c78b5b6619733461cef18734c18a669861862ba61da93ac31ed88cbaba14e39c6fcc361c61c7b9a25ace15dc36e1d6c38c3a1e70a761ee61d1d0cd1d61ee4e9ab0b59ee6fc4e9c21ee7787b90f34c3bc7099761d815cd9d13b02a50f2ee34d873841bf61d9d34659c30d770b998660c30d776a4eb50c08f99d58ca90a95d41e23650f14631c75b5a34da301a670abed58ab95f68cc79830d31eecb8ab8ab9ca1c2698658933ddbf34455c3c4728d36ac346be98932eb1a2e0c962470447d975f4c18798658d3156708698cb2e42ac698699c2d98314d11b36b4e087095615234d9d30c32c4f9d6c7819abab1e11f384d30c31c26882ace1395774cd6d)
(br 120
(k 8 14 0xd98579a2186345631633ac2cec7aee0c32a4ae81f4a92d630cd68b38cf34563063cb31d2c88daae61a65756744cb90618da9b239427c61943344b90b93153b13321e3867593b0c5276b985ac4898a3863943e96212268868992ce8688729622b42ba4d8ae9a664b225f581069a6630c0d339c34cc39d6999172be5dcc1987366378be86924c1b4c9037e378face8c9382c79865480cf1623498a3545c88a28ed88c9075a6640b5a18f44cbe93b39444c37ec786988b68464986172b3855cb387b98a5f8b1afe192c385ecc51b961d8f4ec44c07d2a59d286618b39720c333ad58f77057d3456d)
(br 190
(k 9 15 0x6583ad672fe9d8e095d1ca18a2ba36c6a8e5187345434eda90e91a639434a4a99d1673146ad976a5130729671672e4345436a5630e50a914339468a7625e2e26aac61a250cb3aee1ca2663bc728f75dc5ddc70f719619668957276d98eb226e0819677aee0449a2bb9ca152758b38d1a86b1b52668d1861d9d4eccb81d6d1a76cf8cf9876a468c152ce8d1754785a9133705771772761a23a4eaac668d1f0d5b66e0869ae21b34ed876d4344c50639a2574e0b521c11aabb8d19862e2b58b1b0e3442665ad7731d9d5fc2bc728f706d5bf1bf6757734cb18705775740f73453b61d67384c08384890c799d204af0cd18a1ce588409c2d58709723dc30c9983c85dd8723c4ccc3b2e66861ccd0e11a4b90669de19661ceb18618661ce7314a90b905c85c9a63e855977112668c738406f1e4af1ee6a8698c30c30c358c2a4af05198e66b3a1a638457a86778ab8f70638af6ac7b9c2e0835434c6d2c42bc47952739a217218e2e5330db45c6a87a4b91e945c22ed89126682e4cd0815b159cdc9c133a589a21e9694a93956d)
(k 9 13 0x315331872d64cc6899a0ef334334af1b26186cd971560af65cc30c52ce3dc2acd334416e998d168c18a6888f61c3dc699735ace11ad1774cc8b82eca9382618618445771ab59c61d5719d5cce11b23dcd15b44cc3a56b1a636c7586596b17755ce144c55c579330b9b2e266bfb5228e30c68b3e1711f445d910d4a2e4cc3dc77b225c9a232261bca6348b99a22e39d33133384618709a2ceac62e645c45c30d5770463c56ad62e2d4ae22bcb1ac63dc57ad617f2e6b59022e261b3a1732ce645ad2e2c38d486c98aaea3a0e1286c38d58c8b06b1832297897b3a63cbb17ebd860cc6b5214e3459106db0e6c42bd6b674f74ec18e998bb13334c578f736218351cb997f0b99430af4eca761c63c648b71b661b5a1a639c51cab17f2dc4ec6db0e7289d8579ee18a898c305c95e31ce13456d1711c10ef2eeb8833a99aee364813344cc5c56b44c4ccab899ac633a0af71cb8ac6b58205330d351c29d6b16b30d773846b45ace103dd6b6b4709029d839c5599d7048b86d98661c61cbdbd2b683c8ef08b04993b13b5aca38da579c22ec18a9d8e13dcd16d4d5))))))
(br 196
(br 153
(k 9 14 0x16231ea98c90448c0b4e8b926192bb8bd9772dcd311f18a6586883bd87302698629ce1aa54cd90bb8c7b5a3cab8b0e5f4f102a4c539c34d531720499a65c9d20c23bc489aa16e54c2dcd53642fa43de90c91a2d695d19d11632487ae21a218a8788795219d43d712fac79e2b19863160af3556306a97d2aeb689b97d60431e548264af1b26a8698d92e56330c30267c9d2da1663942ccd916d2bcd526e1865c45ecd316d1ca55b167385c4c3b022babe8bf98f17d55d6d074b0e2fac7ac6a98294cb0e734c31c316739ca0de69861ca52bcab0a90a912a6989d18e2fa2c639ca918e3798604e9865784a9a61d26399209d5f423e698cb1b25c84e8a31ca2bcab0d931cc58674af4dcb75dce10ab8af30c1a665aee3945f42fa559a616e0ab22cd33541a6b19e211e2da59855b1672817eb1869ada394f10af4dca939d131810cb26ebb89b9b21635fc2fe6c8cb1372bd772e2b19771bf5b458cbb95213ac586049538262cb91774dd8f0ea92a31a5dca92babe9860f15b42dd7731e18a2da54afa0af3658b3cc394628274e50e096d2a4ae98abe8d086c8a963cbe9e20b70bb952be98a2ea6c86c95e9b9ce17730e1923957d23c12a6c85f58b2b65b58f2fc1b25286c99263c61ccb06299755cc5afa30ec0afe0c318e34cbe92618a34d8f0c532cef54ceb)
(br 139
(k 8 14 0xf10d15f4ba8c71b218ac08abb3e0af2642ecd10d318a738c90a30af604489d21ce1cea995216e354a99b206f57d2a45d056b1a5f43455708b364930c0afa5b4c93c4047926619b20932a4ae9e23023023f8d91e21d2549a633e28c2dcd90d95ece50b29a62ec594a32ae6d8518af2ca31636c62aae77972b181caae976097097344f11ca08f3c45f97616618a5d8db39c1b2618d52bd630628be93e6183c4c32fc1926195e3946585d9b6aba761a6126b18af2ae126c398e192b197b0c755c4e8678c728c2f655cc76042cc5b85c9462bc2dcc72e26c84dcd909331ca916304abf23085c9b232e31ca90cf35abd98134ce90d915e31e698b09261a6364db39d1d)
(br 174
(br 190
(k 8 12 0x3a41664c9c232e55c9d8b1a3e56cb92743aca927630c578249a230e67d8126474862cadb02352b1857a765c8e68eb2765482cc9d1726c456ccf828c9d18b2b65cb9ac08e08c5b9a549c23e8d88f1055b162aead8e4ac2c091f0cbb922bc789a94ec7c4b09573dc7256316161cd599730eddab6c08e6b6204d604708c24c8558cb8709cebb8789c958c382e48f14ec2ac6fcd1ab66a42ee6a59f65cb0b024e8186b19ce1ce9d9526282c6754a939c5dd571bd39a6a53b065dcd6ec7359f60495)
(k 9 15 0x4eda761c69d6726e1877546cac21672ad8b1670d3ac26f5832760e519eb3b162bec0b3a23a2f69d85849558c61da93022f6156c596310f3aa62c9db060ab62d8173460cb393b161364c58c5b026286c8c59d618362caf9c22be60d130afa6ec08314f10e14dd3b6746f09d85fd530f74dceb09b9d68e834c9db0233a54857cbb95334cd9384950604e91ee3cc7592a1d4b9075b520ce95234a7612ac086c8953841d654a3a0d31322697262862c8eaae3843cd1f0f71e23cc254eb0eb2a53b0379d627631cb198b38417f3aca96a59d0afb1626e19d62d5f7a581274c910f0474e72ec910619226c81b2c8ac621e1467ba762c675868aee604b917731c6ac8f98358c58ce70e744c8f848913674d517b0eb1e6b3a7623a6398170c57c9f8a30916c4638bb95f3ac39c6755f5ec674d962c2c63845ed1d226738f319d35609158c6c9c233a7591360c60d811875dd6118b3021a34fce717b44c43c75a7615ebba6e5b86c8d5870b061c260d67674558cf84fc5b9b270ae22ca244314649d632c5fc61c3ac915846a9b21a954c11e6cac2708644b29b22cac3856cd96ac61ccb2e56313f2c662c166728af9a6738cb15355d1319f1c9171364adafe62cab8bf99158c3220d947da969c66d371d5585871a759c59cb2856dcd30e584b3baac1a3a0d34742a4eb153063ba2ce8d51754dc3ad8b02e4eb35638587584d919d30e6591f18b55d771a71a934e585872c60eb61d8306ad8b6745cabe316d0b0219d59c35459cc3963645a72a60ab3dd8b10f15361d374ecdb))
(br 195
(k 9 16 0x3022ee6c8c085dcd9674e535a2eeb88a19520a96742e5810d950ceb0eb063889384648f15c418e234e12a42e4468a19d672ada2f633a54d574ec1b46c89505cb4e548b9a6e18ab89614742e49d91d192184d8811d3ac49325d50c71d56c4e10c50eb18e6485c9a615e34c639c2c085f869aa64ec23cf49d64dc639b2143744709a90ceace1c2755d16d4ce9a95f454cf158c0e959dd11370c954ce1078baa2aea9b3a3d2d4a763d28e83647098eb69521a92f6758b995b2ce708354d90e11aa2e4911e2b191d0369aa1d678878bc2b68b1953605ad069a3e5cc658f10db6045ccb095715760434c1aa2759d2cc65ac61261aa738ab16e36c46ada70858d531536046057d1c914369d6d16d0db0bb36563302b09d61262ce47ccb16e3641226a86aafa54cdb4ece5264364244db12f5ec196bd9570595b32eed89575b455caf1430e72cc2ee559a62ae49b3e3064dcabb021572f654854cb324563384176bd8488489767b86a8f14fc578b1845aa60c524cbb55d3b0ef1962ec2dcd31b21a62ecdb16139d1d3442ec54873aee1c268868a765d46ac1b2bdabe31e5d55b0c554dad1372ee54d7117b3aa31c5dd531775f44ec5cd772a44ec2bce134463cbb88b322b88788314d91e231d712fab6aae2fe1323a46c8d158424469c68afe6a8bf9e21a6062244549812c2758f10b708f2548f9b20e92867589115211e2a4d975418169ce928647c78b5a2f6244d12e412ecb98354c5843655332e19254cf116147d7158cc3)
(k 9 17 0xaf82a4e71964e862ce73021b2bb9a623a2be43d6d171171314314d90c516d33e62dcd6b462cb6952758d9af6ba85ec475732ee4e84a8d9ae6302755771c15b4af0d591615e87ae221ebaaae2e634c57cbb15f25c5cc2e6748e1755611d562ca98c0afa3aa2e6316ea9720c52757d15f1b3744be9e22be5f45b5e932ea99521d232431eb0895364c08a931616d302c78c93c4a9ae22be31e12e43cc0972d38578912f667d8b0d306d2ec4b8af3541e15b463d811b4f16b5630d92ca192302595c15d434cb292a5c43245b41922a49d18ae0b9217565c2eae0ae6152c8854adad98c59912545cce0845adab8aaed88385632ae1126983069f9c22c65dca99a62ec0da7095e18d58cab9b6c082a663916488779750e12bc67cbd9a60ef2e5630d336ca91570af31a31eab9522fe54d8108f1aa2ac9139c4dc58d5336455c14a45ac612f58d7d034d9d58c62b0205d98ab193f4ec58c57d7513b4fcc095733eb69e223e2ae58c2ac91099604e11770b7384be95e2fa898aba7672822d5716733e18a2dac596755c356beaee634734cb95624462ada2e65b4b3b522da59d9f0d35dd4b1572da5f5810a31ce32d7b3842caa595f049abe36d3f057baa12657c61916ab85789f9b2738364e75ed1d0a5996186ab8d315e36c5f4ab89339418b2bd570af52ce744c15e12a70aae39459cab9ee31a55c59d7b191594b6a7e9db6218e2ce57c8e8739c2698d92760cb17d1e26195e1722bcbb0f11ca5182e4639c245aae2ae7b8459a10f71612bc2c257b3e19e518739a67082ac31c4895e33e498679461ce699c2c5822ce71ca57d130cb0699c23957d1b21925f4af5dd4b0931ce1661564985b8e72bc62cd31467089795f16139c2dcb95b43c5130bb4ed3f6fcd1)))))
(br 176
(br 116
(k 9 15 0x17631c698385d534a365631c906a5a563d635c40c20f24c8d49b24ab1a3563d2b1b021b616e2ee61af61b2d483c4b90e52dc286488d90eb1b2b88d383eae2d285c9715ecc358c06d2bc58ceb18e619c20d31764a8bd9862f6b8a3a1633947a4e10eb1b261b02c38578d30244c367c2bca305bae26c88e8399912bd8d0d90d33943958d2e5631b31ca31ad2b021b21466191d5ed170bb08eaf6b89811ca15e30c16230c43cbd98ae48f15c46c830cb911d5c4bb0604b934ce558d6b18106045ade93158d2e20c51e44e891684c8a3a30e30e4f98b143644be87a4d0a3a44c644d3ac6c68f4899604b909105c92a33e4e89518e2bdcf715812fa07931427ec08d57258d0578f2146c5858caf31648b4230e62c2bd770af1a6c0b3a708be8c8a22222ce85f4c50c5715810e70e762da10b197238ac09b2bd82e6618bb8879ce5cce11732e5cf0b5ac631661ce4ae6a1870839cb99c26292218a26417231c51caf73ce160458cd96a55d)
(k 9 16 0xb18eb0851877543c8c73840d5474759de17719b15ec09730879a673b9e0c32bd433855d1432265b458cc384eb02095604c71aa3026595d384e5061ada1de8e89f8a30e517f2bc51b1a1a54fc6958704d634910a331a15ea182bce72455d0638c59ee2bd4b1ca2da9fb621ca2bc2bc698739ca28c97a7e2ee23d630b5a7e63b02709a2061ceb18f54c97b02b19d516d18114627e638c681f53f28c7933e698bf946362a589fb1a15334c6db0e429c20fe1c2518910e16056308509510a479de688c092f22661c2454b18d08fb66c09a558c47cc0ada728e785acc5059b3651cbb87098ae7b022e661c708c3ac63ad435742f6c08778f12c60ef5b5810a19debd9a213f302b68355a558c2ac2dc2dd6b2cd7b28672b7208898647c30d8117b0c3aa60a3384c358de92540b5a3eb694b2f61e55b58129c60461d6d09d0d358d1f2641468fa2e72860c889de302bd86582bce10af3ad813142c67083857b604698bd98a5991f11d1175cd43575c92e430eb88d305b4529a21b68b9ca2f6ae815e5ecc516b2dc699a218a11a11e2dca5694bd8629e2b885b8c5574c358c1ce36dc91ca0e727ed4b165dc395810db16e3921ce31da916e598cb07392a2fc578cb0951b6638b7754990c72f61662da9f834d7b604a711615e2dd630b6a7e0d78fae49a558d715ac0d362c11e57845946b18b1b024a9861bf21ece97b10f30e5ec3146d1af18767462b7ec085c8c698a1aa5b99d2eeb18a9836d9b60416ec0aee51ca1b5230e66ca99772d651d8b574e104fca716330c4fcf35c4cd0538bb26432ca51772da58cb70990b317e316538bb82e57b30ec59860e161d81255d50ce98b36208f58d8730d710c1ac616ebb888b026a55d3acd9))
(br 184
(br 116
(k 9 15 0x16339260458c450569d658c5ecc55d466c605bf181115570daaae58c23a58db511458da961c1522283642bc639752a445475170de8e144cbb8708de9e254d6335208ac0a6608b2ea34d130528e1644d4ac64746a5815ac5ec385633023226943648d2a68e85798b18b54c6381ce4698a1a66a8c744c54ceb0c3aa6c0a660a53642ad7b1461b24dcaf17b31d1716b2663ac578c597b34c4cdab0d367c3829984a9a66ad811812a6c381aa3c8d9152356cb8cbb0e8e8549c20af6758155c0f26a8509b211a31a26ca53c426ca92a6b1986f48bf9d10b5a2622e8e9632a417f55dd13c432e8e9631d562cd90cb8365876951d1735ec3c5631972f6c5bd2069a2e4cd7f2d62fed18b5861ac65dd737242a4758e10d29bd55c38533054a3abab460d32c47084998e2ae1c2998bdafad1b0218e8bb8216b0354c368c78ac6d28bd8b58bbaae16b3c56330dbd1632d62d6beb020d35ec12e618af0c334d6345c74444dbd2c699b3a18e34c54ceb22e58c38475b0e13f33e8e8d2b0258d6b0eb33e5ac604604e14cc35465d5358cc36a47d17718b17f31631cc0b52316c89c20db6a461cb196e8e8c596330212aec9910c77547d2845791f11f31cce95232447c5798a18a6a84dceb03e9524dc315531372351d1aa6cb52cb83acbb91323ade9810ce95270af61bd1bd2a42a58b2ee6a47d01898a8e9817055d)
(br 108
(k 8 15 0x52c9f8d51a61663546198b5ec4fccbafeae8aeb2209f8fa54b6a0d555c55d6b6742bc36d871866285cd5319d4dd8115315e34c356ceaba352645875dc4fccb836ca5b66c386a95319731d33054da915361c6a53f57454d3373c7657b62ce1061d8b38407d18f2ba5ac99b3a509c26aac610f54c09f8fa548b59333147a44bd87294c704098a30e8f953724314224315332cc234c3354e15b411a5786498603e94a14e54a3a30c18a8e9aa266bbb6a16e15d52d1d17b26666b162daa99e60a55ecc38ce854d0f5b56307d0c5ada5293634c62c8d10f0bdb7e08f2a652a1e1166c48d5b411652942629e230e17e99823c62ca761c2fd336cc5fd970c35b412a2ea32ec3b52e9865caeb52c59b502bd5730c9998a15e5759d4dc0fa2340de3e986548619422da0d2468408931f4c530218729c18b22c22d6d26661cc530ca53c4eb)
(k 9 15 0x638fa2da7389b8ab44c54cb18b1899b165b42daf298b61ceb08794a34c6d96d1d68998a2a64dc508639371632dca98db3451d0c39d60c3aa675aee1e6c59630eb2fa1d6c5ada15e5f41e688aa669830e75a226d8539ee18663ada5dcb186395e62c4dd8f0c3aa631cc5ae60c554cb19962a662cb19427799a0fa31e0debd887aae2c649862b0eb68ab9870678fa34457ac65285b56362c294316c7adabb8de8d308b08b344d896b21eb681f4c718a52a261b15b451c1bc58d3332c638739a661c7d07d294eb3c444c59c3ad8b23c17f574eb065a3ac38739135d465d6354c2945791331c4cc7783ad331675b5871b9222ba86da7e11eb199a13f474475871ce2668987793f30eb696311d19a6d8f734452cb5987051b16ae8bea660e7316a59631635ac62d5d23c2bad88aeb562bac38aeac630e99aa604aae6ae94b16b4fccea6e1a26946ac9982d69fa3eb6b0e2661a52543e8c5afa68a9617d2541f59d574c7385a916d1472d6698f301a2b698a788db0af1e6699861a65b4618f73344fc1ecc72a618e19a598d32a6c38578ab8c761c698a9ac6618a984294626e5f4af15334c085255b10d48da13f1a4952a42958131cd10668a330c5782bcb323e23e2d69fb1663825463863aa6c58a996669a660c0b526745789a1733da5f5a925462aba7085d4c50c52ead88699375ec3c5630e109560425462b52ae82a623dd308f31424c4b88f62cb6986c389b8f10e1302e08beada1815fd5311111e36673cb6afe63c31caf62d333acc9)))
(br 192
(br 116
(k 9 15 0x2742be5ec9d1c2e684ec45c9993ae690f07091d7343ac9d22cc50bd9131d64e8e167430e628bd8c796b3c4708af98e2d62d670a6e13e26670aa6e6899899899aea5f5572be1c217530c30cd368d5b7041a6ad8a9ac6ea8da2c654c15b5f5871b92e4991770af55c1a72e5a558cbd8ab869ac61a6518be95e709862ae0d32e4be8af58d171532ae0aa5c870b4e61ca98d1afab185cabe2ca56cb1af6618b1858d652e46457b2a6b581b217d34d912e457ac68b817270ad631eb197b1ce54d337a45ac58da91cf2be38469ac6c88b597b4dc322b1b161ab5ecb1b3af4831d8b18731e57cbd9862f631d17034ce15fcb1a66e689b8638da364991871a658c62d5f54dad254322b19130af9b616361cd318e4c834c2e4db58d173942841a62dc4f8329a136cb90db09f2ee54cafb165acc19772a6e698e708d49b634c6398b2a6644e117b2be16e27c6d8ab385cd09b04f9d65b85b8a9afa698ca64827c5ed3b3242dc60caf89f2ee54c5098e70b3a4e85b84dcd919e13f13f2dce131ca10c726465c26458cef0c75ec3ad5f73461c18b274db15331663b9a70830dcd1cd2ee708e6aa6594d306393234c65c31d8b09318e28e75b5270bca13213269854c67d7734c24cc7385c12e47d02649f1531372dd65111644b911d0d33acc90325372dcbe8be9a6316c8af60d31b61862ca6d8cf58c445912e4ef0cba6e2a6bf8b2b16186ce858cb905b9d6c59372fac8abe1d6356638cf0c717d34cc9054cab31c1c4508bf9a65b8379924e8458af8e48aa14214254c557346446131c2a61264e93f31da90bb94773caf1652fa34e57c932a6699727092a15f34e4985cad631abe827cb968423a2e4951632fa2bc54cb923af48720d323a4a813e5da765c843caf92a13abd9d62bcc91533167041a63cafa2f61224f97218e2e47586396e4ec9d2642bc1e47597216e2bc5f46f17d15ebb93a15661caf8af91655c5f4af31ce13155d)
(br 108
(k 9 18 0x13364457cb586993f352bfaba069b3a28462abab99c213f3856d05cd97574c88c88d7833d635cc30c9f96330e5ac998de5991f142c89c24a870ada2ba166b68b69c21c236c95394b90698951ca59461d5d2ae7081cab58254b357461cc307d34ce157c3956d050aba79812ad683155f2f6ae9d62c655c30d332d60f223c61ca3b52314352478cf2be3eaba18a2c60c757d5d2d64ab5a7083ac70bd2b681d69796e29422ce1394b962c6745fcc38d9b162ae61d733845ccc3b2e0c39ab574eb0c330eb1abe0afac62fe99b5a0c5ac6d69723456d54c3ac7086885baba1f5e50ae9a91912ba5983e9332e42bcc33844fd5f2546286293b0af02bcc3166aeb0e1ce36c51a7e708709ca2f65cc2bad597f3142fe28c9562c7285987d0c307d574c52e4eb7346b42bcc3aba26661c57d5d3ac0b73855d3959d4dc2f63441469d8244c31b91b5ad315cd0629a2ce8ce814a598da0a51b4c56e56d0b912232e6747d574f1)
(br 100
(k 8 16 0x1721535753b15d34c68868ada18b26630c4cd5334c4cca30c32662f657c5ad5713354de931c34c30c6986293ae08da31e69c628a9b9a2a64a84a89d6744cc4c86193318e264956a5ad08508f18a2a6638b33dc2942946d10a5780da47b1647c16e6390a10aa99a66887949d05088531d9d19d17211e2849d6a415323cc59462cc33a4798b06195f2749f94230e4fcb331c62c598af91e6992a17728cab85089d2bcc5574e10d33cc2ccce98b18a2f6055c8f10e219425ec95274e11a613a2be30e62d631e954cab92a628629751a6e09860186c8b1eb1858ca15dcb992a0ad1b462b822fa62d6d4cc2a6cb8cb8172c895326e4a966f2850b820c8abe4ab1612a38206192a509c24eb3a1322fa2e430c378bf0ab8deaf93a4a98aae9d60eb0da1d6628599a6d686996d13b14a629a2574f1)
(k 9 17 0x1531d631c54cb1afa1425f42cc9d1b40b32744d0856742a65ac61d7d31c698fa32e4a85fd8b16b54c54c33ed5b2e7057d3155d054ce134c33e698b19de1a658ce15f447425e9f8429a60851245f55361ce131c17d2d663937063afaa99c27b9a215358c4e9ca013a50845966ae8458d30b323e08f106639424e9864a9c20d68eb1642ba6d92a1a665c4dcbe9535cde93142a66b4950638e1b5e9b868d6b34262aba1af1975dd5d5f4e173434e8fada0eb1a61b66397d1f428eae8b22b42742e60fa709b65f44caba6296d7042cc574e11af0510ca1345f4a1385cd382166b6869cbeada57c698b59c28f9ca18b58ca983343bd8b1e93156d12a16d315cd6b4ea9c118b047b163163eac62d651c5b8db3342dc5ccef18758c2c66d95334cf716d0c334cf13442ac11e58ca993618e2a66da3e0429622946d8fe59ada1621b62ca559661652645591e69866847ac6284ef18b2da166bd84fcb331634d6b2b634e30ec5ac65b9cadc87580eb30d8722eb196b36c10f30da327e1a7316b1b0e05098e5cc51986754b19770d354d333842c67b88797f3ac2a651ceb1636844c9773bc3dc638dee79e52cc379d6126638c595e6293a18a4c8638578758af274c52843142bc698f20c331ca10c515e06f30ca1050aee54cc72742bc4ddcf18e2fea996618d18ecb8a994727454dcf62c950c589a1d616e639424293734e54ce78b58db5dd731cf32ec385f49b9d634c6399f56c5aca39535fc27e3dca31473ac5fc9f98e61d8b1f4e15741344a83f869c7f2a667c5dc214f726635eb19461af5ac5ac8531ce11f418e334998d7ac63e9de6885ac1c2cbaba0b331654d5d0b31c2689177344d0a115334c316b586396b284e10db13234ab59664a9ca1ee23c72869d6b16b54cc3a3e3156d6a4b9))))
(k 8 13 0x738e11861b22caae8d11af3522843650f30c095574254d930c274a972430d7d2e4152668e12eac6ac661da735a344b917d27455c998758e52844cd9d1333a4b398e1c230e61a6ebb86ad7b2c6344ae8172384c31a2b1830c364e12e42e4c39d6aeb4e0e11b6aba6e9d85c8d4afa3656d03099219a3842ba254eb0eb36c344ae895384c96c409d384613a45ac758d10ab1d6728e908b09d17e2d663a662d6234c33844cc3484cce919a3ac8d0d15dc619721d633455c1ed9b3843adb932439ab189d9632fe5cd3f2ea073bd2b597761c3ad676a4a909984698630e5395d3843445488d33430c58dad1332ae2d69f96509558de91a21432f64aaba046af6f49ad2ba0bf30c9561cb90b197b7a56d3658b)))))))
(br 176
(br 161
(k 9 19 0x254b515728c58c6683c946678619790c308b5ad9929617326467ac6186ab95e36c31a674ae8499a2bc85ad6f0d147c2ac5b89323c6c45b95e4c88f96509215619e4a89317b2deb296a2de5184a9992ba3442d56b2bcb934c1a2518bd045986ab85ad6f2ae0a3972559571995bd473065dc2dd8f28c5dd633442e6518ab1a2628b9855c9930cd52bc28cab85b95e2c65e4c333458c63c2bcc4ac61022f45aaf21631572ca4792a5c9a217a6785c999334bb05e97b344344124bd15e4c85785796a3c85ed8f068ade5d4b197b5cc2de5e8952eab2972699de061932578264af624264a33742742d4b90ae97257857af212e0b96646445acb5354678dd2bd6f2f606e95ec3a960b52ba5c8a595d2645bcc7ad62de5757916b5ecd33cc1862fa33caf061d1f15e5adc334c58c265870b95acbb0bb18d5ad6525428c5ec608af0d35ac30c4c976c68af860a2e30d75069ad6b2b322fa5ac12e2bc34cb198a2de58cb770c684c12d68f8c38c396b47cbb070d7d2bc5daaeae9d20c308f314668ee1a6428628dd18657862aba0db1a6bc9892f4eb)
(k 9 18 0xcf81c2cf9323a55d060499172ae9ee0d30b90d33a438e44cb331ecc94617234cb50cd8675a95cd995b4e10a31a633a3a4af3bc3a45e99f1652d55f5bc0cc98aae9323a4eb0c58e93bc3a5b31c95b4afaae0ab05594677859ada578be8b597d64c675d539e5dd9331e2eece82c5175d4b6b3222e13a2c45c96b64d8502cce164d5d1931de5e8b996d0599c257ade6985a82bc4e9de518cd55c157384384c55746756b09d16a2cdb315d5b4f70b318a13aae8bd15d15d314b53ad6905f4c69ce5945eb166741ce4e98a2fab1812abe8cc8be9d2c293a1721725a85e8c71aa1aa738639c232c69932e8832d2f0b50cb4bd892a636d6361c35458cb514628e65823c4eb32638b98c495f5f4b29a60c12246985e849b122c6cc9320e116a698af97d3556939c17a738cb093304638d3374176b48594d32e4db05c96628c2cc314af39c136c48a336c2ccd317515f3664798e74a2e17f2643341a6578c70c7664990950d30b29a64996a1a65184998e1665b4af2e4e10739636ccd0834c73b9213260afa1a66db1268839d832e23dc5a83a447d8336cd08d5ac63a235659867ac61ce60afac48356bf99f1a747d890e751cd31a719b316a397116960c55c8fb1223ed0ada19f0e747d7d19f60d7b5754b0b50b53dc759532c60b50af314a315d3dc758618c097531c7b85eac6a99de1de2f25eb6617a5bd5f3125ec19e36c7593633a738e90bd0c19b30eb176b1b12738574e92bc3327397d5ecc50c18ccb0e6256530a15ebe845caf30ece85a8eb39ce152c38477836d7d314af82ece719b6741a2d7b1e33aaf8574af93262b1202fceb39c6785e8688bd39cc36cc3bc334e13126d8618e117d624116778e10bd3adb32f6c782f5ab0cd5d55f5e41762bc5f4b898a17d2bce10e75ecc30a55e4312beaba57ce955d37))
(br 188
(k 8 13 0x1d63627b95718164c55c6db9e5f46d9ee186ab8629d62fa639de3261b6ab8ef2c61b67b86397f3ad9754c1926aceb18e1c56ac5f59f55d5f2f633ec483648fabe55c57d650f315e19e3cc6a8db47cb2afa15f34d9b054d6f2f68f95618b594af9532fab9875867d7d55c16eaf9533645782ec798db5f4c1a3e0eb54cd0ae6c3a8617650caf8e10d90e167d891a11895f4e702e5431a739c67c73b125db0e0b71aa5d8c95ec15e61cbe9862fa7984dcaf2fa28c684bb3a44dc5f49d0e126e578579aa7382ec9f17e6daae3123a4132628d793a13aaf9c2189274c90bf19761c5f42ccc957d530af17e2dc312578e097e708634bb95e0fe65d9f314bd8cc85fb56afa6e758bd98905c84db2e5e9b61b6658c497b2da6a86a8758bf3121d65d8cb1466486249f36cc506488d16a5f8b90bf2dc2e4db034b1217e4c98a354e13dd3b)
(br 180
(k 8 12 0x5c5892e26d86791f2ac5fc73afee385c8d598ac5afa0e12e2c5aa62e65fc314559c2684c4b3219921454cc50655f4c90c1b1638aa9869abe312cc862ce92fe332afafa08bb56beb3ec28ab5ccc918a2e62fe6db16bb9710d8b2ea99a10e0afebeb521c23ac5dcc49b6354355a15b42da3246c8eb2142da7b8eb055b62c2aa615e34cd8afa30a1b26a4c2b625b56f09d0ab2bc2bd990b59992dec299316f1655f57f16f644d33a40b33641664e8bd39cd316d2d42acb695e1967b8adaae6aa8e1ee2b61d6192748c51c2c2afa1d20db3dd992e457cab8f70db5b5530738db2ec156c4828cbf384f762c17e458b516d2bc57cbb15f5ec3846297b18b5b4f73553b)
(br 184
(k 8 14 0x39c62c1d2c5b52664c496d2ac23ec597d31c6a4d50c59826c4d48365d111f5b5890639523a4beb822dabf9b60e91b2c885ccab0b6982c8b320e111f2e6549890a33a4ab1b2c585b95f1815ac6d82dcf32d636c284c49c26c98e05bb82384d93120b9b2a1e6609b22d65aada16e1b2629913a4d54fc5b5570609b26a41666c8e97045fd7d54c2f6738e116e1c26d85cc619521b2b98c32fa36c5b9523e85785790217d22ca9314c08c13a41a352cab9b6c48748b99c10549d2779892f619354d978541b2e38748c15943046cae6fe8364db2d6f2b520c73a4384d964537)
(br 196
(k 9 16 0xaf85dad644c5f44a96b0469d2608cd9a30c15ad8530cc99d537a8f9656a58b32e595cd5f45dc31567316316e6b4218a2ca4a9925b462c5dc55cdb7342c655dcd5f458cab8c58cf8e75f5ab614684ab8c95b42c6af874b060d35f4e718336d1f724ab9e63a42d4ab9ce0e933d650e71d20de79b423160b539cb2879aaebe9261d26497d55c658ab9b239c2c662c9b5948f8abada6d9821a72ca12647ccf9cec58b2ace60c5f5772ad4b06dafa3ccb38aba6e5b5870d19861a747c39c6ad5723ebe87458367d4b56c3ac57cb78cf16b2bcd58af96f2c65acb936418abe8af0af9762f6146dd9a63043044e9922be33d633a43547996f3651f0c918b382beaae0c16bcbe8950b5bca3042ce5bda9254b9069ade0f35bcaf326316bd8698b59d260956b2a861b218e1a6364b92dc326e38d39363368996336c15e2ccd90c130e0f762ccfa3e604b29b61b22ca47cc08c59b26d9260c71b23789b325830498b19b609b36cd0b16c193739c192356c59261e659431d811ce5babe33e47cb28614c399147cab9aa37e35e17673a3e6046855762c63462cc70db36447cf30a7156e3ade185314b18b19d2326c58c99669bad69f8254a91a21321465498a1ee608708a31ce5a8077152be98a738c59d21522ae2fa519826d8ab98b3841b67b8bb9d617d28ce9324614c5b324e87397b0b70e936c64a7e3841525f8c59b61c2be9ee55860c798a31766d8c58599d21d161d992c66c89f9632ae7082fcab17d1632aec3855c6f6bcdb3dcb90bf0cbafa5785a8b595e2dd3f0e90db39d6317d16e1b26d92e1661b62c6b597d39cbb17d18a2dcb19ee1ee649aa2c613e5d8a30b597d55c32eaf99f58ce7057aae708af8af17d2fc57cb709516357c5f8af3245ecb33ac55c61cbf17767cdb0709632fc18a649d636cf74dd3b)
(k 8 12 0x18262b8257c32470875862af633e7095f3a49d05193a1b67bb161ee0db3dcc9064af6749561c247c1c2be8c957d530cf9a62bc518f70e1064b164c87585b9a6304e90eb6649d0c90c967c62d7b0709927b95617d34c66cf71773ad5351c192cf99518328c2d6d39830f3306af98e0c95cce28c19ab684cd8d1a8e5ac31d5f62d3f0be9a218a5ec274baabe3dcc90428f727ed88428e28e2afa4cb52708758e10ab62cbf9977341d639cc561419275bb24c9750e73059909fabe2fe2eaaf9d607d4fcc28c5199714e11630bb3057b36409d31ce102bce16a416ed495f324950578c72744c83849d182be85799262863463bd218a6c9a109d17b684c10eb13a2f662875abe6486285793a18724cc7385cd3a537))))))))))))))
(vacT 138)))))
(vacT 131))
(vacT 130)))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro c hl hr h0 e129 e130 e131 e141 e144 e156 e138 hne hav
  exact useF (by decide) closedS (by simp [e129, e130, e131, e141, e144, e156, e138]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
