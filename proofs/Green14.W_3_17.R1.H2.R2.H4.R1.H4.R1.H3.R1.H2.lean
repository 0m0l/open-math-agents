import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H3.R1.H2`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H3_R1_H2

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
theorem closedS : ClosedP 3 [(129, false), (157, true)] (rootT 3) :=
(pb 1
(vacF 129)
(pb 2
(brp 157
(up (br 117
(br 97
(br 96
(k 8 14 0x1812d214eab95b0d95142a64989a8b0a72ad8bb18112a2a4274b329c0de4a8b32dd5f0acac223ac7827ac0856d612ca8e959254c908e92a15d254d957c16641845abe6691e10e30210eb4a7a2f29a843a8a2f227a4e84aa8a2e4a713d0951691669e9923348f43c28a3253717b1611dcb983a56160c359060ee45864826eab9925d8c095d56c10664b064782948f15b2746f1592ba1ac2ba64ab6438a294e10e659de0da33457d5d26a63d992ba6040cac78de61c23c9aa1e2725e4b291d57d5315927a0a19debe8bcabeae89e9252a6b493a31e3747797f1cc4949d5cc67c67dc30d5afa24c9d20c2cc7497957c63cb38bcabe4789c93d43d610ad27a27456c49aba166274ae84493d234b69b25c8274c91810e95653d2720b0ab6418adae6929e232e2e62e6d1afe2f2c7854cc38cbae6c7b8617f5cd9b1c32e624c8316d18f5a4b09731615e50f5149f)
(br 78
(k 9 16 0x6049e854cadb02192788c693d3656106bc2851d624c0854a4abe81bdaf1812f25f8c0abea984f9c335e34a0d6d788eafa5f8c09c317d2fcef5855d16715d5854103882a5573857904c9c2ce8bcb021c2b08bfb5231e5fcd95146049a93d28230231a6055959c1deb997931256c364bc877b02bb82a5790c91bac4812a64a4aacafaae85ecbeaba5655717d12a56d6918d15960418c60c5dd7923c644d48674ef222bc84fb12cb877b02ae94119d18d09560cada4ab4aa619d1baac8d49b21c2675691792b5456f45fc2f4a09355e409e9b2d689292ac6870cd6b1a78ac215919d57d350d1a6a2f2ce98d0c91b25659518d4956115b2b259d3d6043069e8a98c692a928635250b76b41264a9831929e83649322263cbd585690d90e113216e5689bb3a15a9aaf22f2181675735646fcadad235656c4986ea6ab0a8ae7821c499de16909332eae9de14254b3a18a32415724c970873bc5314e658ce85990f2be0a67789f574e1088aba2b2112b0a6a088b0260d6157467492ad22681de2fd25574a10b395f1835a48f13e2c25a46f24cc92545642a632eacb3a92829ac26680b0b3e64aba9a808f5a4ad183584c94f419f23cab85faba648b49612b266a4aad89a8aea82768224b085649f11e3bc7919d2845499a1422ba356a091216656423cb9112b08478a11de27cad08313e14e23d0f264e151455c5cd5910f57427c324b09592d2478b0824c5d62464a7a4a8b089f0bb91e1735e45f93e1bd2556c11e31e4fac22fd453659915b05f59d56cc19435a454cc496719d2faada6a18554cb4a822f217e5fd670bf56d451990990bf0d7a8a474715e5c509b9262dc4dcc9064a6e9a89aaa60bf2849a8dd5f5890ed0bba7a9b8c4870b325e44dcc94d43845a8dd5159d087bda21e5a8cc97d67d1157587)
(k 9 19 0x2860b98692f22b88f65d45023d572e6cba6e05eb2eac9e209f65c5faa606928a4f92609f17e7888f1735f4a993756c2b6c09390af96a30a6c82558d0cd4e4c091eb082be9ab022f221e57d7d0dd605390c2a725f4b69651794d58d0d95055303b5395e4a096115f2b6c089e9b25c82c29c96d27ad694126a27ac08a93c42f2668335792da2b6c09521b24a8498cd1b2505ad09f1c29aa8a21e2f663cb38878b398f27d530bf21eb089c9e22a64785049c8c095d19a47aa63c55f1ac54c930a28c0aa6cd99f1610bcb1a5953957d5b22dab05dd895741a36255d4f4b2823cc4aba192624c0a7abe859c325691a7574a1a7a5c86049aab6788675813120e14544d55d08aa6a64af25a4b2aa635660caf82ed37574bf85cacaa085a4bcb7e1536fdaf16909559d8f0bcaba5946fd6943c27c539a32e6bfa8ac389a83a5455e4b69692ca2ba8e8172c49b29e82ecd90d960d4109328a0a9514478a2b2e0ef65c573343343c46b4cd2fc1425f91e272af8b98f119a77ab6286046952ae8ae8ed4e4b9048aba3356115b1da2ccc7aa60b743c37856856af2778bc84c8d6284bf1972b647a8a709160a52220a12b692844a8aac9612ba306ac8aca8ac897d1455ccaf85f95f56d39334284ed0910b14e45f44dc4e48f564a11326282fc8b15f13e4b9723a4224478479591124f85151508f3348b09f28c1cc60c8f15d4dc913842345147d1870fa30e5283ea8a598acab66c8ce27202cc8d6342e57d17916647a7212a675613842b2b696527a6483252527a45569049a7a564b084b8ef13e13e5e55b32cf108d1da1da2b4b911d3a54513d1922b261cb3092ab24a8468529662554536449456427d532be1793c55b4e427d610ef4dc2c22fa9c892ab257d9d1393b4c3892ab6478bc9591b921e3bd3905295927d610b71da5648f514cd1e599)))
(br 101
(br 89
(k 7 13 0xa097317315308b2a6df95d15361c7f17610e13ca757c5cc54d2528228254c5cca0ab25142a6ccaba4e829db322c5742f25385da4ab99821992be3f8cbae6418182538b559429d5f2ba37ea98b761cff19309314529cb70c687820ce7ae643caf83c8a71413fcbf8fe31e65c53a8a19d7314543c2a6a08a98a75744cabecc83f85d93229cc1141132282af8cbaba32e29d5361c9f)
(br 98
(k 7 12 0x634ac95b3c40935cd5f2e42f2116a0abe28c4bac227261c43aa609d12e2e62947321c664b4aa65849709755c25d5b0cf9532b2bc827553494a0ae60972e64eaba499de15d15d6657315d30424c54cad8b48c6aa64eae61732755d0873052519957c56c9a840aca0fe29c49abac38365992ba61c1fca9504ff03c4be8b2ac29c9262c2ae8499615050f)
(br 80
(k 8 14 0x13d0ed5645643463cd5d494312be9812ba9e9412746646354119930e2fc5cd41574574574cd0cd235995e41eee1b1a16eb2a7208d63469d5d1da199575410bf495590bca7256c3469c84f9e6ae8b295d17e92afa4f4b904fae65ec0a95ccb710e27d5b09355cb3821c731460bf17943c811de27c1cce55cd6508789f5cc77abaa285ed59179145197665595cc19d5157359c5055f0665390b55159b09d09f66483165179665730c0a7a5cca2b0ead9fe1873fcaf811cff13e0b38c66044590e5f89c95d30eaf8fe08730e7f8a093957c57c9709d12e5ccef1590ccaf29c9452825746093e4984b8bb97e7b85cd790a289f30eb9b1e2ee5f8ae8b298d4e55f29d53)
(br 62
(k 8 14 0x2ae1672e69caa618159d450a2b2a4956915b24a29d611731732fe5b54516517359d695042beb38a29610e49391a7362cc8fe58465d456bd7357432e1e6b3a8a57cad8ad96554d8716d3020c93fc9f16aadad2272b2878a820ff56c665415842d2624f10b5585570649fe192cc8c39732c24eaba14a2d454854b026642a44fad22ba4c84c96961c5954151412e7783fdaf21c4f8c3abe32ec7aa6ce8a28ff2ce57427ca30ab9261ccb092e1fe4d4a29652bac38ad9930a2b26326ab926878d184e59f2c2c98bb97b2cea28bdaba12621c4faae418b38d7ac213eae9573cc5744e4f31695045851d57c69d0f1de5c8ae90f5847f87face11d585692ca19d5755f04f95d1995859f21e33e7f8c0abead824cb10d396e8785dd0f27c3bc5bb9e21ed7877b1e0d9664c38b2b2e7fa8ab9821c6bc2744bb3649868c935ccef09727c39eb99fe0e511d664930c0a72ad8c094eaf81dc7fb7e6bd8754d79)
(k 9 16 0x665391fd9f0e521c8e8cc8235935147882d48d5844ea1e16156cab8cf97f2ae172af8bf95f585a325c346ad89aabec3825c9f1fe31e69c274a088b27d0f0a713e5f9460cfab6d1828ad3ab6c98386cf97764d610a2b26bd864cef17e0ae4faae1fe5855f20c1fcbb89709d5fcab84f94561c2c2df8cc96129d5f3cc3fca0833478ab69c8ccad2332b288a8f15641ca26a6085cb0ed38cb8afb8a26a24a74cff69cceb32ae86b5250c79ad5058d0cd4745dd5d58443c3fc57477972d78ccb9e5dc3ded39cf049ba62947bb5ece8e6b0e0ed594acb2e1c943cf515963d455cc0d19264b8873bc14ecb9fe386332cd93e1ca346cc8971261fc6649f0c11ca43abe04f9fe1fcaf8977243bb0e10e15f2ee318fe22c56d871bf2be61ca71ee5faa611a13e2a427c813340a93848b08b3b456c8b2824f8409da3c95a32433423422ced08b3343b4ad4e43b44584595aa296228a1da22d5314555c272a9abe116b094a0a91b223a294c94942a5451da2a6176b995f50467d735846355909f514a98b995357c24acf9fe2fdcf274272504ff1a31feae8929413c422ccb95a588a913a294ae8b997f3b45aa8a1732744f8ff17ea9b7a09d17a43857cad0439025e8b524c2a69a93928217ea294a728ad857c9313e1527faba2ba1fe3c4a993e928dfa8209f56c27d975158715b173584a29533dc470af8c39fe5d8f70bf1fe3323fc3fc4fa8a1feaeb2e3dc8318f0fe1e76655f0c11252ba3b474d41664c39fe49831a4598712e302664e190eaf85dcf72b65f83b85e90e22c5f849b0e7f8495870fe24c30e49a8215766c6cd8722c9f54c24c24c8330e17322c65d8727c7b95f3cd67)))))
(br 95
(br 81
(k 8 15 0x2f2c188b66451473cbbaa626e5157b3dc60d3f011ad1af62c2bb9871fc0b2b0e648fea9854cbe86761c15d54cc92746093f60c1cf2746fd995dc09554ce799239e70b0e2c29f8d3afead8ac8ac86bd7b574c3b46306ad8a293f0c0aba14aa2b5eb982a4574813845e8ae992bb8df8a50c1aba61cc954cf713f29c6f0b9ac21795cc254a151468c468b9afe19551587116ad8c094e0c1585831731422fe5395b3069f96e09a97961d530c5142538594bcaa61656bc6bd8719954d832fe1c24d5731ac334649767f8a9837854d8705e59b062a67b85dccfa4a22d5b1831665d84948f0891322ba4793a2cc61ce108f0beab62ed253259d18709d0d20de6085055361d8309d0e122c13aae93213a5aab61325d9d22a63343043fca99592c2358494ce9615749d60c5dcbd89aa299f0d2324608a29b22f6c39ee1a569cbf85a89967c2bad2b0e33e4584eb7ead835aae0b916a6689909d324bb5e49f)
(br 89
(k 7 11 0x9d182b284e93e0debe86289d5855d09f0dea983fd5d2a64c9410730b1192a28f113a9f87294a378c386686f30e928c619a1bc8b0e98de22cb71fc61c728851bc214e51323044e8c6494c11ca2743069e9b24e8de0b7334709160ff22c61ca29b228a60932d6872827c9d13728a5b9b2c08585ab306356a2a7e3583246316216a4386c82c22299a3652527c2747f887264bb)
(k 9 16 0x8e88f0cec38d79ca12a23c9d04e93e19a438c38cd1793848b0ed09d2f2c384e982c18d61a30cd59c59587326df89a864ba6192c3aee3f8c9876abe0c95a449579070b7e9a94512559587187132495771bf30e6556756c28a50427dbf61c2f24c94159cf70b5061dbf1820de7b9b211d2d46e92556c9f12516a2fa0da508ad1527faf2458244adb0e3dc9f3840ad3857917961c384a118a5385e462b5a30e479810c61eced0e503b4b95e4e129461c56c9d06ad815dc56c9289f61d5d1873dc2babc9813b4c90a08a714e7293d2049d2826c86e9525b8b114a0ac92a2749e9fe54c305612d4d90349b2a085fc4797930e6c8de2f22746e94e4f83644e96e2c4c506f16e0f63383b47b3942145a86727c5745e5532c2538ac9532fa2ba365613dc34eaea7e7089a81424f8950255af2748f27e37aba13e13e254c115d16e2c24f86288e8a92a65dc5d91eb493a2d25753f494c960c13928a274ed1835041daad91618210e3144f8a5674a737419c3b45b9ca1caad85155b4fc27e34ee98de3f814272b022945153f29c14227c6f15d2dc4fca73dc28a4f84f8d296ead84f94e459c216e0b527c2846f15b1ee3945096e13a4a89a06089d56c494f727d810a12f2538c38bc9825d9b22ba4fc6085b89f27415b274608f727eae8de3b4c95cc731a53ce21c33e538386d397756cd78d6bc84f827dad159192c083794abc9ee0de264384b53a421c6bc6b1d21ca7f9761cf3dd670ce83b4e5182bcab21d237e13a325770cfaf23a49f5843a57d06b176d38ff57433eae91e0e531a2f23fd5d69c23d9f15d16a74ab60ac8e1ac24f8ff0a093e3fd996fd6716734e3c53f60c56c5dc116ad8b98f71993466fc45ab6d38585455dcabaf215b11ecf957674504458b51827493e11e0cd2ae4e8e51ac8764c83)))
(br 93
(k 9 15 0x5a95d0ed0a766429ce51020ff27c5baba1735e42dd5d16ab081665395d0b32049f16eb4a8a17216ea28ed5640b92cd612f20b3059972b993e2dd5d0d1abaac8408599fe30e2b2b993e2dd694942cc29458a8a1625c8b70ae9451f45a8a294329c9f0b113e478a284189713ec18a32be7fa7266827d3523a13a26e17d6249d4744f5770be91e605a34745f5772645dc4f84789f0ef6249d4d41de3149d27a13e3bd1d5855d0bead258461c4eb0210a1eeb097757408f4dc9faba0f2b0824c62aba5a49d474604ab83d85c93eae83dd5d585352d4768ab9591611662e65f42d4bdb12d185cc9f5dc23c6656127e10a584ff60d5d1773460b5594ff18915d5dcb913f0bb9892744fb32305615a52532427e5a93d13f57423c5cc9f4941026284091e14a59a8207d1431ec811432dc27c8f29c27c25c4fafe1612ce61c9f12e23d8f09713f13eb996ea2827aa08fe29c4f40fe50ca733429ca513d1451995b47912e5747d09e8aa4fcb096a4f85a84f94e4697207f2be2dc5384991ed182dcaf8feb9a6e15f0a3515a31891469e84b8a715d61d830a75cc574584af96d1792bab992609f5cca3504ff36443c5153f09d30e30e15261d451cc9f1610b09892750f2be4fd5d09d26e7682f44fad26344fd5d0c6ae6a2937504dd)
(br 83
(k 9 14 0x768b90b08ce859b0a4ea82b481ec5c89a9324e84749d5a4584bc96aae854d812d2565150ed18d5843b57d199049b7a07b3b58d1e55315f27e584b5091575393143fc394604a954cb0857cff4e4508a295d13715d15d4e4ff2c22741feaea8ace865d5d30ea198215d3024c96915d584574c10878e69c8b09394fcc537431ea98b987fb062ba665612ae04faf2aeaa60c1664bcaca19d27caeab216e13eb085cc9f3fc5e9535a52505f5795745e42dc1e4a56656147465c8798f07b57c4f8c784389f55c1064fb06336bb82eed599954d5f23c2ba10688888a861825993e3b427cb109f8a65b97232e31e28c598c7aa64b8b29062a6af97f3fd390b990f1ec61cb99fe2724f865c9f14ace8878bc82c2bcb32b9b1e25c63d8750c2c43d88716e4fca30870c13364f8c7af631ebb8878528573bd7319d4fc7f9062e62c4c388713f0ba23c9f17326e5b8bc961294575592cd45334584585371835746ccc399351443c6158754d3d26e2e42fe5ba8a12627c5baba33427cae98210292959199504b91812d2a095d27acc93a0c0abaaf9594dc2cabf93f514b315d14a2da5147d09f27457cb70c39662dccd09f2ba6091ee08a99652ee09f5845145848f63c5050f1454fcb317b2ae574bb89b9452a63fd73285d30102cc82cd734fd615048e82eeb08a9ada478ac9615fc2e6b0a7e9286153f13f5753931423c4f825d832f67f87f83fd9563d731532c263c5ba1e2a65158750c4944e457d571a35dccbab26043dd690e54e4ccb1ea98668c293a2f413ec68cd6642dc1fcbd394aeac212554c43c54d5f2caa0b0e15f574ac816e2956117f5658d505370afb1a4e4b29612b2574ff0bd15d2c254d253042dabf8bfac215d27c5499a305455e4d9)
(br 89
(k 9 14 0x4dc50454c9361c2d55f04e9fe30e9f8ee2ba2822e6ae915272498fe141274565152ba5b82755f2c25641835056122ab4836a7213f574b095f15d24cb51bcc511524a2d42a69284dd5f08f3fd5d30445460d692da59465c27c4d48f3055d15d4f5870b49873125cc595614953f32424c54c2b863d6718f54c2646cd4157c9323c282c38a2afe5ec479971612bac1824c5b4ae99247aa63781bce10b90fa0faa997a0de6485fcb995f13f2f4931b32ee1ab6cc6ac9f97abf9731bd410acafe1595fc9316d31a5753f4947f14115d66437afe57c9fac2a08fe15c0feb093f2be23c931592be5753702754123abf93f5141bc47b065b8a28565732a6928609452d46649f9455045cd5d0790c1a824e8c143c2e69f9b33322645a8a9aba153574c157c54c6cc3665eaa6a096d2ca1252e55d0c1132a2b0e4f9b20b75149f89c88f27e2f6cb86bcff0fe1febdaf20973fd532e60a9aba9cabe0bd9febcb0e458bd97326e2e62f60f2b9a7eb086fd872ceb296d2d25ccff11ea984dc1e5731fd5904baa62dc5cc1c2aeb0e4f87fab2182b0b069285853f14561c3585145146b61c9f2d4cd)
(k 8 15 0x1ca878509fe4fc3a4574dd0b936413ea28a2a3a50ab627e7b809d3255b2e42cac38c39b27f83798215d3746bd3d5858313f21e13a3648a9692b2306a085aa7e2c29c902628e60bf8deac80cd6b49d43d5d0a2b0e1731bd7f13d2fe4fab61772ba8788b14561c7f0b086ca8aada7e063d615cd3f3dca313f0c78d9514314d78a2aca59d3f3dc3dc3dc9f5645cc0d6b9b5e3fd5d2be2be58411eb39ee0a957457539282182b094516713f574574a08a0a6eaf89b8970bd57c4fac26c811ea2ace272af8afac2668d6d59e635e15d6bd830ff5cc1825f4d3b065cd0f051b06c785754561d4302c2458f22444dcb096a23a5049d314172748ae88115b2a48f0cca824944f4ff284adb2ab995d30e4fcd194225c47a8a0f260456c8f4dc574274504b693d1f4929722f56107927e2f4494a0ac2629b215b23cac95d0afaba5c8ac8b9aba9b8c095d5844953f32493)))))))
(br 123
(br 101
(k 9 15 0x3f8d90b75147d1592ba508b9ac63185a55917b57431ebda8a10225c8b3cc2c2b188725cc997714511630e1b23f8408bc8faa28a92dd736bc731460d11592ba5cc7d21c1fcb70b70e190e0e65bae6a28bd8c9aeedf81725ba822c25ed450f359d8f20c04ca8a10e63d415cce52acaf0b985bac614aa99ca2c25143d89936428a0d5116318e1906d78ae839a82b196e54d670928e65e4ab0635592ba514c38d3aa658ce506d3641022c65c96eb39261ca1ca3986aac614a3555314605c8fe728b50c39ca59cb5a8a4985ad593c42dc56cd528a192a99b25097e16b2b6c986a8c3831e68a8a4bace097344c3aca28a61d4117714534ebd96b574068b1ebd92eb09e63260439161d764c9363c22c75d9365c970a093564c4590634e5f8ab54c21c31e4b8bf54c574ab28c5842655958d1f064cb187311c1cc9702d55364c282d7ac64190e2e6302ac8688b554cae8d39af1a72d56306894aa292626a2d4a095619318f106b18318a99065157321c6bc6746bd651455e5731592bab58c9aa64985745e5452cab995b17954cab1f458c2747331414517b2ad592cab98c68b554c10eb9aba58c145564395655cc2d55318d58c93284ef)
(br 93
(k 9 16 0x106020543334102668a52b263d455cc9f0b9a8a26e5155d15d58c93156145344c11610ae93e668ab3146485051f06d0ae82e8814941e541275691693048a84942fd8911d584a0aba2ba2ceb49155649360c5649f84f8c7a8ab39af14535e578ac8b08a72b2a28a09595751f0e7ace47cd79772fc6345842453f2dd255a46bcaeab2169574c6a822d28a8468c5a7e6bc5f8564812fa1a25ba3ea28e61612ce1f49f0b719f27c5f0c787d514ae95e0b9574504584d15145755947c13e8f96734e5f926b9849835eb4a4a574ac8c69735053f0aeb5e5782d5612b28f8398932fd630b0b5e2ee8f88f16927c26cb58a70d7af633e1a2caae65ad4556413ec39af15e9e84e89f15e31a5a460c970b92d42d4b4b0eaea82a19aa2b25a4286aca8a1735156111f0ab4fc2bd4517eb58565450b49435156b22c286a2b0e0609aa27c5ccab56427c27ca34d4564428a29aa5848109aa3e0b49028fa8a23e2bdaf2dc3069a93d3255d1350654c7ae65ec27d8156456427c8131eb4a8a6885ccb1856537574185205695849d1522b22dc529634e42fc63c6bccf969564634a518d2dd732d6a2a826e86356502bd43634bdab216a2f2c6ac20b90a19aac6a82ae86a8932869e8565834d4565390d38608d797e4fc779562b22c29f84996114a8f8b098d1615e58f21c5e43444ca3e4fcb75cc30e5dcaf069d7947cb70933bd43514e5)
(br 85
(k 9 17 0x4289d15214e2e6a08e6282418152398832bd5d0ac8b593a398ae94513a499aa1993543549154c574a09462ba12627cd5304564a09392a61826a98a11620c564d53345a44f4d50b99ba3355d3242d6a09452a617aac9e20bc9066693907312520c5e4a32d2ad8aca8208514e22cc38aca8207367d6b5cd4504e48513925423c6293e518324612f6548cd0850c94fc6684289f604604a92d6b9aba2d20df9165184599abc8518acb7e22d5d0a5505533841615ccac8c694554c54ccd5e40691bd7314531aa9aba0de2a6bb94e2ba5cca98c1ace5e54139417315e3182bc8b24cd514128c274116499220e65497e1aa2a4c10a0946628418731aa28c5a99217e374538ae906668ad8ae8731395a58313f24a19aa29390c5041aca668579aa45ae61024983f85317e0bf4748128c56ca084eaba2ba5a85fa720b92bc51a8a4a81465f93f5749c93d282549c235e4fc3545f8244731bc20caf60c17ea08a0a7e0de0cd5e5af27ea2ae615e5aca286aac2c79ca5b85f43985a9452fa5755316127a648c7ad60a2ad6b98c18e6ac85cd591652d66354530628aa98c699731660c22cb557493354214504e50e55e42825e5732b654d3909c9caae8ae9522f22f6362584bdae654d5d3244d45ed5d2d42145e4e515227a5a9722a639424cac97d0775ad4504796ab49aa1692724e8aeaa62d4c5384ef)
(br 121
(k 8 14 0xaea824f56116116129c1af5dcb9a3eaea8a14e3164d8b92f42e4a91450b0b4e59d7b31628a4fd731612babb8565451c31455cd6163cc393e2821b2604b48cca8224ac695d26ab08d785b47c9f869d1f21d7317362c4fcd7af661c19b16d1f5dc0c593e66ac22f2685692b2c789fad6a29a227e1693445ccbd96b4fc59cac8b2aba5051f5144fcac84096b51427ea0ac24e9ba2822e6bb98f0c7a4a5e45cd412d6ac82dcb58bd2b25caca17327c4096b1772e65ad615741872dcd096b5758b0669022722722bab093e5c8a71f216a342ae92a0b5584b397963c1bcc7ad6a2816c24dbf59c595871695dc5658f05658f22d7318737e63d6b35416a574b5a7a648d78ac95d3542d6ac81cc6257b62cbe8a3574a093a0cd5ac5ac5389930545374af)
(k 9 17 0x454b904a8de27c9d15b04e5452bc5045754547c56ca2a7e4083153f08147cc7ac223a504a904fc7f2e44fd5b30e5149f36406f2e49f28a6084d4ae93a23a6c99227e58cad9592c261c13e2e69fabaa286c8a9504dd11f3165eca18d791f286b28b4ab62f621d5915d11abc8b999d63c514514515416bcc7ac20fa564929412e4d10a9ada1875b54128a17aac8b0824c9d28ad084eab22a634e62d1d57457539125584a0b4237e4f5590f12b254c7b2f45042e55d28a19f6945edbf56454c9327c24447cbc8c3a825c8c3b1609d27c5ec49902a296e6c8c595314e4f44d4d1324564a095d14118a565371411392baceac22e613e8f8a5514145344514a554c6055d62cdd18b0379424a9792a60de4f8214488de12a53ac22a6316a29a21a22f262c564c527c15915d2cac3ae6e78de9b8a28ad1450d95749c8b228a39eae95918b0a55e56116158c3165ddbf17961d531ac4e411a31af25090205b1164a8ae90a2c24f49c84298527a35e58495574592e456cd0861d5d4d4be8cfab232458c930c189369c4b09aaee22c63073d61346bb94530e1a15e4c193f56c04b255af15d61d631bc8f384bf)))))
(br 119
(br 93
(k 9 17 0x1371635a455d3509a85ac8f18a60a6e189304f52f2186b1aba282548ae96a055a86608478af0ad11a60986a2858d591791375655d18b163564b0ad22c22c2b586896b2fa3cb329b860999564b48d38c331e27c33e4f92e5dd430ed1791ab5dcb58b4b3258468c5857b564c320c30c0c6588ac94a2864f8674c133ad1ab25841f450af261b322d29fae6a28514beaca5ac30d572c604f902a196314530c6641e5452956117d57427c514c35a51d18f2fa20c58432ee1afabc830cd38ac88127d7b17d2f6bc84fb1635ebba860bd1627f8bf2fab18285990418ce22c7693a09d2f43b4b102b8ed274c31ec159664408b91432745d27d734e4cd0618b0aba16356462cbcac22e617b2c2619775e4c58305611fec1861ac6aea4a6699203b5814f4ae9822d4e90b08ff0529fea290619a14a304ff18c5145f93e0a12fd63126658a0815a5584191abc85e55d28a3e8172bc89d69c1cd7732d7318d58c2f2a2a8617267c5a8c6a6a5142b64b8bfb5e34eb996332c5041fd732ac1742c6529965f92617a2c414a2c57351451559334e5)
(br 101
(k 9 15 0x5ec584f30ae8a2b3e69d732ee5acabba60e61af2d23942fd775e4c6b7ea986bd7734e3fd630b195d2a44e8ac93d2da5cc30aa096528a508574ac8665655157314564cbf8c7aae1af6fc68c7354c2d4bf8cc8b08b96354158d793945ccb693d1632c25649c9455e4628ac89caf2509e249810610654cab1fcc1092abaae89715d5cc27d574e4ac822c27c7f20c27c97514cd0972a61023c44e9061732a63f956728a28574ac93eb982746730c5149343c182bc95915d0c1177575734e43056515d50425d5719354cc5021c9721e3fd7958c54cbd8326a9a721395e4f155c5649caba1792bc5cc675590c30b166579335450cd2d42ae498ab19315d0a55157305755c83024c559af5e59354ce507f9065cc498574b521d6315727a4e4a08aba8a326b2827c57986ae8665392ca2b2595455cc24d6343c7d060866461a8a668c98a2ae6156bd95339422c265932f687ab20c154c6645ad9351449430d455ed6517b1720c15f5731561915ecd5070822da7564a0ae65ad450ab2f6bb872aa6ae879815cc3126c78a28c127ca9aae0fe43c4b88758ca165c0fe2725a827573514e51733345150f0514e524c54d5d0458c09daa28878cd182ae89c8439165aae65085a85cc8b2846087330c5cc4e4a121eb1824ca917304593a6199a28a788a984389f1420e6bbae66085f58d1612e69c8b9a8a18d70cc9aa67288e97f0875dd635e42c62e66199a1da609353155b)
(br 97
(k 9 16 0x398ab1ac06b23456a8abc8ae9571814d42b457a8a58c8f18314529cadad22fa5b4b582faa29832f6ac8cca22ae8be89b9595753d0ab30656d6935474855829d5d302399920b50f919d664a519932561045ab66756908b0a5116cc8bd88b14e65d6b0675ec22d5b4dc22cbf07d07d22d735e45ac5395b5a4294af5140795e464ac216b574a9ad2928459570d55ec5ec5384db2e26e332cb8bf15b5cc8b1972bd4519758d591730458339422e8ed2742fc564cb94215b5cc8b15ea28b199b23d393341b4235450a29372844e4c5574244ad0aba72272ae8d58c796b22d452a42e6ae8cbafa54ca296915726a2f64d4bbaba1796ad452bc9d05ac9355c3564e49d584b28458bcb7aae81ad45093574af16b58cb516b26a3041ac31a388c115a57a8a2c6116a2860d63574a934424c56460d692446a42bd89192514b515d1922d424caca8a4e8ac89ead2609aa2ae2a62aea2af211eb685f5395942fa9c8af332ae9691ab272295612b258ccd43c2fa9a8608ad15e16315ede8b5a8a5656d0ad0b99160ad22d6308b2a42b4af5058d05b563504b0a4a11617a608af4d4d104e95727a56d691a913d654b6ac215b5a54517b0ad514ccab22da63cac82f49116a17a578ab63422c2d5635a465cc6a8aa09aa0d10bd4e5792c2272b48be94556454d25334f1)
(k 9 16 0x6493a5a84e8b09412b22c25653d13f514f10ac8c1aa69289e89712510c45aba2b2286b5a8a609aa1161535a4b08769430ed5e40fe56d612340d2bb95aa28cb85e5432b2a2839b06ae85e94514554c65c28a2d57954cc1aba9a9822b65b45b5610cea8aac856445b32c68b6953494305353c4d11891530b654c8556ced1835042b4a71cc4582d8ad916498224a72826a97e05ad8d0a7515430a0b16126a1aba6a8ae94210abc97207d6641a4594b918d564ad043ae62c254caeb160e6c1854d8d15a67d7902d8bb9831cc5cc8b6345759950d411790b5574634ae9322b6564ad4d4d115d05b504bd0431451fc28aa98d62845e543304e52ac15d0fe9299a0354c123a68af635b7e18f5ed6b2e665c1af5854318d2f6ac8394608e6ae8a196b2ba21b06558161394ae886c181c54550c3f81f44365cd12ac3c4c907f3348314e0f317b6fc7f14e2e6272354f365c8b07285a4d12d65cd451730d53955910f1e25858308b326a18a1983574ab24c304728cd26caf))))
(br 121
(br 102
(k 9 18 0x332ca82bcd55acbc830eb391611611a1165896b07f0e22b481344b30c121612e27c2948b09f10e25cd147c0f24f88b09f304ff3441fc8f91e5ac52966bc822c4785e5672fe4ba3e3425e49f30c2a42a56715d0d0aba6896b19d664790d59a2b28ae93a11f344c11791a1574116cc9a218242d655a4b71790f92d4b595e34616a14a7cb2a5e41fd6b0b70d9684b5aba0790235991e47f07f22c27cc12cc6189f8c12dc30c5982dc6192ed79376acd15840c13451f0c32f227e304d12d65988584f8fe1672fe8f87f25ccb047d732d65ed5d04b9826896e2f222cb58c32bd595146645ecb9827c5b89766479182688674c32c25ad691695742dc675990ccac216e3ca8a1452dd650815746caf28e85984f87f216a9815f2cdbf4fc5edab58427eb4ada1522c26c83323fac2d08df8cc8fe216c3ad21775841fd996ac2bd975742beb48c5aba27e366b08ae95eccaca15d15d27c62caf364b68575872f66355f02cc7f54d6915d15eb0af207f09d65d5d15d2bc42d6904f97f42c2f64fb2e10b354af6655949415f22c8f0972ca42c27e57dab22cb70459ab1ac62cb721665c9f0c51fc65ca300c61e5791fd5f1672ae5943fd5d18742c3f93e6582747f18f18757c9f09d23c584aea7e598514b096a2161fecbaba32e618dd2bd39)
(br 120
(k 9 19 0xc6ada2d2928665614f45a54508b18d332a097b56454c61c25cb98bcb0eb38d08ad5a44fd6151459dbd30ebc999056a8ab496d08b2c2116afb1aa08a28ccb1aac85148b2b261d353440ad2da689695149c93d0d1564c10ac9a203cb1a68a824e4c51612b26484586496a504e905e49d24a0d5ac24985cad6565416344944b8c3a82b683ea8a2d665c4b85a54127d3d16118d2da928b0a72564a28b5a7a3f9b20c6ab25a5412ae1662824aa8a2d64949a8b5ab264855d392c231a5654124a2daa28605570bd12ab08b5ab29e9b25782b24f89735414522cd535647842cd52bc2b21a45fc972742f48f09f1662a4af0b6abec3857a8a6c81829aac25a4ac84595f30e5a54109f514d130c1875156703fd4513e2bc92acebc96b0b3a8ab68ab824d45345690a29a2b08c686858715ea28b0ad6a0827cc38fe12e182a2a3ea984f82f2b99821da4e8fe141664768d10ed3049711f13e19b59c4f99725cb99161024d4af564604bc8c693d5a427c3b497116cc84f49713e60813eb6a824d5871871b21dacc8c39993447f57ccb)
(br 138
(k 8 12 0x2d4564af1450c157451559057d59304c30beaba31e186bf9672d628ab9ab231e2ba2baa29262d6acad2579aa1aa2baa985ecd52a6ac88fa8a0a35f409f5745eab26a860853ab2a295e074959305452dcdd0aca3e28a2ae514d52bc54ca916a6584f45eab227e11127c1f5c966412a214d3966608d398961c16e5998762d5d0c4ad60af182aea7a2bab69650bd0b317a6196b1995742f45acb3305593542da608acaba61d5315918161cb58618956b4bc8254af07d2dc594ac8952d661b322da132cc8952cc27cc3166ac8599265ac2ccb595e30e27cb75745645a4b704c95ebc8bc95d2d62bac396640859d87179654cc98d2d637411ebcaba5b4a9514d9)
(br 96
(k 9 18 0xc31963246eaa62f22a616a69d7912ac89720ff26e2e5796045e56115326e1227f8b916a255893442a68f87f95e6e86e8af32474aba11f1a2d18a99da16d65c65d811895ec5ccbdb42ae8cf97b5e5591571733a59915d029c9f374658618b513a574d90d957d611810dd2757d03a4c31b2c085dc9f574574b34dc1860b25385b83488d24d5d364b9053ad212eae829c4f966af9aa9e81cc9e89d6041bab086c9722be6a9535a4165137624b7137172b59b20995841cc27eb5972c49a211f5acd506ab2ebe8126688378d1364539724dc13e6c93ad0aba8e84fd0b3562ba8f827d7f1a11696045fd5947cc30aea3e564af16b2d22bca9025cad23a4981fc4b9693fc8d0dd1ab0b31fc09abca3e46847d61474b71590fe47c1cc6b0972cc9f17f0de2cca317f16647c7f94e2fe1812f2458378e68f83992e07347c4b94e619a211f356618ac95e7481bc5397213e1bc9d1320d59a2c383fad61a2ae9790b4b0e34eae96107faba5844eaf24f96e09b8e64f8c38ce23e5b8b391f2fe4b853861d672e65e51f1bcc30dd08a1722b2216d0846ad64aaba3e45995e6c82cd3718f25c5f461cb597d595690b58b995eb2ab26a81da3457904baf24f8b213e17f3445482993e2f2a984faf64b863c8b13e41a3e16b574688b99fe59996a2861c61d852ca15e2f42bc3193e2ca29cff0af4fc1fe57b2e13a65cb35742f43fc57aba17259af26c857c9f16e0af3fd970732ba13a5855f18f2bc61caf9fe539ba14e0fe59c57cb39fe658c33b539)
(br 87
(k 8 16 0x971af09f2546f1af12eab8d59732ca31e0de9eaae1592ca598928df86f504951021252ba4a93e235992e428263427c6658f4f5590970975655704ab362ce4b9732d6ae9aa13914159d5d15d4f42ce5fd4115d2d69e8bd564ff1ad2da2ee6bd5d024cc52ce2cd3f63423e5fd7318d2bad798b13f5ac575772cea08bb8dd35a2ae59d8d177574b9a722fe316b396b143316538518fe9eac20a08a0ad64446bcdfa4a28d9916b1c3146dfb1632e6246956b3fd5d61c30ca08ababa2ce5757307fabac384e8ae96b26c5045acb0893694bcaba3e9721364c8bc8c3a3e6582e56116b574b520431aa08b5049972ae85651f30c950b53e425cb9849b0e1bcb5966302574b38ae926126b696b2a43e4274bc939204548b096606f30c710c32642ccd529d45)
(br 89
(k 9 13 0x14e4a857db318d15f132ae92a478a0a3e18f23d4504aae651467d3714157c9f09f1fc57cbd98d28a2d64b9450b68f83e94607f67c9f05b57d5d0c52a60a65c8bc8855145284b89f3551d0b2a8a24a504c0a7a17767c6bd1f06049562d5f17b08157c7f575ab1e431a5b5411ab2caa281f54109f514515a719728a28ad591e172c5865c8f0c925cd509f4dd5d05749c9656ad5f16931ac7aa6c384b89730c1fc9f1e41fc4b9262d6cb9871e4b996b12665c6f0afaf254c23c24c9718d1e44958158447c4dc9f0b907968488abeaeb562ba564d683fad62c212eae9450975645147f1e4cbaf613e1454dc6649758423c4fab2c982949f09f25c3785297f07957c7f037a6e3262be9b93e49863caf9264782dd4114154ca286b4d5a82b0a3e3321aa4dd5d15954d9716c4445b95315d2f6ac85bad213d1e56128c9d061cb996b5142f65cc6456b5845ed5f1915658d274092af6d796916b356362bdabe5cd611aa5e86a8b5a8a8e8a08b9ac25156d0c38b62c2354cbae62d6a28a31872ce585ab5753f)
(k 9 17 0xaf94e13e14eaf88327404eb325c93e1412751f04fa3ea292e0a71c31cc2e4972a6a084b84b97229c18a539feae84f91f515870192ccabe25ca70c684e4ff2d6ae8b5a8a4e9523f86c449abe3561a2b2a8a2e62c2bb8acafe0d992e16c530deb3849abe2ce356afb0e1855049c853b32b096b2f2a29591452d29e8bd98b1925ac59cbb96b2becc8ccb0eae90212e0d63f97a093574264a095d514a92745846655f15f61cac8af8ff57459c27accac22e661d5d5143325156913d56427accac21615a5850c5b92356665455745143fd5d61c811612ba2ca2ce5dd5d5141cc2355d07d5142651d6641feae8ae96551587344790298d630e0a67f81fdd95845fc2345abb22c24f8b5952a28b611e47c38629ace4b8b282daba50a7e5b851428a8faba28242d5927413d584b295d5145841d2a2b324f9871e461c42d454fca313d2825e4c08585812f2ae84789f31e5fd4509709e87d27c234d15145042823795d51429d3d25423c8f89b93e5184f831eb993ea28cecc8b58bc8d526ea095315f59431ea9a7213e35629d7f23ea2b0e14e2d661c2558f2be47818712a8892ea0854a8a2dc51a3e1870615252547957c6246ad6147c47d4504aab25143564aac2bf8de0e620c3488e8cca82c38378398830decc97f5145e4a29872fe47c970a18a6222564732545e4cb86f28c9f274c3)))))))
(br 97
(br 120
(k 9 15 0x13a28c274be8bf334604bc86595f0cd2bebea7219a4d4ccab2458e916d0bf27ab08b0a8a5045aca0ab224abe96b0b58b29ead214527a4985f93d6656116b126a0831acb91e15f4556b5648b049a820bf5041ec8f5a45ac6344ba1e0ce25c4591e305592f4d51590a0ab20b5584b4a7a4e4bd26a578a904799716117d5a4274cc8c10f2ac8ba08f564a092635aa29aa0d516a2753d1614d4929924f83486d06d2fc2740da63d4158c8f08f6645046349ead24e58728a2bc24c5042749e8d2368d093d282cc8d08d096927accab627aac8b696906d4e5870a08f2a293e0c7b0215e2c6b4ad69e85e5455b430624c6356b5a4ada4a2c615eb68b1a7a515412a463458417eb1ada31a57a822b223d391610695a45ad810af2c6aca7a1594e45653d56cbd36416316363c43dab15ede98702b4790ad3b59916d2f23b5ab0bcaa6c384386963cc399d23c19d22c8712eaf86a88710f1a71bd9d5fc1165e8a51da5fac613e2b4af6354115909f11e608b59971692b4af0c10c127c5ac3e95e49859dbf2f2c386088b2c22fc5649f2fead85e58f1da2f25285f97f24c2944995ed5a8a33219d1636348d15ab48c69632be1635a5575b45b58115e0b1b1ab68c1ad22bd41494604ab8c68c0982ac81f581182a286ad4517ab08a285e98d564af4d4d1)
(br 112
(br 135
(k 8 12 0xab2bc4a82c64e8c7ac25785a8bb9632d6cb84eb060c6ad665c9d19758ca95742be31ea98bcac613ab0b1a59412ac2991191306b196132eae9b2a0973574bc9852b223cc198f2bdad31a116ce8c2b564eac22ac5742baa19592ac1ad30a4e88f2bd6166413a4a84e952169444ac93e0668b54449f5e41dabc97e09d60cbb84eb0e13ebc91ea985a89d0569265785a92a32e4581a455af254afa9c85cc61c13ac6952bcaa6564b082e464b0219d61d791874e4b0814ea9937674362bc8fa54aba1794dc55cb5afa26eac835ec1abab095e9a8508b095d5e4584b912a3e43e45b8a10d123c2dc9f0ce6683e44a96b23c5385a93e4e829c29c5699d54d79066d791876859d2eeae84e8ad31eb4853ad6548ae96b16947c1bca70ad24c126bc8cbad62c22865856b63cc38d5aee5fde52bd45)
(br 138
(k 8 13 0x166b484f8b32c6ae8255635642b26aa8a13e61c27d451872fc61ca291e338a296328c07d4d4a289e859aba2ca5749f6045184a89f146b48f215b5f5814f44f5692ca3025e42f2aeaa69a823d7918727c5e4b4b1ea291618361c2fc13ea9a6a5146b13724c22c4d46b18724c8f19c1112e426a269324f82babca6a3029e9690b95148f274b517d1aa2ac0bf1745b916116aca8a668be89baee55c9e8aead658c5f49ead25945f44a8b5956ac84c9690e92d231eb58bb96b2aebc8b5ab25fde5514af)
(k 9 16 0x935aca1152050a7a17e5c8ac96b6345a92a4791f16e13e23c30aa09454742cc61cbf16b29c5b85b93e9e8aa0a90c5254bf18d27a61c8f11d27a4f94614e23a8f8598951bc28a6640fa23599254444358a761c7327c164c29693066053d2542be614955747c8af93727c504a293d61c28a5858f13e3e4a323c790af87b1bc61cd557d39174b0a7a2d6a292a18c0952855f1b4444b59664783791d14123ca2a3e0de2cc8f96e26e26e2b6af96e20c4e46f06f24c8889e9924f8b08c391e13d5dcae9610c527d3709e92a5fc0a65c89527c6f28c9d06f06f0d261c5995f23c0dec78378d22ba684c7b0e4445755927c61c61d6b2fc13d166c791e2f232eb98b097f4dc24d8727c11acc97e2a54519c23c634a093a06f2553d09d0933425ac9513eae88e8254bf4f412a5f9612e6ae85ac88abac39aa0de2a45b95908327cae8ac9661261bc950d5095166b0ad6a2811e9eaae13d584b2a8a2c6605592ba9b95e31a5e45a45ad991692dc2dd5d15d3256105bac2b2856d6b0b998f22cb70ad0f20a123c568c7847a3e1425f8ba4582b47c91e2dc4f93abc85188b047d7322c4e96eb08bc8d596e57a8a069156116adac208b23c558bc95e2f2664558c95855d4940ab27c6715d22c6656302d633879674b082fd6b17318f5ad9d22c224ad6654515eac8538558632fc2cc63ccb8bc98756c8b08b57c8f0b70a32a614622d7d4449f08f2b22dcaf4e4cd)))
(br 118
(k 8 13 0x66422c3b8b997f564871732f2539a21792fe6892ea2855cb926e54d5f0bea722a6c08d102feac9a25e51f514648de15d0bc8691945696d514d11455949c91e022db10d1304304a917ea2af21735142f2a29632ba6348f5641455e4b2862afa19f2bebe8bc9365e91e5fc54ca28ab15b23cbf4e4cd08f89732c2fa2f4a291e6696a14e09d5e43eafa18354c8f14509d28a604c13744e49515d0a3514a919230e30e58ccca823042ca564ad1530d25485cd592da2ca2ac4b8a706923d79305453450f)
(br 116
(k 9 14 0x9523d5d27a2ba2ba57d3d27c11e4aab20aeb0e4fa8a12215d4dc6aaae5645745ccbfab2a295e13e1595144795e5182bc45b126049a9452d45485189f09f2ba1972bcbfafa58415e15e3792a09b2444a93ec8a8a0af2542e6ac9811ab5f4b5a8a54c7308b18128a312ae8bfab24f8ac85daba57a6e2a61911764787303992a2ae478a55851d0254a997b5655d2c29a8be99909b8b0b3236b0216aaea7a649821666653d1aa504a9860ab24dc27a60ac219918220c3c9722b26a8af9994dd5d27c2b227accab615d2cc4f8931532c6518888cec397e159604b48adb0e3321e44f4c109c9824a96357458c2d462895574b304fad230eaea3a176254518c284e4675746053d61c4f4b09825e91e0c7a7a5a44dd611ba38a61d5d0950c15755927c2c22549f09f2b25ad5d1664785497ea289b85ad375641691f4a91592d64aa8a3325641bf5ecbcab232eb5a8a3422dcac96b4dd5d0cc95d0449825ea7a2545753915d15d254574b3515612bcd9)
(k 9 15 0x19a09d2bc5645299a9c8295612b20bb19a2d62d6b09692759d18750c2bcac89d2850f514594b693d0dd28223c664b18b595e9e92a27223c9eab624a5b42b25988f4f4c10d2b023026b4ada720d20f2ac82d65f95f56d251c33569cb1a2ee5fc59d8d16b5ec56d9916b31eb4a7a4e84e8cd5ccad99737a6acc3b1a594356b695f17e04b92ac7b1a928c797931a8e8c282549d30ec68b1adaa0aa6159051ab22b2b1b025e8adb1a47402e93a4a987635410b197f1635ac6258d5642c659847b1ab0a7a9b89e89d0c15e5572da5a42f2e18932e6b0b1e1372e6b094a2e666460ab21262d661c1bab08936bc7316b2f22646ac858a75849c893274af050860af2378bc8a12bc1baac9af5cd7f0c09611a35b470d6b63c23a63438b1e58460af216763d8717918d59cad85d86094abb8e1ad62b6c3b3e4783382546f2bc1bc5856b27411e2726ad81274b696b24cbf514d915b16d1ab51416b24cd9635610af0c117a13aa29b221e5ecbfb1aac854cac85aada51409356c9d634d95a456418f584a29262c2b585acb314563d6909d3242f6b0860cb32ce2d650b1a2f62f64b8bb26c26c5fac6ac9b29e82d209d15e1e5596349516561c58c24d871875a56d16d514d9504d5)))))
(br 101
(br 114
(br 89
(k 7 12 0x63c4b0f628a438bd8b7564a294e87857aba1262bd632a612e1aa584a757c58c1612e5632dc5299324d0f15e07343c22d5f29c4f09718d09754d41193097584bd9672a661d451535751f1591393c419a4e8bd5841f422d6b07d5045ac6885316b57c5343d6330ea08419165b9722fe2ee87a8a09305747d24c8307d284b917d1732d6b08afaba4e8b9a8a7086ccb1abea985fd6517303e972a2939112b08688dfb265ecb996b564ae9532ac7f)
(k 9 17 0x28217956c5dc875151f0bc8b2aee33eb58fe56cab18f1895acc3887afe2fa2ed5f08b1610b522c5d9570bfa82a297e2b24392e2ba6355f2ae13957ca2b3e61c22c5d97e3f8634a2a8287af20bf5e45157f0bf15d43d6b19928aab8528bb57ca101af2e58d5e4aea82282b685e58d2faad94547c5fc8f8df99b0cfad65f8b58c68b5a8abca1eac8878bf85ad416357907f1415151f5841429e9450b72fe3f866c5b9875145fcc392e5851f08fb3643869c8b30e11a187515653b421cb52fd5b10f12e21e5085150f5e4594bf55d9324c16ea281265f96ee78594b29263f8bb2b25fb5e1772725040e6bbb3a5fb3e63c4e414a5c9760fe43abe2ba505850318a29265f88595e35e1761cd5f31e4388e0bf5144d4a299f5e40bb2d65785d97e43d45172b289c93557c15aa28be867579514a72d60bf514b29da2ca614cca82ac8cb8bb21e67c438b5981049b5e318bb2fc664be8d557d5d2840f60c614c3990b2dc57485956578a29260bc96e8794e0bb20c87053a725ec33a5baba15d2d48757c57c126af90e282cf85b88751421cab1fc7d05dcab10e2dc83139282af870cbb63c22c3f8399765faceb98b58ac8be885ab2354a118759d3d3122ba312beaf2362574cc89e84f5652ba5c94259cb68c6af2a085fc879af5e49e8a0ace47d6105dd7d5e42ec3b5995742162d455d795f49d10b3c42ec22c5a97e2fabf98f5853958c12661c1412adbf0ab21c6bc35ed3ac61b131a2d5932ae326c3b7e49af237e0b56fd7956c61ca70438fe30249855cc38c98a524d793025dc22d676fc2d445ab65097e05a90e9c8a71990c09995e4284b38a733ac6a6a272c38e61e73625a8bcb0e2f26c4ceb1a55c8b18d03b4730a522d8d2da61d7950402953925d0b0d1a7249af2b1abe1163b4538ae96115f2ba35ec6af264c7f056b1a5b4ae9612d43865dcb0b1a38664d6d5045b466c64c64daf25c53869c932fc64c875e54547d53))
(br 120
(k 8 14 0x4949e84f4a90af0a958ccc86d5b45993209d18a5b541272132a28a0a7a30e0f2ad8cb9810b34f49d15e9293e1975b43325ad5b2822b6b099749418d65d415640fa59c64cb324c0b52f47d15f2cc50ac69e8ad8af16961d453542c65fd6915308b15acc9870932f2b1b1a2c6634af0bf19abc8409162ae5793e2b22bcd50c10af65c3051f16b56cab0b69822b493040af232a2a655ab6c3a8a15a8a854c6355b2c6b48c6ac21531fcb3494624ac84695917a6085eb1a61c55caf4d4d103057b0c117b564abb0209d5658d181665350c52ae18a59d594e458c2f5594f42b63458105cb02b386046897d3055951417a6655950431ab683044091630e2a6609a2a296307f2b61872054503cb1aaf95715758d390810a356cab8c6a82928a98a298d505595e4ed)
(br 118
(k 8 12 0x17eac97966455caf8ff18d56417e1163faf228d531632e654c62aba33a314c885dace2ae28ca9af2bea720a9ace9c85cc2855361c0f20a33fc810812fd396657951433a665592ca2b216524c24d1f5e410eb9acea2859d45054d4526424cb914628a55af2ae8a28abac623e398a317d0a30bf1fcb905097e23447c97514930bf514515535e42b659d454d45155d14514658ca9ab217b28a2ca727f9162721467f8ac95d2ac28428d5d272a997a6082e58117d0334bd5f42f56554c1ea608b1ace3155d4e49e9410bc893304ae881514b5)
(k 9 17 0x730b994e4e8399533045148b051453ae66c95e282b18c3853982518b58a727228aac8a998727258d5d3341633fc3055359c0f2146a993e1726085bac613e0b7574a089e94a5cb322822d431a4f96954cae93a14e2dc31a548274b75753914127c9e9fe6c85ccadad259c27cc113918259c27c3e9672640f25cc812cc12e4e96e6ca8a7a813e29c25c574a993e599b22e63642ba6c966a282a6b38b35a45a55d334f515e6a82ce594992d6a28be96b5646fd5d1452ba688a7057b321635e4166b08595535e45e55b6652518515705fa4a2ccaf42d252ad7b12529c2ccd1664c6ab20234ff1e57903caf22ad6117b1aa30aa98ab5645e51d05195315692952ae845859aba4556905793e20c51828d7905faf2a98a9b0e15e2dcb30cf98f27d7322c0f22f20ba59ae6326a9b32038aca5995361c0c65f94653a8a0ff2cc27cab16e37e37eae83fd792be2a6c3ab60a995d1fcff1532e64fb2e458ae8599633fc116c682ccc69fe5647f54c2944f9630ab2bd610ab07f204a349457c1fcab1450feb9827d9318722c57cb354c5945f94653a72668c38689062ba2ac18764c2348b5e54515d504a909c85ad79514ae9412a49d1732bc505631611560b9aeeae855aca55d971a72ae498a70bb89f5155b2c651a1e16624c2c627459926054a824e96e152518fe24a264bf10f0aeaa607357cb3173515991450ff54d8729c28a5485993229caf13918703397e928c395eae866aca2baa285e55d1795151d1692c29e9021062e62cc4317364c2ae418cbae6578494af5ec2cc629460b0b3eb995f1591c92b6ae841aa6e1829d61132a289294164c4957b05f87d1975cd792b651b322f624c514ae96612556d9314528c3155361c9f364e1))))
(k 9 17 0x1222bc1a22d99a0993549d1821a27282da68ac62d63445e916274604b586f1410d5514d13943843c4429aa5786a8e53042c2928d5a8a668d626a13aa0854c8b38418159d45145584ae8634a9504e547c08b1da6684c9b22f260aa65ec49476827cdd0215874947699a13961cd95743742ba669dab282ba27276b0e6687693a304574d954d830629b25142f24695d0c38c6669c22a66084e4a299a7694e0ae9ba3b4c10ed3342f2b99453651f28c2648f8aeb060d65384c91f3c428a6a9661ba608e526c09111a5b4d115d1a24589c96a7285a8c13542d4e91460b0a4a504d514522c518458b517a689e208f20458c62d3d25427c9d1872f4d924c0733b4c108b1466682442b6a2ae66088f9466e828c8f8ce56c5383595e708344539415cc2b25745ed391cd831830e65985e59319310a2d8af0bcab6459267295612e5a4b294518d18523e4cae62a46c49f312ae851827d5d60cb1a7213e12aa09894f4d918a3242beb48ccaba5146c9393342e6595451690b5932a0979312ae9a22ca05185e56558d5d4e44e559159514cd28219a628c93b40b50c4ad2c3a7a2c661d4128a6c85cc32a61c9e932b18b9989173504931732c61412bc95354624bd18726e5cc9f1895e4d957458c9a98a324e91792b65842b2bf97e31a5b4ae97d0c69b25757957c2daa094515f5e4274bcab6c386a95926a1329c8559af0d12fc5b42d5671395958724d8309c9b21a53655d15f0afaf26c98368c6690603555f2cac6a821655e45eca08bf5854513d0d5575832cc61cd89a7066b62304b1302189634365652daa095b0438d51b2634d88b3504bcaba16d31ea29a52f660426416a4ca822e4504d96346b4634684d916aa098357419ab29415e5610ca97d354585652f628aae98156428a468b14d5731651aa56410a1896f5791792658d2ba32a167574d12da31a5c8a13645f89e8c3b1a59461d6d3554117b1655746c8b54e563394bb))))))))
(vacT 157))
(up (k 0 0 0x0))))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H3_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H3_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H3_R1.H2 := by
  intro c hl hr h0 e129 e157 hne hav
  exact useT (by decide) closedS (by simp [e129, e157]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
