import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1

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
theorem closedS : ClosedP 4 [(129, false), (130, false), (135, true)] (rootF 4) :=
(pb 1
(vacF 129)
(pb 2
(vacF 130)
(pb 3
(brp 135
(up (br 154
(br 162
(br 169
(br 200
(k 9 16 0x708baada0a939c5c85a92229439ccf18616f31ebc96714218736c55c675871572de142b39161b64e98654861c39c49b626196a0a71165f8db16e33c17e519812d4f71571790a12ae39922c089b1814cc62ca71a242868b2626634424c2fca12ae618679331a2b395211e284b396f37c594362c6ace64cab8c69425b4b534ce12b43dc4e87b92e34c14e69b262e625cc996a157142488bcada1a636c284c31de4e8274e115a5aade0a13bc4b8c31752d461cb784399e5688f82cd1f043a3e5098617e44ca7274df0b694a30e55c6ac6d30cf13542844e4999ce0b791f2e4c337c6d81267896f30c45848af22de23e589be6a834ca6b022a45e4b38bf2de6f834d674cc6ac59d810a92feb9854aae2ca6f85f84e8c0b3a509575bcc3384fd068b6a1aab78b398f614bb86a94d5b4604c286a9935b469cb6af2cc83ac284c3226b78b6aae1465bd8f0d894d30cd98678a944d676ac2726042ccbca9a2d4c2ae6146bb855cc098662c6c51331eb38715810db5cd6f61c18631c16a1423c9866a8508de96a19e354792e4244d11340f25c830cdf18e33cb50853456d0c318e1226785a8a135463cb99812e5850fd15737c21433c619ce604b50bf1aa36c6794256aea7685f85398663c55cb98c3861aeec086758f5b4b28ab8c35bc6b1ab0de986b79871736146f4b9afe1fa30ca685bcc3675810d35dc604c38cc9beb294216a11634c6549d12e16ac084e9be618518c32951f0a30db18e34c354b53846bc2d46ac9d654a68c09a60f1535870b79a661cdf30c1be618cf18131d1359cdd)
(br 220
(k 9 14 0x1c22d45d4df0ce9aa5ccc9b26bc9aa19e568698eb3145e45696a1aa2b42b4c504d8a32b4b537d750b50b55d42ea628d516abc8ba91337d6d0df09b3166985598b3dc3746fa26b5b1e0f762c6f83551311330c6dae61eeb5837cc6a26bc8302618e734c18a15a9c9866d8c99aa1aa3acb50ad37c354f15d587056b1a2ea2d6c6b1631ac0859aca0d51fa3145699d5d434ccaab2b986e8b5aea16ac6875b1e2d6c58b59eeb6aae18f2b444c56b1a15a30c708709fa23e6a8c55e40df36cad18730c3f57918a18644cd56743547088999e36c5d42ea59b0e2eabc986b98dd0d506fb5a30cba8f72b430c30d751ee36c709fa0eb3dcdd226c288f88f9861825d4c298f37c9987b8628d55d5795b56f0739aa374698db19e0e73546e8db1a61822e4df21c30a5a96d18b3f431e21cb52b4e10569aa39c69837d8705696a4cc6f9a67085684385c916698df33c5985c82b4df2846e9b6d985085a9ba0c51aabc98739c6d8b78ba99e6fa261e25bc302628ca9ba3546d86e8ad38429a6e89f61c604569a6498c39810dd0d53c4654e124c6057918519d5e56f16b2ea99834d9533ca10708609bad8870af21826fa3e15a33a5345698a1392b4c10a11826e862d6d0713745b4ad2d4e730d67)
(br 185
(k 8 14 0x63489af21795d5811751dad4861913664ac8708ed2bad680c333cd697e186899da3845e57f6a575634b695d392302575ad07d2c4e71a917938428c356c09851a95d4c33b46a5ad59cb50d30e6214ad18e274e11ad3040e1605670e9b02ba9fa0899826d860986384ed1131816b475875aba2ea2f2899da23eb696a0e744c758ccab235a69861ace46bc231a5bc30e36d5d1855bdad076a7262c6dc0b56a5874e4c30d11da758655795bd7511661ca735614667829cb53446a8c7050952142b79b60e7314eb44c5bc39c304759daba87686aabaccab2e68c285747915d2746096f56430e6183cab23ac59cc10870e159cd360463cae9871676ac356b3987604b7a266e830c39d8159c0b539cc30c328c1ce629d6ba8608dd564f1)
(br 215
(k 8 12 0x30e31ab78a4b0a57439c769ce439be3b4a11a914a5a85993939cd319e0cf21cdf26c5e42925a9da39c2d57f2de4385958d2fcdf30c314768c33ac37c688a699e34230cd50cf186768769d678aea2ea1a65d4d5b1e15633cb2b661ce18d384d305a9ce5990e0970b53c45e5d52ca738b786e9ce3c59d0bfaca31aba8d5b0e2eacaaae61ace0e72b435415a699ce18633c2b4d537c7591a1be31c1261e4b90cf26c5bcc3304ed0619c239c156708cf091182619be11631c34cc30ef3042cc99843ade33cdf35437c619da50826cc10d1142618ba8c3354f11852ee5bc62ceb1822ba2eecc9951955bcc598530cdd5640a963ced13959cbf89cb0a30eb2859d8d5e4b518757431ab38aeaf2549ce0cf5fcc782842cd8f33d7530e6f86f86f99e3756f0e73ad13)
(k 9 16 0x5e45e4db0b52b4d3179314e70e734437ced179355750d30d326c89ad605a9ce3c5750e744c7b85f8f72266aadac788f8698284ad09b3b46e9b63ad4905d4b6b1a6754930c47c6d85a9860db44c44cd50873842d4564e135661942bcade1652d60e773478aeac7b163265bc604b797e11f36d9919330273c1ba3b56f2bade999564332df8ceade8985a8ed11f2ca6a8b28b7851986509b6326738f15d41566a8db3dd7f16b16b3dc60478878986ba81be6099930c16a618f10df3b468aea1867383056f0a35d4db0db3dd7f0bf9861365acdb0b79820b523e619be16a698d15d54907b9462ea598739a62de5ace6986316374ba89b36d6d55c2e46d86db1631628c62c2d5791be699c216a3a6558df0b79c232a76dab34c284b59b6438b285a9ce37d130b797555cce9650b518234cd897916f1bebaa3e2ea23e39d7930ad5986b38284c51a237c284ed1d60bc9a6508df30c352684a116530cd50e718d37c5e4ed2d4674c58629ce1866a9e214a2f22f2ae9c25d4759ee1395d45256f2ba1ee166c59490d09815d58503b49b1ab2de61aeabc942374db1812ca186ba8b507b861adec09750df33ab2afe19d2847357516f3c585078aea2bac096562dad0604dd36c6f82f25a9ce0ed2b5812e41b61c136a6992631e55b66708d583b46eb0249849aae0c11792d47892633a3c4c08954cce730d670594ae91a738b79752ce62ced0ae91a37cd51791be0a4ade574df1790ad524ed36c304e728431e15ab29aa37c27237cd58c5b02ba8d5ace2feae9ce5a86656518f604dd44d87)))))
(br 181
(br 97
(k 9 16 0x5fccb9160dd162cb93a1bf44d8708b33c2745645db4a19d2755d0b13c4548bb32a5fcdb17e2fe8984e8bb565990f116213e6d86394d13a2fc0f2cb93eb386aa26c38564459da1162ec639ba36cc10b998167c79d570bb1521c2c0ace2ce5dd5934c3541765c9b63c41767699eba92608b0df59cb116f44c6d81ccbe93a70c59d330b38cf1e459cb116f19e5f95922dbd0bfa26565990c51621226f89d17d1fa274c10f12d57532c36cab84face2c40dd674c093eac86f86f9ba658b38df1bab28152398dd97637cdb0bb12612a24c9f2cab391361c5f43c9c905d90e1723c82a5576e4b2ace0dd59c7896213a59cbf1491496759f078b1a19d70d7f30aacb7a0708f25c86eb2a5245bc6556717d2e4acaae1ba37c8d0469beb29a60ab9726f85c9da18a354f15d4691bf176182b7855cbb0e6c3861c4e8e6cb8d30bc85fabab999d1791b6a48698b506997e70b02cf85a84f965187534db2542927084e8bb1a66d8de9e2588b28ae8bb1be6989d1852e22ba2ae5d8df6a427d81181674b2b0e33a12ac0979305670d51b62ba182c09ba2ca674bc98d332604c38b137d130c70f21e21aac286fb32458375992ec31c55c2feccb3a6f93a13e3bc6e8c289f26632cb29be0c691a4f8cb3c41da678df2ecc11651be13a7084e8df374d35642ae5d82d4ed18aca8d48c0b7231a65d570db1dab9972196354f10b99813b43b4b98ad2ec3c45da9a15a6f99eba9420bf574362ae84ab022a461c374c08705b15f55d0cf2a5670a92c42841952755d37456ab2708235672ec30e67cbb0e1604549f20d51332755d1760ad33eae97e5d4ef03755919e3584586b14e1ba5d8b686e8c5534cf1e427c22c4f959354ba8b699e1aa314d121c374b13c4af)
(k 9 15 0x13e7685959735433cbb56419e768b29aa37d750558af33c5959759c1ba385670cf2c4ba99618e2ec65c9d0a53045957517559c59d8736c3846a867aea07365cbf9b619e1da19e6e976354524db67c33cb383b56731c59ccb0c70c12ce67b3e1aa1aa76aea19e32e4e99f1825d4b398736d9324c05c9da6099933c03c98f70c832bccf59c5f99932c07d3c4d51daba8c38c3b3e2740e6cf98e2fe14a2ce5cb0e5d85d876972ba86797f0cfb4a528d29722fe59cb290e609b6b98589591422dc2bcbf0e137c284709da3443b46e9760574f72acc795e5ccd50578b93540f75dcd52dc5e46f44eace709969982bc37cb935421414e6a8ee2fa31e6a93a0ee5a85a95a0ee5b8284b11fa2d42c4b765432a5e4ae9ee15aac85aace498b39812b25c9c208515a2c4e10b9aba10e67cdf3545d4b398a06aaba7089b0b6ace549ba6781423b83b9366f85899e15d37c59cc5aae5ccb906293621c26ccf1724c86e9a26d9a629a3040d28cb214284458c6996aeb3a15d65d3b18717f30ed2aca0a11ad8f0cb18b5956f3dcd505b9a61812dc2ba5b93a33cf70cf31c2deb286aaba5a8c1181332549ba1961963049f09f2ca6a829cd54ec1824f9621b92fa6285889f304594d536cdf0cf30e19e0a933c9315631e5cc33d8127c33cb716f2925f98214214e9d866d4927c26ccf37c2926f8ab17e2dcb53b513))
(br 171
(br 187
(k 7 12 0x698142679c27b9751aa5a819ed19ee0f7166679aaae82b2578f72ea15e5d4b333cd105d9592ea679da0ed0cf2ccaeab21a26983b5b35d4e714d0b90dd28cdd1fa152768d547c3b46e8d50ed1adbf0d19a6b782a4d333cbf0ca9ba3bc7594a3366641e2be8d5b5e5fc1dacd9b3645b10a3302c39950d51d6322768c0a9a29a33cf168d750735995cc3759d0ceae666d7f0c6b42694ce975076b4accb161a627591564c3)
(k 9 17 0xf11be3b4b30789663b58b0ca9676ccc59a62ea62c59498b22d18b3b26678be8618ed1e430cdd1ab32e28cb78a927465cb792e12ed59863dc2de0861ac8712628cc334c1466e8f71a62da629753ac1aa6984986a4796ac1e58730c37d751ee0f22eab99d6f689a17e2e46e8c10a31a6191384fd0a1374c318b2ea628304c30a12cc628b7b167693608734c2846e8c08609a35d4790df07923c3545c90e2a4d330c302ba96761c0b92a47916f2e65642e4d5aea609dadc9b60b30d12bc34c9b70c5fcb3b26070c6b2bc53966166c989b0af0db3ac931ab08b356cb8b986c5d359c6ac58b86c886ad672543accb8931736acdb06f9ba2bc2bcad182ac822c4a89770c18a75ae63863c5ab5d4c306886f986c885ccad5642157505a95eb38aeb1669b360fd5c4595873021665c57d1955cc16aca87e82ccf130c654b51a20c35fc65461b226f96231e35633db10c596aca86f9b132a6ad7f2e6438644b10c33c416a58976c3aea0dd0d4b5633d7d0dd644c30599161863749315e34c30cbb61c30c438c39766f8b88bb10e7681cc4589530c34c58b561666784a976175356618d321d9559c73437cd509d1826e86eb2a1663045c8ad0b390e5d9daac82cced0971a630424c9d1526fc13a548b365cc30599da2745d58726c32a438dc9da5d8399931a6086304c31362ecdf36db339c6041da64d595fc32e6dafa0c36bc1bec9aca30e64cb31a562c3b4b28b8b2630d7f0fd604654b2afac8868db917d61c33a3548f0c362d910569462d4f717d193644b35b53b))
(br 179
(br 115
(br 205
(k 8 11 0x1933b65dcb30459c2193385950ab11e5c9a65a8c130e30e548479a61561425888f1c32ea439be37a116ba92e61a3e05730c30ddb19f186272c395d34c09d2d5950d9aea2da69af2574c38af64c930ed98744c61812ac39865cc8b09702e5751824b8469166186195e12e44c57966e1b2e11616a1c22725c9a621c931b62722a4af0ed32a3c416a3595e76c2e457aee59821d390c12e612618a4595211625c6cc874e43b11a628709fa3045a84e9a6478142c39794e5c309c94d3145a8628b521cf130c3047686e8c108d06895e6e8d895a9c9860861aa4989c98617925c3b84b8fe6596a0b51869c9a60ed24ca944dab)
(k 9 14 0xb31a60479a6be8be8e261b5664413929a578c59812cdcf059a72674658bc98b30dab17930429acf98b34d7317d266645751ad3826d4d59912ea2ad930d30559c2cf8c9aee62c6ac698998d3156cf8b9aee62cb91810d53165cc61dc32cc70c37299956c9818d332ec3f44cc3790a2d4344ad34caf0cfa662a439624d390ed605ab30e356e1834d8162c2ac679ab1bac9a26c785757306f9a6c98439661961a6195284b524ce11910b35cc6db1605d5792bab99760df6e42759164c2ec4a85d8f6176498ba9969984a88311e5dcc58870d136cd32e40b35d44e44e57324c126d58cb22cb509311654864cb30b337c6acc99964e8678d10954ccd30c7b7224c32d730df5f45ccbe8dc97d6ad793051369c604c98c7b560dd714af1a66acad1c5604604fd0c0b56ce83f4c31e26284e96a458c09a63421e2db97616a6443b4f16ad750b5356c9b2a056b226f84e8fd30c5a8c882b59144ced0c8a26322274c3185322579ba19163c645ab70c37c3446fb3e1a2d586f83c5d367c322e4b8676c10e548459662edab30d7d6c4654c79853261812d5750c0b4e6c432c698c30d369dab19f356ce8c099d5d57d19d32a19d67cd5afa5d43142acb909732c64cbb0812bd8f6e42b42843f4b934c13a619ba0b963ccb18f09d6acd16453308d32211a3841e421d912bcad067d73234dc98a1856c4356d899d182628608af35656afa31e1a2354ba89d6444e4ceafab68dc8c09b92e6e786c5b96ac6c5911955d4ed0458e996611669b223220f261ae61662a5b91ab5f430cdb3f5790b50589a6708254bb05a9a6382999561753146a9265c85697d36c1aa3996611e36c458930c50fe34cab44c2c4498628d52ac35449a261392d4569a62ccaf05a8e62bc54823cb11b66f8f12720f20b52c432a589ba2f8b287336c6ec952ecc361db3))
(k 8 13 0x609ab76c285132e60af0e15f5b13446c4df0699be2e611a1326e9625a85a8d99be3c5ad1733b437c769f2ca8cf9930a91ee2fa6f8ed6cc1425a84f9821ee1ee5d9aa366594df44c64c6a8f92bd7933c34c574d98c897d31699993384e799f1760b5384d3182b985a9736ac0d3384c0af2d982bd5d1735e59333c5cced1b331613a998be863b62605ab07eb026ad952ba1332bc274a908f952698cd97333aae8b98d3376c085f4568b52a45f4d89794e5ab3846448f8bc84ea9ab99da356302ba8d88bab562e6ca95e78986bb8768708df17924c1cc89996be8ca868afa6e8bc8284ad13a5d4df0b993a5d4ed6440f2b98509750a134cdf6e45d4c8832cd11da5f5ab0768b8996d59ba18657444c61996ce85d4ed0df32db905d56f1ab3b434c768c35e4aeae6508618285c337c498619661c230c69cdf34d1f0609a22de618c997537c3dd5d09f61d6566cdb))
(k 9 16 0xc7824cc10d533eba9a515e64d131c21da5d4b963d5939c0b99620d35ccd55645cc898314eb28d653566d8ae87699363c182314df2e6574322899932e6c7aca30ccf5bc1bec88ed191196618ca97565c3846a8ed5e428cdf8569a20bf34c28d7537d652ba0c534ceb1593043b5755bc1b68984b9d6cb8574db67c5745bd5933e5342cab7aea61ae62ea0ad34c59ab2c7b3618f5641b62deceb365742cda719d3325d58f5cc7046958f5958b02ca758b9a26d38c35bd87044c1be0ed26cc11ba23ede8f756428cb995d67d9b0b32e617537d13186b29b6b798f5fc3b4cf834cccae65e4c583c573674c319d1aa7b830cf1030cad6741225689d5e428ca10c3374e10c09865cced5640b315a344af0ed30c2ec354d32e42e66a8ad0ad30cc10af3755939c5cc0bf30d9f534baada1961962ea674c30d51ba34ac59a6322c9ab20d2b26ac99e1a60cf68cf719d362d6868aea64c186708d50b533c2b4d1645655bd7718d1932b4768ac8db0df6442cc518609b6565930df68c304c302fabc9ce604c505696a688579aa15e362604b53740d5186dfb0e6fa26b28d683746a8b539c6fb0e30e6dada0608ed5646db2630d710bf0a31911b13dcb506a8a33dd5d15d30da30e1162c9aee0ad5e4d68518c897e36d87061caf39c694dd44c27469c19ecc9b61b6c3b5a33a36c36d9915e17e5d86d946cf8cc99315e326c3857b3a89aba06eb2a302bc865c708cb99e6e8d5574af18119f344c117f30264c1a55e4c1186e79da0ad734ca8d533a1973555d665595cd3b)))))
(br 174
(br 157
(br 123
(k 8 15 0x5195e54c1361365195333c6897a32e0a326454b3a15e22c2849b176c583c44cb3a17d28c950a9b3a548b51f43129e99d19b30eb68bb85dca344c48c9b176c597a6e830ec18cb156161375231465784e98309d28c254b53ac61d533242d66e8c9050aae5e98318754cdb0bbb2613717748cc38cfb065d84183e8bf14291987030b06cb95630608d16a55aee33c932bca98b5937049b0e2acb516b1871565ab2e0ab2d42accb1872ed7744cd505591629cd51a213e6493a2fc1569195e0ee5485699e0ee2ac2accf2d41522d4ab1b63ad831652fa0bd2dc6482acad33c3165e4b52fd7705aaee2265fb0e0d12dc5fb0651851869d794dc15a355791792d58754ce1)
(br 195
(k 9 16 0x5f4649d61a22726199d0c3314e119d19d2da619ba1b533a342e6ae64a85a9be2da2fa758d11aa16a5e4694bc8ce2ee578eb38430cdf2fc30c6298b6fc8f8ed16e6e8d50eb3842fc2d4244eb1e216d2743457928cc360c2fc2a65faf26f8ce89c89bb3a618e7255ad0bf1831cd0e0ad65f85f85fa226559d5ccc31791952ee4e5730c1b3a758df28d9f05c9aa1522e45a837c790df2845a9aa1aa1773559d3c4c30c33ac1866f9ce1660af2cc5d87e986738ed0a330613a3064f9866f8eb3240e72849b1951976bcc5981312619ba9e826ce13061c20934e4b50e13542ecdd0dfaf628c5d9be6182ccc99892d418662459b2e548cb9731ba3446a95e0a131437d9d16a6ecc998929ce744c67c6f82f4550ad32430d7d06493e54cc49ba142325792a42f44d85d9867e8d28fd1aa1aa339220b937c3b45b454cc1af26f9221467e8518d09810c55e553172548f235269460d6d0c90e11e5790c51aa30cc4ad62f23845e4df2847042eccab525b4c496b3745e57d274db)
(br 204
(k 8 15 0xaf11a1b60e24a9421b6324a90618a327439caf0c344c6d86f94615e6783f97e5085095615e64895384ad0ad3062d660cbf0910ad274d29b609e9e2c08469221425699e0a913a254d28ad30c5b85097e7085187095233a2b49d324ed0c316d3b44f422c6c53d3c45acbba26226738df33c1d69e9a92f25b4c918b2f232e24c2545699e0a35dcbf44c2e62625e59717e61b060c595a2fd135b4e12d437c13e519c21d61866f870b060a3384cf2fc1cd244790a9992548b999d1424e9b613933c2e6cb9ce36c2d4ed16b37d133142bebc87683b4b344c458bf2d424439c6f8f25d85dc33d732447395e3524c448870b061226d9fa0bb0ab32c91031660d5927a5093e2cc5d9862e61862fc59b164588f85fada65caf3c4091b1664d6b564565730c58bf6759f09897ec18d28a144c6d85583c59d5dd3d0bb1733c495274d5)
(k 9 16 0x9e99717e32e89af617b16a16a6a8dd4f55706f99744cacad61a3336af99709330cbf19d326898a311314634ac9b2e2ed770afa260bb1ba89aeec583c49eaeec48bb85a98b1bf66d5f5b434a1e2658dd1a53b430c5d9de1da1867897ebb9c360c48c2ec39c6f9974f45f98616a1cecb8bb15f37d130768f130c5f8df60d7b19f1ba0bb67c33a618d62fd590ceab24a82d4c317732e658bb44c33a618374731665f8bb05fb3a65b061863c4a30bcb066544dcbb36d7316d061b1665cca86db12b58ab9975f40d26e8d522647c3546746aa26cb87393d67c342cbb062daac8988c19925faf62264f41aa9e83753d30c758bb0d128c7b0cea7a6486497ebbb7a4e8ab8bd9731accb86757344c4385cd5928c604605930ceb26bb8cb8ce8d53c46eaf69e851b062ee1c23c4c30dd0c33846a92a061b2e4ab8635e26ecd99f32e0618e709533d9d67d7317364c62c1ba67ae6186709461e238583564316619972ee1aa3166e9231961ce59af60a333d930dd60d3d0b30ca916b9a26e78336dfaae0c19de6a8619d6374374244549862d4e15dcbf15933e27a62d5732e1522d46a9590f22fc89af61d60f228ce1b2ec183ac6ea7a6744f4c5a46246cf85ab2627a51828d8b0d78a316167cbd9862d4bf60d776f4af))))
(br 172
(br 120
(k 8 14 0x2356708d5ac5cd770c195e18b66571181332116234af00d49f664459320b237a348790af2649d674c3048cd13065acaf1ba33abb9732345ac59d2327c738c58b32e69895333c54ceb0bfb3a28c33c24c872bc37ace93a19d19d21cd11ce14667aea15e24454c8b0d1274bf30cbd04c859977146678e72bc4d89d1d615e67475aea6485e8459d60c3374186ce9a23249d0cb93e1ce648c30ce98637ab697aba9da065cc36bc684cdace62d5723e17115eccae60bf24c2cc9186eb32508bd0792fe664cb19922c22c5eb7a13a1f57519318b48ccd8e997f32648d6b17512333cccae660caf674306d08245990c35d45cc8b0bf19730c9d0c32ea22cb316b2ee57b3a17b2cc951672be5acab4c4d5)
(k 9 18 0xce9a65e8674c31751a6738a681a645b3a569c21a66f9421a6284b908d34432c73833a699ce468659c211a11a558bf975674df1571c20cf55ce72bc2bcbc8ef11a37a6659d69418b30d9d15e15e738674d338412a674e131c19d1f456aea34cdf0ad18e2fe6f8af0d32549eb32509aa34a66433aba88b19d15a6f9427686a57906f4bf186385cf37ae197567426eceaf2655f904d8c5ad6316ba983674cab922da2e64dcc1b3acc84f9a92f40a997317755d9938438218644c70b3a19d6849e922fc85ac6bcb9aa6ce895664d50ad1bd2eced7d4a10990c32841a42bc55942254d511f0af35a634692b45c86a9c20ab3546545595a2ea4a9993242da6497907095a509daf085084884891a6a8c91a23848f85d59d0db19d1d6618e162d5719d17555ce719d0af354758ce8d539c354e15cc5cc60d9d0d50e16758b2f276b4a0c31a95cd670ab95ec585cce115e19555c5cc9530ca10abb325b4bd8579a95dcb3857ae67383dd8b2fe60c0708eb5ddd35ccb7864dbf11365d7f0af0e744d8b306cc8519990e762cca9837259d0b59733325dc6bc6fafe33a6658330c5acaf47cdd2741ce34cbd0c30ce86f86f8dacc8f7048b3a6995a2540cb674ad274e11725085c9da2e62e45dc34d5f2ea12a0d32359d1dab997ad28d284a8bd6a41a52f4f70a1384618cd861aee60caf674132618af0c317331c5d942cc81a4c30c317673806f986bf942ce9361ce5786185ccc7284e127418e7087395e19e684cc8af2b433c196578d318e7094215e5dc6a437d9d15ebf8d0af61a6c587688d13237d9930c7937539))
(br 137
(k 9 14 0xed57cb5942374bb809534c9d152708698ba9da6d8b08af1a66e8eb5cc60428470869b9a628ed0cb0a1274d5012a7093a34ca12f4186708604a134cdd0cb0b39ba5e9ee17f3547595ece82eab3b2e13334c4cca91a33365cc9d5dc5dccdaf65fc2fe2a5cf17314e33c6057b34d5f39c17abc97e31c678254e12f413a769b639c604df674274d50f70bd3ac6f8768e12e60df3b4274274bd3859d0ca981674604bd2b418ed48b993a6a942f082e6674c50c398a6f9420c537ce70df0a15cc739aa050b0e488f72f439c5fcbc9772e66287b88b2f4a97346c4b08768ccabe3dccf05b98a284c338428c28ced33d7307bb025e85cce13ac3b4bf9be3323dc3558717f37c75aca03526b5795d4b0b0e16611662afef3857d992ee679ce5a861c3cb3a62c6a57318118162cc38b78930c361d731ce5a8738738f219d1e58118b0cf674f70d099d2f4b98e722ca91831ce2e6664ce9424e9baa9837c5a9aa1a654c6a8c38cf0cdaeaaf96a738af99d19b30ec09da13a6042d4a11810bd62ca93753d)
(br 152
(k 9 18 0xba98166cb586d861abe3dd9716b61cbd833a7097557c13aaf9b62be6ab060e7186ba99f1d660c17a7e8eb13a67467cd336cc3ae619768cc18f72e6bb86844e8beae61792a4a13846a8f711f37c35267d7330e738f159c1d613664b1666ccb9661925d86497a738cb1be173316739a62462ee739aa17a0b5314254c939c57ceb16b2be6f8bf8bf3c4c31733165dc67439cbb92a314f10bb9e26a8df33c2d66a8618634c330e34d6b38439261cc31a6cd8c39be3260c35cd9b39d6705a98634cbb8cf28c33a362ba9812e21523c832a61952699920cb98b684951756745d47eb025c43146ab32509a536c36c5dce11aa1a35dccf3dd5700c315e64aae35437e5a9a6738284274c955cdb66cbd855cd518719e78830cc3b4617a19b55cb534ce75dc66cb89650789aabbade1b13c4324eb60c32c2842849113a1961962ae50986788788e72d4d50e72a4244ad039c6aaaed0972037c75aea5a8d36a44e9920599e230c738eb030cf1685835d43ac73b0e0e761c39d8b34cbd57d3d)
(k 9 15 0x37a628ed1e41ce33a6d93a648dd0b7aea7885e9732ea3c5830df1731ba498bd1ce5a82445fca995218a5c8ad1da3c89d1ba0ed2d4cb99d0cbb3a648b79e218a355a15d470c6ed230d4ad6c3aceab87398115355c39c66d5723c1daab8af9cec5888957302b3a7a30e14605192618a6753317328d972f6b3986578b9833d7359cbc8186998cf2fd9d34d7704985093ec39b60a95ac17a59cd35dcf70df19d30e284a913a11e69830c30c30ccf5ad810cbb526859b59c33c6d8b39a628d8b18b24605e98b28cdb16d15e91b367b8918b68a134c578518a133d7755c13a302558c3196bb8bc82fe6197ece812a6757730e61ae632a67455ace57b061876045a98b1561612e66385cd7730c6658b28c0fd16ac085aa2217731651ae6cc8c58c08618b55cd772de69828d7760c3165096f0fd6045e4b50548b530c2ac30cb08b528d7732ac1b0e5f837461ca160414261ca962c6042858b19e336b79a614217ab68dd274db18109b97f604871810c396a2f56508b2ca2fec08c0b0e508cd8cd9a61b6c3aaec5862cbcb0e16ac0aee7baa6708bb95f0951975cc34cc598709d32eba9b617a7b818a33668cb52da0a33c474cb562cc35d5770c59a336d5f55c0e72f42d4739a63740cb222196ba96a648b09ba61aee192374db18b0a711e69839dc32cc3259d57d3d05a8579ba2da62cbd4f5831570ab93a648649ce60427a698549922da302649e25e8274db2ea60c5d4738518bf30c28c930bb96d674c089360cf131434c34d3d16112a2fc5853d61c74cd484996d16139cc5060493315731870ed1cecab5e302bc834ce762d7504a89f2ccc38b09c27b96a0bf674c3827453a7a36d8b19511133a4eb0633a6045e9ee314dd54ceb)))))
(br 156
(br 166
(k 8 14 0x61ccd8bca4665cd9b0e30ed5ace17e2cecdaf63565ed8306eb065d4cf8db5cc6acc382944e8bc89d3b5ab1a609d17a375ab1912e58736c314315b90b96445e8f15d55f0d68638db5e469abe18655c274dd5b42dacf84e8af30ec1ae61d55e46a58759c5b59538431c1466385597e768cb1a62f22f25cd832da6445b4578d30ed55cbf2ea0c68699ab6c57d384788dd1dab3986bb8d5862aea11637c2ec1e44a9727686d97a1a32f2ba8bab02628bc8c534d5f034cbd1bac88f755ceb01cecf9ba13a37cc50e731a5e8d98628e767d7959c2fe59cc51672f5750dd0e71bab3aee1ce17ab39811675ec674314549ceb9ada8983745c8e1274ba8c78d31731e21ce6e8ed1c2bba660d357cb39753066f83b55765559)
(br 169
(k 9 14 0x2e602acb56356719d30ec18f75dc32ab985aaaeb085a8d31d161c2d5795942ce2f47eb3a634215ad18abc9421da18e618a93745e4595870fd0fd5945e58d04a9a6356619876b5671676ec6645e58760cb560455c55c31ac1aca31abcb165bc2e67698b5d417e768bd0db1792f5910af97360c7b99137581076b5e1eebc9731791ba3b5915dceb064dad0db3063066fb0e0db5e4634d13dd650d58315995fc6458130e6dabe1d6bb81dabc98160d730b32ee322c08c19ad304644c1b561b6645931eeb0a7630e1ce4e861ace62c604b50e71be3843849d173186c69c23dcce8db1d65e8c38bd13a62af2061942708d58c5b0e08b384ad2d41bec38b53146ac31d871ee5e836822cc7b0e5a8b78e719933cdf375650304bd09d17a5a9ce13a6f8302509be0ceb0e6086fb9a654644b539cad5d51305fd6f1bd64d9d322322c68664baafe59cc88679ba6f859c142b7967374c19be2de5e9860a15bcbb8b39c21a6c785e8e117730ce74cc5cd9518d026d7f2743759109d2f4644b96f415abbb3215a275730dd0c367462d8d2e62e6c08758c3316cc9820f15cd753b559)
(br 172
(k 9 18 0x9d8bf9862ce39c619422e4678c286d384c885889f0af96f674b122c4f860c6d2641b4ad063afe609866e86785bcbd98328458986142568fa22637439ac681a48b1826e986468186c19133040c36f479374a518f061b32366abafe1b6b784edaf5ec57c5ed3b60c9d0ad0b68c6b3a4699110a27437ac88de8b999333e5fc9d2dece8af977694dd046b9a6a430cf10dd0af10e788738dd1733c58f67447c28c8f6446443c59d27423eb9b4a5eb7e6886942b4d2956bb8675771be2ee708b399f0c1332b786959d5dcdd30c1136745c867d9d2bd8f0e117230c578c08c897a1bac28c293a2b5b359c59c6eaf61a63442e68997a3742b46e95e1a57042f48d30c63434c4e97a5caee73a6614214a2159113aca8ca89d8c719c6749d89323e24436cbd67c1be67d9134a5c8e1066cc359c275573061861c2c1ade0bd30c63aee13a16d55cbb9671e4b96f4057d1f2e65c8f22f5cd5d41ce47c374e127423e39cc30c32747095acc8d28498b323459c2deab96766c5b4c086e8cf1b61a45eb1631abf97557c2ce73af60bd6fd8330c69430ce71ba33d770cc97534a60c67d7730c0d62fe438b330ce70a32ea2e430da536c10e6199eb985fcb698634a34a618c09996757316d5ec30d830c30df3c4b34ec60c63d730c30c314e3724fae68f82e4c3146c58c998323c3c47348d2cceb304ed)
(k 8 15 0x2cd610ed5ec1bace8c5b4a2ceb298d32a70833ac89ba3b4709655dc2bc7b9bb0b2ace36cdd9c2c08584db0ed644eb04eb160dd6a4c085985a9a275b220db4ecdf18b276c383ad916542eec5870b0e1c2ca9ee30e62d675f41be9d89d97a34648cbf1ce316678cb923063196bb8df0ed66c2b43747793a19e768df2fc599860df5f45f461b0e3161be2144eb0e6355f32a2fe186dfb02cd98d3261ba6fcdc82ecc5166d9b0e187336628cdb3abe830d5f336c58dcb2add85e8569a218657cc49da04db466193a654166274c332ac3b226d81b930dbd356cd828d9b1c26cc6986e59b36c32ed98cbb3673b0e63d670db0db0db2f4d10ad3842b4cf3dd6d))))
(br 186
(br 120
(k 9 14 0x5899e0cf2ec659aab5822c3e89109f1465e9da294614614bd0cf65c32e67ae60931427681f4cf2f59d05daae33ca9b16b5868b2a1a22745e855d6b2b26a85298707d2d42fcbd32a598bb96f13ea999528d232ee61d571575ac2d55f31434455c4f4b539c578ab8bf2d65e865cbd5658b1951b330e2f54d0ab99eb595f0cf2de6ad5359d6d30c0c5aae5ccb69592924f9a227a1a224c6faa62a62f4097102598bf54c166a9ae67693e6481965e86596a3155714d27aaf8648c50c889f2f4d154cc313d18b13d2da176c582ccb51a2ca8b698ad982d45e8c530da3062d9b6557355c6555904283e96a16a4f89d0ed254c90b534408724cb309d30c21cb694e1165898a14e5eaa6739d60cb1ab39da30d5073b625a8d597a618648d50e730d871870bd0c517ad598730c2ee6cdab2e61ce6f8678e7655670cf0c36056b5342e66aab2061827c952f4cf5ad4905e9ce2466a8598e7312b693d0a35dccf19504f8b339d3d32433c68ce72f42ccd52d419e599be09b33c658d55ac10233c814f4648409872ccb50cb2745283e8a30df274c509d30427ad89a30b32ee2fd872d61774f46093e6a8d5843afe3469e83048733c33ca32f4c355d31)
(br 126
(k 7 12 0x619a539c6d8739be634d199719757cdf1822f4176d18694c30812d43664089f37cb91872f4e7024c9b04b93a2ecbd2d6654c336c2842be619be17637c6196a0b539c6fb0e1beb59aaab8181254d330c30c5ad57065986af9be1865e46f8619cd0c361c3c2b3af25085cad66a82ece70d32ae5ad810971766d97aa6839c6daae5ad49)
(br 90
(k 9 19 0x2261b10c361cbb34a989ce0d19962ca1a539cb2b4664a62758988738c32cc7582cce72ceb69be12634c21462c37d6d302654b309368ce719b2beb985d88f8439ced1859ce761cca867ad630225c5d95f0730d3196b78bb5dceb0b69ce57c47d6b37cc30b68af9f26186196615f30c9f0ca85db46b68ca9a308b3053d0cf18230d8d39c57c6545b5a330e25437d8d05d09530e64a7a739a60df4f4d51233dc27c4f4c3034c61b36112d9a7a1bec69ce7585accb0184bb39cd319e354bd4c5570bf1461792cc4b9ce1ce1722047390e2fc519be1ab6042cc4b9ce498bd0c309b16d3146543056d0933b4b332434cc989704e98a304a70c91852da62864a7ac09ce2da13a889a21da5b4df18b0c93624b96f0d11822cd6d179604bd3ac1222e4142c88a324d811811465e8d590a0861662f4c31660932b58f2ee0c524d870c526dab60415a3b58122c31474d811cc29c2cdab25ce70973443b4739aa2da1265b5811b73022ccb79921665e8739a2758678c30d51da30c35630c518cf3b5812841362cca739cdf44d5316b0c68cdada98867aa6738c08634b69812eeab8c0aa6739860c115a5b56b060a3ea9854ccf1da1dab58a998639d1337c04b93613e59992a982dcc93b42ccc304b8df66cc9837d5363c1366fb0e5ec54d731765dce73ad49)
(k 9 16 0x6aa62739be3b51319d1651ce9889897a618ce9310c337d9f0ed5dc3b4eb2da2be3b457c9f1730ed62ce715f0c386f9a366c664c6ad67347916f2be5acc95b4c30b696f30c3ac649da5ad770e70b319e6f8324142af9be568bd30c1926fad698aae061992c08df06f87395adc8739921be5e4eb5b40c3324eb5dc09739c6f8569bd6047906d95a12e061dab604e72cced1be6480cf2b4ed3244b97a3023562f2b9b3a3149e99e302428970679b62e661ade7686198739a18a2f57939c312de9810871ce27c26ccf69cdf2851354c0f2324ad07798637c19e6fad6988a98a99ce16b27cdf44c5dcab953192758648de98154c5acbb98116d324c3059b025e4b78791bd1be0cf6047d2842cd611530c330267ad609f16664ada899daa4831c7d08e15a62cbb13e1536dcb78cf07d354a134a15a1f4759921b355c30d7f2be0fa5bcce850a3ea988fb066f8d10bd19b186b7827cc18c34dced2be1aa37c37c37c973b4c08c086a89f37cb90df30cc985cd13186b78324ed3ad535e436c5bc2bcf735464c5c867a262ca2b4c30d55b4df0324613bcbd06a8c30618b96e49f1e41be6182acc31aa678b928430cc93b42de778618d7ade7688986798647cdf326a9ad61ce30c39c508d79865dd534cd59))))
(br 171
(br 126
(k 8 15 0xca9ce36c36c2fc438db34c2bd670d31b67bb0215229cb28b0ade152be86998b0459da36c5ac6db0e16a588a68d3255910d36ec61d67604c30bfae20c337c14ab895227461cbb0df19d346254c332c6d8bb1862e56b17165437cb8b0e1be30c6d9952ccb164417f30cc58ca9660c33058158432c6d812e60b463465d9860bb22c599beb2a7a16b35459468d6b36c708cb3dd3b09e9763844f41cc933561814f4bb0af06997e8f8a904a97eb79c261834cb53dd770cb0e134c1e25ad913546f8e71672d65dc59d890bd1ce3541726f89e9aac386992a15232a4a8df3859130c1a64f4c3034d774f4e76045ac534b98c0ad6304c336c66cc09891eea48778ca8c3ace738b58b59826d8618c89aa36cdf5c531)
(br 120
(k 8 13 0xb598731a14ace96718a918c8aa65dca31cf17761c355992fc30468cbb86ab0ee086a9c562cb3a7a0659aa17a20cb698d33d6b1231962cc519a239c3b42e6654654af73c674c16943041422ccc10bd982689da5b45796b1cc5d874dbf0af5ad7b3558d05099d0a1304dd0df1766fc674c59971deb58769666ab3261ab21872659d1a22d56d3165f42f4768ceada0ed1aab68b6986c68c38f7604beb220d4b0ebe8608ed0c30c35b4b56645b59505eada1866ab1a0bb97a61830d773b45ab029e8b697b0d12bc634f717f2d6186b69821ee304ce8ed60404f986b58cb05ecc36fcb3355995653b1771774f43121667b8af182678c95b44f4e718a031a609ab21c2bca330c2fd6b33cc397a13d3045f86756b564c486198930e6954d3553113b2a617730ca994617ea68b10c69a2654186c68ceb3213e5cc27d530b35ecc13b5590cb0c109f374c30619965e8604b53245b4cc830d81304ed4f4eb)
(k 9 15 0x254d32fa34637cd89ba5b434a37cdd61c61ced1bf34630e7697d0c3375610e7061873b0ed9ada2a60c3986b2b6665419e444c35ac09534cad63ce159c1a6c885b56761dbb0325874ec1614ecbb986768598325874c407161c8b16d3b43b4a917a15e4a98609517a989a673861ca99922a6768458bb95e0b35dd871a6618d98b098654c2f4d339ceb4f42f427ce1196324384cf04a95a699311d67b87585b5bb2fa328a12f45b428dc9374c31bb13b5f44ecad37c4c4186deadab58e48e4a761b9724eb3b40db1d6d29862760509869d9be061afa6f98739cad0bba762e4136648c33aced0a13753d06e8cead69d86d9d67b86f861d6d30c6756b59c324ce8a985093e6e8ce8518b9aa6758b90d28d2b7ace986768de81ba6f986cead6ac832c39cdd19e34c2ccdf0b69867680d659b362fa9d9771a32daa99d69e848cc331eb396a1653ac18617262ced14a3cada2d62ca6fa620b58d136d3b0c59766a8eb3dc57cbb866cc330e1a157cdf5b53d066cdf1872d6b69861dac0830d6b3365f58b59c1a633ca99be39c36cbd04697a68813e6f877ad65c8af35406b22c34cad37cbd86f97639c2fe5b4bb95a0b31426f9aae68b682844695ace82858b32e779a55acc306daa61362e4b30db2a6518508970972246f8c08df27c1163caf6694c33b559634c1)))
(k 9 16 0xfd1791e20bc9fab5b1abb86f839d8d3c43c55930e02855915959cbb982c69721915dcb09c2a983561babf99154d6d0c35842a434ccf85098730d6b0a15cc645790dd14262c3dc5f9871a6bc830cbd19d285670fd0fd0c3375610c3ace5696d2d55338433660ab2c08a9817eceaee5cd810d317e1872d461c698c3956cfb02b583c47097eb6838476ad63046057744c2745acc782ece70b33c5773055952419e19b112619825e9730568c33043c4bd6042b25e8989591d66586195911131e60b1a3f40c33b4c16053d18159c1be33ab5ab23f56515958430c7b81115b459d1f167594c31135dc1796e58f07697930d1f16533a44cbd5645942d4bd3ad8d30437c508dd2b45286e8a13b45e9860648ac867a7a6d9da508dd0c91ba1426d97a8982f4c91ba7588f86e861b62362bc861916d6869b1a5696d384384b90cf06199e768bd09e9426e82b5b1385130c116e5e45e8c33acb51791a61be36cad2e617934c322bcb0e619fac080b38bf6f4c30c33047b97a47d6d0c09861810c1674c32f5593c55316b1c52c27082fa89ad66181a667a2618744cc357c44c3dc899c231230ceb54c1be36d532be5dc0c357ca98db37c33c2f2678c35b454c558db186ac9da898ac861aa62dc6d9d619e5dc61a620dd36c54c4f4c30dd2be54cdb3ac0a13b454c54d6b374374bd30d591591d65286d96b4c45aca9832cdf1da6d86d95616a3b45e8db30d13604c10eb13d33e5b45ec54cbb8b5afede86eb32ac986788336b59b62be6183dce10870e126ccf9b62d61ba1c2508cb36c9e986c0830ce105a8d3384f75dcfd5256f))))))
(br 126
(br 157
(br 109
(br 174
(k 8 13 0x224cd1452a4218931562a5a31366289b946306614a28c5876b0a60c30d7d183594c50b9b2e594a31e4264166218f20f2668219222ecd50b303c98a548598bd2442a4c316512248932b289f1651f4c509b3245ccc198651864d9706fb7ee18648df60c26d5b18316518aad9466689e88f19f33427d8305e942214912ed870619521fc2f4628b706299526ca90b711e6185192218d23c3f99acb8cb81bd9728c624748c498ac3ab62b60dd2dc598a365d8358c634324b29c22b62c661ca326c32a6a8bd0bd1632e627cb298a519221c22f46484889b314314428dd1c2c19522d215b60cc9aca32e60cb296365427ca30509562ccd53353f0518254b29425e9c22ec2a6c597330661c2a65958b0a15cc63587774cd0c99633342f4a326cf7)
(br 111
(k 7 11 0xa164c2ecc31460fea9851ab660c54c5acada8a0b116630dab5a4670c50b6851ab662ad215b1c2b4b0a2d215361d5b306b286183f9665f5571e45845f5570ab94a1574e4ab93630661ad22b6c398a0f26aada0e15a418ab48a356d851690be98aad8284bb5ad4527415f23cc31ab26cad86258f2ca508e956c618312c78c4b3ead8d5aca6294634e18a3346a8d6598334749463143346291e2cc282768b69af61cc360d63)
(k 9 15 0x6946a9651835fc5943058f30e5d9265fc5c430e5daca13a4fae6a298d1450a2b32b2b2a32a0c1176b68c9aca49aae0bb0c199accacab48335492da2fea2ac62fa2e258d450ad9365146aada1221c42455b176b2897897ac628aa983024d8c5305650748fe518a287f2ec6a94a0b1604be9630bd18a27c6aada04d8c260aca14255cbb5ac990b28d298161452a9219a61cd1ad20d1ac6af8c1afe0a9614b1b0ea98bf8b2b0e9c862d8718714a355a330e49825c431b561dab1912ed6d0b69266accb85ac9d2ec2a5636545a430427d872c6528cc9aa9e8126d192e58c5d8c1595570930bb5cc13ac397f54c67cc3ad63462cac39712d6ab8668a958c30e615631651a558d7f1635cc1ccb1ad6cba8a618585850c5073694c51461aa478ad1669f9915b45249e861850982584a4b023226957102a4790b72b6d298a2cc705915b5631635f427a30d8131a584b886199504d9ce1762a43c9866285d8b33556d55c5c462cc32fa12630d6b0e756c186b5ae63565cc645812e2a98618c11912fa284a90c52e25f4cd58d453b41a530e6ad6d31430cd515b6546545b4c50654a53245e84e9aa315930c914a1612a4152988a53157d0a312232a14a6295235665cc305498a355315b5a558c2b430e518618a518ad2ac625c5daca16660c48864d832fe58ca30c9936192658ad0c6a6262cbd0cb354196548971a528c58d6931434ab18b1b26354c1966b6a7e0a330e1652f4326c785284e936c398ab68c3afead831eb698a38569061cb30bb30d6d57c306528c5584bea721c212e6a8b719616d54c5c427e4bacabf8b2828d8f5b464d7d56c5b41cd9314632e5b4a958cc50f709d56cbb51541)))
(br 97
(k 9 14 0x58417f37d6316918558d5328c712d4e133258c788b19be1c2768be9631aa1aa7685789896158ce11a116e30ab19ba4a82ecdd1c223e4c4ce9461beb6b0eae8594374a9a8a1ba3c470ac617f5144c467cc3a3eb19be51b2216954ca28c28df0df5142faa29e2b1819258d951bebeaae1c22a66f8604b19ba384204528c3ac6514df645652c42dc2a4608ef166658578c08ea1021acb51760fa6a9920c92d4324ab94565428457d23187126ae8ae96d2e2649aa788b185855d1de1713c422d5d2cc4a9aa76860c5d94a0ad1521665a8d62ba55cbb17f2bac19da0d6274b19926f8a28528c955c61d5d0b8a8a5a4254154b1b525155d03a9262dc918c96041beb1957294a13753d0b496539c152152c18d5694c0ac60b8963514d53c40a758c14eb19662a4e732461454d4514558c1925ada5302b29c20f12ca2ec4a8b2902a295f1451955a413e9cb0ea98a2829d45695633752f0871da09538465c1e4a70a1314ed58c2c68f840b066f8608d5840a7aab829c4f45755d630325574f5610ed5246acc391f0aea983b5572a62a6c39731711712dad08c396e2dabeac65ad457dc6ec648df15f16608a2b9533b4b58bdb0e15748c40b563582f58729c6705ba8a3b4bd8a29aa2caab8953049197d192478b714e2ba4f429d453b410e409ba0ae6fac60c914e2ed570dd58cb095eee8524b886aadab196105e85793117a5aadaab8585575f42d5570df47ccb9956643243166fb2ac38284ed026ced1ba8f96a34e14276b2eb18578bd12a2be5ccb88b8ac6508468a161cd55742a6b68cc8af1831a728d63078ac661c204dd15e0e621ca16555d314342c59712d61bec38c8ac62c6322abafa2d6b9a8ae1855c47c62ac6284285450164a129cb33b46acc08b2957694649de10225464847c8158cdd16318760cdf294cd)
(k 9 18 0x13e0e957426c4f860d872ba4099a1925caa62ecb1810e629da18ab18b281bd875746149d17f18369c204ad91f33e43840b1eb18ae87f27cc928c5046687b2cc54c4581e53d0aba7a58ca51451da2c65295d334b33541f49e84595d0ae95e789aa28c17127c5e9e2668604a091628a5485087d33458d5d06155d2845753128ce116327a16256cc19c208158cae858d7f384a337ccb02aca709b2d4e11ba2ba16a708c3aa608504990a2e4e916aae83745a926ab97614e2845c8bb1653a4a33241920935ac61cbba46324b95741935749302e5310dd6756d48d5716b15d2d6b9a8a12a28a5d829c5097a0b48a12ac7d14e4aaba0875748b2dcd515708b5742946a8b7374cb3dc0b10fa116ae8528af0af2c541354cb0a084faba658a7126648df0a095e27457c2da2e42c48b56d6913f5845ad7b13f0b909318348c952bc0f224d770af60cb58bb9727baba3265754515d54cd50ae9aa768a99be55819aae99215d1d22c4b2992b982bd5d1da499767787684fd5d3142f4628c154c32a0b12bd6516a2f5231233149b0ab20c1c2559162d257430ead8ca876b0ea28c90629d23255d5cc2ca2c4b4ab630e30e9eaba322aba460a7374832ec12e2ec9b0b90d62ec172b1a7a4bcb5161197574575411872c616a60d5d4f458d2f2bc2d2585410b52ca5a95d15e35983163163574a2a821531ac8b0af0ee21cbb3a46ccb989fabe193214c0983152b19534bc2faa08a72c4c505da5e2ca64982030e91aba57a7a4bc28ad48d4aba5c9aa0bb3a4c18be9626f96628a09d2e53d09b09e96a37cb113d29d63047cadac66f89e96a0e12c448a82c88be99127a1666149e9be57479048a825758332ce7)))
(br 162
(br 115
(br 97
(k 9 19 0x16913912e18a5daca2ca535755cc0b8b2e659913c42ea8f86d97565cdf17127a2fe6d9520a75fc9e8548f12c43c4644db0df162d68ae92a162ba8ae8df32a9eb2ed383c4730dd1e253869cc514119f34e6294e6aca94bc162162549e22fed295d5dd630b6b36176bc96304eafab98608dd5c4b28b884c9ba0bcafad984aae258b223669e86657d2e25e4c3866d71655750932ea27a5d8b11d36457755c6acdc91f11f2545c4dd0a92c44aa6634c6f4ccb822e6594bb04a9c12e2458bb1a6d596d0de9db4cc5d58b08170c5c422d8b6ad970df356254ae832a37a6654ac6be83159717612e2ecdd36c37243822c6b6ac36d970c12ec21d1f3b418aa084386295223e598628b319518a9985722c6f0b32a4b10971524aafa1754ccb882b46e4c512a375335f41572c57d06e962b889565c09d25c6c4a95f4caa3e162b290218a10e9c9da12e10c6e9ab36c374588db06dafa2c5390db18ab2976d986d86d857862916358a96ac2c430e629025d84b8409766ea5e16234c2ca09711a3788b11ebe9620863c8219b630e4ab2e0ae8df1bc2749715ecb9ba08130ed082ea43b866ac69afa1161e4ed47d9b0951522ba122788579521524e82f8af2ca5d90215d25411a9995e1024e8c1043a66548d9976be8549dabbace0ad2dc204dd0c50812c46f8499e2ba8568b30872a4654d586c51f3424386b0dd37235658a66408548973b5670604dd6ad3d0c51022fe18a22d8724d2f0c087334c608a908125c950a935613a2e62749315225cc5093304304dd36d53)
(k 9 17 0x17d0499aa2ce4b8b115236cb30698db1332cd6718f55c1a659aee0409e2598a90b329c6dac662859c8b16734c355772ec34c1636856d5045044cd755dc8115d0b3196b192616634e498b393e16265b1e2ba5b8b98b136cc50c51962c429d631632dcd52442ae10eb39631675f4bbaf205d8d3156b390e999822ea2669f8a993330413a2ce5d569169266288174be9674cc21ca71e4c508708725c4289e9be574d52cc2ea4b8a917515d2cc4f9aa0b98c225cb3152609261622fa6cc588589752b6bba660b137d6309eac6ae99634e3661ec5dc9315424c6593a0ed266bb9825d84a8c09672145dcb69732ce9c82056709310ead9760871532c4810b196621d8f0815f4df0be86f5dc5f45b9d22a69eaba27a254b18c88810814e4870951cc99069cc78c79beb18c8aae588c5a7a539a65c84984997616731e5f53309996e2e622c14d3324cbb2c6628c79330736cc13322c538b2a5e4087486b12f29c59c59d8f4cc6f3142ae4797724c24c26640851314b90b29025d86a89f2ca609661022c424c4e4812ea102b38c08992c533181059972315390e61d2ae8de1634f460455d392c4a734c24cdd2bc11655c05756322d672a47932c302498ab15729c24cad0b12dc408589410c0972ae92a2fa17d2c4cb15e1be102ae972b39a67082a40e6574cb83f9beb195716356cdb31457422c2754106337cb106fac66d9960c798a18aab8dd24cbb9761b31750931b6d9aae1d2bb88f89358c58d2f314b30b29712fe56cbc82749317f30ead9b61b65043c4ed116ba8769ab4bcc554c1ac1d422c40942264be856a82254b115b2ec2fa1be4089358cae825aae56c63d530df2d24fc37d8f30e17d6555715b54cdb06f962162ad8ad9b6cf869ca708717d2c45a48137cc08bb5d4c5067d8f2c4504953840812fa7493d0beab623ea99626f89508115d2542559126458c58d3d29cb934c9b))
(br 109
(br 97
(k 9 13 0x17f54d9b1655f42cab7b0e17f65c5fc66d535bc5dad630eb18ca89f16f30ea984e82193e25c10c699be1a66ac8766c1baca976ab86a4a4969274314caaf2b98ae9491652c6628629ba31c5fa5eb9832e398bb5ccbf8bf8e11baa485dacab586e4c898169c5745498116617e488b998ac38b984b966bfaa632a346cd8cd89765c46d7f1ab1755ad730c8b0e66c645b91915cc6eaa6ab9263560570433464fb2eab9730930b758d6b06092e2744d8a30b196eb5ade0a689d13e37d672fe06537d6365c26c3749d1652445184e92e0de60aded39960b2b666ad671790bb61cba8c10c71955349d5cc5bd6314d2ba645b308768d6516562cc397f0a6979594ae862831cd316f275952bab3ae6187524d58ae85b99a5bcae98e2a5955cc5fcb78c8af22deb98b7b722dec3acab1b4e2ae2f2d58378df5c557167595973162ce126b2b0e32e10ed5afe17532c2cc6f81e4d321d655bc34c5bca35cd9b0c598e2a469ace37eab8d589d2c6c397f063b56275731ac39e6dd7309d0c5272bc95d152c38438438e631cb1afe498608bc9656f4ba9571951a1604c2862af2275ab0c293a5e5732c6b7aa60c71cc58cc3aba18e1cca90a693e5cc2dd651be13a639762e62ec2758718755dbf1872ea292b18a48735fcab8bfaca1a658cb2b2a1856e5690c70b734d7365c244398e10e155c5d46e56332cb49811755956f5aca1)
(br 77
(k 9 18 0x2c4d30c709934d5316930413262854c9934c604c10df0692de3c881504c50811be748e11ba0a09a63745198a6449906eae252840862a825690a19154c5bd8f15306f8a33158f56c182a9afe5ac3a6c396b066b0e978b697f0ad644b5ade17f5aca08df63d631dd65073028b226f8a98a9a7259437cb12ea27cc50e086fac63b99a19a31e1bc4c9a659854c3c90a162698a9ac624cbf1531931dc7689f06115254c99305570cd84c95a2945487931c5982ccb19da384bf07903e8f21bebe8ee6682a47d14a12a126372b19a51f56b049ad654c599633b4c10608fa1a618e7487d264dd5246fc61c3b92634c5ad7f2de1a6ad963097af21da37d750ed6155303798a163374608cd1f42fc174cd1633155d0529ba3145bcc126434c5986395a2c4294cd1631795d4c537d6517f0b29a6b794d2ba16b34d5b0c50c518e28c6faea10e2cc4c9820df61cd354d811912821da594ca8b79975046fac62c6b486fafe069b222eaa498512f5e4b1ade18234c9354c18aa09874fc314698991da0b12d2698c9aa61a6518c297f58cdf058869a82cfaf2ad86982c56f58c50441ab61a67b8308a924c24cb198b54d6b63c2fc3b4a915a0812e2699621be2c47699a1655d44f98a1791a44f83093260aae50856cc7b2655cb7867cba8c11412746fb26b58509a516518a6f8284df0de588b297d5741422a58f5056318f1a758c63d4128ccb)
(k 9 16 0x6e56b09935427c6a9be2d66955d1912c412a6a8b7996a0828227cc528458d490c513eab855c2dd6363cd521c2a462c2fc62ac6355a30d521413a5f9ba0c524cc707333e18227443b2619f37431c54a9acf86e93a3984f8b762d730c70e662d530b72ca2ca498cb58c1265f8bb10a0ee17c5956331c995ac1644286aac631c2fc1cca12c40aaab8cb073284c537c54c59858ce9062ae62cc5924c164dca92030982d18971765082a6b182a5911e4bf1422e6524b70a12ec8501ccc517eb994931ced0b3ae217119d664d50df2c42c44097133262aca2d62cab196f31e65a82528598b2b2631667d73050afe55cc3aa60dd5956308713e05894227c8316e0e65d98b5cc6cc5598b087285530cb18e19650ac6b582cab795b2d6c98b30a1316a98a998719c1025885195a1625981a458881284ab34c31c1622056528c10251819763d6928cb116531ca10a1106658c7966b19be05189f64ca114954cab97315708514213f1cc9f5ccc50c558c2142de2189f887214b1942292be9667699a1990732c6549960a113a63858ac608116315658985284d316308115605f2ca519626995a0b2adeb183a8ad1626997e14607f2fc63ca358ccb37c2c6588a098e146504cb1bc5cc21c284bf66c156c5ad615a32d411652d6b1850aa6ae820c1429f8e6548a09950a137d630853345ccc73b4e1)))
(br 118
(k 8 16 0x4f936126bb851aa602fc8b12ec29712ae574a10b1a5e0975cc25c4e97ea985daee49829ca9179524152524bf5dc2a58108d14e315731570792c6b98c096717932eb5af25dccb99b2a6ab8ba94d5cc9f0b9ace2e6a99631536ac59c575792e6bb8b58baac65e54969c2eeab81e5775cd91284cd04b95d27c14927d5317f17755c54d6746c21c2a5531732ee142b393e3c82ea4daa6608284a90a10a314254b22b199a8f82754905399a8f85f9260b993e668b994650808b54cbf2ce8f85fa9224c0ea5f8cd18559ca114930297952709860a53841e41c2518931769784fad63223223849354c4bcc35cc156b78bc99a36616f3349b2c6c88519863c51f17d0a316613e5599a14a618619c2a498e1750bf1872c66694259cc313318617530d812ac26c6185084dac62ac18b22da72fc0b9136bf8a930c2a5a728d1f0ab17e2fe5bcc3986a4aa62ce58c1165bc66986a9aae0a48a12fc5d4cd2ac5ac9f63cdf)
(br 112
(k 9 15 0x68c5cc58cf72dc366638be89531e698b18b192a574b75042ce28581050ace2c4cb1aa0a49026999a1525f829a748c7949204d31362fc2f2669965ba6626619a152c889b58c58cc8ac66ac59d1f2ae525a12044ccb18255a1282c88de12a05733447c9990e408bf026ccd17eb196ed984f9632046984a93a17e54a3e524ab8658b1871102568b117e57afa12a0bf58d9f1330a9504604bf6449330d7709b0bc9262844ccb28539aa2c45948b2826996e17733e15d4cc7927c5f82ce15ecf9774cc9f14e66996196058952658659493342bc4f8a92fc664df4cc2c46f8cd64c5042ba2a4a124cc71990a1165524f70639422e465ace2ba12a2e581292594e909527e669a65584983589999714e4f8c70cb204cd0c58579496759f2542a4b10cd173196998668bca6650850b0217f2bc6b59cc35ac1a62fd330b71562c66385b849a7212a26c508bf172438c098f2ac61d5d34c8b058cad47cc88ae9b328432a8face0d318e22c4e858c4597e54a3e03d952c88a3284b70a307912222cc897e4980d6509733356b30c19a5585194a27c47c1428f99a28cc30749a630c14255aceb588f8ad102c79bea985cc2ca51a8229cc71652d61816842cab796e04e94eccad614e5bd632845ccd5859cb5b2e218b594e58caf30d2f)
(br 106
(k 8 13 0x9924c5983dc528ef5dc56c932ac14ab286e9650f124d7305f92618e2eca513e12631c24c5293e788644933bd7730c266bb95d1de0b7ac661861aba6e96e0999ee3c46f9561732c67b8ef2dd8f08b08b2fc638778c78ef2ba508930df47cab18f18f2ac5b89334c37cb316f0a512609724c4ab225bd57027c6e9772fc3c52f24d730a51be8f86e9652dcc354c30c2ba619ba3bc7b857857854c669427b8df2ac156779a6c786e95d59dc92ce788cd2ea618b39a613e69c3c5753bc25e5d8574af2dc1725b9a67bae62ce21c65c3c5751763dc9f0af2ea49aae126156e08579a61c11ba3697619a1b4c30dd0cd3dd5d5941de1e26197e1e25884f85c5333bc3bcc3334162b38bf3745cc2bd5d0b924cf732d6b)
(k 9 14 0x102a9854c932e65c869cba957314b2ad630410e524658a48cb27c32e6595eb58b5aca2ea102be8a50d3176b594d55c14d19732d9f5ad7318714d2845d56b16e29553334ef1630a516e12a4389993e66827d5709b58d910ae96f09f55ca14f434c4983c9461465783993327cbf08105d9023664a8c2b42d895d1bb2c611f204cbafaca84e963295670b284e89527c2c44a95e10243ace12627c59c952fc594578578349822049f09f32c254b184090e5099ab58bb97f08fb16ca89316212a408a547c6bca102548147c1544e8c092a294a1655910d58ca8b2b5e4996f2853d18a342294998204604a547c102294c7040b424384593e50b2a5ad6754c65c5d86bc7d17d3142ce9c84ab22578b393e5ac2a6c28c296965459d7109f5aca15cc3145ccb58408f218ec3942304334b7ac613e332b595eb28b98d7850b0ab596d2fa16b2e6d2acaa4a5e6e8b785296f2ae50818aba9022fc294a30dd14a5881426e9020b928ca56442c6c59751635fc5299a8f82ecbaaae2ea0e6ab99a2ea1872ced3b0217569ccd0cd27c0e66683996259d5728428432ea4aeab2858822cc5172ba858ace0ce09b20563334cb5acdf))))))
(br 152
(br 166
(k 9 15 0xd3024d570cd0cd5d55f1752aeb58c19967782aeb398a172614a495f14923e40aea2d65d4a537cc30cd3a4186af830cbf97368cbc862ad6655570658bc9412f5670668bd6ac6ac5da82af82fed197aab8af866aae314df1955ad7506197a2fa284254c3334186b98a113613ec098aae85285e8c325428430c953342ba509413142c43145ea82282b58fe0bd30d2f58cdb06985757536cbd0d30d32f4850bb1860615d4604b115d1a558c604990d3ac6999726992a0bf86f972af8bd2ee1426142ee7897ab3aea0bd30a5dd7560457c5785f5773065cd7530e2fab3aba1b659cae866ccbababa86184dabac397755c61cd28a92ba3025f4951332ba37c9798761563314e70b9aba55c2aec895d2820bf2a4a12145ccab85242a5735746845f5b1073952c8ac6177574ca99155c9569455c33563065a8255da50b71965ad3316337ca517d073afa186b9aba644528c890a09530e30d5f0549b130c34c61b0eb1b4a10a6fb0a708528b709185ea823563c4c318f37d672ee1e2254bb186186788b90f1334bd0a7186c28739beafaea18f5d56b1852ee5cc5acb9b0e5d5331b11b635a23e142d69c1645a5312142695750e71b66f86d839d331bed2b0a05098e25e142438bf2f4c30bb97e334cb066b1e599e2b18c88c88c8986176b592a12e2ec6686686197e7885d9b65eaae2e62ce7384aabe1c95cc58d83167352c38d4afe5e52305d56365cbb97f09532ab996e2e6b58724a10ba9ce5cda51e2c2868c6392a2acdb574d5)
(br 164
(k 7 13 0x294df06fb0acc99d294c695d0c325ed285b830ab5aba558558749a6af92f12f30cb519919f57467d6f15d5dc32c61abebe9c212a1633a4ae97d2d4e70b7986186b18372528c9a82daada2546158d2ba2de5757d068ca530aaf8a0ac619aaeb4a6d86586f8bb96b334c31771be5287396e04a9ce698e92d65e82ded1b3663c694b88669be1932f54158c2decdaba17a57431d971893046f8cd19730d6b36d75)
(k 9 16 0x6d9671815dc73836c5a8355690b79b63c5750d5574c30db37ccb061db32d46f824cd51b616a69aba17534ad18df17561c16a5caba619ceaf816a6585d4d35746f9ce2ba6d86586f8bb983574e7355631632ba0499e212a69aee618498354574933c4c31d20de354df0d534c5a432d750d52ea6f8baaba6dabe30e37c254d51775743542ccb19963026996a18232a5a89530ce755c1963bc27ce15ac5ad9b1a11962dc2ac5b85b89339cd50cb385830ab18e09e9263859f2c6658708384b75ccd305d4b524c172629872cc5e4cb0b31a324c65aba17537eae9a673abe13219a09331c58c6f5cc264b497a13673aba6d85989f1c22ba5acdb0b396a61cb89790b52f214ecaaea574e755d3f0a518a356b7865b4a31e9e86b44f9ce32c19963d3d354315a55a437c2e26a9b616630c36c970db2ecb784b8f1674bd0589de1262ec5bcbd36c6fb1e17637c21c698bb0c51e2cfb461e22f4c30d31d52ec2edab5dce75d418a6d8b780dab26c7aea309b618a548f12f431e7095e1be16d34a2deba98a6d8cc9a53844f4b89aa658b396d0204f10612f5932d46f85885a4c31366295218a4aafa0db25e628e10b52f56d6d45b4755933543142e23325c4b13145a9be12a2e26f9aa2f42045e86289b254f15d425e1360ea548bf92a10257afa14220575314708be85fc952ea628d31965a825575355a539d630ca9c236c1eebb865abe0cb57cdb0db306196baad66a8c3868474a66bb8afb06306bf93f0c53061d25a89e9aa2ee65cbfaeab18d1993030d7734ecb97d19761d6375435468c6dabe1aa2f577674e757541)))
(br 112
(br 182
(k 9 15 0x11f2ce2cec297915b2ae574c2a7232a36c57c5ccdb27c978e74fc2ae5a54d54c3dd490cb15d324167704ae99639ca950485141122184c0861a72186bc86e97d0611ad4e5410bcb5a48999302644ad0569be1be32240b4665436d7909fb822f4695495ac524a698666864437ca090a665e130264aca0bf26c17a5f9562465ba465589f09f24ca9a3e282ce98e19d1da639462a66f85e8725493164799d18b09b23c6745049fb165f9da1923e8ce9633166f9b60cd47c9994132c58c9c93f05e97ea08b58b796317aa099654c54d3359ca50a90a717e30cbd055902334d30d328c2fcbd56d3914157c39c59cbd4ccae855860d6531e5b8b3abe4bc73a7e272186b3aae3025044ccbd54c54c3342acf70bf1eea98b18b1b3e61a3e0910913343dca96f4186de9772a65faf22f297a925a85e8998d2ac65a4214b497aa695d06697aab85e83998e19645865aba2be156b59a62ba11f5acbf24d3f0bf0558611c9574bf2f459ccb504d5)
(br 197
(k 7 13 0x34c4e5535a42ee61afa0559ce9f9535842f436d571572d45793305a8ab90e698c09562a66d9774dc18336d732be9f86fcd326673aba0bf16e2ac2acdf54c2ba668df36c1422f26d942618bf0c334c204c796a1865b86197aa98142619b60ab36ccd08b2dc5a8bd5753959417a12a73ac61d205eb4a16e5792a6559d57428c57cb59a632e15e4f98616734cae8b79865e826d631861ad2142845baba6984297a1632f4154a128cdb59541)
(br 177
(k 9 16 0x1772be54c254e72d648c12a36c2556b52473b4a3541615ac57d794fcae9871ee302d6aa62de16aa9b120ed2dd8f0d357c3dd6b1ce1776b4c3189186302d69b6a4b0a137142ae8c795d2f29f969282ca80bc95263db52f46585e86992a73a82be84095d0fa1427043e95211e59c4095d23eda847d872d60c931c2a4bf3b45dc73aba2a639cdf614574574a90aeace1ba8fb621db30d691af061a3e3a5912fa23e3a4dd1cd285810ae91618131ced11f29c6ac2e460d5d1912a4a104db028f8aeace61b0a0bd3a45f8a098e2820bf3b43e9426d8699ce2d23225498616e3d92f282638bf1ce34c15e479860db2dc2a45c98634ca16bc1522ee48cb58b73346b4c297f60cc305498673a3ed292a30216e11f48cbb92f31c9b0c728c1812f45f8a13b42a54136c654a096732c196284c09b66f94a18e32c16e5f9a60a7254cd0852f45cc8f84a96b16e668bd30c5acc3b0a2e6ae8df3554d02f5411875aca996e30e5047055d36c2a66385a849916698df15b39c61c61d5328c18e28d4119737cdb3a40c72d5530da9be1865e8d898118161d855345355b1792be5ac6da7e15a15a368748da9225ea82c885e4bfabe2ee57c24ca0b1ec3875d870b563d530bf2f218f61d4114d30c50428456b0e30e5887f37cdb0df14d5dd5b14917f694c08df0df03e99a61a9a282c9b66d68694c09b10db37d4d2ba5e4c38c393f56ca98a9a6e1b515a15a244bd64436d7f0ae9d22b55b0c332637d795058306396e2fc1b531c2b4a3504db0cd3025bcc34bd65)
(k 9 16 0xf71850b3aca4bccf9162ca4ccaf1691be1b314237c8b61431c63d651162ca6996a25e59c36d6530d530b28c359d574e434c34d5704d9be1eeae8ae96a08708734c4dabaca8574b5615534dc0fa0fa6e9520ca5e82f21923e822de5284a9064b82ae85495d375952142fc322b598e2ba6d8c897334c47cab8c88c3ad65098635e2d28fac22b61daaf96b1732d661856caf8c391b5aca11d22ae5ad1f6446b56169495014234ce92547baba0955ac22c4a8c354d1b14ac28236c88da236d68bd1ad306ae85aca10652f4c35954d0574a9057d7f574b7861ad61da30d532844bca50a525e54c61992c28c4afa099ad64f98935a57c73863a5e12a57cb592f30da512f1ee2a6698a305fafa618af843aa6c296aa482d5570254af0e934c7b8d31eeab8e71965cd954e40c096aa99a69b8d557456cb48caace1420b72bcd51961692bd950e90c959ce757541031c584749a630cb396a9c82f59d2a60d31865f5395cd5d61414615e6184384aaae69899869aae54d8d2d434c638cb0bf0b534c28cf75744bc2fc9530d8552450419654a663b432c55c8f0d3284b3aba15618e5b860450a66142b594134c1847697e16b284285812ae27255d1f30c9515d15d1562ba698c35ac30ccd35447c4ccdd0c70cb2a47d07386996e2f4639d230c15e618a31a650860cc31a62fc76a3e4a855cc326616eae9aad28c09390e91a934cb38ed18330c7babac28659411da1969994aa6816e574d32ae30d3902848115e31db30cd5ac2dc61861992ae85b8c328c18eae831db32d6618a31f54d0d30bf1a60d35acf75745bcc35246645687b855ace16e28d83574574c31831eeb48b5b2618634cc88c75bd4159577))))
(br 102
(br 177
(k 9 16 0x8128cdf17e2cc6a8192a98598a35dced16a3dc658d30cb1da6a8dd2dc53453832d4d1666a8a69da9183dcb34bc17ac08509626286594629481166166314a937c1e25989197a6a8951911912540b71e495095322488528c52a412ac89428f81e4a71660d254854942ab82044894a284284952f4ed0950c892a8f8af04a98a294a13754d08118d11f5b4a501e4648a11ab5ed7719954ced052aa66faea2da0509dabbaea0ed5d55306eadaaf96a2eab2a9214e2ea0873b4ab96a12a6a8255811ba37ca52840c737c40942b2834a529652854908132c095284dd2bd3d30c2b627ab88d3b0eb2859abe60c284c3aa6354594574654a4a7a65cc39952ba9eaca5085097a32cab811ecb8c3b06508cb534c31651652a6aeaf20a15241426386596e087284c3165165534ab8a985098734ab2a924d8fab5821461ca10ae8a165c7f0c798aad8ad8588fe65a9a07f535530c08c329461c285992e214259850abab28cb95b55c284b29969e8d281a4ad0812cc52aca17130c69ca995a63c63cb35d54937c30c18a61a9a27aae861aae142b9812a508b3534bd0528795d5493b4db)
(k 9 17 0x3b4314664c3a465dbaad586db322f469abe1233b58f0db19930d9555c36cadaca1960b3186afaae0c336cad8c5abeb2a7a2de1661da6d8b28d593e61aaea989ca5e0b51a60b33b5750b3355534cc0b3196788ed2ac1de6a8ed2dc55c27c6a9962e6768b9aca2f4db0f715b36d2f4fc2d636c528998df2f2594c90699be4089f9dae082bcc91534cc6f8599b6d682ccb39570df1ba8f9020db32c910628f1204af30c11b30d1f11f31430c0f26198a658af2a447c9996b2f223e5e4a71671664fc295753b4bd5345ac29437cdb27c57c295570a55acc325e0df16a30d57266a984f865852ad66192f0c336da50ce9ba37c166618df36d6512f05acc337d530c914a2a65a8a988f96a2a6b59867686e55315366cc78bcad66daeaa4865855ad62cc15e91813eaea9a524c19232ec2ba748f12ac59992026cc729229254cb30a4956699d2648dd078a7a6a96a0cb5342ac5d549074aa66999299852850a664f42846985d95e524b785794955c524324a6aaeba8b78aba9aa98ab8648812bc65a7a095654a69654e4ef1390cb16510e508ab92a9e9490ca8d29424a84f895095284c507929234a4094aa69ba6182f413e21c21d572853d2720c510e26c4787947c3226a8a532a314a115d5d4136328ba9425ea9a17a09513e5988f93616a0f22d48f0a992a4f97b14a50aeaa498629230c8f8bd2dc48c518574b9a9a0f28f8ba97a0f25355705192a0a123eba8f219d4930c524c12fc54c27c5594630c5248dae62a62ea518c32f4c73b577))
(br 177
(br 97
(br 158
(k 8 15 0x14a0c7152d7b02152599924989b2944e8a32cab2b46c09a53045483aaba654a11650295650c7654a10a115eb3b020639426045794ad28c08b50a15955d374102508db32c36c6586daba6a8c09491967881526d942060b022a4db24c605573b4152a482958316f54c2ead395f524324598bf9a736d650a955ca11671b62e2599966f81823a8788e9b020f11f4811525a9260695490ad574755d415d22cc0ae2172bb85c95257c0bb91e4989e5996acb830440aea1da0fa5b4f11be166ae9812d4274db0b90b5302ca952c182d5810dd2bc2d55d1be0da60aca2ba1a5654604398c095d23daf24c2b92a175195254b2b1612a594b329ce7)
(k 9 15 0x12a5b56730e738a11912f43b46e8d281cc6594ac29b61920cb17f2a6c09826d87395d2d65e8ae9da1ce788b888fad61da2d55337d750c385096b3056f1ba2ea6facaa486d8528629b61b66a8e71724a839cc50c293a6da5e1b655c638a31ce769852849b31c698b90639b65e86d86d9a662891828c639426d8528588992559109560cdd0a33b58109509536c36c5ccc09a66284a97218a648d50c39b612a51847c95302c18578d4942b39ba12276aba18116259cc50c530a978cb05e94a2541bc4d8bf10e629b65485f5831653062be36cc18bf2ce658b399155c1625d4811912a51f6cc1426d8a30c29ceb38ae8c0b0a525750c2b0255c2951f152c89da16b284c18b39ce47d8737c08b152978c1ace2465898a32c2c428c60cb398528421ce72ae628ab94a6f8204c5181284204c094a6e8b39730bf2f42f52f354f15342e26d85b4bf1da1675d4b68cb1ab2a4ae9b65e8295712d657cdf0df1da34a5d4db5243141f42da244df14662857cdf2945745bcc716f244bd36c284638df35565078aea2ba0ca9e25a8bd1beba90e36c978788bd1952d4b115d0a137d6515d2545f4244caaea5b46d8b48beb4a25e0ce4bda55b4a90beb2a17a5c57503caeab69e20eab2abe86dada32a5b57537c37cb6aca12a1266d86d8ca92ac1967574c539d41))
(k 7 12 0x11f17a2c43b4b731c16a598a316e34c2d4c70c3b0257c5baba649d20cb16a2a49b0a683c95262862aba2ba3245756d3b55d3253f15d3029e96a3044ccae99659874829c814f40ad2d53d0999732554d6045b5930afa7aad91f27a24c9992a13369d3f2a6ae9a67382a647854cd324c538af09515d34cb73dc254ae8ae93d2d4608254b393d574d3183126c99ce05c4b52cce732cd51712ba2a4659330b3136a68648e721cdf))
(k 9 20 0xdd1ab5fcd5b723565cd7d1ab15f24db309d6245bd9b3143159536c664b5036db361d6506999957cc4869b366542fa62ace594870d30bd2ce9197e5dc36c6e8b56441aa5e85a8d59775d4e754c354265650b909315e6a9660f12ca0bf3c45d9aabc97a2ee5a436d5725ee082f5570ed1bebaa3e1be1ce122c298117a2ae1ce5e9e21be518dc9851e57509c8ed30eb98c1aca2d68f84897a2a4ab97e1390cb17abaabe5a42f446ca92eaab8738bd2d655d8736c5a4a98be9691da5d46dae63752f31414a356356c386ea3e629654e4654b58cab5661c5d86db2eab84091f1aa1ce548738d52f5691ad1ce6143c4bd5d5675345ac9785d4a334c0bb6ad752725bcdb0baad6356b386f8528c50bd274db57c36c68cb0b56b79960d58c957c6a9b60438db5d55f15f5745d4aead61b6a997a49832d692a61975a4d5ace1a36ac61cb4ace5dd39167574272b395d2d43c457c5755324632cc512309136c9797a2ba2be59c813242cc57ca995d2045e96aba9ce15d3c416ab39ce578b396f595410cdaae1beb59771461be3742ea6faa65f85ad9d0af953674598659755bca50a99822445eaf2614b29b60e717b32476aea97a922de0e75dc5a439d750b55755f2f61b6b79c12cc6ccc38c11da16a30e6a8c10932cc8f55c324c296518354c366738738b557ca9873aeeab8af62c66c2b43a8574c91da6542e4bb2d4c19ce073b0eabaca169504ae96f32c55cae8598dd39caf59d3d)))))))
(br 158
(br 118
(br 162
(k 8 16 0x33c5f5ab2b22fa5dd5b2de5745741169d8cf18e2766d8609ce1b62d58f58c31eb1ade14239c5753b0c75dd5b0b89665c4d39ceb19812fe5f463d6f0b1a76ae850ab62c630d671672c6bb952cb8a986aac65bc355770c11575f454c6385bcbb9572a4c319e08126ccd1aa7886a858ca99be608cd0d533c9c91a0cf292b196f0ccb1eab860a7619955d770d52ea645532d4b30b89824fcbb8cc981322a997515d4ec346d08166cd952c786859b31ebe8d0aa6322bb99955d8b15706ad7d30ce70cc9cecd95d0cdaae18673b0eb3ada2de54c9d8e7049aae574b7826ccd1be31d536bc126c997715728c31d533a4ef)
(br 102
(k 9 16 0x16623c32a2c89b18e2b6534ae9395dc950ad859ac68896709b284b515918158c35e535775d4226ce8e956c16a192baaee60c2d43ca76306c3aba2b21524fd5d15b2de1d24bd6315b5d45dd5d2f4584ae8c14eda52dc2c6b885dd596642e2c38c3b2a186b1aba5844e57d0186abafabb888aba2ba42961694564b095b0eb58c58c5d57d524222d2aba222618ae84a9869d96e30234a36ac094a139234648ae94d28595059aee5845855d1954e45096a548c08ac8c15655729aab94d2de56d812c2d286195b2e2584b509db4aae8bb830252aee678695814bc304575110a5534c358c48cb18b1aae186a695d0a493b574a6b0e1634bd59236ca82f488ac62ee2fab095d52425ed992356c30d575d49b5ec3024e4a516a354234648ca864ababa84694a11a6a82366793b2923b85d5492145e96a5986955d17a1915d55327611a30c29c5185d57711a5999e16617e678b52a433c3053b31e2225d4518d9966bb82f57554c9b55d8b17d2ae11a4285497ab3ada0ab9116642da565114e46655d6d4674b08c115d17758c2eeae92a888b191121426c2d55d2f46cc898db0cf58c304c355c6a460cb1ab230ca6942d2848cbb15617a898b3ada1b633d630ce96628430d570b30cf17a63850986bb96d1531b64bc7c8ab986b193633a5b42f5772c65baea2ea08d08d2cd112ae2b250b320c3166468a1574d557c30c195605572949d855ccaaee4285dca6957186c093b6946a82dc5d8c30bd28d775d4ef)
(br 174
(k 8 15 0x5996a2a42440af96a5999e31c244db58d111a555c0e765c2d56d58c5d4a16042dc65cbb96a54a223061832d5110e75dd7b2be2225e8af8a95241ce55c751aa17a5242e42344386b2cce72d41527395759d6d0bb854b06cb82d5755b581027cf13544aab2618b68354910c319e5aaf60b35ed9706485c9b6548d50df2d4488ce89509135416e6a96a61b0e1952a45a8910d55b59902845990a17234aca92a548d504598678832e6796626c604889b11aa584c32d5634ec374d282eeb199eca817aba9764889d9aa2761ba6041ba42b2a548a137c157354c304f95a13e6a89d9662a4df3c430c39c599aa16627c122508e730cdf039c550e73025c8c0922598a133cb544c08f2825c85e9420a12144a9526d8b50b50b52a45e82d4a92842a49530c2da5a854d571ce284a93742cc2c2ca84fd9d604a92ea039d8b5d56d0b9604b5324eb)
(k 9 13 0xde8a104fb9a284a5089b0a324850e72b61676555718517d2eeab8748b3aaecaaf65b40a99beaba263ad892d427c618b18bd88993eadb0a09b17a61aae2b60e726c2f46396e5dc61ac61ce30cb6aae5a82855b15b2d40c339c33d9b0e763cc496a16abbaae54b4a1f25c49b16e16eb796d3162dac085d9815dcc31a90a11fc5f430cc915f163524a12dc2fa6d852942324214df26d1305294226cbe84d95f37c2848504f96d17a429927585986f8e726c5b8619675b46a42e4b317a284e726c3166795f1fc33cb744c0b35b4c92be2dceb2d5750b31be3ac32ab1a762ce1672b4b530c166166549ce0c939ceb0eb2c69d89105a952152ab98665c5384299eb18e758c428a4aeaa696f0eb56c19273844cc95d4678ba986ab936bd87146aaae564a983ad851532d44ecab9aa5984d8649d630c17aa9b16ba83ac9db4a37a6a8b570455d675b416a6f84d99e0c91aa73873aea18237c664d52ea598bb44c122d496d1a92c65b5752b216d55cd530c3046e97517505b47d2b2428b52ccc93ad5f3c42541a5166ab967088b4a1825eab25282cce716755cb50a516aca8b3aea61830c604db1ba528952ea18657c55cdd1ce5a8bd3ad39))))
(br 106
(br 119
(k 9 15 0x34c37d3b3341a648d5d2bc0d261d5d2422de608bb8b6aae7884489d852aae348ab95e668b793b1262bd4530c186b795315955c2de2f4cd28a3c42ae61b0e0af30cababa50577055af606a4af19a61ababb86197755d3b14515730c2ae61945177306aeab21be306ae8335651a35a415e33577574c34ec7d6bc30c48c55d931772de09134d9b30cc1aba3321962b25e8af30c60c13e91aee1a92ae5d57730d5d0c329ccd16517f2de618e70a763c2de61aeea2848c65aee65c70d832bc32ccd5742ee3b657aba0c95dcf130c2467b84e8c965cafaf6064af65dcc355c30cbfa8a9db3a0244af1e23355957417760caf4ec3c54528274856461ade1920ce92657857986bb866831d7718634cbd0c32ee659115bd5d0aeb069f86186199a18614e32ccd1beb482f629cbd30c659e205e9e2488658df27409d2f465922698d18c318332cbb99a24624c6985e98663abaaf866c4eda3574c98a28af857aee788b496f1a33c474caeaee4e8ac97714a324cd0bd304c355d31)
(br 105
(k 8 13 0x1d229c61c5dc73aba2d54505a99e16a9195f1b633648d5d16506d90ec79be16aaf95b0795b55d08b1666f95928a73a260c128a574910c294517a48816e74922ae96a16a66c504d196957ca297715f1b616a7387b8e766d5d21c57466c9196a57a62132508a72822ae5a8a9aba32c5e9ee1572c65a92128a7485385749914e9085d9820cbac64c4a29665a9ce10e2be6d890836d8d2c62f6ac942c7860a22037b1e2d2ac9661826d9ce6f9722a62d42dc599d236c1dc2b25399e15d444c795604395650855c2b56557c8f36cdf33437c2be6f8cd15733657d6f36c4991115e2f4c3)
(k 9 16 0xdf2d21be2d213a3056309d5b4db1851856a45a53b15d2ae2f56d3c4c30df276528ae87886f93a304c35642ec116538ad09d1822d4b31692ba2bab2975284df09315730c18222cc32cc5d8c78c92b26f8ae8b332cf144c1426f8a718527431e14e1cd5c4a1304df0598c337c748bd2d5750284c318e2ec9116aae830e504342d59865e8c79b1615751b50e714132d855a415730c6f9415d432db51872eab69590499cec2b32332196177684c355c63aba78a6211329c5a8df0b513b37ccd14d0e71beac9e20b937cac8cd5a458cab9590f12b2b49862b22ac58c44d5939c888ab86fa229d82e4b31966482acce8b28c3a765d9ee059ccf30e578b52cc2765797673a460c1977196789922ee9186fab22768885c4f1374c35742acbbaba2baab9763c41265d9ce2ae54cb39be2ba658a99670c3abaab9860e762c39d5d0c12ba14aa29be3164ec619e20f13dca28ababa18273a624582aec694130e7887899a2ce3c4889851ba22673aba5e8c39411be7c82ed870a2b3218f61569171334df0df16aae8f91710af6146646f8abb0e7389d957079614c317a30aae83c85aac62bc6699e78966b6805ca227396aae89d1820cf166988cb0e70c2996aea2617a22c6344984c59d575a10ae8ae9669d8ce97a91865824cb52ccc909333258cabab2619e205097a61855cc329c27cae95932c5a8e933418213a5998744c11162cb322666833cb306098744cbb1569d85093b13b564c30509862e26143e4b8b1a222295992cc22d5d58cdf57c8d0a28cd16f0bd335873dc3dcbb0bb39c334276a99ee1655b4b795b2c6a28579ce5a8275772c63065793b16616f48c16a27d7732e58d3b18954cf70f736c1162d53b3742c65783c8a115e5a9ceae89887487b858ce72d5131970e91ce5a95f4c45c89157415e738b79eeb4a8230cb7)))
(br 110
(k 9 17 0xaf8afaae33654caf96a51430c33c61911334484b50cf3c42ca69a8a625950899ce276264c91b61360bb39c53abe2aebd8a296e6186d9a6c38618648ab9865153b0852224eccf0a2986739be2a612326c64a7636c2ae3498619e16e9d95e0eac086992316e2bc618c91b6b286482ecc33064e8b539c2746489509d30c2544099a19a5aa22ae86555d1952d465c69a8a0ab95e5a8ab94ac4833d5d0b729c204b50a72f485034d450b7a8a618a2b02d893214a2ba1a66197a5142d4aeaca0cf55caf4e41be618255952742545395d1be66a222c834a9092a29a5944ab022ca668b29a52c6604534d2a425289d95318155cbba8a0b18c097b5352130c30cf10a9ae2a2b2a13b604444c4b4a312ca88899a32aa283dcb732a5296a34a4e4952ca2425298618616ec28a5060986b2b020f1121604c3654668b18d30d318616e60932a28304e709532a182b29862bc5a53b14a1866685b85b986a294e2e262430d81189654528618d351430ccd2d5871590c91867593b0cd65430c42aca32a334b506191348413e31d5f3345a94a054c43b1e679a639c61a8a6f86157b09d2dc6986d8c91d4275952ca17612a679111b61d629cb71a92f42724a98622216e5e96a2a85e989604312b2837cad2722f68883ab12c28d20c359432a8896a6689c82dcdb089996738c365c66c6d95318669a8aae94204d97a2942dceb2d4668698b55145145a8cd654594758264d3514444b519aae86249b0649d6af854cf919a699be748b6866c918e75745a95e19e1966f82ca6796a6999a3565940955ec3056d6145756514a1bea291a28a61c6f95d145654d330d67)
(br 102
(br 111
(k 9 15 0x599630598ee698f92da0f934c5182acd32cc2cd6309b166b6aca15628c1dcd30b194a5991a14a4445a9521975b4564be8a90a30cb30cef5bcb385886594a2845140c930455acab695b26c2cc1424285f2143b9465884295621c2ccf934c26c5195b3bd8f36c4444f832cad9b67785a952c18644db19208f36cc7b021492ca6dab22ca514c31110e0b221952c4a136c58c14d705656045a975324444c334c2845a8a52a42fe36d651862e218b55cc39632cec0859cdb19261d7534db30608b2b8a444d3ade2ca6445a88d2cc6e46455762cb3adaa983e5632ca5a45955d0b311130c58ccf1f24d855c9b09f4c461c6db161367c83c8b52cc62c598daa2246ada15a163166888c12941668896a548a998f2f660cef4ec11115461b0e1114e479061aae6084f8679663e42843056f30da518d1962143e5a558c2ac58c558d332434c234b333c284c32d454c3242cc4f95d1622c6a99b60ae93650986ab84c4b19f22ac3e4b8986574cb036d6354d115d42c433258c60996618cc86656f30c30da516d4e4ba9632940773049b0bdb325d4b194a678b495d182142618aeaea1de699633242ac638a993e888448b11135d41624d8b361c5d4b110a2249b0b12b452ac62ac15ab19920aa1622d2b18b89995d49b2842de6198b306142598294598a1316cc8c7ad2b198211e26c1fcb10a12cc5b4ab34cdb5955f)
(k 9 17 0x7582dc578cb48cbd1560af2ea16f0bbb3aada465b89d9767782ea215632ca2bea996e2a64f8ba8af93e09b13e428952dcb33acc917515f2541064d8a32a6156af9d21e27b99e1de34a0c93bd952be192ba93e2da2ea4d8ef54c5a45a42ecc93bc62cb1abeb285d55f284db16305596e6485589782f55b48ca99366382624d9921365e96357c26c588af93e2a42cc54c9b15d04f9664dabe2a4c90c90cb17ab19131311d2518afaa65b9d616657c5b4ae91a6787482ba5981dc873a4c91622f5532462ee2223b95633cd32d40b3594b715f2c464c9f15d15d61d5318716d5d4ef0aeaa657c9d8bb3242f4f718324654c9d9f2153324f10b309c91ab695f33c246648cf1f22dcd329c1a426ccb16e055da33042f5875945dcaf057aca4ed9515317755cc38abadea2851417a4daca60854d452b42ee57aea17a2bc5db462eed995355c574d197665d5714a9d89d95351419455caf5d48f6bc17ec38ab9694ecac85e95d2aebb95e0ab982d2a764a8659571772fe9d8bb96f54d4509516f51464b2a30e6546556f28a528ab8cb17d2f5756740a50c11065eaeaaf8194bd1591925dcc155c2f457a9a989de33c0518ab95e5656506515e5b57528a47808f57d752f5313bc509a60b797e888888c14ec5956d0bf2f45eccb15d14d2723056532a508444bd94a538222bd97e14a658a114e5482d24e4609422f429ccb2345a97557c111142bb946153035902bb8325772a6b784a8b52eaaf9424786ad770a154caf8694ba95f182508bd5bc8714e698608a50a30fa0fa608ab93b1452945f4c3aca478d22620afa6232aea5e89896f32cef0650f232eba85d5310732cccb145163584aea7608f30e5281024e92aca8598b19022c64a95d59457432d632a6ba8b5444b73ac0811957516f08754c15e15e47aee5b4a2aea182535313bc234b53c4c3))
(br 90
(br 116
(k 7 14 0x1667389882cd5d2ac2ae61c4eac6d98b355c6cd5b2a6a2936132578b38b32c64c4b939c2ba758af2dcd317a2be058cbd26d5f1728898e0b30738439a6598c098eb197227657817a4996e2be54c9b0d32e4eb15f2945f42e239c6a56505d8e25eabe55d751c92762761a6ca9656a44ec594af88d1e57157430e5ec5dcd3575814c4c9)
(k 9 14 0x57d3113124c4c4af9862cc27c18659b021415d4ad8598bd57c2eab6aa64d82142cc7157c4445b4caac25484f8b789354c9b574c905483e93124c9895f2a65b57526c2c6a495b2a657581324324c32dc15667863855ca9ada26c60c89abe4f8af8b1a7654ca932460c26c58ca909b3053b0a108d32c64abe619be19216212664aa61925b812a6048f2e4204888b7284c30549926f85b9ee69865832d131f4b68ab963302246aea621965985b5390ae8fa4c45d91a26c549861134e423c61b0211e272598c35b42ecc0a6216e4c4c096d574d30988ba34a15f16360c359666f91a116172658fe28a6041dc4785992a5c8254b94c43ac37d310952e48709530cd316e608568698ba936574b3034cb344c2ccae9d6c596704089534c2aed291a26c34c694c0b1659c590971a60ba0a758cd35741a558521234b32e4664595112c21865b55d2c24fc9b6045ed9504d986908598a48bd98b166ae889a42b0b4a09f17a31e5ecb326c13659abe1d630c3b8810eb0eb62d5d17a5baea2ba548fa13f2be16569cd2ac62c6132d49815fc69aba1a61521ed594ca9a6c0aae2ae2aeb685d9c934aaf8725a52daaeaea989927385f42cc234549966f98613e30c9d84d8658af8c12cc7d3ac2ea6155f0df5753132448c32c3e82ccdf272b691a17d0b30fa126c7898afa89996af844c2b47d32ca9049898ac6659231764d8988654ad2a448c8d0469962a42c65495f2b57d09326cc315d15217b2c656c5ed5d2a63e9362620bd352645315d55f04c45d0e22f43faea0c39026189b2ea2ccad07f3056d324e70b1abe2da5482cd8f16d15d57c9316d4ec58d2324448c2cc5082f55f2047102cc992a57d14516d4e44c8c1234c30b695d234af33cf1))
(k 9 16 0x4d8bb1d613b36c7482ca89a424e4e71813c49901429c9a62725d81f49c8bb2342ecd330425c5d5392745a4a939c2625d82d2b7a6208f36cbb304274aca722a4ef1691a625c2549084398225cbaade1425d8af8b291a142244d34e4272142b4b0a549d630261c39db10e70e757c57ccf5d4f130c0e7274b90a11e248830ceb18336c214e70cf18e78ab21596749d8ce9ce66da917717262cb682ece70e73125b9b657c618489a675848a62508c084287d13a759313240ceabe658af99ed0830ccf48c1f41ced09814c4c93c5750a919b2be4ec34c66d2339cc1ad23a41ce31257cdb1a64e86d8699ce5486d9225082a4cf0af2622547b9a619630c32ce73ac7491a1962b2678619ce78839c2a4eb1d44a857873972428738eb15e788738a91de53992c289084d8af9d60aa5b8d32844e48d1215a439c3a4cf1b60e7564759a64282626d9de1b6509220fa64acaae8ae8988674eb0851a6738e9574c68aeadec282dab49d61a62ece75d412334c678d28ef12a0b28fa7590a6daba48834c19275aba1de5741a673a6233a5a4eb2145b58d14a2bab7b0a548186afad257433c58ce72ce1663ac1667584299633d310cb0ca61abe0cb3ac30d313bd7505d4cf57c953c541))))))
(br 118
(br 162
(br 119
(k 9 14 0x17d346ad9572d607304eb469d9b65dc4d9762d66386386d9b6cba9231c5dad61aa1d23357757411aa4adec990616e0334a127c49ad65da6616e3a4aca7619a4f85b89f5dc7397613e24cbb97e14218b142529761766284f84989d14227cbb2e462c214c514227ccd0832b2609b631d730558c0926bb85cd7752467cb78adae619a5bd7763cab9462b22ec49849b225d557093604a4aee05355718266aee508498cb8f223413e5dae6126c08305591b6334baa920db19a2b236cad52433460b021761aa668ac982b98c08caa925cd752856b0cd32265c6957f1ab1762fd7705d9b6335730e7ae62ae5dab29d8176ab9b6564e730c28c6685256b2ea19a4cd7f2de0c12de6d86189f14666ae616f37c30c30c51ae666bc2508668c097f30a1be335d718118f2926f86299aba942c38274bf1d207f18118660b0e6d826cc128c1aa6184f98218d136609b628ccd0db2a40d52acc10a515b2de609b62722e661ccd13a6184d94618a1b6668c317e5485d474ae6524c71e44e4304d699a199334b7ab246b9a1ce17e126548a363d410e90508b72a4db0559525f8284db3342f2284a919a6182753b042b0a17e1426195a5484998e0db18650861a7666b8213b136c799334e5bcbb8c795762d6d64553)
(br 112
(k 9 16 0x15306449b0a32855305355326ca915308522cbf2ac62cb593e1362923a4ac8dd5cca3302bb88fac649849936a98a48ac92626cb596e30a524629674bc1793024d94954c1d2a4aee5598e2a64ec54c629772a6b9822d5b4eca495715308b10eb9aced582d48b08b08b53456952509461260cd5dc15235b1ea988f854942b38c09492e62a65dd570ab9532043a48b0a9142b9a760f22846385095249946cc85dd731770509d2302ac936179142bb946a9854ca955c2b454ce92b249a361be15a0816c4b51a2518cd0a48c528c8f89331c05dd7928cad6446689da5e1775cc50ace17e17728c28d732848fa9a54ac6678a685284287926cb7146284322a98a994255820c4488f2dc10a679422822a628249a9a1745097231e4bc21c535630978f239ae620c50420c792c6a997e23e50455c338a0ac6678a097215319cbf2b4a908f96e1366693a083041952a99722760832b4cf142b18a999a2a627c54d6331428458d532fcdf0bc96f54c2444f89d0c528d731532d65cc930e929ab194931cdb04eca73345b89798a0851391465284295d284c504e8a1534284a90a94e4b936c2dc6d8b99462ee21415229d3b5e4a48c8aae2e65086448b30ea6aa629a1469d92f0d5a9a5bd5358cbf3ac0b391658cbf2d44e8ae847cb559c791494bcac8284c08229792a4670db0a928d1b0abb227245096f0a9575630bf2ce4bc604ae94211f2fc978872a48b14111a47c21c4512f2d4910459421b64bca92742a4a98c8aae2b20db47d532d655ca119b2a65acaca922c6564458bf1469d9be568bc81722fa34b365dd6715955d1f1732ba2aeb69594ec5743725a981152b38bcaae564934e45dcb581426face0813355347c2742e4c719ab98aeaae2ce2ce5045f859c7b1e51f0c8879282b392630a30ac085cd912b411f1b5850892b435284a9534c3)
(br 182
(br 98
(k 9 17 0x3c91a0ee5c9760d12ec9117331c14a2ac5989f44c294bf3c414a31c7966410a05921585684d69a9372614813c4668a98a98e61ce615410a99e239c9f2441026f5ad1bd61428cf91cd664791991a9332282664e72042d6cc8a9b02c2810e3c89b172739f25aaea1764c8788d09793722d41e5991a2ba8a92b41a25dc345533c42ae5287393b2e6d385c8f92e22e844c8d1e24f9aa0e76047c96a60831e8f84f97339c0e6ada76c997f34e4bc5756b11f0c163cb78d3b56356b98b9b32a986d82ccb51a73565fc2ad9344c5d9ce16a15a8f986b385d8b389d8e72d62d4a9a2660aae0c317673889b1e3165048faa65cc3325a96b55d7580414136c9799b08739c47c6acd99ce61839db30e730d7759c9d96f1775cc67c33ec786ed8f28cb99b65dc5dd672eaad85f463ce71862facd9b610e366be8c359cbbaae9c844d5b18559cbb8d5aa6185684be98f34eb18b186aca930c4b9f219a2a4d9873a7e146ad861aee58c5d55347c1e46e4a955c19a1e5a91f22a5730e68f934a7a4310f970433428c3c8c32a66d88da264bca96054d)
(br 143
(k 8 12 0xb90d52acd537cad0f2569522a6518dd30c66cc702d4549864396614d30c14626c61952678d564454c9c854cdf30c116305a733c66cbbaae0b199e548c318e1866fa9a1666a97e0a31ce5dcc309b09b1e2608b533c6aaea1860ba986598ab16ebb84d8a315627c5bb1e2722ccc8a7613e26c5d4ab0ba96a6182049b3322dc54b22a999a17e1825c84f9533340a363ccfab65bcab85d5411756455326c2e42a64d973186638ae922304b719f0cd8f22b655c55d5353591069d8f1e42ae3ca9adc9a50b3a722aea6afa29a186b38b3b2618f53456aa6a08dd2a4db)
(k 9 16 0x4bc5acdb2c654c136302549b6498979ce5dc64c978ad96b61c3346aaee9d863d7533d971b614e33d2f58c4299e33d634bc6d8a0aeabf86da7e5dce734a5f4cbac664c25e608d50d554d8f1a52a65057f2ba5dd3b0992ea305490c11e22a4334b50cd3221865a93613b19a608dc9993548d0d116abaaae0df4ec6a8b199e09d37c5d8be9822c6549b629232219eb1a7651839ca6b1e2fea99872de8986a86a8a958c5f4a99825352f1a7153182e289d9aa4e4a699ae096619b56ca983355306093654c2b5911532a4db15333c33ca98b7b22618644cd5dd5718f0adb2616ea98d3ac630c27454cb19524d9b62a63aab1a5e16a2ba6a8d118256c14e608c316aaba267386f86f96607f16e5c8549666d82a4cd2fc4e44e4cd30c2d5bd2a4df19e3343c4d10b5305c51572d62d4bf9aa356d3a261aa54c67a5e2ae61cbb8569ab54cb185a9aac8a760cf1e4be8c7aae54c30d6b44c9784db3e3722a678aea6085f8c71861866796a0f12fa6097534467c19e4da5e13654d752b4061ad66095327c30485046b9a6e43c5752fad38b5335495e45f41a22a59154c30cbaaee2ae36cb585d59154c8503225999e1366d8c8aa6abb1e15355c9c9756046dccc99335619132e61aae2262cc9c82a459aaec899e11319a6188999eae85055d0ad1410f2de8a090a69cc8b8a3046a93936d3b06ac67ac6d3826ccf4bc36c89afe2fe69d530598c344d571130cf4bc2ec8999155dc50f116a5044d8a996363cbbaea73b160c3126b586e59b322152be8cdb665acdb05759b2ccb18499866782e45f8cd36c2a4cf33632261aa60dc8dd63cdb25e19e70d6b0a954c644c30498dd2a57d60436c1332e4c12ac3046a8cf2cc37c7886096a3569c9860ab304598898b333c2c6678679164ccd59865484683f854b665c8dd08d2ccbb39d67)))
(br 203
(br 98
(k 8 12 0x1933025acbb8518db5cc39d750899ce2eeba8db6144ec6057f604b993b1ce7487393b44c5fcd39b61734ec33577177276b5b32ae81cebe9811855d55b08dae65d56b5341b628c59896116458b51523c8549b6334664a330c5c4236c786188e5086f8a91872d46082d459b66459ce12e146678e70c136d7344c2ac2cccf14639c28c66986bbace1750a3166bb8898b3146b999e28231e35ab8ae66d847cbaaee618bc8d8b1e1be6d8df63c78aea24c4da2612626d8f1b6b8836d8f0db5c5b309b5dce72d60c136c6a8669d29dac613e09f44c27ccd30c19a598b193b28c5d4c333c1362cc6cca71868985a9d2738498c597327c27cb317526c27cc30f9186518b58e713e28c7336d57)
(k 9 19 0x2c65dc5c9461735dcc316b16b30c182518518c358c58cb333c30c58ccf4eccd061858ca50a115a4d8a69866794619e30cbb94d335911910e72b43045e4a697173426cf9304738a698612e2e89f1f4304304c313ac29910c1214163644c32b4a10c118e29a5c820cb92b431c5c84d95ac8839d4d30c790b398e304dd09dad6362b396311f31ea6a826d861868a76045a92619be292322ad89daba182b78b9ace142504b5ac66782e57919159c5985c8b18c133c25cc31670c15ac9f284304dd13b504db061af20b3614bc860ae2b18a6ae65743055b1a718d1bab8860b3663d6739d13033c61af2b58b5ae631644c598a309317328c5988b33c5ccc359d2f0a4864d4936c3343355d30cc7ad62d6a68a48274e957577089a765dc08b30d1317936d6b35a4bcba9910a90db226aea9ab98ae85d56b30d6f0a49773a49d85dc4d9d27384f99115d0a9644db2855b0dd03caee13ab9861ad6638e699909b2749f99a12e10a17344ce717747cd117313e5dc73ae21335cc4e53b2d65bcc30b5b6a25cb98cd1d62e6898b591330d493055906696634463cdb1d62a45e4508c7a3e1b63ace70669b615a54a76c885bcd29822765181e54931c654a689d97731ec88a4ad61ce89952de8678758bc8898cd33c851863223a57708999e49ae60749462cccf1b619a619711ba1b650a920b333430cdb4ec3266086e4db2a4e769c2266a8cf19a31cb558cb7))
(br 210
(k 9 14 0xc0b0a34e30eb5aba276535771870bfa7e16b4fd9f18744d5d17f6b497ae630eb787487395d1c13320e7725cd5cda717d62c5fd8506d92f1ab0c13a4e73720cd1d2d5a76d3af21ce2e66152f16f36c9d873a3e398638748c797f44ce711f19a678c32d5630c302ed7f39ce9045ad630c6cc2d57f0b363ce744c68ccaaf25acb7860ae258cbeb7a0e75e53936c5e45e57d0c35ac3a57762c17d36dc91c939cbbae6ab89d85299e27633c4f8c129a66826c9d9762fc558a318e2726784993e7485484d8c793e7385a89f33c33c55c9f5ad130a30cf9461be89b0e1469f8c784fa7eb989c863d1327cc107358cdb56c5dc614c7854b02b5830e899a72ee6b55d25e6457311f5bc1994bc4bcc15ccc593f0758cd1bf3057363c18246d735dc5cd6f56427ed997317d17d44c21c74b0a1a2ac88f8e726c226b9b223ad8f07586e93a2d4668b227eae86e9529d8b98304e91543346393a1595cc66a36bbab618631c678d39590db6cc2cc75aee4287c8a914d3666d9421660a933c5994234e30a10a54942142c89b61523746a926c78152c78c11ab5fc5aa26356978458c13a4e70b885ab0ad586d95216a614ae8a956c224c88b533d3b0c30cd3445346195231c738668a963d1f58cb7)
(k 9 17 0x3e4e0ae6c08c0af21a7605850ab09304b90e3351f2cc24c39c872ec18f39cab4cc36c36c599ce19e2a4c12ea22c5f5811873c45a9ce2ec9344c1ce5d8bb8439b6498cf0db2fc6384fc2d57521cbb9661ce45ae62ea5dc2a4932720b5152498374bb9265dae610e302979870b52725e42a4ad1e412633cf11765dc272438792d57539c2d46f89747cc359c32623ed397f5c461cb8b02302bb86046d9a71e26aca107590a26cc284285a9363c58b0cf5fcbb9ce31e2e2bf98547d7503023c9867385e4c098616a61ca0966d5849b1e17530d1f59c2ea16a1b6c296663c6154d6c43a2535751756ada90d4b564e595089926116618c71753ac3a6509b60cd2d433d2f05f986b38db2cd810b30b36acc3ae2302392c29756642fc89889b1e16608b61cc30c36ad2f0a136c12661ace5dc63af2b9aa61815acb3824ccdb02bb8b3b1e074976bb9131bd16ab39756141365685aa2612e22c638eb24c63ccc8d59cea08c986f58f44db95e42a45d439d330dc9ce605132d44ec735f421cba9130c713936c31c7367d7356c5f43a5790c12f25d4749ce0c339d670c31c925c5c4a91753c57302ccf12d6c29711675d45f55b1a15fc37c78af22fa5d426d8f078b56bc93b0eb0cf3c4332e4952b9b4e1424eccd11c3ac3ad850e70a9614db1852cc332baae616769d710b30cd36c3c4e75e45d0a90499732a4ad9b60e730cf113b0c347cdf13b23e668e602a4b912f26ce717e37c21ccf2cc2cccd0bf19a09724d2f3ac15a1e2ba9ce5ccc32d56305d9f216739a54b026645cd7d0a92ea665bd06eb6ab883a42ed7539c678b8873b72226468ba837a26508bbafade85d5bd30d7906daf25ccb386d9670db2ceb9afa9c8be889826d130f93a57939c678b39861133e43e567167665810c3113186664e70f933d750b39ce33c61878af25cd712d557))))))
(br 166
(br 120
(k 8 16 0x5d4628459752849f09b0a71561632a6538ab2ba458ba95d27cc50ab2f4e70c4b4ab6952614126bf916574575750baafe13ea9922628629aa739662ec5f82944bc4f9535d5490525755b42ee2f2b68792364285b57558c1e4b18a12949b0a1314cf33458c2fca50dd0dd294ba852ada14255cd51c42ea57cab850ac6564668ea0cf11e5e8b30cf24c58c3c8cd28452428cbd152335572949b11b0489ce2f5752ae3026542f2baafeae8bb99a30e60410eba97a04397aba9ce2eaab8cd5b45dcc18605c10a95cc2fed297a0e7302d2b0a978d895d59c22cc086797a30aaeaea33563314c30b685d85093e29d5f3342f45f8a137414a5498602149b11ec08b30b35642cd6d61417e2a657cb3215753242a62a6ba8a324c11650851ae62eaab8bd30c2ee58cbd2ea152c0a5e2f22f4c282fe614cbac65ec6157517f574b31950bd54ca744c5d45fd634bce7314eb)
(br 156
(k 8 15 0x8f9672a4a50a51525e8488a931418a644dcaea0792a42f25e8f95d423e3e4ab8f262ada16d1f225454b225f59517d1756458133431c6e8618cd65460430c950dd2f4a51d51a904a972d2ababaab20f22b22a5b50c515915d254488b68ae92a4e8c50a31d5382b69812b24298e1c11812557706eb82b6952d28528c512a12a5757d152ca9c20a92aeb682e4db12a23e36cbd0952fc61854966d28ab81464297a2a5a50e71a52a6978d2b06c08498e717ab695b60c518b6986186b9b3e574bb98a14a2545f4cd152ca8488ae8950f25c85f4db08518aa097a2fa2f4cd5d4eb)
(br 174
(k 9 14 0x9b16330c5d844cc198a32e312629b6758254329722842dcd50bf97212a5fd133141130a15d4e731416e508c198a6d9d6d28bb833a6192a34a62942708ce96319d17a758bb9c247d411a51720a12e5850c3149285951771772c65f8ca9b609b54c30e50986306bb8614a158c9516359ce10428dd0c331430a508ce91f18a6e85dab64a8bf60c2e41765090a197654950a99ba504c536ceb02e4e7694504c50c534a508bb873ac632a1424a8c5604dd44ca90e10e13242dc70ab217e898638c90c92a43ad49375731bf65cc70a9284e11de1131d6ceaf60749c2bb86a4dd0a1385131a91c22e43526d98330d6305cae6acb4a4a8638df1ce1861b15cca4aee2ce36c85384dd1426946484a9c224409531d732e5590a91ba1526f8e144c1b65ccb90a137460cbd9632dc4dab26485c95212a709d6c28638c297215a6f8ac99205c92a6d8c93ad7515917344c0c9142ac98658cb73549d02dc850b1ac28892a16e16e4aa3e186628254e905baee8f84298a328328292ca9c21c22ee77b52069385811492a4950bab0269413e1465fd77695a91815e4c5159354a10ba98a2b26a8f206959b5657530208fad648c950ab19e30d9b04a9c2a9b2a1b12c2292ba8bab6a4a825454a9212a166b990a47c254ba942caaee11f2dcd532430e3bc564525955ecaf8ab8aca2247c2f5a96949502557747cc55f4cd)
(k 8 16 0x2fa5ad5900c4c347c5eac62c6508c89730bf1b1322b1a3e1de50aee32254825eb19591915dda514912a6444482c68f92a12a508c885092a5eb4a3083a54904d8c358d1f1e46445dc47d631e4a92942ae4a88f9491945482a4bd8ef254a110aca8bb859859a3eb18bb9de6a8284ce97d051186649c20b19925f4e152464458d495ec5dc8d93f142778644b91227c85245092a548112142ce97a2a4a50491af1443e43e563644754a10284c30bd384549428d88d9f2c893f794b08ab8708a13563242f45099e8d93f6749508f152b6b4a0871944b8850d289f2847cb821c22e650879254136509a52a4c56043a464861da91f450828c493022cc3bca12547957905f46492adabaa23e2ceeaada02dc916449504ab223c82dc4da3e2f56d11f0f2be9f2052936b68ef0c32542ee26d7b0bc90ab684d8c33bcc90e4af63bd7d142a4825479079214c55d4cd))))
(br 174
(br 157
(br 106
(k 7 11 0x3bcaf9861163326d92211a5986184a9223142b248ada18673d8b2461d2d39772455f0d2922bd97622615f284c30bb156628bf05f88b30c2da4590e599e21221664684896e2262cd6d2d41864a82cd635ec112254c31b65b833c8d5b4179284c33bccd)
(k 9 16 0x569be186708b91921c22da14626cb09c22c66f97e181284db14144ca90619b61866f92219a19a7785b97e44cb71de6686699e2b4334df23460c2347b2a5e102847b33433459adad285b8b697e1631eca937427e598b693a1771364e9de306549920bf27464832ac393a3249f9761be16d3ac60cbb9873846797e14639c61d5336c22cc3a2654b0a428b98d38a158c9f9870dd0e71ba30d871971d2b1af61423324fcc93bc2a41b660ca927e58d970eb0bb244284a08c9113374a957c2a430c549babdb0a18667462cce8e15dc5acc197366457c709996a46758505f8ce99acc8ce22c1866e99517232430c674eb38430ccd61c2a46e86e8b92ec5f8758a932460cb99c211a66a7e23e61469cd791f584614548e499a888519d2b1b4a4a8166648c39be51814670b4a146cb97b0bd5b4c30b90c39beb685086197717728c4db320bcb0661b0e1469f82c240af2498cf9167097e0ca32ea483325484392a2cc9fa2227e12ab190ada8cc8855b43846942fd9f5ec9f96d584cd0932c21426f8bf1ce1426e8cd071152142708b72da67a2616e3246f9d25a8cb8e92c22d654cb18bf0c328c8b1a760c2dc6d8668a30932fcc361c16e758c19662fc738db4fc65c18651b0e4fc3c49f844d872a4690df0bf1165a9c20b53a4c389fb064884fc8d3360113f17e17eb18c18f23a4c91976545c8e119ad08caae20b524478b526146142d5971c2c081465ed9f19f654c1ac26a467d851d2b18c08e70bb6a4715850a91763359d2c63c82d4e90c344c8b05da821722d4e71391e2468a34fc950df0ad3062fc9c8e92d467444c51b4a0bb2d4e905a88d3a45dd9d6149105a9d2615950e9122c084a8bb1951817143c59d44c2a4489b60bb2d4e91546749cada2ee0f24687888d2ee5f5390ab2a6166468a33a4cd664c5))
(br 164
(k 8 12 0x74870ab23acdd2fa19258cc0aee177285f52144697d334334f101c2bb90acf8db0f144ca90c38eb5dc3ad630bf30c19a61858ccd33d1308f0bf2b423cc0b8a302508af9773a4e11132d62d6e28cd5b41426bcb19c21995dcb68bbac66685dce13a40a1384c30c333458ccf44d952d433c57c2843745093a709b63025dcb686dac661828d7716a7481e4ad1d63855905a8df30c5acbe9b61792d4cf44d8504a9863c42dc1ce619365a85b84db367585b466c47d6d5ac9b0918ab32e2f6678c326d770c30b196630c2557d1972d4b6aee5b8214c909f284ef33575)
(k 9 18 0x1755fcc335e2be5dc24c5c8bf1921aa3062fcb50b55d42d437cc51673549103158361459cb52a4c35b436c62430d755b43ac33c759222eab686296d30d9d2f42be54d7518518ab38598314b6aea61836cb92a430c9b58c26c26cb52ea5c8911e44884f8d27898a1225b8ceb4a6149118a2c2624b92a45a8d5624ba99d18a5fd6d44c44c58ccc869d6d5d4c50c50c55d4db3ace708512a314e1504604cd177564ab86a89d0b72d61423065cc5eada6d99a0a939c5186a99a037942504a919a6dac617e10a254a09b61b66685e5a52e6192c098e1265a9c22c65cc14eb1862b367385b8234b996e16eceb4a1ad2dd9719d5b45d4674c516ac48cd9896042a414660459ae61ba4996e4f82142cc53ada6284a9520b336c6e8c516a254b70629b6c49cec18b982e4a10a916e6e8c96146686696a0952e45aaea17262abe75a7e1533ac274e11772a689833c78b4aac816e384db0d298616eb18d2b32bb9755641c2ac9135ac30e09373c9d159614e12eaa9ae62260319b544d6b2b261865d132b213e66c314c3384db0ca98916a708ef54d574dc37c55cb518a2be0cbae655d9511f5d5773343741ba62867ca31b630da55cc655111771860cf62d1110a2f4b50c518b2d4ca867aeeab9c234a06db2ad2977254334b691b1834fc4fcbf2d42be46cdb05059d1268d97360c4585b58317339cafa7e6281b68f9892e60b55b4b760c5cd9b0cd95b2e6629ce2fe2e55f2a65dd753ac2142e5a52da11f3c46a46a4b91a930da50dd6749506d92a60ca98d290a39d9556539)))
(br 186
(br 102
(k 8 15 0x5d86552f2be1921e5592dc2c617a7596e5acaf8db5b455c7586dac66285b4db3bc1b617a61833a254bba222f5a52dc30c34a5f5111332f4b765d592ae31537062d915b45b95f05ccc34dcb69dea985b55f0af9361b960c26c8faee5cd6d1de3062da979773155b0bc8dd8b35dd5f18aa982dccaafa12ae68ca9e2aca7213e2fc33cf11661666482cccf2d42ee558b1a464bc09f2947912a3c4cf0550598f63a4955f448c27cf10892d64cdb91e59d1660c11e5790675e119d6e4c090a16b2a642af264ada042ada648b68bd8d6154791125a81d652b3a508bd8b50811825e860a3e284c326c171214c906d4853256b074b6a254b52fa19326626608333d6b2c6daaee12e5cd2f17d16a61af607917736ab58c316adc9735b4b716d0a32a6bb84da461425b4db03c8c1284c33bd49)
(k 9 16 0x39d6d54c34a284db0e72d53f03626296673a821ad694e683c899afa0b76144ccef2845c49b3055905aada3c425c314df15f146a98c537c18a408f939c39c5d926b68bd0b18cf31458c2446aca99635b4c539cf1504ab82da604b70db0795b4a53041be4d821c73936b696aa48a482842ecef4dcbd81bebd8ef0795b4a5524c156418a2d4e70bb2f4344734bd0d16544cc3c92aac9534e4c3067816e67942c78f105b57f136598bf8c557c57d6716d05689f3a24886888130ab684896d26cc554c0df2e55f16e0f22c654cc292262858cc530a30aa98a9baa3e45eada5a9cea08ca8df2da16e0e7186b69be1792dccf2d54905e933564ab837ca519e35654c26ccf166b684d8c35ec584bb84b94a19e5a8284db2145d96ea4982898af830624c2ecc0ac27398a5a8d12cc5d8c31ab3242cc5dd7f2f418523eb698a5a8628c92e416a6285aada2da2d469cb698a5eaa60c2adaafac20b51925b4314d1172738295a70e75b4af8649362d4bd58d410c516a9b82cc5a9922dc0b79666496ab6a9217713f4bc61ada0c95642845b45dc9f325492dc2845cabe0c32dd3705aac227eab98a0a56245b95f2daa998208536c4082eead873aa662817f314e723eaf96acc86292a10e2be10aa09b6564a997a0628a35dd41059abe3156d15f56428d5b0c554cd14e4eb))
(br 156
(k 9 15 0x2765683ad592b655cd102dcd117e26c40ab61a246c9fab211a205573345489d8b39ce2f417e70a7e0b95e415221449af22f4bf0679468f85facead8b386cccdace61aae04dab68f833c7755c1662c90a2b627eab97a6696a2be2b657cab99104d334a91f22ae59c59d5b2f43441bf36d7357c36d8313b06ccb336c47cc357d410bd0bf1b6758979834ec33d911731d623cdb19e4bc5fa76e086d82e4db67c1c29d99f2ee5f8bbb228fab62ee17d1266198f3366daae38217a598cd89d182b98b9b660db1465e9860a32f4b988f986df833d736642ee61a66acb4a0678db18666aae0c355d3b18f2ae9f85cc61c2ed3f3329d859aae47cdb0c396666abe18933663d57282b38b9860a224ec4ec30dbf1bf64c99863ae6ccab2da82fa13ac89b6ab8c389d3224fccd036d3b23c3347c99147d5b11b27e19a34599186acb2a5284bd7302cceb4bc2e4db57c1872d55f13f0db2f4b7baa05489136d5f6954103065e9467082f4e14bc244374a90dd3041f2c08e13323c9b614634a6d97217e2dcb98c998f2e64bcc19261934bc4bc5bb060f26d99928ceb04bc54b2a5ddc1079754234d10b9b72654f919513b6ed993355b12306690e5dd5b18730d6709d8b999e48ccd177189366b398610a3042a4dd18f0b930c28d9b1e41f2609870c10f26ed995f42fa668c359cdb55cc5)
(k 9 15 0x163795492b655c5244cc33c61aae45889b0ee284bc57d833ad3f1532ae34625ed69e533e9f854d1f25ea4ac208518a34a5c8a54fc2be4bc3ace74fc6196a55c1665e42dceb0eb4bcb512f30c1b66194aa48979831860f92fc898d2a5e30cb5089aae1665a9a72f66285852f2c6c2a760c355cdc88d033d135e4598c32d447d8515716a61412eab82355730c779aa9d8a9a660468bb1de6a9720dd614eb0e72d53f634c106295f33a9f83e53f5842c261aae18aa98c791f33aa483045e83048d25e42847d612d45cc8f9aa9f862d3b694c883169d982468792944ecb50ef355571331112c2304a508d16a6aaa62c208d0dc91e47cc111f11f304792945ab6aa4b1a23e27e16326c6298216617630c8d1de6a84d9b52c635462a229d949664cd0b38c539c186b79630c360553073b1aaf899ab6564ab830464a261860c107737cb544c2aec6ab21132948511f067aaece99ada86acc48cd635950c4a26c2a920e70689cec18bf3ad3f1950b327e33ca518a2c66a862837ca51a533262a260bd3328985e9465a88997e14aac8714b564430c30cd10cd22624c344629862fd99355574ecf1))))))
(br 162
(br 110
(br 112
(br 97
(k 8 14 0x8b146588388c88db2b25ad4d28421c31c71146b78509aa06297e04a98ab5ace578388b5835ab212a698c735456465c315c159c60585534a15741123e440a9a2b23885659d1852ee655972feac942266e08b5b2eb996d16d55c32ee1b3ab38c55742b46a91f16b25e5385091f1965b88f98eb793a25e5bcae99106797d0285c15ad730cbad6b2abab3809f12ae2ace38b025a8564af0d31592bcb115a18b2bc55d1f2741e46149d33e4bc574674c0ae6254cc985564a108713a2842842849d31c6845b57d0956cc4bc24d772744cd592bd670978274beb622ee9995d59caf31459430ab3afa5aa7215910215a1e440942228508348ca9425690e12a2ba25469112169114b697d204508688142ca90e6d84488d27c408924e81ec4193a15e4384e8950db21ca104b235390bf05095d62d952fab1829ccb0db191204a10ad12a2dd1f0b7095574af534cd)
(k 9 17 0x58c0cbace698a32545095e0439a658d672a4cf1632b215a6d9961b62ee5185cd7734c28462d5958cb7051ae636c28d673143142849d8c533c7382b4bf54c2a6ac8e9276314b70b199e0e62ce4299605b92627d732c654cc716f19e3160733a4c593a5b9a6b585f95d19b2d619e69ace549160a996e6985b9d639c10a679531ce2ca33cd327631eb29732da575531874ec31e678b68eb54d6f67452462c8515e24d6b1ac1a65b82dcd35ac0bab5952152668b7854cd30af33c6590a33433458d2f2a59502d669ab25b8cd196ae8b595331ca103025bd5334c66b2a8f8b58b18e767c30a5cccb4bcc529c2fc6784f8b392610a54cb72ca32ac794225e62863ca9b2a362b1ace6794639c39c9b058c9354cc709514e27c0d65b89f0a996eb995d0358a98e6429025f82e6c08cab0a4a95d17716239d7d102629d6066195102c78b78b290a1ee302c895d28458c398b1b228f96ea98518c8ac61dc5dcb296d1674e4654a9087604aeaa649855d531632da1ee6457363c2856f19f195645770a9126193594812bab388f85495d27224d675f4cf34c302c583b89515259c870de15e15a354a10b38d62848533c18134c21ccf59c59cbf1ee15334ce924c34c9b5acb5016ac08c524c3025dc9331d530a1292316c782a6508ca8cd3a4628bf28c3a4298a10af62c5a9a614931c9b5dc674152ce9633162b2334af34c2849b5acb70bb97318a1523356727ccb1ce99854cbf16510e6982fc5490a6d8af0b290a2e6978db0db4eca3033c5b8c728c8504a89f36ccd19519536c459522744bc9d95e1462fc428b995e7586d8578852dcd30b199e2fc34cb71d619e3ac31ea985bad669aca0a52dcb29b60b1946978cf2d657851a7639d8b1ac25e518b984292f152b59960d8b1e21ca318f15e32d6333c7385685f85fae628c21d65214274cb36d670bf0e70b119a65ac610e27cdb0ad13a2a5530bb96e1932de2a4b754cd347cd1))
(br 182
(k 9 18 0x1b6132738cd93b37c336ab9772de5cca998633ca51aa39c2a4db15b2a65b8d308d30c56d9f30e688484df0d1152678b71131864c86794a36c499132a45784699a2742bc990699326186194a7c8724d102dcbb2bcc98df664d55ac2d615e34c9933c5b8a99ce15a264c31aa5dc44cd087389330c5b91aae8618e74cc2344c8d11f215e738d50e73046d8608458932341be468c15ac6d98605d8c71863cb321b6a48f929436c0ccae6b59967c8c38db2ba4cce72a439cdc96b1491a2678899860a55ac688c313a7c86089d354b71f436ca985d8c33e45acd50d3186644cf04d9860bb30cdf08b0ad1367b99e1866a8ae96e16e2a4619b69d89d8548e2902334528548fa6792f0cf27c1aaae8a9965344b589b36c72433c6aa265b90a2ba2d6898d32c62c65acc30b293219e2659d2727c82ba899332ec618d3354af06f861b0e33d130899827589b1872ec344db1131b6ae93339d8b0498bb11319e658679a6b58578579962ecc38b59a22d65a8df3e4264689b619657424c5d95e09344d8739c2b4578931711be0678bb37d6b55c22caf2ca468569ce61ace0af1be678b193b2a6528b715d36c2ec609ce3462ce484699be2dce49868f861ca92fa07c94a5487c8c32d581099814e7c8bab587cafa3c832cf92645ac4ccbe9ce17d14ab599e0995acdb2a45ac4caca0f22655d6741ce548e213219d234e709936cb290a14a17339c2344c8f924c52b1e31e6782957730c574b7054b1e6d82d5851f22a57d07c9992d4264c31beb2a7210e05495e7392615e36c9f0e72dc39c9930448437c810b19be30e7386f94a548db0790cd1e24085ac7930e909860f220432cc30348796a4b493a0fa2d6539527c826ce7054ad67c82a56b36c618d49024ca9a03c986578458930932bc4c97e14a0f22748b16e2ba08d3c56b2bc24c24cc127c2949944c978db354c5)
(br 105
(k 9 17 0x12126cf921c2662b67c95e16a1d29999a0af0af1dce93160733a42a42d4c0942898688e916a29ccd08984a99ab2b167cad60a7335532dc2bc898b989348424c469950a762d5717367c10e2dca119555d6f16f16f5cc5cc47c50adec88c08d9b2236675ca161d530df04596250858ade16e66b2e10e2bc2848f89354d6716f19512132259d5328422cb7a3e2a659c9369c56422c409421422751f16724c59c6fb6613a2ae458a702b86b37c439422bc49ad6cd841840946142438ae95e24c176b38a10b3afa146498ca9695acaf06b1425b85783993924cbf3e57730c1522a6b79532c6c78cdaae4d9be18b2a6ab91306f5dd5d19b2d418a2c49b0628ad26c4c8f20ad98b26d652145a85249b2a56b04c9655ac5acb5042932ae95e026d652041123b959102589be2d62dcbe96a6681bcf90c70f92856b18124c2841b5591264586f8a699a4098614212a9c8cd10a136548b591629c334b38c31952bc3356b2d463c21ccfab631631eb8aae116b38be9852ceb183b83aec593659c20445986abad66fb662de10266829d8f26c26d7715d2bc102ab98609b2141ee50889234234cd16a142334619023021362bc85264226d08b72a56b6942dc1be0811bc4c9d256822ca12c463cb2957126629362d62d4354265772d6ae8a92bc2dc136409be29ccd04d8d22d657822d6b2b25089330d9733c28c5888996e0952145490e16b15b1ccb708515269428c6447719154d8726c2fc5bc60553152c39d61525ac872642b4204d116b2645cc4858754c2a424cad2ca1325fb3616e6aaba10e1ab21c0f2304875bc20d9718e508cb866c8755c9323e1462856730cdb)
(br 203
(k 9 16 0x1130a126c1624bceb16326c59cb48b3aba58c63cd118218f58ccf44ce71135ac57429ceb1362bc44ccf01cccb19e31d1359c59cb124c1f428d672942d22d24f8a334422673aba5acdb058d332ce4bc9d84fad665858d6b126578df0cb36c28c5ac509360de578b5ace15e4999e7c8264ae9b619636c9f0db4bc3349784f89936c4ec9795e7c85282593b28c49824cb513e8985489911608528ca716b16558c519be15228d5d26c2d424c4d8cb5ac226b5aba5799e2ba1952ba909d610230e5745a9361364f89d8998df6cc26d8f22c58c59cb29632d4c395d24d13099afa0761cc930e9342ae95e0fa264db39c59c59444d5725e3526746face16a37c9916730ea6afa0cd5f4810af13a3341268986f94d2c45c52122cb182bc935dc15e9c85292e334951712ae5a4b284b93240b660c3a9a5f439d5d12f6556727658c59d7768429c7884f9162d4332ce845aca0de27d5737c0e27895eb58534970a13344f9b66198a04bac614215e3459d5cc5dd5d32c2ba458428930e6b585755d2e6309261ccc70b5ae60e6509968983e8c715222c668458899265799e2262ba9d96328c0814ed5d0af16531d6b1164d85ac730733341ee33451ae65753b0b294ab18106b58c128513163132132ae9366d844cb9ad62cab183dc2a48b15e64d6b0b298ab199625e039942658a50cd26cf7146bb82c6518a92d689864c4590a116548b50851466895e2d66699e0a90733356b16b18b335631361364c9b67c84d8999692ca0be98a45845982266344af136ad85f55b5742d4999a72bab1a26738b18b2aba15d56c34eaeac62b658d8739ceb0bba6622657432ab9ab29d84849d92e2eeae8db19ab18534cd5ac564b58db18b4bd6f30cb7)
(br 210
(k 9 19 0xa6aba2ba3b85aa261ce36d871134cc17331d135ac44cc305ab0a5245dd5b0d55a431ab58b995b604c2a9a594f90b2afe5dcb79c50b5b92565730acae6a695b040a9ac88b189718e274578c3355950c109d2c65bc609862263dd6b16b5745fcb9844dab1eeb196f1815acb50f71d633458c5352f24c5f463cc0ad65749da267256563c7256b3dc738a69652d69786599a2ba9083dc3ddbf354b78cf56475ae60851524c8c15240734bd732c65bc2654930c7d6bc1f430cd50851820f921419e7c95e39c6192a6881dc8d0534cd13ab59653e48913318616b214a4959344a50a68fa29456cae96b234a9133057a9a3556b14d30c11ab5ab20f95ad650cf1863555d28463c4b873873ab25357317357426c60aca25eb787caee1ee36d6b0ae9ee2a4cf09d2d661932ce8978b2b1e1595cd771655ac18f25eb199e30caf15d15d28d3b04d8c35ac264538c316ab286aaba508b28b1a26564e762c1b6528c347c2bc274758cd2041f444c950af0af5ac9d3541133547393a998498e714219959457824d13276ae9aa5a85ac8b16a528993a45ac5dcb5afa5bc0a918257afab19811632d6b48c78d52ba16958cb5a9a19e30c4c846aba29430cd55c4334bb8b1a5e11f276409863e42344089939d7d030cf953452b02bf8ab861ad629a5ad5d1572debeb3a0669f2c08d9832d7136c36c89afaab85a9b319f25ebe84c9b6b18998b19861f2b5ad230e2d61ce6db2a132be8be96b234142578db3555d5cc28cb18c10608a35fcb196b0cd30d2f0db186b983e45085b932428cd0678c3264b544d650b295d2fa67867aee19eb585ac659f25b82d2c797d0b55fc2dd8744c40889b3e7382655d04c9f2b5889aca6d89d8cf95d24c5d8cb1b65dc44d653555b0df2de1beb4844ccb16e33c6dad61ce25e658db58c5a81c5b116a30e58d4d30c53430d6b16b1426a874afa36d5d614c5)
(k 9 17 0x2d48986f98632661cdaaa6153654c38e4ad60db6556333eb9861d93356c58658d38b99962d5a906fa261aa618db195295bd0cf1b615e738c36d56708986d99d30d570e48db55d730e099e3827389799f5cc19ae097330c6dac611339c22ccf17122c2ec81352d882ecf95349c87cb3a254c316b1866dace1be3e41be899ce36d5b5f424c6c4dd98633c6d836c334579f2b5a9a16b24c5b8899ce36d5b1bb1bb36c5ccc3a2637661aa613315e7384999e33a12a9c89930c6dacec08c78302b59f233c73afe62c6d833c738db5f5670b393939c59d8130c0c3605cd0bb0a9535955cc36c39cc12720a95cd4d6d43562556732a4cc33ea6ad6266c78cc8679526fb3ab482ece916a37c2725a8bb0b52543624394d1e4c30cf334176b58c336c25c2fe59cc34e425c63b0229a668bb0cc90222cdf44c5ac5f4b509530d2f5941a95cd870cf1211954bccb0f92d4738eb0659e22d4c30e937c6dac625e1be2e65aa2636d530b515337c5b8659f2226738db56c0e61166f832ca115e7883896a61832ce719e272116788df30d1302d63895e37cc316a5d8db59d85))))))
(br 102
(br 112
(br 97
(k 9 17 0x15e3a90e274b71691950b4bba5944528446846b4a0cb17e6f8875f45bad623623e4e8479a610e3c8b495d1993225a5651955bca136c0a127c450a146c1143a9a62bc06acc95d2755909d06532c2c6b4a3e12a194af045284645632f2b28b19535a45945ccb2b5abb8645652a6b68e68b4ada6441d5791696544ed5d6842bc328bf9952845fd6956481027cb52bc33cb2942163594e2ad216a13e2a4a10a12045e4cbad2caad60af21c2ee5785790e32c59c43a3e1964ecdf2044ec349492742ae8d865d3b2ee6cd995640cb20426dc15dc6cd6b0815b5635f415c358359632de13e218ca11e6984788d90e2fa46c8308f34d1f02b9a627446c8f0bfa3643821c9d65421c47ac6509b617e0ea1a4b49a62d627447cd311f2bc6504a95e5a96e568ae9692c659cb7899aee15e274b1ae62babc82bc950f209547c9113a2d4b71992c62c64ec664bc95d5cca10cf55c2b4664a111a33a564950c5ab2b4841846af227443ae65789996332d6b3541424bc6acb291f5dcb795317d2a69d8beaae19f5e4b697d5cc811530875fc47d5717917d47d671872da2ca5b4d35bcdb09d2a65b81026f99547c5bc6657f2661c362cb9aba2ae13ab9b2a5084e89785faeec595eaca7238232e6d96b1631632ced59961875ad8105e431d9520434cb1ab22ba654bcad650ae60a708133ca155c5a4be85099e031d952d65096d5cc2b4b5aca2eeab9021025b8d21b62e6408cf84397d66c2846559b20567056902102b98b72fea98b3b0e17932261c810cb16ebe9595dc2a62b48116eb1a3e07057d32e2fabc99511f2fac8aee4082fd77564021b2e40ae661cb1a5e2dc2d2bc96d1795cc5fcb499d34aac834ccf59d6b2bd4d)
(br 153
(k 8 14 0x1490d32bc136bc87b0794c4cb0af28c529365b88131c6a9a5274cb30e3dc16e659a61021dc528c709d1ee1fc5fab2508ad8429465a42ce53451b1e524810c9ace1965194ace89519d1846748d146142b48c7b161aac9ab25795615605658f3024a9491a2559a62fc870ab057956284c708d881193193564af2accb27c34458c32caf3e432cd5063d6934d7707c95e5249b06503fa7e4689f94227e3c85797d274bb820cb68b72bc4fccb08db3a61d4926c9f081152152c08508529d238267c6e4beacece87488531a5a45bb1e2fc1944a85faba345592bc33e9f8c793f59c4c4204a12ce6999607cb4a7483a5955e4b68ac846b8214ad2b3a5f45f4ad524ab5ac0b72d4e90ab67437c2366f95610226cc705a8c79564089534c5dc5593e0df2aca328553)
(br 111
(k 8 13 0x1621025185aca70a71365484d9026999e16732e8d98708115931eb78ac8cb1422b2b2ad619608f9025099eb39a6142519560b589d236c99062ae52469c2c46559420d8f0a696207314656aca0ad5958f285630a10ee28c448850a31620ae28d65040b1e2c49b2b4594284a4ad623ead843ace1362842848763cab34cdb0c78db05094667ac661c36c518509564ea7631e2842ad1f0ab59c15b2f250b1e1561b6438b690631e4da3e8d8a315d09b574cc942332c8af21992856b2de23eb68c7856a3eb493a13b27c27ceb19113e4d84d98f15b4ecd9956c383ac5b43f94629c870a136c2d2236c893629c2b4a333d6316b16b3165595902849b33c8105bcc793623cab047c810ea4d8409562b64795a6d829d5718f28456d671655bc8734d53)
(k 9 16 0x10a67434c142bfaa62c65e53b57427c4bcab0a315334ccf6543ac9d865a5e2a64f85499e1732b2679a6095564254d32ad8f1572c62f22c6aea76be833d7311f25eb18274698ee1d628c254d321431669a3ea984d877851952bc84daba9d96e0c72ac196b987b89d54d952c65285484296e09567c988a133c3329799f31e34c4f99631e21c2da97996142678c758c2a4439060d64c4629361a61315258f276149254ae94232c63956b581428d8528b72bca3067b1e4ec5b96b20c5dcb58cf146558314c79562f26387b96e2364daa62762e64f852aa60b9a7e5183b97954cb73ac2b42548509518e2b49b13b0a310a5b92f3ad6316b1021f22542551f2d62bc5ac5e47491f54c772dc262428a912a2041464095a1792ca5aca99025099e16b26c428a915a31e10ab592a0fe214812acd32d45ac5acab04e89110e559b61122d63a96e09f4ec658399631960c241afa2fa5185f4b734c0a336c254479a6be95613e1a62dd1f14617734cab0d32bc65ad216e5a95a0952d65b8bc97f6c4ec8b4af2b2858cbcad2ca816e6984f8b736d696b45ac5bb1a5b4650b2816e6d89f1964884e977276102a98d8b1eb4b5a5b46564429c2f2419b618a2d2bc9460b71b6b49a62886c4b49d634c27ccb23414a7582a6b298f0875dcb734cb52141b628c28d3b5f44ec5591a30e13a2bca30b29b632aac828cdb63c3dcb75cd690bb8af2ac4385dd692dcd306996a13a0b734c855a5534e4d1))))
(br 109
(br 111
(k 9 13 0x18231e5ad990c15a40d26094261c524b3a362d61f2c7ac61860b22a68f8ca27231c61c8da3ebe82751f18258c65ad22a630c58d8f32ca993b5a4618f9274535631563057d09d14a89982182618b4aa62b6182b78cf58c47cc8aea329361752a6c8847d535a44e4c3afa0695f427c652a6608a994d17d304b2ac63fada0c332c56d3b081182b2858d65276b49530299022a6cc96958cb10d236ac6408a510e1a5650b128c65c9f03691e21c10e8f96f1cc35986508cb8ca97f30c61d532c62ca5198754d5b32eb28c32ea13a51867863d6565d635a42c42da6593627647c65d7530c2c461ac613a58ca35f42944f8c3694653145bc6193b197186b58c794656c18728428c971915fd5b1871753ac61adea99de0912c42c4a30b796615d314a3214558674bcad256cc886fd870c5166c79671dcad0bea7259430d910b308728c244a9936322146be9623b8605c134a2ca3290aab82b4650652c442a922a617562c5f4c8aced398705f4c366c33c9b55c67d5b1650cfafa5959b2a6b785c8ad0b29672a6c594620c598224b1056ad2a983683baca54d6f26d8f47c4e44e55b2ce272ab96b11219e3f8852ac15a328852046281a4ab18a43aca10e08910e67867b663481953929a36619e4d839b165684d98a40aa60ab21cd5081015c8f1a4a31361cc204830abade439860da28c594ba8b2a9a33ac89391fc4485982f946428428c51ccb1284d3)
(k 9 14 0xb98cb0cb2a41764189f3bc27c438658852acc507905598a3bc2143c92ab29490419de9d81ee9dae644c20d6332cb7060a2622634ab188519429a54c2dd633e4778f20ef32c3bc8520c9b02c5530832ec10c9f3bca10a10568b73bc62aca16d17d65cada762767793e16e10677ad618a5b59b06b5875a450aa615a0f25b9aaae808f34ca1047942629d60f228461cb79972848f34c27ca92da2dc690478f213e5f4c8aae1655ac6acb7aa62a6ab8524b29735bc870d5aa64f942176136bf8285991826ad974ecef16305725c2dd6f19727c2e69d96b3bccb0b296f3145488747cc30851572ca5b55316d55d8b33a5e4ef0b196e3bd970ad17547c588b690a594d30ef2a40518b918a4090a3282dd7933a65832a3ed284b8a314a2e63bc6293e1de0a9ada2dc77ae6428674ef55d910d309f6951f1444ecc591f34a04e8c14ec65b82346d29de0d2594588ad34c34c654ef23e5483053b0ad91e8f98a18232ca499d15ab6afa0f72dc5e4ef0698699f225e54cb598ab98a99de16e1a677b1e428588ef0b113f2ea4bc970a316269827c51b1e778b597933a3bcb7215650ab12e0ea18a40ada63c5b820d8f2d667cbf9de9d8628b295334d1f5a4d1))
(br 97
(k 9 15 0x528196469022956d0690a71775bccb2dc196272366508abaea479020409964b86714e2725b48f2944ecb7314564b78be8518518ab9424794d2057716e6984f89b065ad6408a505d48154cb5840a760d24ecb58b5996468535530a55ac2953b0cb27623ea690254ada16d1651a55304f996b5854c55d6b11f5d48119727ca10812c69d8a69972c629abe83995a2e2ba8a3294c502c433ca6975285571570ad2d25b4b78ccaeaa9a3e2ea54d49204d337c5b4d50cb09b5b45bcd33e40f23444f94a0d211e19ca11964081974e46711e53456902578ba86895eb58a68bbafa5ac204a50a6902304344a51635ac2045995e46ada2764d9e21422de68c2945f56f74c5f4e98a52bc1a43a6ba95e1872bca52ed571a332c2ed7309f01db2e3022fe5cd4d184bf88d2d2ce91208d3ae27cbb55caf08d11214a22446982112654ad18715e4f84faeaa48578ac9752ed651870a518230ea6b025d88d32a5e4cbaae0a56744685c48d304caa9218233e4489f10eb98608ab9a614ec3aca2ca65ca49732d2ba9420bf95e5d53332d6b0b9ade5fc27c6bd6f55cc381ad576ac2eeac86096b5bc27cb7aae2fe5ccab9022ead583c8c129a52942a9855cac97365c564354bf88d386cb8ac94e2945db3216e2ec5f8a538657820cbb14e1775acbf8d6608b29532ae295ab4ecef)
(k 9 17 0xa33142cc2ea5998a5a89b08d05296628cc529c46cb18a32d6102c89362364689da26102235630408c126c831460ce11ab185aaea59ada2ca142a98b59531752c6b293b44c58c5a96614a5f4a3314df16e16a7b829a62afa1772dc51b4a15612231c58c952dd6b17d37ce9026d572b659c2fa3481fd7d2c463c8d2a608d2c64282356354d592cc29d6b0448508b32345d2a42ac4d8b3aa61461752a6cd88d26d5708d16254d490a9ace2a62cc51aae2ce2ae4dad632e5b56f59454c28446858d1f2c4214b6aa64d8b295320c1620a92849b1672ca54d1f17cab06309626c2c487165214a9946c79026f9a61770ab5ac3c9d215612a74a6629c0f6658e92d416a558b70a994e7b9a63c40892cccf0cf5acdf09f0a71be166254cf16e6991a1712d6196ae98e16b32c2e65d9ee4685293b2d66f8d35b420c9986f8b994ea98106b58fa5b85cd6b4ecef3541a6196294b55b434c65ad61491650c79a626ccb098996b6ad655832d6d27c58c518b19660be91220565053acab58b38812142cd5734ccf1634ecdf0af2ca17758c1cd6b32cb702bcab18a0329364ccb76956b09b2d46f812a5a96e33c16e5a956102112be9be1a52ac2922bcab2d46f84d99eb59a674832c831a50af26c65857b2e99851aa60998999961964195e04195e2f265a6629c9b5aca98a98a728cb7068ae62ed3b3bcf9))))
(br 98
(br 182
(br 109
(k 9 15 0x304f90a90a924d751aa372bc92e29a9c854a3e2cab7859cb296b6e48f976618595791a71715942ca7ca72c396b2642d669cd55747914d18629ad38d39a257470839c619815344e5650df30e4e4990c3a9a428ab96525e58cc119430c4c87090a14a608d52cab5b4a1f20bc9ce3e47909b30461c758e72a42a45dad64c82ec4e8a31a69c8a68ad1325484d849854b562ec8fa9a0da275390a3176568f26181a49c8da20446c21c4d9a61ceb189f2a455c4f8ab9864ec6a4cca3e1bf55cad96339c9d37c2744e5a33457d042a7639c3442158f29ad1858d7d19b5343858f61c32ca6873aa62fe9d98f5e456c4f856ce72c6be828d5b66c66d4d1634ec2b6c791f1c25bd530c11722444f9aa6f95d5a45acbf86ad8f4e49f963059d8f4e4b195339c2a65489f8a993a9d93e2762ce1a628c49b1e2cebea722de5fd5313e8f85288f93a29a488791630ad47c853845740ca25c9d163146489be1934fc5c5672d65bc2642657d17d535632a4cb0851391a664cb78c70c30ee28cbb1e415a535ad0ad3449159541)
(br 115
(br 144
(k 6 11 0xc7b9a30cd5af230cb52baa9993342bc8c323e61d670ba90226c498b2b0e1a612644d8763d5715d30ebb8c9834d8f08d126d9aae534bbb4a58c2e2594bbb0e57573)
(br 137
(k 9 16 0x2ea282d58a68be98f674baab62a6bf8be9ab34e2bacd8356beb36e18578b315219976d790ceaf25d5c36cc99ace19731e498c7aa6b182fabcb666fc5f5a11a563d570a9afe175504505532e2d985042cb0a26629aa09525e4b88359a22ea40b1e34e37e352cb8a0b16d985cc5a5a54cc1e25a5ad16369541040a822c668b52c78b28cd8b399b784382cfad270d8f19731e5baf2fd90a13e13eb9830aa0b6654c67d8f33661cb99261632bc5a96e2ca408b284595e27c63156c793b1ad54c2dcb998769ccd86a4812ae54db31ab2c6594d99730a0b1ea9854d4130ed399b24c851a1030ad5a82b3b662ae9d8d3aa62a6cd84986cd331411524998759cab8a08df54d8f18714d4cd731bdcf0a6b1e356cd8a6b3e0ad63ccfb265d45fcc9a762fa64cc7aae2fe1656cd5761c2bad089917d0a91bec7a9a5d5630b52fe69c5fcc7b36a993605ab1e5d4811522b658d9718f2a662c18569dab36662d67054b4eb1835a40b1e08163cd9acebaa8231edf833e2c8a91752042bc54ae658d8f4cc2d4534a9102bc855c810b216a204469f22a463d7361db9)
(k 8 15 0xbc9633364cd7d0bcac662d5315314164c99aee16930cdc8ceafa1a61162ccaf17d2a430cbb50430c990ba93950458cbcafa5a85dc812e233abea662825c4beb0ed985982a5412e47081bcb2a822d4af011c8d0de354af1392e470a661932665796361d8f04cd632aec799b0a0afe55c3c4bc8a71a235a5e4b51be4cd8f54c36699aee0f95e468b422c6166d982b5ab30c356d996916963c850675b334c6acc30d0b5663d532c6dc8619531a664d770e1b1e7b59d34cd397659b561a6cf82ecb31ab30d756cc5d46cdab54c30c69c67966b186857711f63d935045dd5d05d8b3156c7863d7517764c1c2c7b3a33abeb6699ace4382ced98548bf99f24c67ac62cec9a8219f58c6fd7f30ca9863cbf96630c76d67067b4ab18bb1cf136336b384d8cf2fab1b26bc9730372b2976b98b98c36ccc985dace0a924d6361d2f)))
(k 9 15 0x58cb7a5e6585dccb5d42fcba9de2a62ae2eaa98b2ad6779a61a215e5694d2ea7885d4cc8ba921152d08ba9212951f1751966e4c0865acab585d8bf2d658d3b37c1a64393b13b30c27c54cb5ace1264ec5acaf30c44c31c4fad6659e22ee2ae5cd532d6ba82b45298627c4ecdf09d9a73c454c9f5acbf25e13b0f130c5d56b079294bf3bcd50b79213ac6a96e10e2823c86a8d12fc909f216655ca991a5ac2048730c58c5ac608c7ac66583057f4ed130c32a629ab194611659c528b194611a2d4ae966b38a32bc0ba458b52fc15ea68b3a7229a909867882d55318f50432d6b065a825e43e85d24278aea0af1865d4f1113594d10c313628c24246aae2aebe8b58909025f56534c344b38899be574d51f26785dc9c98610a534eb16b09354cc71532766f8459392d454c0cf64c64d7731ca99562721b34e4af0b595e354a68f223e55c9d11f37cc306199e31ccb0cf06399ecd833d93266bb8bb89330ca359c28c28cb998e2c65cccb14109d344eb05cd392bcb798627230cb54bce1)))
(br 166
(br 203
(k 8 14 0x37caeaae2fa898aeab6226b98b197916e1d25f55d0559c299aee0f158c4e45d4df0d899e684be9e2b398615e1d21393a5790a3614549692eab19be0b358c519733c4cf1131735d45593e13356cb196ec78578e10af3a432c5584f95e33cf10cf34c44c22c2426986956544c9b16332ccf37c2a4beaae5942a4b12ea484df15e15e708dc98724258cba9e261ad617317333c59c59ccf30cf117338475a5e2ea2ce61cbab36226ad8654bc9c16ac5d5572b62ee9986ad675cd7d057ac65ccb70152d58ab15e22d1359c6ad5b2e61ab56d330b9ad25d4f18789264cd6363ce71a72d62d6b18c0839d9b34eae9a6050ac65955d3ac27434eae8e7302698ab92e618a09691575e41132e673b36ae8264f918f5056b0b992e34eb189f2d661952047cc366d671875fc28c69869b1ead86158f34eb18b181cd63284284d30cb30d6b37cdb)
(br 217
(k 8 15 0x2a4b906f9d6708a9831c8516754ce10c09d2266708f15dcab0e11d697829ceb0eb18e2ece92dc2d6578b70af3bc0a09c24990a2e632c559e2638a992e30a6983c8b59e25d8df3542ac214af17d3a42e654c8b2c615e58d6b3c463c63d1319617963c5d5532d655c2c454ace5f4d315318f58cb337ccf08b23ec290223e4e8508be98547c6d0c3ace9086f9773bc578b597623e0de6786f96734ca916b2ee176ab9f215308b1cc22ca11852bc116b59966a9571571755ccbc832c8b15e0b132c81614908458da1262bc2c4cb2a4cf3c455c32d773ac04a8cf59c9795e9c8589be709861632a424c731732ec5e433a7cafa2d6c08b5b4a18161cbc9424c8b389c88563c59cbb1962d663cb38dbaf261d6511f16732ca95040872a43ac971872ce698ab9764991f30c0a154ccf14130a2eab38bfaae8f8c79570c35acbb1790a127414269b0a5f4284c2aea58d5b37cdb)
(k 9 14 0x16b15730a604df2fa678ab09d3e459cab8eb30c1be4e8b18aeaf25ccbb85749d5f463d811692425f44c456caf59ca91bc2644583c9522c422ce9242499ce0bcb365f56719b5ac6059f1811815ccbeb4e0ab95b26cdf1415944cb1e6d8d68df19d0c35cd6914161463cb4b4218f1b15cd851bebc8d086f8c336c5cd77574167234af17317359c9d01e57f574c28aeaf21a15fcce8bcae663d692157f2ae59c2759530a18e2bcb399f5ccbb8518af63d3918518f2aebc8b3ad22cebe8c296958cdf70428c3ad530db5cc2bcc318f37c0f2c796b2d2e097d604e1067d5b63c4cc63d7339c61830e5055b68c30d735dc2ea61d7f0db5cc5d58f0a701bca156c5049336ceb0db0f161cba986186bbaa62ea484b28cb0f11a1574d508538430cdb0cb33e2ec54cab1a61622e6909861766db82b59de0a74bc1aa6fb1e57455cb283a5335dc35697b2a37cae96533c618c79b6356684b2b4e25e3a57758d7f0c09d21a630d21033d7f3a409b58c4eafe6fa2622658c619b6b58485771b630e1c261a5e12f29c5a53363c30e788d319e1866d8639813a436ce15ac1523c5c91d22d6cf92f5f573059434d812fa5ccdb0519b670b1e31e58cb98999635fc13a74b0e5b8698548be9be3c58f33c34c67c67d6318544c44d331875cd8f39c33abe8beb0a6041a66d9135944cd7718f5cd9b0f10c73a4658cf1be17e708d319f36d6b56da5)))
(br 174
(k 9 16 0xcba26738b29530b997f2ece71aa4889d6941e54116a748739973ac2d413aa08d68c0b2a5a9653a4e10eb1be2720ad1791662bd971e422cf13a44ecb39be6786796e0b1a3e748cb889afe34a37acbaae58c9b1a711f65d670871bb65c1a52ed730d364c599d20ad9a674ac6bb9ce2ae5cc5cd6716739c1392bd670b98de748558c31a524cc09571ce5aaee0eb1be2d4e94ece15f42a659ccf0c34ec2c6bb93b0c3177057aee9099ecb9e22427589d9533bc39ec389db2e2ee0c99635dd4165ccd8bbafab38bb9532ae59d2139c55c30d6727633aa99c2d0816544ca165c9d837d213bc65c9099616755c3bd812ca242b99a6136344f10658ef1a6d18908909e259d770f109f5ccc70c3276242b29be09f31c31cab0ab34ce93541e4778c32dc34c34d210ad0b2a82cb97d3a416e748749322341be699aad283a4af2c67899e18615e74815a6197e5a82bcb29813a4c71332e61735dcc30c732d673856b0b396337c1c20f26ab9a1812fed6ad25041422feb490a48415a698f2b2b820da06f1e4ad0792642ae708cb2e647c69ce72757d05ad692145a42d2a9b0ed185956b5041bd7d1872e656dcf3bc1e4b4834d9b19b069b366f9422b6b4aca186166d382b59b2a447c739572757d069acaa085f4eb4ec0cf55cd31a30c3aca4d9be31c275732c6b5b2e19d19555d9b0e704c9ce5bcabb36be850828461a42408e108512117ed3932b28698c734e274d5085085122c384fc752a45cc7093a152274b99321323a5630931be6aa76276346ab85daca33a63844cc75cd6b694db)
(br 190
(br 217
(k 9 18 0x186d58b98bc8f23325a8d69733053b05d9b61a26fad60e15ad77078878af26782bccf30c32c11a33c614b54e4c33841966791f37c0bb1b4638c1152274930bb05d48711e619be8f825cdf32cdb19f386152d58dd97605da3ed8821d1f4e49d0b318f654dd85d995274b51c335668834c45b3e175725c30ca9865d9be09d0dcb62458d3176618d103f99e6fbb62ea66463c59b562a46f83986acc347c9d0a93b64e4d305dc872cc37cc32ed41075539176d5861bb6186186d5b8636e0fe24ddb1a61b73b6bb97670c735e43569c89c8d893a356bc85db1ebb9750af0af5dc70b3a1a721c21d39067c8730c57b765d421c54b3a15ebc8699be5889c8d8af233a6c4bab1e37c76dbb6e5330b53161868f8bb078bb2dcb0e73ace18e34c618e11b61d21864bceb1930d896aa08d16ac6c51f5fc2d4caae630464cbfaf215eb39ce4b824c659b61d530a9784d98531e36c8fafe5cc5ccb886d2c42bc13a2b5b13da61ace7395216210e59c749ce2eab296b0bf4ec1672fe7396521c5f98636cdf0a705d4bf90e6ecb39ce4ecb309b17539ccb17515a32cc33c56307899e27632ca51260d333c499621f2558b7049afe34c0e0af2bf92e37d130cb9beba8559bb08734c37d1363cbb8698cb15e0d337d1359ce704e9d259ce11411323045046892e1a65482a58f0970cb2a57f58c34cb19be1411f44c8399a20e734cdf274db56c10e32a5e567043ace6f834cdf3a4cf0c30a919e32cdf1f218670ad65dc9d86f83c85a8c330edcace3721a61024d9d2eb81e5b90b33a5bb1672542d46540cf6c4c37046a58719567432e618cb1a6bcace5886949caf216a2ce5ccbca720b35e4972c425c664b51e2dc8bc93611615a25c618da5c4274459026fa261863526c4df32a61c655810975cc5ccbb1713c57539c37c4b8369760b137cc10cb1324e4a90bb0df304688619525684b8c31794e41ce30cdf26c10226cc347c9d36d57)
(k 9 18 0x18f2ca2ae9d9772e61ce31e6dab60ab8e933c31e8996505498169c2bc9d15a67567010ed89be64d8f2ee1beb3ac633659cbb91355ce70b299eb58899632ae23e1c3356604b1b4e1762a57739d6730cd303bcad30c3e8c38d3ace23eb796b0e758c2b44f8cb23eab93a0ef0e726cad0ad1a6ce9520df2743687d132609b606f93a7487495a0c32c66f87936c5bc043a3e6f9864e98159ce17044bc1e26798238430469cdc9b14bce702752f39c6f93207393a4c9b62f21b424c8f93a14a789d21ce604ce8ceafe1d226461d9d4ec35a679130789d26746084d9325cce70e72823442749936d8f0e90e96c4ceaeead82c66d996b786d8c133a2c644ccb07cb76c09735ac4bc39c4f8468db32cc1272226cead21c23e43a4cf17330c1866dad61d22c6ad874af25cce70305b90b926ce70db5ad130b5132bbaae0db304304e90e135a3048d05cce71b6978dab2b4a3266ac2f2b98bc9c16acc3a765dc37c37d99182b589c981182b785785acaf34c15e738e14cc1d2678bc9711811bec599b39c3044b9b65ad131ab2cccd8d3af2274e71b61ce97878ad631666cb59be0e76ac61cb7939152cda3e61863c599ce1526d8ce9a725e618d599f18f665792d6b987886ad332e6738e1073a723567897530261aeeb383b26759b0e11b632a738df62c0af62d774cd672de5ad69015e788d292e898bbaea738ce89d16a708d28f133c63c5cc9dad6344db027c4589744ce719e5acdf56c1627398f2d61a631630d753265ccdb18f2765ac27cba986dd86d98f2d64ec28ccf3a434c654b59b616b30ccf19539c34d8f59c3e41bd3566653b5e472d8718f654df9ce1b6b582bc789ce36c26cdf30d1355d97))
(br 86
(br 214
(k 9 16 0x1be19d5fd5b18f1beb3870ae61933bc36cdf594ba85ccad9dec0863c6f963302708c33422c66db0a2ee54cb98618db5bc63d631b138415ec78619de1462fe63c36c9d37ce15a430e6d8b4ade2263164d8af1692de70b1eb28b29e90b28da3858f605c10da99d54c3567898f36a675671b15cc5cd5b0f109139c6f8e150431e409e2b395b2ee2a6b9861da158d8518731e05d9967389d82e8cb63cdf1860a9b1e59cdf385850e71e21ce32c618db37c1bec79c21c2688899634ed7f070ace1ce78aee1e230d735a40ba738cf1b638456d216045cc1bed8a82362c38bf9730979ce36cbb0b1afe6fad22821ce5d8ce9becc86653f2d2c981be3696a5a581595b318f18f1be16a678c319536c1cea08678e163cd08ca94136d8559c6cc5d5772760e15bc102ba9e21411aaba9bec7ac616739c2decd9b60f144c2eab196f26c57b1e1a2978688c35dd690a09b62ce6f859836d632ce6f86f92e64db31990df5a58f1412d22dd6f59597)
(k 9 16 0x3c5b11a1177366d58c38d9aeeab8d0a762ae1aaad8bbacec7af218f32e0df58d3b5e4d0ad612f58c59d7706f98759d5318f5bc2b66ccb3b1e1572de619675dc0a96cd2f242a9af2067b2e908d399719e54d855adb90cb93b5ac6e5770bb96b55c2353b31ebcb320e91c25a80e71e4817042a65acdf0b598677a4235e18690b32bc8d15947042ce738c31b65486e47496a09139c6f91a2722a4a100af63d672042056339cf16146885a8d1595950e71b66841ce78af275456cd89a10a9b665acc7af22d678a420d514adcb0aba8366ca8c32762eab29be12f16e6859713b179316a981a297b2ab38d892f2eac7868aeed98cc8ba9a2b29ce0da1226f8c29e26a8a99653bc3444ec5d5650c7b6659cba8b2b2eca8369aa6f86f8c2aea619b618637cb38a99b61a2519c2b486d8af06daa65dcc30751b91b9354ca88d1e2505850795a5c10d11b652837d21090986778ba9c13456506d94129470459cdcb326a8664d55e41e2dcad21ce3326f9795942ea36c9c8b3979091595995042dc6d8898db37d69052aea789a22d62ca74836ca10a130cdf0c33c5211671b609b1b62eb2a264174cf16b32a61952d98504c3654e719ed08a51b619e6658f59c604bc9951b6b98c7ade2fe186469950c35e56b0ca8cf5ac372bcb1eab8688689ce6142a4db1aab48664619ce19944c6d9be1ce2d26d8678db37cd106f98615e5b86f99e2f21e4db4856565c5946886890a27428caf3859d))
(k 9 17 0x488de3c4608708f15ac2fc58879182cc831eb3b321863856b1b40a9a2673982384f9073857acec78658619e23bd6b04996b30d770b59aa1e267ab60d339c6f8459e2a9a421be17344ce70953ac7087085cd8f16754d1318f4bc6f099982898b995e738d30f133c778eb04a95e7085995330c930899ce5b87092f5ad6906f8bf63c28cb9a761ce4ed132ee5ac19e6fa4218f4cc658d317933c6cc739865ac30cdf1730df30ce159c2f2758b39be3bc59ce10e15bc33c7787398678aa6c28778e10c339c24c384a08c359c6d0e12541c2b39a21a20da2e6c79ce89875863ce7254368d118f15e70a5e1d635467825d791932a6c7857859d791a2d9ae630c26cb739c39c27c4598730cdf485650734db63c39abf9ce5dc63d731675bcad84b9a91be39ab98ef54c63c6c41b6c7861aeed2ac62a663cb7aea1b163cbb8b7aa630d731b10739776c5cd0bbb62d294156c0af39d4106f36c7088f9be1aa61acec2817331ec29ce1024f8b70bbb66ec832d673845cc32c70b1e28263cb9b0a30a54cbf973764db21430e344e71be0ba6d98218f5fc384988db5cc1ce8993b2a65ddc113b13363c36cdf614d50a9ae631e366a9b0abaad20e10db037a26738529be332708c359d411b15cc54d6f0db2823846f8c35ac332f081bead96724250953354785950ab8a9ae659ce70c33bc1bccb9be3848d0cf8db0f93a5b30e11b339c1bcaf186b38cb9995ad415e46b4654778eb1b61ce6a8df28436c37c9cb665ad410a08f2344a55d45e42fe6a88d5acbb95769430c26c898ad97325e5dc2bc61ace46897967684e706f1be6d86f8b391a7085047a4e71742dee99f232c1b67793e0ba0c759c1bcdb21436cdf38439ca98db2dc1c2a9986d686d8186a99b6326b39733842cec28b39395cc9fb662ce18b59d8f25e5dc3e56b65d951731ce4ec39c9d9be0971bc7795e1de658659862ce30ce1355696749d))))))
(br 112
(k 9 15 0x2ba5a858d532d6638254b72bc12a578c70bf1425a99e18e1eeb599315e13b574b50574af06895e4e86396a37d931655bc8304296a2dab784ecf7574162ac82148b2fcdf11f159574c754c09d63ca10a117e2b259cae98e074aba13ab398e2fcacaee63c56c575592ce7395e9995630a0f2b68b38b12749785585cc854bc589931932663c95e13a5ad6f055ab25ac4ccaf16b2fd5d32c2742756f02e922224428579732745aaba1be13acc96f18f2de16b214ac8a9adeb98739bec28a11562d44999e2dc61417e508ab6756b046aca55d535742a639d5d2b48b0ab15a1622fc569263685ac659562de29a4299e16764c930b993a214b796e7c8c68bb86795322c33c5c8318e72dc6f5742a6ae8bb9ce2b21ceae8b72153302dc2dcaf18d2c667abacb8358850da16e4eb4ab582b4911412d20a15649157423e5b93a5392a69825415a4886d5bcd312f12a5bc9d09d31c1265f96f2d424cb385dcbf2bc4e8c7027cbf24c5096a0d324c5dc2bd6b59c9506795e1772bc9104a95e4e85798e2ee1e44e84e98e50ab2ae8b584689f15a2755937cc3)
(br 119
(k 8 14 0xb954c5b8c785ad65126c984e9934ec304b92e4bab26c7864d8f29464d7718f14ac3850adea99562ba0f2214ae9772dc16d126b2ad65595e2ba1622765ac9302dcf74ed73244116b594a2e61ee9d8b9aee578214ae95e999961620b7aa63e98215a54c6095d244244644a52742b64ed5337cdb0b78b6922b58e715d5dc5cc6d8659562a61535cd5d24c64c69d5d39c12aaeaee5c85595e698b28b78d31576ac564c8ae6bb865c1126989d1753c57328419722ca12deb2818e34d5d5ccb292609327c564b99572eeae9652bc5d45f87915e274cb5ac2e6b78788c8adeab8244f124d530790a50af564f115d274608df4ecc3)
(br 105
(k 9 14 0xb31422e416f2dd770ad1422de2caae85084690a5b8cf5ad1304e8bbaba5090e1761764686daae5cc8fb4aa686d95a16d4c44aade15714247dcd08515347c95574b93dc34a4882dd5d2d42ba5cd9b16e09933c5bb1e18e2e667857442942558574a131e5bad68989095d15d1b424c694730795754d1a515a19e6955d254b93a45744e8a08429326784e8cf24c26657437aee2ba1bd6b15d2d4b72bc55c2dc9116a1130b92546da9a10e16e565132348505995e4e82454113a2b42b24e96d15a538b564c0da5c85c91a1725686dada14e1324995e5d86d91310e2e4244b3833c9515a5b56369c484ac85c96ebb8ac8952bc54cbb96aae9ce14216f2849d30c2cc2cd8f0564b122c55cc7867ace599ce2ac2cc2742849165424477165091285690a121cdb2a619e0b1284db15a63c1b4908c5aba5b5655ac2aea685358539c6155d0264db39d6d04d2da8f8244db116569721f236c23422ca116a1424e8ad04386b284db55c66cab85c86f59c23c6149d54d1f30cdf)
(k 9 16 0xc12e45795d05c8af2cd2f0598d12146095d44c0b91e4932ec16617e236598bb13e2b58f13b29418245ad689815a89b1e5ac47ca516b30d6737c4ecf90658af44c2a6898c324c1ce24c4f8ab14e2bc5da2632d8f061a2652830ccb0af116898d15acf1044cae9265f855d3b18f5cc2b4b9ad65d8568568a50852ba4997e558b18cf0cf2e6b58a50b1a5e498ae9734ec559967b8594c1012263aba16b574b50911732d4af1f41735ac1f55d2454d08998e2bc5a93a748564bb96f2d6c28b5ad20b9acac69592d23e867468ae644c67468977564b78998ceae60af226ce926b583058d58c8d16518e61c2759d44d6b063afe578b5ac6032c7d12ab18bfa6657aee08b44c5ca76ae844c998b5ababf9870488e95ac6dae60ab10a998429721734cc912c6bba9a7b82d55d29a0e64e85a96313a898b904595d15d24d1309d1225d95e738898855cc6956b2a625c8b0b99965acc715317932cd10979775cc5cd3b2d65d8b1ade0608d121513039a26344b51767382e4196b593a7b85ccaf2265a8bf5740fa2b4912ba214294c717630a30c9d1826d8498af17f31e5bc5bd792d65dccb3e56d06086096d5cc8516d1cc44c9d0b925c4ccaf0b55742d6609b609d8d136c4ec508674a15ac6957932d73055ab29986d8284db036d1b2144b89d32da558c142b185ccb58e65dccb5bc1335dc9d95e0bb9964ecaf58d5d0578b281f48b5cc8517332c2e6c69422b40cb5cca13160f213a50b3aaead60b5aba45a7631eb1a267b824c9d073a265a89701cc4985a8791732855d5ad1331c5742ee2d55d4cc33c0c75ad5d18422c4e8931cd132bce965cb7)))))))
(br 166
(br 110
(br 102
(k 9 17 0xc0838458ccf1f4698db05b8fa7cad619d56458c7085ccc927c9185d963146678549b63eaba0a91772d6708c08af3a4b714299816e16e7095ece828ce12be34ca1046d6b2ee5ba3e6185b85ecc91b616e678b19493855d0bd99e578758509b654830e34d812ae1d68f9c219233ca129c1c22ee3dc2ee5798134ce92dc509534cc47c222e78184691f42d6b49570b758d1f0ae9692b451ace708604b49c2509860f9163136674390b2ae92a47cb718e3e44f94e708810bb15e6480c24a8592dc7c8c94cc384539422a63e4df2142465dca99921027c8db1862c475654254bb9630c3995634a716337c3e44f8b18df1f42547c94eb4827cf903e56d0d32360f946cb712ec8a3e538589bec0858d5f09f3843062e660d770e160446d131b1302b18fa5b85b82558d16b65d6304a9c2c085baee678c096336d5d16d07907096e5792a070b025a59107c8952dc6cc4ab5ab18408c892a28cd3163322c38b18812d6c1a3e16d61c2dd1b1a9306b18af1f44e4ae96d59c28ca130d6509b13e302a9837c9f2462dc6db0e12a484604df5ac234234b294214247d5f11f5b45b9860e1186c084a8c363430d211520b6b0e909633026fb2a0a4b3a5b8d294212a618a94cca504f99636c32cc08579365b8bb0db05183f8a3594b71361964f9c2ae82bccb0ae84b9f218f5a48132cb72a699848d6313e1f25b84d84688728ccf1d61f22a56d29c16544c07726ca934c58ca333c4f9be1f22c409714d1f2043e416e4b8672044f99615d21c1024e95d27c204f91a43841f4f92bc1465792a0c39a12046daba17720569302254a130cc5)
(br 120
(k 7 11 0x2ba2bc574624b484f92357415eb59235ecafa260c52bd6d3545ec5ed6b33c758ac9812ce0a32841165e95904bd8d159694a158ca526c2ee59ca517b034a2645b2a0a12ce61c8b58c59c2858533aac91a09b674694d55b45742859d30eaeb2a294142ae8a56046542f4a518760465481694034b2a4fa262fabb963050844dc155d9511332c812744843c8659020aa5e8d69391a56d314c3)
(br 156
(k 8 14 0x1f24e879314b28a50c293ab386286149527460c34cc1b0a0c196e4aaca16e628c35740c5574beb4a5a53315b0d2965215870c530c30d8560418a13a61b0e4cd6d384336d4833c7d17a385a56a4951695dce13026153305087d5dd6514a1c21f412673a662464cc8b314314990274e11a52849507916d30a4e83c89d2bc3855d3145298606f19e116274be9ce629650cf294df44c60c384628a11850f2618614b72a44caee29415361479604314618a937c2946f8bd1322a56d3ac2f65dc1a64aa6630da50284e11a6428c317a27e2e66992a1a6bd93306d9771ceae8c32758518537d59)
(br 144
(k 8 14 0x3544a92eb1837d6d16d274c501d5850a118a4aac6c0819239d851a50b7574d51865781363e8a71862c42dca12bd950d537d5916b18618730c62ada58ca50629856042d2604b718131c69b4a0b722ca90548a133c5e8bd85e89d654b73a4509aa30ac085b8fa1962f4e70af0a939cc557434c55caf1572ecc306790a3542aed594a30230c5ec215696acc5050986699be898499871955cca9862ac61920e75ec325970c957c851531ce57c950c90c91f45cca9b2a152c098aae84f8c39ce6f8628a9aee23e2f6604c511f61c6048f92aaf86285cda71955ed5d0a16056330ceb)
(k 9 16 0xb685ace1186564d508992a10275840b5a1ee0c530ceb25c18330c973e5950f91aa4ccac84086a9860c35ec950b69867cb2a5d8708579ce1a625e578eb29c60c978b09771614bc2859165425e6299d5b42555930c36c385132b20bb3e4c35ada50c50813ac18a40a261aaac9be17e66c4697722601f4b7284e14cc4cc22c3e86f94259c324e72142144ccb584e8cb1f59d0a711614636c4592a509673841bece9d6ca8ca84fa6637c1be738db3ac13e8993315eb698a548c289509531430c28c1e4c30c35ecb70c334c39c61936ac85ec5ec5ed9d254b709534cc485b8ca864b522d25ed59255a505098639c654284ce97b564c96142eed48a986d96e19b36ca998330c36ce7654c53ac1a633a15e7496e57cd50db3146182dc6295e73a262ee0af73caf8d6ce8c2ace284c30eb3243a42dc60ca9b2adf9231426385dc448c96745082043096e74b4a06392634c2b26995e39cb719615e19612a5784a942b995730cd50931ee06d8e7325952841e5850db18e1972fe3dc6db2a1d6c1854cf7306bb8648792d2ac96ece857ace42829c28c3ad132dc658a99b630d7318339c29d570b1b06186bb95e629c20c19921531f44a89936d810bd92a39c31465cc48fa6db2a0bf14236dc90bb99f1b6ceb0a0679533dccfb3a3026d8bf2540fa1ce4aaeeb39c20379c2ce833c5f8695772dce11ce4a8c08919ce628ce8ce92a12619e16e4a8bf5ccab85096732ce10cb093246629ce07d384db655132a55d)))))
(br 102
(br 153
(k 9 15 0xc53a42f6ac8439a66a8284648c398d2d2c7b2a1a62946597d31e14a12aacb02d28c78a535415ec798a7086545f8c38af31ce113f18a27e6a8214e10e1314314f92bcba9962262b64d9be0f93bcbb05496d37c525751ee3e45d4bb88d0579a67c9d22f631e32cd33543e4c501f42bce92545dca1694bf10e27c10a7cb1e284254c798d302bb8c094aca82bace8cb6942ba50ad26a8b484ab02629c255ad63225ec60488b4a372694c88d29912f57514a3140c73a4af0f72f417adc99615b2c2d2865ad27c9aa1696743a415634ce906122298b4a4a85584da623a4a516915632cd5055996629c20629022ace10b990277877a6e2b22ea575770bb88d1aaaeae65842f451ac674b061f20c89f2234952bc6386497a17a2bc5cc5e9aa2ba659ee10a2545dca48bd0f92549b1aa0af3541aa5390a2c4d30b4b2a354d299616932c5598a7086fc588989f24d8ca8d52ea314cb3bd6b2dc2f48885b8254e15cc58c6f9754448108d1de19d254e11633159f1612b29b8698cb95e4c4c096d16d61c635a5674b48a1694b48ceb1a4a8c517f6042dc628b49aac39c214a142629be0ef65d750a117a78ad611169415e518444a3694a10b7222628254b735478aee61831ec89a65fc16e3246a8c334d770c78285b314ac0b2a354629c218f17aba85ead22eac09775b553)
(br 111
(br 103
(k 8 14 0x204a114ab28b698a9c9810b3186b48568b32da5ad8d18d5ecb68ca6d95a32450b02b282e45990a2a5a511f34a302ca8c6aca528599aa2fe604618c0aca628b595318157cbeabab1821d532c6087284629862a658c18ac0b1e31ebd8bdad60c0b1e898b5b2e58d5b26c284605532ac302142b1b1e18f59452abe59a3613629c484a10c08870a128cb103f936558a71941566d83b99263c4096d15b58cad1630b6b1eb48bc98d0f9605651652f25ed5d214604988b4861aaeb69630adb025a4b68c7af62dab1aca6282ad6b354d30a315f2cc324324ad0b68f2284648ac95642840a265c88995a2c4558a30a130c604b1aa63285ec79102529361021e4ae8bc95d284c50ad0c30ad28c314a10652ac810a4902228a48ee2d2284a4966292368b38b29574c4b69f21aa34a66d6519254d5d34d75)
(k 9 16 0x38469869b02242b69752ac32d132c60ab60c599630f9192ba88998a1133845b4ab18316d34d11113324b1aca3555f03255f44c5d56d03258157c7096d3ac57c5d4a307d0e1654ba823cbf5b4629d61aa152649a6438d982b4b6aca5d5812ac3e42da4094634c294a958d5318f0ba8fe6cc6cd1b0fe8983f9a6afb2e2bebf81fd5f61c09b66cc7b2e0ae5d48fb66ab861c9b0fe1061fd1323eb5826c604645752d2b6a3ea985a4ba8d359cc08d38d9b1eb68ab9b361c69d7f0b10a11c33acb3346af863cbaada604c3aa6d584d8a90870a48588c5284b2b2e0b12cacb996d38ba8d68a565c2cd650b12ca62abe3f857dd361d6316d0b5b0e1653155f60459430e5098a9c8c38568ef63c62ad21de61c62aba18a57d750a118ab1854c4f98a5482d2574852ca70956c188985b4d30b29a6c0a4216d654604c38d3595390eb22619561c9f574594594c50c55756309b0d9af230ea99de15723eb68ad34c224acabe17d1425198abaab66d832eb196710c5acc18ae13625c58d651ab294ba8c1956af8b28b59025d452828ccb2ca628d21631635a460d7531415c588b498ab28b18572951104d85246534d7505724215f10c2b864b0215ab18aa06948157c4f8861a63bc571956505729465cc08b496360c5a4aeafe262ba857d392ae146b48c0aea57579314a10b5983314356b28afaea17559caf98a16559cafb0630eb18ba96518ab59420d3222b28b2854a22628d2358d98ba8ba96959d9b0d990ebf9873061523145b5872eab58b283158117f5d4b4adaa98315972d61c20d2628a921d6347cc3))
(br 97
(br 119
(k 8 12 0x14ec0853ada564bb8b28bb98a5daae0ce2ca98833ae64a96b2ca295810c90bb5ad771772e63146a93a12a3025dd6509514eab8354a75ccd3284254c89310d55e465d4915d315750d30b6af634cd50bb5945285fd310ae92a50850af2ba84a8bc88f5b45fc51a622ecbbb0e5e8b584d8bc98314d7532cb48bb32a61c2ed7b19757461d8314a5d57702dc6b5ecbb85397b61ccb82feae97570d8309f2ee218654ba8a55dc1ed7f2ed6b0e982eae9aeeb597f2e66ccbb55caf)
(k 9 21 0x27ca114662850aea17a4d84457b081242254a517b17b6ccb68a5222b28d28b199612aca8a72a408f1771ac4392a508a734c2c68885948132cb711f14e2cc5dccb0812844bd7b0812ba2f55f047a3e29c5b92aba821c1022ea3cabe58c8f47c10e0bb92f65d6523c812845b847c9792e14a53996629d614e2b23485997a246564cb16b17b564a114a6a85d49f12e03c98aba81e4c52eab68b485e4caada5ad752dd1f2c67c811e222bb9952859d06d94632c2f4a71f45ec15e40af22dc8896b5dc2ee699ab1f2c8840b2ab485089f6345dd8707cad2285631c12f22843e59160436c408af2f4650911c12249cada3025a4524d30db102b184095e13e30223eb49b613e648aa5684091118d272508c906491167489ad2352c08b18d89b72c6b4816e8f8bd6c58164417eb484695e32447c48cbb8af5a59108f0c8ac6302ab93947cb49676cc73cae8bba720bf0aee7ad258ca10678a7284142b191e2bc0c75a4a131ab382b45716e8fb2e1236746455707b2857b6540bf23caf0b1a229883d8a30fa2aeca8489592d22b2ce9a9574a10a12f46046045796e11eb4a3ed292a0fa1b44e87c8f223e40895165234255a51770ca93a61c2dc34ac68f8409630da88840996b48c089511a0bf204468478f217e36ad25786556509b0da2ee9caf269413e6db025082e65948124636ca11610b75dcaf04093e65aba628c68b9aba2ae0a72bc6584f97a2c68f847cbd1a933aae94225ad61615fc2545eaf661c23e4a84e97a2bc254a163455c6586795e1b45ead2918638cb0952bcb7354e1))
(k 9 17 0xe10b71aa5d8254e10e95946a8a4aea558d28c52d22ee54c4f96526c12a648325652c6192524a9aea5b8e118a748908bd1c26a84d9e2638c08bc84aa92ba9571562fa16ed2818ae0a26634ab2d2708ba9aa15e2f4a98ab3c45ec48cf709b3c4bb33c27e07f2dcb2ac6708f132c5ec578cfa4603d89f2bd2317532c9b04d97b48c46d530cb20cb7176778b696517319f306d28d98c399f5cd952a6306b28509a544d810c3995604d2ac612a142b287cb4a16e6ab1a2265642cae0ac6b48a996308733e26cef5d4db09509b1755f45b95f44ca98a316515328d633a43a4558a3314cf0bd8d29762c64d9d27b8788cb1ee22633c16b2ada53dc598cb2dcd518332e2eaaf82c618d772dc2ca5bb0654c54c60ca996e599927582a4595630b726da5175136af85a565314db02d6b997619554cc18579732ecb70b726c5fcada46648d193110a67c2ead185c90ac08a9936564db1590b75dcd53bc13e6d854cdb32436c9504d891953254c92dc4442854919655818e5e8a496e149284ab255a50c719e0b1992568b1942142519b60795a410a4d9925b8c182dd835dc5ad132ad650bb8cb165604ab31412332cab0cb2dcd53855d033cb1844ccb0cb58d5f3545291a05796333c8d5b45d41e4a526c2ac4d8a33141762b25b4558c7a2658cb70b485eac65b9962461965b8ab5ec5ac2c68f92a699aa7b85f8b706792a2f5230f71535749f9560aea262bea98a9b0e33e9f9561369183dac663897811a6295d58ccf28c5ac2d68f9310a948c97ac62bc2dcb585bac69f8519132e62bd7916b27e2bcb1aba6586a96511e4c40d2678574a12ac153214a121c33c55a6216b1ac595312dc58c33d7347c9508d16e549a6708c18bd8428af5ad232a62a651854c8734cef0628c894a7085fd650ce8c50cc59a7e2d22ba315872222f5530d32c62cc54d791632a6c3b1e5b8b185296515d5d49f09b0bd136c39b92dd5f3aca7))))
(br 98
(br 120
(br 152
(k 8 13 0x33d750c319e35619eb3aea6584bccf12f2a4282ba92f63d630d29892fab197539c14eba8679865ac9981894bcc3695630d51cec3ae61672a55706192f11339ca919e1ced6b022e66ac5ad811672e639d870df12f1be6586192f3626a89799e3924bce758c28416333dab32c58d811ab2be2b4bb96339c2f211661b4631d732d6bab0a3022d6998b584e8518696149797d6c44bd8118561d6318155c66c21c89abe63c4bd730a365cbc8de366bbaae6ac244cf1ab2c69785dccf28da330c57c5cc97af213ab18678a355ca70e7186c386ccaf8cf63d6719633c57cc32465dc34eafadad58b698f31265d6350418626cc290e2fd6b5d4bd16b1ce2ae18e5dd7361c33c65cc39865dc5dce76042be739672ad5d)
(k 9 16 0x5d4bf8bab0a1a16d4c28d9b2a2956705e87d33ca304eb2a574246b9aea0e72e66ad7532a2eac095d6146909096739c246485b534aab8c1b02c385e8be8bf8de324e719518132a102d0afe32ab998533d2f16b2ee19e2d21ceb195721c5a57759c1794e5671e42e64e9bd34ad68c38caad217a5f973302c18b98cb1811ce33c39d6761432cab90213a10e488810b58cf21c5d8d25eaea1962ce0a98d25eaea55cbb99e518ca83c8e717537c5309b5acbb8ab0c961d215b42d634857cc332c0695d4c355c2ea5e9d212f0af5ac2bc65d731769185acaf0fa5e96b5d499891ac61536755d24c2bcab31c5ac2455d1675d45a4574b493a32a5b45b4bd5d57304593e08b244bd2845ccae8b496d0deb396b2bcc305e89195e6181a4c32ed570274bd2c622c4856929c24c58c8b25e2acc708b10a0e24e975064af60c9655751215a47d16b2bc9f0b598e5dd5d32cd5059aea166bd9812c615615e2f6c29632cc590578ab2cd2104d95e2acba85599d2cd5d02da3493a599631b430c29c59ac612eba86185d55d1869189d24450426d5d01c5671bcc31565797a1572ba0ba1a569274c08b495d6f424c3483494e4bcadac62c65cc32ab1a82126618ad893574af2a430ca98d395b2c62c6af869d5f15d5fd5324c54c2a653a5e56c55b1e2ce2baad8cb95b14e6556348c0712f4c2ada654ae9815f48b39d130295812843022c55f2ae2c6979960cb57ca9ada5dc0a617a3f90e186af8a995d05dd2114629851b0e619260af196619794bcc9061b025e4ae8a932a5b422c274614ca97524c690ca96d24c5d057563244b6890b2a468488a998360450461ada5eb420a724c2fe349662bc15b1bd1325e5e83490ec78af854cab9632b63785e58132a49b1e5886046d0b1b7a604bd0933060c358d2f2a4ae85eaeabe8b18b19be1634855d12f162234ba89d30cc939ceb))
(br 144
(k 9 14 0x54ad217677824c5dd573bcd30468f217555cc19532d68f98737c34c5d83c8cb30e5d4df324244579696f4649a515ece89d0b995e2ed2f15615e6045a4a90c9694324df246c38978ab17aba9ce15d34c6d8c304c89195eae8698c3aba5384995d2a4604574950a11955a415cc92a44bc649231832dcaf30ce758c57c2ae5484aac62724a8ab2a4ba89d12e054b2ab395e619ce1a62142a49d5ac6f459caf0a958c36cd35741cc17365cc29897342642d65791ad2981574e908b15721422cb394218610a1962cabab66af95315328453069b3a31e4597539c19659ccf0db1b35d55f0db54c2a66d9ce3f8c0864aea052942678c90bab566daca1b6abab66fa263025b4b28731652c654c6a42ee49972afaba16e302234b28c0abe54d5d1f4284df16d0af8adaa6c09be15b30e3025fc5fd7530ea99beb282da4cb0e58cb9b2a050b0ea997318157c59563574db15318f5cc2556319516d6dc2f6428b99831cda50a11326958161c17f5d55f15f61c654bbae60952be302c399230e614a158d5d0d5abe61cdf39c5b4366bb97b2ea6141656956d61c1b4ae97530e0dab0b02af868d6d0c0abe57585185152c3ac632e2f62545d58111f5755f09d1635757715d6742a46cd5361d7330ceb)
(br 156
(k 9 16 0xaf8a90baabe152b39f21de698c38c3ace30e1522756767c59d831870b72ec5ccaf4bc3e459d855d4e715f3060f209d5046cd872a460d8559cdf1231831cc222cf9461464d9732660f24cd810a70c18c188528d4118329d6d2ba1ce99848c5f8368f22e697ada06d13ab695d60cc32bc60c28c28c795b46944093a183186b6b0a574df3840b9a5e2f65a488ace6185cd7d5743a5330cb2662d2694695112ba61b062fa14630e574b2b0654d4115d34a9998e70aee0a939c5a4be97a10a6d8ad87382bce760c366bf98336c2cc6985eb06af824d5f306baada17a39d7717554d4104a95360c17a614b139ca705d55b36c2cd5f0bab02a99be3062aeb697706dabecf8afa5e09130ad292a06d97a488950db1536146d5d4c31530af5dc738ba9862b66daba758a08614df0e956d9b2a65dcb9aba1965499e19654cab98613a3022f28d8cb0a1274df15d5d4db18f06f3a459cdb34c0b993a2a4c31326d9f219f2eaad8b495b63cb99573ac57414ea98b722c2842caa08a08da22c48a361421bcb993a08dabab98aeaca6047931c2ca50865aba1424e8bf98f55cdf38417a458c2aea2fe5dd5d07f2b62ae6f4bd9a506937ab48675695b49d08b1695042cd3307912609d24c8b30dab2a454c36c0fe3798f2756709d56c5f454d8f22c1226d8beaba63d7537c56c0a755d6d2ca5a4bab1e19b594595ab59c2b648d655ec30c5388b1b6b983e45eafabb9a631e66c22cca8458b130d7316760c28245ab619f63c63d5b4cc66c48d5b306ae82dccaa5e60cc79231fb34a6e55b5ec5fcb9827d955ecc78c355caf39d13)
(br 174
(k 9 14 0x27cb2b4a9891336c58c698af33c34c8d1630c316544d6b11336c0b29a667ad606f5ac8f98636d3137c37c3797317a22c24669856cdf36d630379231b669a620db57cc39762262265b8930ab9730b75fd131834c5232bce7049b061862fd6b08993e33cc70b9ac6918618cf16348ca30a318609b1e448ca3113284c72dc58cdb16334236cdf3842820de29d832dc2dd5305fb4223eba98612a136898ba9690c1ac62beba8af44cb739c2f46f8379862be5954116517f12a306adaea61c69d6369432ac38bd5a4db3ac36c0b5b028995314667828465a266d832caba26618678c196730c6dac66f82e430d872b66d9671631772be65d671732c66da621971bc694378ca17f6952309b32a3125fda528458d4118137a65454c8b5a4bba26738a9850858c9344c649ce19739cbd0e734e38661d5f0e760c34d530d39ce5cca9ac623ea09b60932c234e8f9b62c62e6c3847d6325457b06619d65485cc99864b06578c19850c93a455c73aea2821775cc6d96e0db55cc32a630656ca98c1ae612a4397539d950952be36c66cbbae62ee61b3e758619731d22a66f8db0bd92a2b66d84a8930792cc548c18b9b2e6d972246578b389530ce718317d30ab99c2b185e8e11970d4afead86f57f2f6ce8ce8bfb52af8a096959cbb9ce1c22ce7386fad616339d5f19d5dc39cab32c2e5c91c165467d9d2b66a4bb9ce0bb996739d630a18ed2863b2a70ae615e2545ccbcb3a5fc30caf8db1cecb97755d1316b065d6b55cdf08fabe7581a664a3e74860ceb5cc34a186b98622e6248793845fccd84f875986b985fd5f2d660d1f1832acdb4c49d)
(k 9 13 0x1ce25c306b395737c5e84b9f21be1b359c409b64bcbb0306889c11966f98612e12e618619be73ac62821962c634abb98e428c18db14658cdf3843247388f9b62e625e4b9861c2d2a822eabc8979865e8648db05e9b66197618654c739be1860df384db2ee60dc104b8e11952ecc3254eb16d1b60c307f36ccb2ae6f86f855cdf2e6408953844cc254850af25c0d2369be73813e4b8b98e634ce70bb36cf944c21c6cca991137c5f9830df18739c6f49322213a658bd36c60cb9a5e14136c37cd29860db25eb681fcdb186255b50619b64bda51832461622546552f30caf39d6318f1a5142a084a9861b61b6658b111b0a158ccf15f3026186d8c355cdf06d9be698ca856af2caa66b990a302302bc8da0975e45383f9bede85e5951a15b4ce93a10a5cc5cd9d6d41775056d0b6986648619335cc24c504db3e5a539d1309325e17e196979862a613a6194136c1b6429621925cc1be10e619923e86912f22636c9d07d2c65ccc099510a5884289d0aa5cc5d39c36c6952f2f4eb2a569)))))
(br 144
(k 8 14 0xc389539cd308d16e7b972ae859cc291a788694ae96e1ce34a2ac4aaba5acd30d30d3574ef15d1de065ae677ad60b947cce85d95a23cf75ac7396e1632e65ec539ce6995e17733aae8bbaae0ef654654b9b0a674f130c55cbd8c30c360cdf5643a4788b189d09195b0e719ece95957432d6b17330a61af619d0e722cd995b5ecdf2342bd671562ce7387b8ab23c65c4c966284156b59d236d5d0e72d6538c315715f23c22ca10ad162b3859ce72ae599be6981f57333a197306579651770d49d2675733dc73aba1a53dcae90a1ee32eae94e2be5d8c32dd13)
(br 120
(k 8 13 0x2ceb68458e716d2f26584e96612632cbb44c2ce6183aa658bf8bd30d755e5590c32940d0bfaba861b6a10eb697a1735ccbd30c5299e19ec7aea12f32c9d0c358d8530e5753104c52f30c5e411b674c35755906198d67439d8506755d32d1b0cb19d275570cb58d130b1b0a5285396b2ba0f72ec4bccb4c44c56306d29415e4f85e9162464bcbb0e70d248cb344c19e2e6ac8f214e22c614691230c957c22d6b2ee2959d44c2bcac96314a97986bd85e5ad30e1a16b4c28ceab2d282ec618cb0f72bdad5a42bc55cc31792c655d131ee5eada4682acbd19655c07d2ad59246578b6857ab216d2fd731735d42fd5730cef)
(k 9 14 0x778b19be0bb39c3bca71865ac6fab21ee1be3685d92a36c12a698df39c2145d9f28985885b8a11be32c7305ccb717a69829d9d31c6f8cb214e10989760af2ecb70b392a1a116e4aa6234a12a5c8cb95eac866c61577564156c296e0cf59d2344cd308996e16e0af6946f0b722cd3113069b4a57849959284c7024cd316ed29767485084c59f19744cb18c334c1d2af8b72ecdb16b06f0b5a6232eb19b669869ab26f8c1830d832f62dd590cb214255610c196e0cf30d59126bb82f4579862f22e6b38e924c3a4b59562f259ccb284c295f2f25fcc18ac85e9656f51309995e5645acaca36bbb3a63859d770b59232b4538b71770b75e4a144c15a5b8b29575ace90ceb0a2cebd8cb846b0a655732f2ac9a62d62cab195937ce103a4e719618e17a5587b8ce9d226660c739565b8b598632d773843dc7387392334c2557b0930935dc2dccb15648cef16b2ae049942698c75cc6f98616e3a46f9221cd25412a50b0a15617a6985096931c4cccb0a10f261b3a70ab22be1a6142709871b63a57315f1a50c93dd731c24a83a5870ad6542846492aab8ab8b9861afeaf97b06395e30cca99f5ac17e60cef0c716634ce91eebbb3a988b59230d29733a42bc5ccf765c65ce72dc2ed5f15716b37c55ce90e95cc5eccb99f0916142dd5b39cd302be7392a698499862f429c5e85b893284c70498ab31ccb385132755d))))))
(br 110
(br 174
(br 157
(k 9 15 0x1e4508b717a18632c7383c96e28430ce10ad3249d06699233c3ac564e71b61a26696e1921ce2dca11d24d82f665ccf16e1b67383e992e49521421592848d0bb5644f9923846d93a0e12346d87b99e11a649521d265c61d6d6542f6748392b69528f97ac290a19a192548db0b19526784f9861361925d8325633ac1525d9ce33a334c35ec5ec19230d7b1973849d17b09b324284e12a5850c30e93ad5f0ac97a0812ec758e72dcc92740af33cbd17e788468c9161654a90ad8bf32458c7b99e36ccd0d4b0e58c578cd30c14e30ccd10a19a5787b8a113a9c85f8c5afa549c2d292a0a32dc6d87099e2ee4d8428c317e2dceb0e89c231612a5b95b694c48c3af65785b95f2b25d8df0569c20ce94e70862ce1136618cf2fc4dc1a22559d3165f85399d1d2d296e57c4fd970d29d23855b335650c309d17a196568bf045ab21424e98646830e1d2459ee8996e0b72ec658c31591135b4f12bc22c284c3196709aa1656a42bee2997604ca98907b92ac285e8a90c398670830ccd18944c19e4a9ee5b8708cf12a30e8987099a50b5e0bd26c22d130254c38e22fcc49c216e2bc254e133ca304a9c21a9385872da57c60cb730d8b0b747c08b1465e8bb0931766a8cd2dc17a739360bd3ac5f8930254f72b65b89328ce13a4b5058cf12f45b8c90b513a708a90126b693a093274458d26181a59f26c3ace10c32bcbf05798619532e7598104e9d62d4e113f30e5db064a811a7899e2ec0e2274b7192759d21c2354530b71a439d5b09b61c9d0711d2284af0f12f42bcb4857b426045d861b0e4a82bce72a430c0de61b2e3845f4e71232ec5b830d972ae57c93057b2ead865c5d9862fc5b8df61c8b44c07d17630c9d1262642749709928ceb0c1aa632454c952a4db09b0950b1902b093930c28c204eb19612a2c64098670854d610b713e25c508a330cdb334c5)
(br 156
(k 9 15 0x16518a6d8d6b0e445532be48c34ca999e30a314b29b6708919832bc27c54c3dd652dc918a999e36ccd06299a274444b515e1b64445b9d661833c5f8b518316a59ca9b0a2465f4c51670bf1d25b97d594e10629c261830d65060d6556cb7335770bd0674b73857717333c60cdb054849b06628b50b75dce71a50b51a52fa62aee18a18a38523624624db55c070b4abb96e2b6918699b6b286a4c530a5946142f4b5187594e154d130af91f24c918709892be60c62457870b0633615ec195f24dc518311a2f4b70c31320eb2a4bd36cc50c52ce24666d8934e18b2ce7086d9d630d836156d0c32ee4448f84e8888a166423e6195eb999d09d17b2842dc6d8ea19e39c6186992a4684444a8c328405798631c9d25418e4a8e48ea50ae60df99b4dd732ee13a25567674e10f10e1214bd614197067a6e42b3a254d309519d19d62cc190e2ee18b5fd531a932e34eccae61463ac578db186cda6e70866d7306990abb9836946957b59559)
(k 9 17 0x18316d5642745a9c23346b45acc30cca221e2664e933aac8bd95f2d65f5a90eb0e90a11d2669c234a5483a4e134c0cd3859b2d616e38461aee2a5970c90cd33c2b4749c239c758ce986bd89196b16b0c3b36919c21ee3a42467085b93e6686699219a678eb5dc66cb1869ad66d90aca82ee5782dcaf1a64aab219230ccd8ce8e917aaf842952758ac8a117706d90a5095216e749c2c28738919770b71a6748749462fce10b1a426181a6678c30e91862d648ca138595334b50bb8664e958c7b9c21ee3ac47c44456942b18b1879332ac816eb1aee57ce9335655242b67096d04e9d215eac857b3aca952624ac8b9ada604b284f9652d4eb0eb58d830c58b299d22275b062cab199a5b8c1831c933843a47596e30a3555906296e1d66499aaf818b66c852a4629650bf0b198ac485493e594eb0b295a2c65b8c5334db0af96306d98a10a254a90932d583183564eb39d3f0898cd28c619590b18619a6d38cd98a18a292186cd93a10a2b56515270854b126d81f4509c22ca74828c5a99a6786946159d0d15942ecd52dd5919d17e1aaac986bb83342d4499d219a2a4db38419a6da2624208b31469a2616a708b28c5334c30cd0b2986186669a632a614668e484eb3ad29c215e16e698699b60e11a66a9861a6b2b2eacad61c205f8b7214549c2ca8354e16143a4604ad97334cb51572e66048986d99a628214cd07bb3a34cb198738565036c853341872d49319e26656c31c930b1b2a594cf28c5642cac58b29d25b9a61595cc668b530c12ab9850aca2cac086698a614db385cf0c52ae38444d65024cc530c708db6058954d37)))
(k 9 19 0xf716b2a62dd133063623a4628ad8f7322ab8b1855c9530ce14ec3847395f2d659c31275b069f8688b714930c54c1940db58d491f4b68b6a7e186acb1a1a761c9bb027585b85658d2bc6285acdb26c564ab986186564bd95f1361be62ad29d9820c31ee708d30d3654382c5ac66340a72d6da8ad18670b022de2de619630db1a658c61ad637c5a4d156433ab4856b02ad85189f069ad6618cf0c336c34c30d6b0d33455955c22219e3325b8c347c69434c5ba3ed8861d9915a304a10df31a74ac6146182618d30664d8b1ed6ac616b66559037d8d6756d5bd490853022b42d47c9d215347c56d816c40953a58111a0a130ce118aab8618d296e2febd84285095a12a538d138437c538c3315694ec1925d85b99627613e21d6b0a34bca71110a338458cc08b1b064ecb596e5a8b996336c2c65b8758cb146708b68b70873846996336cd14fccd0eb1c230e3156d068834cd1384f70919a2126c385a8498d12bce70d136d1311337c24639d871b337d670d9ada22d991761e42fd8712e28c254c388d2bc6f82d5231b669a2630466986ab8306758cd3442ce69b0e30c9d8df57c28c5a821d6730c1865a8519ee18616a689a61a64441fcdb61d8b0c1b461c22f45a8b08c530d8b18337ceb0c396a045b6663cb50c361c28c2dc8b344e1039d872d416e5a89718928cc30a537cc544c19a6886d98216e61cb50c130c6fa76a98236bb93b13b2eed687086698ab6860cd6aee2ce3356d09305e96e73a2616e9db0e5a87093b0cd2760d35dce112f19a1a56e4678d6b685785b86c58f1ac850b719a36d8744d9d1a91bd61c34d7759cd10eb05299e8993b37d5b0c307087087f3dc5b4254e11463683846d2bc26e5b8db34c39c6d8b719a6087046b0d35cc5cd6d2f66341acb988faf6d283895a429a21991b4458df0d31e4194c130dbf56539))
(br 157
(k 9 16 0x5d85648d04f9b66286d96606da3e628ac8c95ecaf9866f8618c69970ac95630d8315924c2ac30624d7730cbf2bc30cdb3bc3bc5b82dd410f25d9d205a488986c192a37c19630caf564e116d10e2bc0932ac9195e778c285526215ecb96d14e654ef15661c4f832595254a98bbad23e8cb9165b808565cc383eaee5596e2bce13dc1130bf1ac2f58361cc315608b61c29cad96e738df0bb2e20bc8fa8986595e5b85b8b92ac22c2dcab384f70459ce2fc498389762cce92d41165f8bb95e3064a8428c356448c2acaf39c5645ed830bf24cef046ab25d8c19131a518a5d8b53a413ad28b487939c3a4b736c116564c330616b22c5da2615369c778d1abe6d86dac66f92216b16e558564918c95ec29c34a6da7e5dcc386db2e1764f8224bd2d429c952dcf70ad12a12ab487916a18727c4a85395e58cbf0b9ad204fb86ccb3a31aac827d115e4a115912a09f0ae5098619e5e4b082755f27e2b94e19e5b8398bd94e5f95609d23414c5acab27c2d25389f284ad996708618a9861ca130ce11666f84f8cb8852dc25c5b85b93a658df15e2fc32e10c2dc64af64e85ec6b2bc68cbbb0661819d9915e584a709f1962dc91ab67799a15661c2ad5912a332678599d21be32c6188f97b0bcabec6ab2056956ac87b8bca26658b35b41762bc1acc35645ec658c695e57d1319a1764a85a8cf2cd2307bada186634b6ab2498598cb1866491a30613e2bcc319e11307930da37141e48f8e90e95dc4aad612a6498a0bf15eac9230c190e19a65b4632e68cc198613a2bc334ac98632e55b1a17e0932d61ee9195e244ab0cd30d773bcf1)
(k 9 16 0x2d2b68b19592da8887087085a8e934d115dc2d4e711319a18634c30c498d32f4e10a716b2c6708c30c716a30e70a26b28578579a604896934c27caf30cef061ad2186578508698b4a665789986995e30c9d5dce10e10ce986d29b731ab58b5ade6999b0d30c59a670aa61c2b1aca0af31c122748db34c2742febb8cd19d31cc30c734ce1065cd35dcef5cd590c3053b1664cb59a61a6578619c22a618d5acc31b631a69a26aba6e4c41b615957ce72da698b50698f116b3bd5918d2c67395e1833bc3a4d30af05db06748f72dc31c62cb19d23c434c8757c3a4254bb1e22d43a4af0d31262ec2acf10ab2d48739c0de488bb18331cdb4c43065b8658ab1a6b58214ef36c2cc6dac6668668af13e0bf32c931ce159316b584cc3998e16a73b0619aaf9652ac2dab9859c9357c614bc96d16b564c59561d22be4a9ce699c29f889889977246638d30b69ee34c871e213a61862862ada3bc44c69831d6b2fce124434c3a49d0c30873bcf14c460cb58bb9de0c7315130b6ad69886f498ad65dce908d16e7b810eb38bf09330613359cc32743a4d35ac0bb9a67493a5b85f87b93a2ce5dd8348ce12bc36c6995f1751b6778c18d31772ce58c59d8b18b60d6b38434c2b660c2f5772dc49a262622bcf71be57c30a61c61860c699d255ad613e1e45e8ad2dce12d5651312d65dc5ac2fe5dc9d0579132756717ece9c23062fc48c628578c55ad133c41f42d64e85b95ece9ee36ccb08709185796e2ec952ce36c9116a0699635dcc196e48ce10e905d92a2dc34cdb24458c792e40f108b2bc910cb1662ac498af274c50932d412622cb504596a4e96e05396eaf99719761cb195b0ad96e48d7734d1339c36cb581864686f98a2dc871a69885b8d31b6262b68df24460c64cb6ad61a63dd772bc0912acb88954c4b947d41))))))))))
(vacT 135))
(up (k 0 0 0x0)))))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro c hl hr h0 e129 e130 e135 hne hav
  exact useF (by decide) closedS (by simp [e129, e130, e135]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
