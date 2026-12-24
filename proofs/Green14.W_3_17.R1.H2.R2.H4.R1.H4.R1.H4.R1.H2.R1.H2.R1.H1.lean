import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1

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
theorem closedS : ClosedP 4 [(129, false), (130, true), (131, true), (141, true)] (rootF 4) :=
(pb 1
(vacF 129)
(pb 2
(pb 3
(brp 141
(up (br 156
(br 169
(br 161
(k 9 14 0xa5166b78b79af23c4b8b986985a99ac78c797a43836469ade618df93e1a75bc5f430ca56ac6ad8f0d914e36d8357c57c21d6f65c0eb29c57cc699b364c3038565334b30b92ba2cc668b797a152619b60b35bcc78be850af216a3b5650ed5d465d5d57ccf0b797a1b617ab799a364306e78afade678b78668d91d6af986ca9fe1b236c2be2ea5e58f34c2be5a96f13d095634d908f31e699862de13ec79d60c33ac768ff1a666860c3fabe1af23c528c35bc5bd8736d953d41fe2ca3fd675e419e1863fd675957d10f5cc2fa698db03d48f24c53986c387f8bc9d61da5e42f249986b2843ae63521dab9821d731866457933c09d1ba4998636c698bc8ff16a30cca99ebab1ea2861819ebab1a1d630d7d07f9b633d8363c63d735646dcb7987145076a8a6797d0f719e2faecb1a156cbae6052ade2be33c5f56f33435ec68beade7fb3a2de61c5bd8d19ec785bd7d65cbd06349914e6d8cb9fe14e5bc5bd9730c27a65cd331a31ab999e6c85a86d9da2be61cc306dabe34c6358718d5cd793d577)
(br 175
(br 177
(k 8 11 0x36daf57432db167463d7d19d1d96bd9517d6d462435ac1b3a0b56c5a9302b28ae8668c730ece8c79955f46b45d59d31e5f56f17d0d8afac1b02c88d48d8b3a6042ccd7b222ca35ec899d57597063a2e36a6b5870638b345c3345a8c71ad0db6758730d650b2afe604c38ceb0619d60ccd655491752ca574c31b238465db30ae8ad3fccf1b32959d0619973fc3647899e6684e8b2aba14215a2344e986ce8cd36c36c31cd6997594655811ad2ca654cb3b461c3c59d5f579)
(br 187
(k 8 12 0xbc9910ff674535c50bc9fed68c3aea1d636d8d1975f4c1634e119a3b4ff1865a837870b1a638eb3045aad2634e114a14e6684f85290e75b5631a1c26383f87098d31c9b1cf2de758cf604cb0c0b1a585ab322356ca8d5b0eba95d0b3b56644cbafa1e23b440821d7d3ac0fe29cc09d66d8758b32943b2e89bb1ab2cc5f4a13fd9d2f467414e7594a1c2678a68ceaf26186782849b11e6185099729c5d4c698e7f8bc8a699d50411eb79862f2334a736cd901fcc719a29cdb0cb8aeb565999e1c2698e7819ec6b9e7099601fd7d6acb30b363436ca718d18d2943a58127cae9d6b981c27f8c30a737e6d8e09da3e676cd5b5abc8ce8c08db0a763426cc330ebc8c084abaa3ac548cd3b54d0c48c49b6768c3986ba86acc69b619a7f86ad753b59518d0c69b6b986a4db1bb6ac664ed5e43fd97574f5)
(br 192
(k 9 14 0x1a631c879872fad9831cc69268b830e6cc9b31ca50c399621e67b1e1b3634be94d36c43c34c931b2152142668d963c60c584d92de6d82749318d5f4c730c30c2cccd1960931666188793663836cc7394ed1b31b65f465cc18629672b61c2ceb5631a2f46557d3a4c305389f06730ca519d31a34e65d4d24c2b4db5e41d927d8f0658c75e49b065cc724c6d8c30933154d023cdb13e25c25d676acb33b4eb18718732c6cc2957929c63453b2a30e29cdb0c719a0d92a4698bc98e31e66a9a67426cbcaea18eca8e29951b632ad9b1a61813e7599618d26cc485e49b1d64f98e0eb244c68c736c152c48e130ced3d42842cc6c567152162748365870d93a49b30c33a28459b0e538b2814ef195a5d5ad07493a38466b1a31ace831ce11d636432e709caa686c8394c71b2a6932bc81426eb0665c6086399a18e30c659b21b231a63863afa7486c82849331ce545c24433ae799b2fe3b2c38b296665cc70b319731c4a86097a3358d0d596623cb39d6768c68ed0eb1d219e728d922c2a4634e13346757d654ff)
(k 9 15 0x3048baf25d4c698631a5f4b518d3b45e5cd17f2f25f5b11791976ad5d28229a0f56357918d5946355d2fa708ba8595cf5e4c68be9796cc1d270c9b1c2c185fd6514970cbcb2e31a664634b4b9ec782cd975bc5311730e524a098907093a3566357d5e4524c49412f2ce8635790c69c239587534664c69795942c4c38589860f55e4d5b12196365175d4a10970634cb65cbfb861752f2cd98f0e51ba25c65b2ed5836cb313629c33665c7f32c2cabc99ef38b28be8a56ac2cd971ef1c966ccb9962f2c7ade4387094d059cd9535871b119761c2f4b531abe86c8c71866345a8c69ab3b5650ed39a1da6e8f533a30e54aea17f65d5d76423c23cbd19629c3346c93e2cc18330e5d4ed0c19da4f93663831c5f19a6d826cd31b21b24e865cc18d91da4796a1da36ccd08f0c191e65c9314a6398616a10208f43c9334c1a6c69b6438768d9926126306768bf9736cdbf09314e3065e423dc31832ded683358d18d584a56fcdb08f199294cbafa0c724c0fe598be94e6d8a609508b63d8d17538a63c2c58d1835f4bd16931e5f4ba8beb1a5695d0c719627c32cc33b43b4315750c72b43b453b1a2e6ae86387f12e5e88794a14abe9b6ec85fc3d58d0a55cdbf15a24d752e62e65d4a52fad58bfab62b6c78ae8bead2cb8334beaf214ab997f17d5745fc3a452ae61eabcb1a1b324c715ab18d36c43c66b1e366beaeaf38c687a8bd31a32d8f1b6356beade439d624204aaca5742445897a275a918d2b62ca56d8732e4585d48b31abcbb22920b55947a98e16626c22cc72f43a4c30e513a6d8599962986182c4c691a166708a6668b78f10ce98d3c4548ae96f394cf0cf1965f85945e9ca6d82a5751971c2c699a4387086785999d32c870a92921625e8e17657d3fd95))))
(br 112
(br 217
(k 8 13 0x1c131ab49730b287a98161434e27d65302bca1e07f32c634c73fc43d7361c4ccc38c706caf23b673cdfae630c7699e5c8cd1560a12acc71363ac2ac439a633c61a1e0c761c52ccb3fd7702d58730c558be94524cb50951b661849b0e6989998727c27c23cab3dc7f85e45dd7319c2ac8b0439a619c2d4ab30c2d4ed33c1ee3347593e18d1162ac4daf23b4cf02e5331732d42a57921cd3043b0a19e06d152b4926bc98687b1e1a666c66d790cb5f46fdaf1af0c0af2cd99e30233d7305e4db31c2e6559962f2698b361c61cff0634c71ee558b096560473c3d4c70cb56c678f75cc1b2b28dfae6c393e16569c56cab0a0ab64ccd30b29566d87698d33c2ac698db18133d790679265e4c343d7f)
(br 224
(k 9 16 0x1771876146541722d54517e4f85cceb1691d62fda331abca8a28ae390e2d230eb29361875e408f61d455943d56f1ad5a4c30c6af2594595990549862d569065a822d26783656930dbd1731795bd951792d217e498b2b2a32d8744c2de59cc319e294b48cd861ad210f30d8724d8117318727c11e699561a61f4634ab2826784f8cf30e65859d690d961cc35dd8f1651170adb026199a28245d8517f2ca59c2b4c29835dc30d6f6746bd3d1850639ea5957f02ad835fc598cf17eb98bf8cb0b35cd6f575591132de2e6bb8a68b38c6b1ea28c695d35abb8c2b02bc8ae8b9aeeca80fe638d944cc7832d8f302bbb0e0d961c5e4274bcb0e8785a42fc878479a6c38b4af2498418bf18723d8363cbb821d0f17ebf8675b917733ab48bb8bf61d6f30c61cbf8caade18d365790cb29a1ee3658f0c79424f88997e18563444c50ababf85dc9f1132fd872deb9a826d83a427c564aeafe7a8c3aca2b65ccb38b2afec098e2cc0ee5a8b7822c4f9672d58715d2745e4a93d431d8130c18eb989f31e2fe5bc27d8f594eb18105a986b299e0ce0dac387f05dca527cc719e659da16f35e658b78b38c2302458b296a142c397e0a597f24c50aca67863432a9e95265863cbc967234bf09e97e5a9b209f32c5945958f0b35fcb3876adecd82b4cf52c14265b0e30e22e30e45b9e5f99a2ba31a5e4c084f845926b2b0e1932cc674cb2f22baad8508b55957f0a29812cabc85e5812646bca58b2b0e1eac09dab38c38c39b230e7a8284f530ed78c2b022f233c26d8352d7731cff)
(br 231
(k 9 17 0x5dd7f21e2c25ccb197e0b192618d24c9b1811133642442348b1132d49309320cc32fc3ac1ea5a859b0a488508832746348b364284cd30c16a7583e4b5093274c334c185284c32ac8f10f1d63343acbf0bf3dc3accb0cb5dc9f0634b4b2a2e6bb9632d42841166c8a918134c5a50f24cc31790a919d2d5132c6376bba8267b1e0a6b021796058544c59d452ba1796fc9eb2a31eb18558b318e35e61c6157927d770509260cd1a6c78c3ace5dc8f2fe5bc1426c8d30732a4bf0c1b1e31e8797703c926c393e61830a4e94d09f14a2858d3645dccb0bf98e0bcaee5098f27c1428997eb9a826d836ceb0eb27c43c2ee59c8f3d416ab78ee61887861d791af5dc126c6afe7a887b02638c099e06d99a4f88798e33d7304d8eb27c31c728fe33ccb3b41b64185aa962de16ac29792fe5f822cbf61c27c6c8659d61326d831e5ab361426c99e0835dcbf98e19604292632d9d09332ab298e14266b0e2de5e429a6c824cb3595870668469b2458b563cbf6340fe5c8c2952196598db05096605b24cb514b22ccf1790935fc2d56935e1161632ca509b21165486c8a12d42cccd61c44cca8bcb02b797e2a9fe35e31a2824cd9d364614f50d79b20d958d9d0c9b36b28ae8c33d57f061afe3b581089977575730d199d5a41b22858d0c31562fc34cad675411774cc31acd9733b58f1730ed116678678678fe6588f08f34c574bf1563021423648f30d6f1b522e4f413e2ac5fa66ce9bf16930c664ed59d59)
(k 9 15 0x15b2e60c531c26d0f19d33d7f2f221e3fd6708f2ee2ba294574db15d3b45cd7d0d963cc50b2b9a2eec29492cc30e63cdb1773b47f97d5e445c604d49da0619ea63d8d4cc605872f2b38da0f5062b0a658cea922fab9ade13a1fe6e87a9655745947a97363467499afabf8674658c54cc32d411632ee5ab1e065ac6be8658bf3fcd398f0cb5dd790878eb31abc91717d4cc5dcb559c8716f2ba35266ce5adebf96530a1b23d4aeb5e0d96bd772cc594c29af5f435eae87fb0e1622d4678c311e19b5647f9662fd6f099adebe8bb98d63d9d0c09da6345f5333620bf3022d4ff61d674f42ba58c9916330c37ab796316516544cb998d5fd7d18516761c30ca097916a8985bc6358744da963c0ab23c67b1e1ad3dcc1865ade33cdb5dc6d9b23ac658b197e1b23ac6b4a35bc1465fb0e16561c5e5670a35dcc713d2fa5a83d57909992a2741b4b530ed4b1a7f8c39852f26749e84cce55f42645e5416345a94a1ca1835fcb7aba2ba9e899afa06d3ac638d963423c638c3275590b3a7a30ed687f98f5343fd9d133634674b798f5f58128466cb9832d775f42eebe8d303acd324c2ee41824c9534cc316f2ee55b1e478c704d98e5dc75815d21ccb5bd7d1fc63c63ca11b22ee5f4aeae62e65e444d7d0b7b1ebb9022ba0c36058f17d18f5e42d5732ba8996324c58cbb8c697d5cca519b196166bb87297d604b99da6783647f0cb2cc66c574b397720c6e4b2b0e1ea05b58c3d56519d2ca24d5d61c418d7aee5198e0b4946166b79791692dec695d66ccf3fd97))))
(br 105
(k 9 16 0x2f26181ea61a8ac3817a87b0ec0843c870770a9654604bd30c2ca132c09361813e4c313332a59ccaa1e23c930ab5e40c32ad815bc873d42ac24cc319e4f427476c619ea33c16a7a9f21866e90e3ad450a097a191356266438c89852f2b79ea364c30f5040ade2f47c91e5586699ebbb1e0ad30c66860463d795145e5671795bc63c3356f04cadec0b2a0a760447aee7583f8b791e08f6546057f29c66cbfaba1950996056f2fe126b39867a9b613d16f2ea59d3316f574f50322559854ccf5117605770d905d58f23cb38c89815bcbf9ea6185c8ae91e27ac09d218e18629c6695d36c23c9917f30259cbd3ad5908727a2b21269e8d596f36c2cc6586296717d4cd8132a302ac8c796f23c873ac2de4789316f2fe438bb8b797921cdb0c69774cc5a97963c5bc5bcbbab211e2d58f13359d3d3d589075cf50c51d23023027a8e3a8a5cc931335643d4a29591796055b63c1ea438b30999792b67a95610e61aee8787a8c30f521c5dcdb0f524c6ec30cbd15b09eab6748931333d4ab02d54526c7585a53312661cbc9ea35815a274c324cdb08517a3eedb8db9ea43b1e0359ea36c28ac3926c780f54cd8763d776bc8f02d5773345dcc333c1ea5dcc70eb0bca666184986192ead87583e9862cca70538fa2ccf51bc6b44b9751796041d2ad94115b5e50f0c0a1e5e4a70e92f230233a5e4f543d3321c6745c84384398a75849821d75314f51661021363d5451d6bc84c8a736c7f0872b216621d451590e9605950cd5e4cf5fdb30bb8b78c30b30fe5e9d6be8668a2afa6783ac3a475b665e42f25f54530d7f1873d4931951a332a5e4d991e0c6b2a4784796f21ceb08f067bce25c8751416923dcf0875bd7763d97)
(br 98
(k 8 12 0x4c9b615d36c6c8ed56433d630479811b4bf364564cf0f116a768dd30c2646384689f56cbc9775e46d63463d4d36436ced10e7a8bb8bf0cb17e2de2fcb39b60bd36c5289343cc790e1b2479d60ce9b2ac86ca2618e13e36c36d4d364f5159226678dd0438db17ebf90f0db0db21d6f06da1ebb8478bf63ceb2843648988f2c62c61d28999e19e618b988f043afabf98f3ad9704c9bf1da2ee25c4394e44cdb09995615636dbf1c31b64399619a1866c8eb23c32c0c75dccb3d43d430e7aaee6d87683d4ed31c6d99a17f61c4b9860c712e6da264f861866aee44c5dd6333c6047a8c7867a262f2c0aea30232ac78bfa26b28c098f56c33c6d8539d6b986182acc744c24cdb61c0e92acc71d60eb1fcdb18633d7743db3)
(k 9 16 0x10f30c5f8cf32e63cd91d62ee1b2ac833d777cc1b2bba7ad78bb875a1e19613e638c317e43d7f0e5063aee6ca7a2ee2ee9e890afe2b23b56331e6780fa7899e3ac2ba759ba43b3a19729278863863a922f4e505f93d30c679b259831e899961e2678369b219e7682c65757f32c6c98f3ac3b41fe30c6d364f55e43fc1fe7a8a531c17d58cae9593c4cf07f0478f961c5dc9f30c598498ff18d294c70619f25f8bc99e6c81fc564c75fc56489849b1e5f8638bab5e5e4599fe1413fcbb98114a564cf3942fc574beafe43c5d5af0d799631d9710f5dceb2842b661cc79673fc5d4b78a68b798f5d4f50768da4f461d672fa654374873fca517f2ce1da368870bc99631e52ccf18d6305745e9ea6d86c8c13fc3fcbf0bf0b936c609d61d6638bb99e4785985358f1fe36ca11173743fd9d32a3b4be86e875afa3b4ceace0eb5bcbb87598f59c1b6b38ed3d53d6046745bd3d0cb31e758a087faba6e87c99e13d61c675952f21feae9ca282374ca8a0b3a53461d3d2f2048942ce8bb96f30e7aaba6da261ee3ac618639ba2cc6c8498b9b2a2accb1da1d6be86c8cb30c6f5fc1965f46c8ed5fc7f0eb23c6cc32c668ed5dc1b2bb93622e3b5630ab1da618499b344ccf0cb1791da3344d8d7ac60e52d51333c21ceb06c99b1563a4cf12e61b1e1af1ba12e29ccd3ac32cd903aca73346c9861d21ba3a46f0f53b428c4c9b2187604bc9692bae08b19672d207d3a57d075b3a3a55d2f4c70a133614266ce50bd3b4614ae97d3a42c65746f0b35bdaf33cff65ca9))))))
(br 175
(br 122
(br 174
(k 8 14 0x1b659863b36e18bf84f8e160c6586458336c66c5b9a619631c6d86398a386ceae608531a6d82cac696e69826cb71b666a86ca86ac6da863b41daa1b2e32ed0831ccd1ba7f98330c2ca7585393e31a618479c20b5594254c31021866849334c9513a1da758c50479a65e85bceb2a417a3158d2ec1ecb28e18a727c6199a6d82a46996e0932f4db14e2ec5ecc33741423865c9862cab9870ce12cc24cd331d8b0ceb0605db3a6dae6bb86685d8dd2dc30cc717731230ccb061850b2e24cc7384126638b29765dcbc8caade0bb2dc508cd60cdb58c37e66d692ee5fc2cc61af61673b4668136669d631d9d1b63827099160c05d986c5ad25d4bb97b067567316e099160c27cbbae6d08186d4b16186c89735bd59)
(br 118
(k 8 14 0x5d99905698e274608cd1992ecc30bb182334bd061827c4d99a305436b431ce15e431c608608708c138236af2c486d8c30da6b4304bd6040c3a86d9999684ac8659990bd3322a4db62430ca18cab066246393e19a0a97542b24fb326d8b999630d9b05b99a1024f827d8332c1a44f9b60cd684c30b9625ad5d416625c50cb736c618cb05d4d4b1a6d8cb2ec4a8810912f44f8b760cb98b3186638628498b72c6638d68950e156cc32d42f427c5e996608468599992dc29cdb0599b6408c30d09865cca193e0e22245c84d9025e99ab285dcc519609f2ca6d8cb2ec6184a8811862b40da4998a11e62440972638624618bb98a758bc9892ea2ea5c98e1ba5d9521832e45b8c309f2ee2dca93354d)
(k 9 14 0xb30b332c36cbb07cb026998906c96631669b1aa6816ec59a61b2c186dac6b286d8c5b862ee14d36d8b34c3666992614d6458316e24c5e9d619a598c50d931c2cccb0ce91e33ab98c518d2ccdb09319a1025b9a6ca94e0468409421025b9b234d4d0b73343644e8c515a1d3594a699a654db03646d0e11b60b76ac5d9b242a9a654990b316e1d632c9908513a1766c85b94e132628cd36c638e102ee6ccbb14e6548d15a6d84696e69b1abc8594cb1c22ca698658ce8cd31a7585b9a6bc8658b71d634d750668674ad99a5b9d638418b2f565062dcf5942ca4ab1a5dcb734c2ca12662cad96e698e131c17918a5bab621c6342ed6524ccb654b51a135a352ca86685d93e1c23666c8cd1dc1c2cc98a1761b2385b3655790698e10c74843849f5e433ebcb2aad8d989518b5fcadab20931b23759f065d436345bd7718eca8c68ad19abc86047cba6654605670bd0a9654654f91597359d0275ad31cc68cd5e55b5d434c6745bd772342866997a1792eea18c713666819abcb0230ebb8668669b2caab617750cc39ba3522b62b666b2a61d8d59425c7f8708669f26359d0509ab644c6859b2e2d2ce8c08548c75a4bd8f962db303e9365dc6e875823dd53643d18931c3645d8b498e3682790f12e3ac698c76343fd7b2541ba5d86d26c3e89506d12a5248d1ed67cc58c5b66c68dd1ccd918d2923e4d306f0d32ea4d9772a42ce3684a86d634c709b15216e31a6d9f2524cd61c38411a19f2ee468da6c86d99ad683698e18ea486ccc78ff14a09b2ee6c8c71a63b85baf6ea8cd2a579534c3)))
(br 112
(br 174
(k 8 12 0x1792fe564c1b8665c65d6304998e2cc24cd30cd96634c316a092616e58ca0996cb875831c9f18d504db09f60dc31c10dd18d734725a909f1dad0b169fae61432fe382b985ab3aca82fc30ca13ac1b65f4a133460cc70b91366985a98d1d61e57311e33ac198e12a698638d361c9362c65c32c6db061da6186d9a6bb8bd8c58ddb3a5e4c7024da76b4cb9d6166284cd0c5b5265cb558d651432f60932d45b8cb19d2fc1d6d59972cd9518618370c33c594c765c06f60cbf98ed682746d98e2dcc358d49)
(br 190
(k 7 14 0x31a1a631aa1b5219ebb82d463926b1833ced31c2fce515234cca8548ac98e6192661d8101daea98e162728a93322d4935cc15227461ccd30c2f6668c745c59433d735e430c22ccf0c325433d4b30e5a9421775e434d4b19560c366bc99d58c67476ab229ab98549866585ecc30cb986d5863b0618131d171730c4b3e7f8d59bf058b3e7fb66bc859843cc318e2d2c18d36046fd9561d49)
(br 166
(k 8 12 0x5ccc58c09260cf18ecf8678679fe31c67a96634c399f11acb966d994960ccb967316302498c5ac60a136462b022cc60d771775cccb0eb2fc24c24de518ac0b061725998ebc843c5baf22f2bb830e5f9b230e2c49362cd326431cce96706d8930d58c524c956041a431c953658b0ceb026a41816b49362c6b59709359c2cc2759d18e5a54961c3344eb02548fac08da274d92a41b454926e78604a92c41b46cb1a19a3025c8669421265249d31c30e6daeebc9860d962c31a1cab498762d650c396e366618365972cc69aee3aa14a382c5b1ab9836463b2eb1a8216e36cb9862cb95ccc08b9ac66383698a4982e6528a91ca4999e1022ce728c0ae658ccb0c70cd1cab284e87298e334cb2cc274668a930ced)
(k 9 16 0x35a66819ab186caeebc86cac2186c0b3a166186638694c760c45cd309312a282126cc8f90cdb326cd7962cbb8bcb02b98b98bc99a30c5989d17912615a27cc30cd2cceb04e966564499a66586754116a30c11a3688518135a30ccd0cf1865a8c713abc9420b91432745a4b514a28422c509664a8cd0329862f2628bcb021662d461b5a17e6b4951b40db13a2cd4162c504284c3564f93658d0eb1b21b26286296a1b335a6658b2542cc19633d795a43f85e5b31861865b861b1a2c65f96a36630cad8e0b1a758d995b2ee11ec58ccb1a604d32b417e22c63c2cccf0933fc5f96a32e758bb98b34c3ac2ee286e096a1d6c696e32a10abb9a618b2fc699ca4795a2f662c62c619b63fc5a4cab660cb3fc6daee186142758d958c8d67432c698db16f30c15a618c395b244b705b8ff2cc18e6798758c6191613e16658ccf14910a62cbb96319e2c621c772dc2cc5f9fe5a99a0932c4604a10991863166996e1ad18e2dd413ac2dccd37418b634cc92622cbb96333cb51b62c6214cb0c592613e24c24cb109b12662cb760c1b45a9661162dd6331c26424cb51620932b4cb058cc724c439660b331cb71b616a2cccf3942cc4a87706d0772d4c70b522c0f22c636926254eb0c707711e5a9226184f86193617750cb309f32ccd3b565))))
(br 127
(br 161
(k 8 12 0xb714a5e8cb96f12e30616223565292538a48a72dccd1790cd65429d8d3643ac284dd0b119f37549019ca73acbd0c6b2e2ea5285e91e6c9860932f4a48b483f96a3955d18d3b4c119ab285b8a716a6c8b28d91ec2d2728a919a3b4152ae85e9da0ea2f4be8a12d47f2cc3c44a8668ce2d45498631a2f2136285752fac78be8ce8ceb3ecb8cbade5e83346caf2a482d4375971fc63cc5b9e3161b261adeb2916678c78be94e33a618634a0b1e5086a55d17d655490c30c33ac5c86687592e5e866853972728635173525e4c15942ca634a7364db)
(br 177
(k 7 13 0x674c182f59d1873658b14d2fec08505752fa0caa82d0959674c08a68ceb0e5758364463c364c7a9a575970d9302bc824cc704996a7682c493394664c11b22fa508cd0cab5a6b5bb32a376d0b9a6741ad24c5db76d383b4c71bad48b70c11d52346e86e8c12dc668d96d58b05ab5275450afeb2819e669ca1d22ca6ea2e264142594dd30c3ac74833ac497a728669ba1ca374a957549)
(br 193
(k 9 16 0x1b21b23346759529c3a4654d92d436c594be9ca3751705eab21d2caaba1761362dcc70c716e659da2ea65419a5eaca32c594a10ed33abc82f4ceb2aac8bc9952b230e2b2ba89d67431cd8b1a6c85eaba1421426e86e89518e61cd90db15265a9a0639ba17a78b3a0cd312d48d8b025f4a10d95e41e22ec54afa74a926185485399608132ced0b296e728758c30eb2dcdd099095152374c31cf2de61cb714d2ecd90971172fc23cbb1866d8e630245c605792b2b28dd19d5e4a698d0eb18e6346259f3b43945a98d0ed186a6b620b10b5594c6bce4fd951ad0ed5343658d0e91426eb0e19d5d46e952d483c472a9a2f2604c48d9acad88bc96a17931ced1751da374c6a2e0ed1f44a98d15a67595754302c38c5b1ab38acaba0e931c3b4cb0c118e0c73a4788dd26c5498634a1872c4716b462c31c5ab52b2afa1871866382358707d1cf33c6e85098eb28b1394574538c32f27582d4c48c7594c595911a2c4ed2dc93)
(k 9 14 0x19b1a932ad5865867ab26558f1ab32e5fcbd0ed29a36d810e519a2fa5e4db5245d46383accd5946d832d77072af2b285e5653b54d039474962be995053b2ab2a921da634c785aaca394172768cb31d416cc36418ebf8c68d95e41b45b8a95d49309b0a167ca70d92ec3a4ce94109719d31d950ce9656ed7918119a284604ceaea0e96059567d5b2fa2f2594694c09d26743c595524334284659d6136674508950cf62cd91b6152768638a489567425467b166ea9a0dab1a2f2a69b22bace86ca9233a2ec634d92f43646a4c88a4b02302ad942302b38254d9181182458bd19a31d8b3741b42b46e8c116a335650368cd16a459961362a44797a7685298136c564b28bd98f635810d95e41b45eaea5f49b2ba06d5f4aea922ea5e4a48c5995594c097d1c4604be95274ba631a1662f2ce96732c22c61cbd2f233aca859ccb6055b15b15b19e29ccb1a41baad86e8c108b3c4548b532c770254dd534605792b214d61cba8c0af2ad9422d21baba95903758b5358104d8c75357932a0bc8ca6d48d181374ce89516ec69b219a36c2fa509ba1d6ca8d295d3a54970cc3))))
(br 117
(br 97
(k 8 17 0xa5162668a91d218e568dd09515218136c5483a58131d83047b2a1da3a46eb02d98748ad1baa48e78c70c73756324c29cb789353579594a08a91a46095d14d0c1595ab0bf31e4a811a66a863522a5416745fd492b20cd18a19abc8b9534acb022f2ad9421670f622cbf18319c12a5f8ae2de4395b18124c12e878a908d15214aa199a538c70b11260c64b85c9a62fc152c098e29c29ca51bc19ac08a527cbd0b297a33414e1bcbd15b2b266aee35a14a1bc604bf2f5610bcb3e152bb8955346b4a6921090a8656cac99a32a564951b114e504bd6342dcdd3645bc2cc2349f15b17e2b64f916cf827d9f60c65424d9f2a43626558114a4b821ccd09f234234970a532e4585e8ad916628ce166674bcac629256cbb9632d4cb)
(br 73
(k 8 13 0x25d810bd12e2ca7688d65427eca96a05cb02a6af20c6af2ca8b4b16356bfa820b28d22d2cea8216ec691a29cb116e568c597f2ea5e95d2faca8a095d56426c53b02698a08b70dd29c2f4c71b21da2ea675415641ba36c658d598a5e4ed6043b45385397a14e6284b8ae97d31c768a736c6948797d0c713edf9961b233a314bd0c532c13e23dbf31cb7655830c0a9a5f456d8d05ca9a18e37e52ab21622ea382a6b36625813b44fc534a50a5565411811490c56044d0c518e282c6863afa5283646bcc597ac68ad0b3316122629da2ea2ea62b3a9fb2a18e65418e6299d05c98e3146fcd31a93758b4fcacabab98534b29da173322ba82f59d17f6b56550459418ec1b5a23d5d17d1da5757914d0ed0dd2dd5d65d63)
(k 9 15 0x6b29db308d2ca768d98a765432d5d05dcd58fed9a820331fc3b443821d6f22c3581f4b910253b36b996660c0ad335730c199aa48a11950815e45497336418a674728ca9521025398160ccb0632cc7305f5af14121c33ac897960c504b7b163199758c16a4286697a152282528cd3745083754131a33abc85e8cd31a5a9b2a185a8c58c5b6631aaca8219b1fc2049919b2d41fdb317956c4ab2a16a0fa25c5f8674bf1ac1fc379665e94919d32d5d19b1491b25a94e6984d8bf01fd432dc2dd835045a814acd90660c3994e037a8229cbd095366a69660b76cc1a42dd790a75742dcb51dac18538b51da418c18ca97319f60cba95d1955e42957729d430cd94e3b4b33341bc538ed0c08a76fc3f95b0a960d7331c0de366204a72ccc18c09ab2b60c1574365411bf2ce76b062cc8332c9f14d31a33a316b28668a118a2ee52ae6604a7292020ccd36467d490852b450cbd2fa53b2a014ed4acac5a862cab1810653b3ac18ca98b17ad58bf867583356caa9213e31a654538c74fcbbae6ae833a5085c8a11ba2c662b66b28568e918d2842959d0b71426e83998ab98c68c5a9a6c85f8b99632dc32a3f9661c95ccb1ade3165bc9708360c1429f94e18e14eba94a5ea821652cc538b98830de166438c70b3286538504b325cbd3b4db)))
(k 9 19 0xed0cbb5a63c76a82ba8678db0cb0498a59166796a36c0fe49836c936a45b98e7686c8c59a9394bd5940b731c62d6519132ce519e191504c59b230232c62d653b54d0ed16f36c0db1792dce531c0a69a524da931ced59417324ced1e2678bc876ae665aba067b1e32d8d18939438672aba1b22f463cb9a8210e58cbbaba748ba98d17531a5745bcb332c33c32ce518e5e8126638cb5d4316639775745d4ae976b99daac82d57d31e5241dc508cf0772dcdd0459e22d4cb14318a304db0dd2ea3c433c788b9534d916517a674d499959467549165654bc8c799d5d431d5d3024986057718e6d85d59d2942d57d3a41a95759d05b98e17631cbd08b18e5aaca604304cb3b419d18ac694d3641b21b22ec6097ac68698c75f4ae9d21950ca845b1a6786349111634d5d674bd19d32c0a51765eb1a534d93c4634254c7018a48b3a7886798219ec08694b189d604c72f41b46099676ab26185b95d032c9f20ced1a62cc1653b478b066185997922e2d47685a8a732c36d8305e97956c1b633996364c36cc1a636d172f256c5a8418b33b57317d0cf0b5674c697a1da6345aaca1b62ca619b2a18728c70be9655e431d5d33c26cc303b98633cdd0ca8a4af2574cf1967886385d8d92926195d36c59431c9b16f19e5e86798632ced58c3062ccf90539b214e78b2a17b18e8b99d3940bd364f10d936cc3017a67b3a30cf157419e19ebb89f2f42f4c70a72f6634638b70831664f99618d18ece8bd9960da2f58130ced564cd)))))
(br 160
(br 112
(br 178
(k 9 18 0x3e87715b2de7585087d183534d915e61861861ade698ad96f32c36630eb18adb2e44cc32e6186c194324c30c15a375771772bcd32ac10f44c74cb99a6ad96f1cf19d5cd63089ab61836756324c2e6ce97731a58d4333d8f019e7290a22c32caf0bb9ca254d30d330a2542cceb2441864a8f90f933c34ce52d4ad05dd8d30ead96327e2e6306b1858dd75dd8f53419e62d772b60488955dccf5cc67583197614c393f5740cf2859d3161d6c7943374b7030ceb1a6394a187d6f43ac6987d18a19934c638d92559d0e533219ec28c2b3a332332c6986468c2833d8b30abb9a73062c6bf8665c15bc9fabaac827e6396e16e658c596317f2c66385aaee28a2d4e533c63c3b8eb1160772d4a321e2c65dcc70cb5bcc33b4b3364a11462ac7690f15a27c29a3cb1e30617763d432c6478678ccae6614c7866573366c58bbac660d37047aee52c2fd6361c58d7f0ed15ab785e53730e316b78b19b35fdad02ba55aee639872c6365131831835fc6557306ca26c7863cc3b0a32ab997f6cd3f36c093382ad845af20c996324c234d956d870b1ab6bf96f2fc146728d90a12fc2e4b336c64ca58bba8617eb1850cab5bc52cb796328c52c5595e0b96345f94d364cf16f1b2185364a11462bccb0a31772f2898c5ac619324c2ad7756c58d7f05dcab56c24d8765c56d3f31cff)
(k 9 18 0x14b06184eb0a14ac6ab204dcc51c565cb74cc7faba306b0aee296bf867d1705ba66bb997306b1831a614af5dc15ec6ade0c5ac2b793f5a45e430d451776155b0a158c186bc830d5b5dc58d695358f05baf21775a45fcb0af260c33ac1ab2a58c695d5bc60ccb97958c10f2dc07910f2959d2acc70b721c31c9f5dc618c199e0c72845fcbbb3a7f8614a11ca0cf395791a63158f56ccb0b08bc97f0bf19f33d8f3065dc63cc356c615590c1ac25fcbc9771615bc5dcb78f9177615590cf0ff2fc6287faf22f261ab6c68508bf58c8d0c7ac230aad9631971835645dc5a467d772fe61ab631e564bcac630ab0b3a0db1fea59431692feac8acaee2b2b7813ec798630a5bab6c693a33e5a45a475472af22f2c2aee58d4d36463c1426385fc5298e658c79a65585755904e8f22bacb89ba9a614b70c715632ca52bc1da4f85295e15b6345a54d0c58a131c658bf0bf6755d2dd83069b1e126cb91333e5e4c6b1e62d4d0b4837b1aa68c694a3b5772b20c7ac25659d18f63463c675c1332bb8cd8cfb1ebca8a2b611ac685848d15ac79632b2ca863434cad56c6e94d61465c31cb78698ab1962cd7734e60cb70d499d65ced2b2ae99e2b209362cbb863ab2ae8cb8a5635170ceac218f4fca5b1a31663cc38ceaeea68ceab258c37e9f8ca9776ac27e50b06ae862d8d13f5756f36d73))
(br 161
(k 7 10 0x5958f0b95dccf0bb99e5bc172bab1e294db1650e563c5786d9b218d5dcd30e931e36416ebb878b1e5e8b28c7b1a5c99e0cf18d365771e236476aea6341e287b06c7986ac8b183658f1ba30c4fb0631a1a6b2aee13e2e6b78b2834d6f23cc189f63cdb3ac5bc1692b452c5dcab2d5650c695d3c4af33c0b93956536c16530c5d4b73742558d364ff)
(br 105
(k 7 13 0xc782f4f15dc3e4c50ce98a748ad02dd335dcb78558e919ead8de95d5ccb918d0d95dc3a56f30c3665659d13332d7f2e655856c8f0bd17736457986c78378bd05586c8ad3a58f56c63c5eab2678bb95b2dc29a3a57336d1303e4af19e0b72bd735dcc38364cf1b65dd7f0c5ab22b2b9b1e1ca3a40c62ad8f126678b70bb9b261ab6a28ad8878ad91e17a6196f5dc1b25956f19d28a63c634b2b66b997736ceb)
(k 9 16 0xff0dd2b61722f56333c7585d4cf16332ced0679967285d4c687fa96535770bc9862f227430d4d3fd5b159186b19b20c33a46c8ae863cae9d2ad99e19d33c63d4d14d1d23b4c30cf1daaeac615e3a4768e51ba1ca6582ee2946cac6a6831e49aea14a24d73374ad95d0853b4cf514394574c70c73742c66e8bb963534d916332cff058ceb2f43fc2855b18b58cdd06cac631658c3655b3ac3fc36cb93954d0bd3b41b63fccb1da2260c19b675b3a5eabac49521d615b32c19eadaca7687f9ca3065a4bc8cea8a6155931a5a4b294d0c2b1aadaee226514a68c6ac2c39b21692ca6da7e19e1653fd8718719ebb860d9d6bc19e728b095b31615b5a59d36460cc596536d8f58c2a4594ad98e18616f58ca29b21ba046ac66ca8a679f216333c0cf33abb8ceb1eb196f2b66c9ee17a19e17263aca18e2d4cb3b42ee5cc33d8f0cb2e5630c71422c6678b18ad9066c9fe72b2e0ceb1a5d5590baab2b98b98ceab6b48635595bc5ccad9775342265e8cb07597a33a65aeeae85998f3161d662d730ff31ece97958d892dc2f43b43b58f33c5b8364af0d92fc678ed30c2ec2cad298f2e431e47b662ea529b617204598632cb99e2678639d21653dcb985097626e619b60bd36c1162fcbd09bab6c696f30cd90b196f30c2de61b1a1b2638c69960b1b4a634f133caf5642b2574bb8c72c66d811ead9862ee58cdb3642fcbb9e216e36cbb9ba0b297331ce933d13087a6e08f5dcb18878bf56d8f1734fc60d6f1372c60af5dd7f04bac6c78acade56cc30438aeae65945858f0b7142c1a7e21ebb96f18f58cdb3acc5))))
(br 139
(br 172
(k 9 15 0x1631961961966c94a14a5f8749862c632c31ec49e233431c31c67af632ce50c73a49b163058d8963cbd9ca1cab383fce55bc624db0b3b1e31eb18c7af60b96256f3b4b705793e1426186153719f0a369463d8916f2eec697b33cf109f0af24c5585ec5285297b234af0a31265599e2fc0bf365a52fa619d217317a678334b993e659da06c91a2e6b2972182c48c336cc50728395650e563c304b90a7364ff0ff3343fd9f36c2fa4d8a3176674598ce95ebba96165166bb9560bb99acf87895eb981775f59f2ea2fab295619ab98749732bd8f33c2ec4b863ce92acc350c33c08d314569d25797f2de0af63c15eb3b1631e18d1b27895ebb97f057b1215e61ade5d833ccd1652e4788c796f2bc618679f23c8b38cd02546197a166488c293a6c8cd3e41867cade1563e408a9e97230ce9604d305dd5d2fab98bf9772de6585c8c718a126698cd594196675771bf33a37eb2ae62ee2ee9eb1e286314d9afa57819d19a5fb1eb18518b318e30c57aee1b630d6730615e3656f23c2dce524c50946678b31772bc658c3067aee5fc4cd8f34c32c2e663c9d2cc274c68a317331cc508d27a3b4b905edcd5f42759d284790cf17e142668c717717730caf23dd915d062946095634b91666c85b8bf1b233427cc7284306a596732c1b2b1869ace61b8609f5cc27cd914b18e578f90a10cf0b331cd90cf2bd7705dc99b3ab984984fb06b396f32ca50ce8619f239433adfb0a4e83e43695e04c92a368ccaee274c70a11962fce55f41960c3254bf09534d671c11850c71a6d792abb81866c92ab78b38295672fc34c5bade72a7a09331c31ccb3b44dc6756f2fe2fab39731bf614cd604e1)
(br 166
(k 7 8 0xbf2e6cb8b933c33d7b32e36ccd63c33cc317b33e0c33358f165051ae6b199e0c31e2b195ebb8bb861ace19e2dc65d8f58c32c678c35ec2ca2bd4b0bf18f1b25f4af59cd351470c2d299aee52c0dd2dd970639ca33ce532e548cb9bac482fd9d0dd30d7b58cff)
(k 9 16 0x30c58c67c33d635cc6fc33d7316f58d4b2ba524e102d263b3e334b7a96c0867459d811c20a9384cb52c625490cd15d2c663ccf1672922c6c79b6a19fe0a185a9c2618a19b617e0e99f230cdd2bcd30cb9c21f26997b32d6719752c59cbf97b57463c7cac6a28708dd1a619e5e87f9b258c19f1c2be99e1b6b4ae61a62ed670db0db196d086c9b69e86db1ab49852fa5bc34ccd067a8662cbc9673fc1435d42e670b0a33a5cd7d33c3fc5e45cd9d30a678c4ade6dac6a585481023fcaf16ace9c2ae86d8e12ba18f59cb095d1631462c65989eac2574cf0b32c6574c71861862ce6995d3743845843756734cf92bc1ca575791330af34d672c2658d78ce9972f259d4b1972f2b185796734c37e708dd1f213d38469b5ab09b2a2aee31e36c286a59da286698beaf616e33418e36cc552c2ee5cccf15ea1ac61672ee2eeb7aba604142374c719d63c6c85b8db3356305ccbeaee19d685630cd0932d4ed33c24c5697d34c58c2b450aee08f62cbb866ac6b79b610215a498ceafa57a960d363c2e663caf2c667869867b1e30c23cdb5dd433841ba19aa496e066ac6a482bccb1772c6678c752ce12f61ba5dc146a5873d770768e56a57b0af64cab33c28c33c1fc2e45e9467282e48f3657705399b5dccd36c182558c359c5dc15e67b3675d9750cff0729fe5ec2dc14630d7b33c16e67b2eb1859cbf98f3742fca589b394d3034ac997e2fa63cbf8cd97d2fcd30bf18f16634d9361d670b39263fc32ec999ea58cb87f68c24c5e4ff18b63cbf8ce8a5b2e5fc3b4a5af267ac67086e8d91b60d924c126479b6c78bb18f34c58c65c69af61da2967f8334ed66c3647cb4238e6fd7d0d363c2961bce12bd7733d4351565)))
(br 166
(br 187
(k 9 18 0x15b34cb186c98727c1c2c3a1e2ce57821e306579961735e4c73846e8878af34cab1650515ab59d791791ea5d8bcb066d860cad8c3996bc9fe1732b26782ca5cd0f165196284cf3842b6879d6152334699ea5b86583d4b298e708cf0e161cff0cb0c71660fa56c679961ca1ca5b8db17358ce51731b6638af2fa679427086d831cff2ac2845796e0a944cb18708899522bd7333cdd0cb07faca5cc659c21ee21ec19b62e62cc6d99e5c819ead96e36cd31bc5f437443c7b8c18af31ce10f534c7296e18343cdb0f53fc9957405095e1592bc52b3a0a1564529ea1c156581384c704f8b48d2ab6878ae850ab2578a5384cb0af37406b38463cf50f5564564c52bc2f2708c543c3466ccf51591e2c78e523cd30638eb070a1e69ae60e12b2878d31d609b3dc7593e6c826c214668a113a2a4e10e134c384ac9b2879962ba58c06b28cc71362f2659c20c53dc314b997932cd906b1f26986984dc6308f34d8f3acaf2dc136142558c38be96615e60c830f533a56cab384758e50830a119d2f2419466c98e0e131c5b99a1522dc284e52ecff4cc5a4c38cf0b299e3fd790cf574a705b98e1660e11fe6396e1fe5d85d98ab282ed830cd214db01c25585b9468787093e0e1152558b194626658cb33fcc70cd2ec2cecf85196363cdb3d41975ccb18b3214cf0ab2ba0998f2295c11764f84f8574e13fc8119e0b333ce532ced06599e3841b28795b10f15e2b260cd95a53316921e67d9b18b063c7f9b23b49f0709b247870af2adb0e21e08f2f2315692bc43c314af5642547cab633cd318f0cd56467818aacb3e2f218aacb1e33cd90e10a356c478cf8c2ab631a4798a7a8628c19c257865c579eaae833c758bb15ec78679da36d654dc1fece836c7091ec7ac619743cc18c1b3611e2bcd359cc3)
(k 9 17 0x1c21c2b384cce10e156d8115d09f98e4cce144c16731cd18cb3846cab218b1ea26cc73b459c6753f2b25e49985653f2ce594c79da7585f8b293363c76ac6057b1656418e709591da87ace67c5e45ecf52cec38c08cfab65653705bb0eb18d58698d92ddc362ccf82a54533ebc84a8a93b42b2b4b061c2c385b8c519a3b465ce1062533364604c19c20a311e6c9265f8628e12bd63191316bd8cba6e196384758ce8bd9375e4b39b2070ac65097b0529d6bc852ace5f82fcbc98736408b58ca2b0e334604bca6e708b397934c8f56d8f30c186bd85ec7698f595792ba226565830aea8a3167095930663c336a28c1ab276ae614563c302618c0b061c263d733b55b036411ece97ed89865ccd7ac667843c73c3857969c3b5b333e0c6b16aea7eb987a97333635628acdaf21ea2ca62ccf8d58bb27cc4ae67685f8364cf8d318e49b3661ace2ce69cd9b0e2e659c59c43c2dc62a7e8985cd3f62d5d087acebc8768f561c36487986c1860c4c82dd8330cbf0bf59d630b1ace2c6b28595730c5aca6256716558ced0c39631a6498c398b0b758cbb1872c6c19861cf26434cc31735945cd895e58f36c3126199d0930729c21cb4cc61983365895e41ca5b82ec5bb3a1c250b120b73b5650639ba364c358c624b28c4ac6a585655d16961cc5a7e061869cc367d5b0c760cb298b366366186c1ac637e186b1996c3af60c330e18730d65061af60bb352c3b12bcab632e5ec4cc618645875ec8d0645871dae984cce56758901b2c396e61acab1b1e34e5ecc78374658d923461c9f1876249918302fd832bd9d18904a9c25c8cd0ab15e6e9ea5955d06eb122cc668c1996594ed0cb9b20cd1bac38bf2dc0ab31c578d5b0edf9835ecc359cff))
(br 178
(br 127
(k 9 16 0x37461d7b31c44c44cbf0c71873746c98633a69437472b0e1ba508d2af2c4ab60559cac38dd1daa58c39670e915b59cc31a530eb1858c25c5f825d6361cc356dad0d90c33a46ea264fc63c2fda50e50c33658727e30ea593606195633c30c975ec5ed8765c8d04499a304514ad9860b3a8a608d90c73358713f29c30e6086192130a45830d5b27c56c810a3525870b620cd93d42d42fcb39861ba17e66aba5e4334973ac2f461cb90c3ac630e66d6f0cdabab39161b2284b516f30661ca73944fc63831d930c760cbe8a31665589f97d25c166668659860b924cc70c13741361265998e72b0e1a1312ae860da516663cbbab219a2cc6ea7ecd9da5b844d871b358c64d670c752c31c31e5f82c65b926c38669872ad5b15b0c73a4508b1af22ccb3a8a30e58cc18c38f524cb397719ea596a34a0852fce503e9062fc1e58707d214c70c183a4ab44d5b05ca26b38c195b20cb184984998709323d5b19359cb797e16731c499632cc66c5f99e5a80912cc7d66c66cb52fa66aba33627e56ca58598931365a8418ad93f29658c931624a98e2ee66c498adb0e32ca59722966781f4b1166669da70828cbca961161423f83763bade5a8384b563c5bca30ed2ba608af2ac1162de4b9ba61866cab0b314e374c30a352ccd097097334eb0c304a88f30d9b2966c8b38b90bb8cd6549f94e304334cd96f12e6181b253aee63d7936d43)
(br 109
(k 9 17 0xe50634bd34c2dcc69b27a87a8b72e4628142e0b6614289889966382bb85fac6314b38b78b197ec59c215abc8bea86095394518d1863a2658c61d832843066398724427e5c8284b994267aee2ce2c650b060eb60d3f3843d44fcb92265e8c169459c39eb7aee6985c85f94228c23c5dd132ac598b7860ceb4fcb710f1674fcbf8e08eb316b78bf96f5dcd313f34a629322b23ac5bd131a762cb18b78638eb4fc61d6360d890c1a7e34eb799b50d5d17f1130c53ad3f0c53022de4fd130d918a7a862972c48c397f6ccbb8ca94b1a75fc336674eb0cd18a8983d55d62d6f14b5dcd30c19d6514c58bcaeea194e0ac869b56b3a1e62cc38b3b060d5b36694c38695452ed67306c78b38c55fc23c31e61d832fd630d31c20953ac6c8d3066d9d34dc10d31b2304c6b123125dab20ad34c669635256f03391e1a6b7a866185997327e27eb385c8f513f3ad8918958c3d418d304b916f1834fceb0a331d5907a976b185d9862c652c9f99a62818a518d4972638850ae98a18a6392235227e214ad3943146599a708668bb97d1772accd97363c73d670c597752cb9ade3361833ad731733353f50ced)
(br 103
(k 9 12 0xac963044d9556ca596365c17958cb51633b456cc31b70c331a186d2b7eaca6e1592d25cd952ba18b384b19da17b3857d5bc3160bc9c2c5a965cd9717333a2d4bcae6708578518a72ba89af61662e6c59da30d3717d0af31644c6986994eac83a5591372fa7098618b564564c33b56f66c51415b2e650d45384514b78caab6898b98b158cb5145070b2aad870a8632ab7870ac6618326b797b18d50c5ed735641d25e55b173102316d68e550d451cf58ced63c2dc136a29ca17939415b17350cab63c3347b2042b42bccd2ac5bb6670815ea5857a8670afa5a8a18709630d32f2ad870a86378698709795157d2b261872856d132e62cce12c6c9b2eb18b49a616eb99c255ae644c5ccd31bc5159b0e130da11c126e316d297b18b34c44c728e91a6b9ab22f665d7d5742863145596614b2cc52d632864d82accd0b331c5d97228631e32c5bd832c650ca306d0fe2d4518c72cce108d0c7384628bd0ab50cc33b577)
(k 9 17 0xf50ad9ea56430e6cac6658b18a716a6689e8628cb03153f44cc58c5ace58cc718b3355d15d5e443c13689a7e5a9c21c2316ae96337476834aae8bf4fc3b58f0f55bc31ea19971b934a63d5b1433363b4ae9690e16953f43c32acb9130ae9431da37eceb2a9f89fadeb99d61da52461d63023ce11d65fab60758654953859743cb7a8615e66c50d0f17e4dc3e4c48899695ec5dadeac8899450beb5628acd98717903b9a6c3ba660d670e132a08f3854518914519a70b0213e23c699a3044cd91813848f61da51813461453858705e4c09c2c3a265f83644f98a61c5b8519873846057b4dc1a64b8478c097e1d24bb4606cb3a2d4e10e13a5871bf15a34d791873756956c346564c59a6167564704acb461dac59c22f6b0ade21e24c564d2b061ba5f4bb17b66cb7a8632e374748628479c23a5870e134a1b23348f066ab64f5812fc23c2bc4786c976d2bae1ba3ac628629d230e3025f9c2b485d8c11d750d7d58d8f30c31431eadb8262c37456ccd1a618e28c698cd38432c6995e18b34cbd99718532d6f5745f433472ababc850cad9a628c31e50cb79a67a83e4cb364728878898d3146366c7ab60d31acaf2de7596a2b253831c518bd166878a1ade2de659da0146509132fa50afe3155d17d2d428caf31ce105998e5bc669ca0c715e708c195b1ca2dcb7aba29c5a9961a12bcc79ba0e15e42e6df95b5742656f0df97f6cc143694b491e61c56d0f15ec78514e50af3857d1435bcb5072ade3d4a734c63c3156f03b8a3384bf98e0c531c4796f3345d9da55815e708dd2dc6a4ed10f37e3821d2bdade2ec0e968d6f34d590639b315e59d9718f58d450ed1a51a523c23cd30d2b4634a4f8c6a26c3b1ead80775f4d35bc4f86995e66d4330d77))))
(br 118
(k 8 11 0x609d63347082e4c71fe0e5604b938460cb998a6d85744fae60c714ab9b36302c499e336619260c099e30d770ad8c0ac62c6ce99ec4aee2e4b91fe638cd19e27cb707f8ce99e6689f9b60bb5dcc30bb1861866d81bcc333d8f50c36c6189f9d66297a07915d2e4bb17718336c5ec5ec9b30ccd15d31a1b66683c986628bd81e4db314c702558d5dc12ac697212a4e86289f88f2755d384f50bd2f619e31c669c235e5bcb717318f2fe14ab7af619e2e6b797f384b30c317b0ff27c6196e16ec48294790da274234bb9ca13e668bfaba70ace1b60a510ebb89b1864f96f0b915d304cf314cb)
(br 153
(k 9 15 0x1ca314c70574a10c093a284628a52bc3145093e639c2072b3a18e1b964caf09d60d671a556c17d314af5cce11e26582f46f0cb1ea6047f0b79e214366cd99ea47811e5c8b397a7a8c299a15b32ce143c2e420466985234748468b39d21d2204f9314254669c219a5e95e6983ac728e159c8786c84f9ee28613eb99d61d632ce163c67465ade0af31433a8785190f5ccc7028caf06cd3d26d0f181614f736417d204ae9c219a7c9963942de2bce108f394d30d31890cdb3a69ade11e17a234af070b364fb1e75aee5b816eb38e12fc1b2b3a1e0e92ac5ecc58c5b0a15a749a61856cc708609a6334f562c788604bda7a33aba9b287aee31260c3066caf604ab06c09c2b78c8838567026d8b1c1334f50c0a7a6caee87b4e0e10d9181385370c09c255870a1ebb870843d773649b67c38418523c34cd91e23850f17b1c2b7aeecd8a182fcbd30a43cb38cd2f4a188f2e417a4798211e5692a7a82fc6cc8f2f4f105e93a17a60823ca315e669f269834d852ea13a10c11e698dece8bb8bbaf6668ba86cd772b658d9d0b1b0a5e93628617734cf50951e24da7a6c85784d847aee6c9d22b62b45dccd32a634be99d0d36643e4c095e09334c274bb9812bc4f462d81364953858f30c0bb5dcd90675772c66c96e2c60f50ab15e3659d2b638256d810af62cc719abb9c22ee19a61a861c219a6caf60cd0bf364e15bcff)
(k 9 13 0x18a0d32cd9b26e1a6b9833a9fb061b233d6f2dc314694c4ae631218d6259b5bcdb09faf67f8ce97b50c2eaad86286299d2c60bb36473cd35a55b16350d8f0ff0b493d2ecc195e6fc384a1826c8f15e183604e14dc11e604e12ad9f5dc58cc1afe1b231a4f4be9c22d25ecbe98a2f669834d3d7056f0275a50c533ab4874af6c78c09754dc60c38462c62b4a2b6bdb1e2fe2fe67a6eb18b48d9191336e08e78adb1ac48628e919163cc5af6b78bd8beb06a1b2a6183062ee59cff1673065585fd8330cc738460ccd1bf2de698b78d304eafe4fca131c274d33845dc6997a334a189f97f18d2eeb798a6d81436fc61b36b3963044d8908b18670b36b78176c4ace5fc3856f69c1b6628b3b4a0c359cb796e0af0c3196e1ace5bce117550d830db1ca0cf60cc51a63064e9ea196509a515e30ce10c9b7e384695831375bc316b79a6e089b963625776746fc31ccf05da1e6fc30ad299ebb817e5b9b613e2fc579c250cbfb061b61c21c25ed1366d6f5cd5d)))))))))
(br 158
(br 161
(br 108
(k 9 16 0x6653f0c31feb38c7aae0a91ca8a95711752cc68a598731eccada16559cc79575ec5946d98f1feb78c3845d6d52d7705b8db19ec98c397630ea59531fec98bb17732ab794706d9fea58bd93f17752c6556f17617661aca1fe33c2dec3986b1b320deac6d19330c361cf11b31fe63c58c58d6f046ac6789862de52ca71932968bb1ab88ca8ff16f51c1b651ceb14b3fca71151656945d96f30c30ca9b0e1861ca5c54514b3fd175845dc5dcff09f94e4545db2a35e11ed28578d32eccd85da1e61830daf3860f269a2eac859c1528789f61cc31fe564133176ac9861b6c385bd332dc538b55dc1fe30c9f8bbaded1aca057a2a13e548bb0bb97647986052cb35dce133c5dc52ccf2ce2dc2a4b39867fa2e19e3068b8a751d6914b052993176ac8d2a96635770578cb9fe33d77020c8f36c2bcc321e2e267b1eb18879712c208f63d6361c2a66d8ff31e52c2c66d9470db16ec78e10a53fd6119321e30e31eb196e2ed6d1a5197665655bc33c6d8b796e3167f81e4b70cf1b62de2a4b7384384c30b89722dc52ccf1867faee1fe2dd6314714730e5b9935b41a52dc34d935dd595a541)
(br 178
(k 8 12 0xb185bcd19c2bb8eb0d53fcb517705e8c15dcc1ade618ac8b52ee8b86185bc9736c6787a8c5b12564d31761913062d2c49fe141654eb0709a630c384749fe1a675b165a87a8ac9863acc12c6ae8c78588b517233274aee19e3262bacd8bba96cc8cc8c13a46658f5c4384664b91aa1863b4ae98219ebdab2057b7e176678c35dc0cf45d7762c33d7b27eb4a8a1a60d35bce102d5692ba70870ab26786d8478d32de1b65db1e5c8ae8aead214128cb910a574b78910fe5c956146296568b50850b55bcae9566782e4b7a822de679662de5b9fe09736c36cd33ace5)
(k 9 16 0x29ab883c4c3282b18a9b1213f3943048a99e1d2394bb0bb30c30cf15643fc354ac986078ab2bb9ee34c03193eaea8e60c618c13ac0b345c504be96a2eea38ad5a42825756956433c23cd32a415a22e5aad228eae992708454455592ce11530d63167061976aca8a74830cb68acace58cb0a2a5bc3128a96a2a4e10c301bccf17130d631a6a09e2c795e0ca96d35260d5d0b496ea08c30b6adea99d64742a6ae9711ca5a4ff0ff0ff1610e5564c116ac68b0a2a1a62b26183b42d54136267ac61867f9e2c785dcf70ae9e21525a433d59394ff06a8ff1b6acac62de08797633d59152788d31b66185b8c30a92b2312b793f36c32aa98aeab2454c91475a4eb18d4759d2f438459ceb16d5841a6b7a8e332394b917a324578768b533c514d29a62de618bb585770e50b68678c34751534a23ac6b121caccafa117186bb833c619c2bead215d22e54cd30b4a7e63cdb0c118b336ae8e5057aba698a70853b45ec5c9e26788b9772ec1af3ad151a53046987492e1d25d863d912f6788cdaba61ab2ab8a983fd6f5742e4305451452d434c54ca93620a9324ccb3a1766a83fd6f62445ca3982ae8619e2b881af2ed3330c8b86bc6a98236c5ecd35741726982ecc32ba6a86a9773054502ecc335430c69aba78ab22ba3fc30caeb061fe1872ec7896f30d7717b51c2fa6996a0dd1826185d9aa36d175a4f5)))
(br 105
(br 116
(k 9 19 0x2ee0c4b3a048b12ceaee5c4a095e2ee24565292ae85ac63d4103549d574a38b594750577674574c79471775f462d6b55ca482ba3baee16a48acab481b49915e0fa588b59770771f4a916b2b455c2b88b962162a39532742a4342b59472a64eabac086d865cd2972ae8b518f30c166b297701024d90a9f8c092613627e43a922925958f1810a92c46a95e5582445c4b90912c4548fa678388569b619e072578d912654986b585982bd6b1f42ca16257b024c8354af1652ac4996aa386181364c86d97d30d6506192670b0230e2d45f56b1975c45ac5a8c35954954d450214c92661265aaa611e54d4102fc5790e5a8b115d5054716f1b224c579861862146c85fcb7aca1666c9b628e504af5dceb1710c3aa6b295b0d95bcbe8ad95716f54ca91652ee4c83b8850db1564e8bf98f24c2c4559523642acaf0c715e55cc496517b037956a2a92364990b78ee17e4985495e61ad61475a4b59530a3ad21a51fc5fad61862d2cfadea485bc5ddbf2fac09610c0b665dc6156b1d3182bead2ab8b58bb96b292604c793a2c45688d1225c45c4a938569181152bd95e1495ac326a396b5a42bc51ae22aebd9b215e0b25c4c1595170c6ade0e638467c6956f2fe4e8126469c228e2ac9d2bc56cb5993365695051d06aaba0bb2de2de5a4ab2e4e50c330416b2e4e509157460818f3956518f30cb918223a4e87295ac092623a1a51aa1a52e4ad394a28ae982b290a22e5ac514bf1a51991cad997228a618ae8c309d15a499822d630cbb0c116b2b4394ae86d9825c8bb215570b58b5a8a568759922ba708574cf5ec2b4c35245ac2d65048511a2d64e9022ce5054701026aad63e94133c2d68a98105bd6b302bb9411692345593a8b8639865782825c99e16b244d50af26428c4c9860af2e48d0a09b645c9d36559)
(br 179
(k 9 16 0x2eea3858ad654cb29611e25c8354b28b2a2e54ce51652da5ec2eeb2b4ab58bd986ac82de24d9b30c196998930bf1811924789330d531772dc2ee5955d51ceb16b0648b551ceb2bc15d23cc306aaba1811624c8b5a66574b72facd99263d7719b152b8846ab21595756b0588995dd8145c6049995d2ac564b795d30caf072b022b2ae8489452bd6511528a1575ad5d1455c40c32bd175a4594578c995aac8be87295d59430d5905fa2ea385faa616234a61ad6c09261774cc0e62a4bf0a3b365797745c56460547574cb0b59b61812c2b5a8e1663165f83188d063354af45c5946a8b5aee2d4b70b0ade11ec0811eb7981254604a92fcc3364e10991335dc574bb96e63c5dc15ebb89991eac812e4a8af11e998609455942a4b4a9ac7986054b3260533171047986c0b0ea98564565775743556951c5140af694d91e2186634c11c134aae97b564594d7823cc304c98657b522caac8b29b16e4a9857aeec082aec7b0231ec6899aba186cf85a8911772a455cd92bd895acf5)
(br 89
(br 122
(k 8 11 0x182b28d517766d5d0bba66266b78b50c95c597177624ac90f575531822a5690d5132a2860ade2442bcae96f2d460465cc7b1aa9ad62ba2babb83985dd6f0915745391e1452d26cc730a912243a7eb596e29a5fd3317f5745c4aeb0ea9854caca66c794b19516a2a6bb899ab22b2aeade0a70de226b7aba2ba5aa8e10e10e10e998b531ab78b717728e1e22a4cbb1e18910a304871592ca574a4a26b791eb595617f28e5dc32e37aa613a2a44cadeae85757f2de63c2bab7aeec38132d29775bc5fc564b2a7ea28bbaba16f5dc2a46f18b09121d3f5a429c574990993658d5acdb)
(k 9 16 0x6d81fc872f44fcc796f2dc2f45ad8f2ca558678aeab20b2adeae9b61a917aae833c558995945fcb797aac8548dc95931eb28ac9aa19e58a92b58b78a48fa2cac086585caca2f55d0de2ba4c8a48a49695acb50992c54744c33e2923a6c08ee0de2dcd95ac59432d5d51c5655351417f2deb58b7a827283996a1723525aaba1771470c0a8ebbb364385745756f28e326a5a2e3183555d2b263c5bd812ca0de2eec08a2acaa3ad62d6254d515a1591e48d1221692b4a945ca08b78aead652cb533caf16f16f1fc1fc5bd5d51c18c0f24690e578bbaa66580b16056b2824cce50b589d1f45bd412fe2dd6b63c7d2a42a4b7b0e1569982b4a945c45ccd867ad62acb55a41322bca99522d63994b514244548b78bf99b2f6a3861d6b3022de57a2e36c750bfa8e5bcb58b595ec98b75754907d0b599e2ee2bd172042d4a08548bb93a8b85aca916b2544e9b63784a8254578a913a8b8b52059306dad62eeb79531b312a515472642ee4c82b2bbade4e8d509d22a2cab78a39772a4282bb8e63e96e6c9c21495ac658999472d616b5bd492ac0cb5dc5c82e4bd5acab2a6ac8a099e0ae99e2f6b5ab2579e205796aa38a98a4953214b115d05a996a99922662de65c6f17e43c2deb495d51cbd13f05dcb2a8eae8cda821b253ade5b8645532ca2ee30ea994750416554d5d2ee161326a09772a6b78fa0c99b25256f0d94fca736ceb))
(br 71
(br 197
(k 8 14 0x55cc7829d651655743654131eb781eabe8f163c2b2708b08f536c5eade61855ce11e20c3504abb1e2aea599e16f3d457830478ab25e830d6f2ae678364c317a2ba7a8c60f52ae618788cf2f48705c8c117a364564f55bcdb0bd0acade6c87095e3d4b75dc5942e4d917a28a498a296e1865942dc6185499e5bcd90b72bc24d573842fa619e2159254ab92a176c796f2e26188115216e55cbd0ac9694fc2f45bb1e4982dcd90bba9a5485c8a9514db17727e16e6256f574f55ac594594b92b2504302b28ab8a2aca5a849aba1b22bd41384504f105958128ab595d3d547)
(k 9 18 0x1532de2e20b761cbea92624a29771a53125158f17d1a32fab4aae1ea1922f51d2eec08b78beaae1e27a83999111d385810b71263d46c8e5514995ac2eecd8bba8e18955c7aaa62925dc5dd570f56056b5745ac1cabb8b595d1895642a5532de7a956998584b58bb95363c33d5716b11d51ca9a92708eb1691692dcae8bea8e15662577177126a99ea5a86cd590cd90f564c78bbafa5355715761c1b2d18c49972eecdade15e2ae31ca292609513ab485da8a2deae9ea2ba5e81764ab526c84986c9ea6d8f15ac21eae88aafaa99862d2514ae8568ee15d524ab07096a1c2709452a45a99e15616a7090e728524e12dc14767ce110e3025643854526c931770b72d45745aad6578488a92f444c19e51ca99772d4e13643246c8c730c13a514ad0e12ba728a736c2dc578d916f2ba2decb8bbb0e14eab9b617d55cc396f32ea99d60af2ac619e22661692a45e95d51c4982d2a39592babb96e15d5bcdb0c79ad17ab495918128eb88b894565c5955d5ac31ed995d17165d530c10c91812de534d91572de2ae564aead654cc1254224bd30c5dc6646daae52c305531532d455d6b0b518232454abac49eace85584c84c8bd19ebb82a5772ac19e5a8bd17d5ac43c995951303e99e1525f86c87709b24cb515613a1922d62f8b7afa5dc5b0ee568568c494156cc396f2ca5dcb73842ac5b95e2d651cf10c89e236cc30d90bba821b2539b61822ba64aa62de619d62ca16a3042a42a4bd43c87024cc13245eb1e19f2ee17708d63ca917c5157d5aca58c494916b594acade0a93125a854982a995617d2d42ee5a97d1692e25f467cbeaee649522f5470b59b21812e22eeb48bbaba54992177574bd36c3044e8b50ab897304ae8f12f4c30c32ee1952babba8e1521525dcc7ad2292c38c3a7e2eeb798d09d18e29a548bd6045bcc485aaca30d5d5acb73d5c1))
(br 62
(k 9 19 0x61aee54ca381326195e2ad6b16928a2a4b716b0b5abac496a0af2d42c45aaa60788fe28e57ad637e51d811451eaa987a8af5dc25d8f2ac8b8879861aa2f455ce10e13647899e4d8c783787f55c51ca6b020c33c4728548e50e5604e15242f463ce5302385592b45dc2aeac9e22ee3c58f0f160454ceb07295d16b604931a50b763c4e85ba9a6c9c25c82d66c94e2f436c5046a9655645b9721b2126b2a8a14151c3248714727e5b8c30af0b7ac2535652aebb9d61261265782f56b30c564cf3c41465b89310e126678ad15727e33c9b3842a45e8879861b615e3785a90e15e498b7831c6b5acb718115e565472542dc618b885b9b22a56b0a916ea38b529cf562c16951cac95633c19e538bd5acb29532265dcc7956156ac88110e31e498bd0bd0812b4514a933c9b06590e04e996524b75bc1ca568274e516e658fe15a454cf0cf1492b4659527084d85a8b7384539b20d91520a944cad394db032cac96b44cab19e1522b4c33c4514c0846aba2fea08b78b79c22c45e85b992bb82d48719210e878beadea98bb98613f29cdb3ac112ae8ae8a962454d990c313a1c2548bd04295264b020953645747093a2f559054aae5bc55c9b05a98f159364951521525e8c95dc5dcb70ab16e0c70b5186b78de4fc2a46c95e4a8bd5ac5bc575770cb98e1b2b7ad60a929d3f0a963cdb06c8b595d324950b52f43245a85a96e574a951d693d59d)
(k 9 17 0xcf28e488ad0cf0571624894e0a75ad8109316b1222d658a922245dca91b2a28574b59362f426cad564152a282bc730b52922bd6f29606f2bca95a42dd810cf22e0c906f70d7f35e2ba67ad62f633c6cca095d16abfa8e0ab0ad33caf1b2bb8678af63c9b16b2044892628c4488d1622b4364a916b2bc2b5812fce111314e54c504cf3c45bc28a5a85e8bb97b2dd5d0bd5054706042257f2f4870b153464aa604e8b7364a72ee5bcae9b67585dd892d216a16a5ed471b654d5d08715918154cab4cc16a4fcc790e26c1b34fcb52dc2148e8b71aa57ad616f36c2deb596e0a9325470c954c16e548364953257729cf50db21e1ca1b6394bf59467834ac0870992b58b485ba7ec794b19f0e151475a8e13363ca3845ccf5f4384bf0bf5ad5724c56426cf108790e3c4b914728230cbb9d65e82caa58538cf18628c5acbf136b0b7e1b624c29ccf0a75ac33c9b64c8785856b05f8895844fca751cb736412e2de4cc8763c2dd6b12627e6d8ae85bab2a39ea0574b78b52bce15ac2bcb78b596ac794b2ae1c21873844753f2de15a1322a4ae92a5782353f2de7aad65b8878998ad2bc7a8574254f528a57ad606ca82708b514e67aee2ca0b78c6578c78b7acab58bf92670a2e09f9262f4a90eb3243242c4a09523c4af0eb16513f5c4a296d24c3ac3ac93395990a9057ad6c09ea1aa5042f55d22eaca8e1762b4364a09d61d65e8930c095a7085b93f3d4db1ad8b))))))
(br 112
(br 108
(br 179
(k 8 14 0x2cc658b584a96156581181514b8b5e2a4b798616e45c2a4c366c1c332d171594cc3fd6b08b9b62d63fcc76bc17732c57a2e15eb5b3618f604d7b025649f15e336b78c096f58412ac0ae2302549863062dc598b09b130c1af2bd7730699ad241862451d61302ca89919f15e2cd170acb0211a099564b094d255a5152618514c6b261cac082344aab206d24c61b02302b0b4ab597e18660c60d692ca54c514b78a9963455711530638bf54cb29322d6ce830c5bad6186a982e55318e60cff6258116b30617ea99891895c4694c3585870af117189302a9b0e2d54b)
(br 197
(k 9 16 0x4589f31c5a8af1860a69526d88b98e15e2dcc316a4782dc5accf15730c6f0b718130c67833cc7186b5a6e1613fd8705799ea593613e18e5183798613e22ccf1871815c4b7025559049a2ea597162411630c9535a2045bd715842dc52d4130e115254c35348f0a30cf2945b83e8b091a2485d0b899e30cd50b59892c2d281f4b76054d164b906056b5346055718122aac8b58b58b195730cc4a9a2c6a08578db17718122a3798622a63ab24a86044dcc325565115302a286245ad4d6045498d0b5a9a2d6b1a2ab8860460571534b2b0e2ca6045954152ca116315235ec097b63c33d7f0a95dc9f8c0a8e3785797728e2d69fb360cd83799e4a8cdae2ac830d9b5856f14d14158c12ab79931172d6c0ab29b8b78b791e4fc4fb0e28e1262d2d9a2e13e326a09b6a59661aa28a5089916329a5486d15728e10261d61161514b503556328e8a9810a396ab78a95c46fc24cb18db64cb78a29422d64588a88b96f284c9ae22e229ab49524684d8a396f2ae5ac5f05199e45ca38ff18124c8b0c78b799e24c8b1b645c116b0a8e598549b30ab99e51c8b08b64c8f17b18f2b234aa0ac61865056f18111728239aca1811bf635b35aca1254bf)
(br 206
(k 9 17 0x2a42fcdb19e16a5185f98e2bc2d65a96e0b49810cf22ca91153024f8cd8b1b0e5bcb732c5a833ca916e254c31f407d534a519214a6586796b2bc5f8b58a094a1fe27c7d2dc0f2184b72d422c5b9864d82a56b16313a4d82949b31c648af0eb2d45c44d86045d254c302e96a2de33c1bcb78a68ba618458b50cc22d932542d42a4c996f1248d2fc8f033d6b1923e8d516f2742a6b794b2d431c678b78a930c2bc618c69b35dd171594cc5a4a48b7915584a596ad484a8a504993a2946a95e06aad6678fa27c5dcb5b2a22ec382c2d28b19771b6c6a96a08ac9534cc24c4f84f89333cb596ac98514b4b1e16b30d8718f5ec54c22ac7ad6b194b15922e16b30d530c32d6564cf5bc5ac67ccf51c8b05a450563181534a91f46a8b78b1830d6f5ac6f07327c9d16b2825296e598312bd8a4aae29ab186256b5bcb28d1ab2d29450b8986c682745b87f92a99863833d6b2dc7d07d09d1751715b2b22b2b79771a528ab584186f274c302aa9a3942e9451891864e952c0830c2d6619774dc5358713708f2545ad7730c5fb5e09d625871545ace56042d63e9411632ee322c397b5345ec45cb5ade55d891172d630c4e82d65dd4d30c95605a51590c36054518928a5a8619713ae6bc5a94130ec68e616f30258d710bbade6055331a35e58cc0b0a16b5c591163095604c8a9a8a8b28bb96550456d8117722a6057152ca1)
(br 215
(k 9 15 0x63a2e2645acb797e17e181584b486dade8b86784a97eb5b520bf2642fc57a2ec98b597119e2a65bc758cf6a417e498eb64cb51631595bcb58b530c5acb18a99d631c678cb96f30c8b09916322620ca51862c60bab096a0c38e6a48379524e96e29254cb094b1615bc454b7ab213ac08a98b09691475c4b51b134a2d436d815ac998bb9b315e8b8548b5a9a564c36a42de51d6b22e14b33d530c78c3b02b585f84558f61d630b0ad6b798645858c9313e2d25854705a99eb5852ccf45c6db2628213231aa094a35428e379772c62a42eec3ade4e96e598524b0b4a17b695590b916b2a5810a6b022d57109b2c65dcdb1d622e6396609f584b888b96b604b91612d25c4b50bb96626ccf6a426c4f8639b633c3ac20cdb18e30267966c9833cb90b898152cc722c58cb596f16b31e61c8b30c1891fd69177564b78b4ac60fec082cc7f584584524585695ac5856316b149584b1a9ac38c996f1b16045a8548b5455712dc7d0a4989063a9217eabb02b58c698158c2c6a68bb96361417e30c73191455590346a4b12b585ddbd56434aac85f8c75ac99061ab22ee4ccc3ac60cf15e31cc31c95dd6b53581163163282acb1a4a8a982eea6b0234a34ac0b1216e2bc5f932b58b51892965dcb1a823f8c88abb02a28d88b595311558c4556f2966a830d155341632d665cc3535810dead654d895c4a1)
(br 224
(k 8 16 0x61a92b59651933020e6b5ab219e3265faa6057a2ec98c3132b78c78b59594dc5ad4718f5dc9f8b89775bc5b4b2b0e5b8bb94109f61cb7a960548735256b16f5945acb7ab20b52fd5315352c8b0605712d6595b105bda55645658505ac1ccc31b4c2bda2942dce56042d6c0b1a4c830cb79972b6de827c679863682e9523e84c94a16b61ce519b15b61c9d6045954b0c0ab6c6b1214531a3986395319156515354a105a8b2947296b49816c430e5b8c098607d26cc708b1875bc5bcb72cc2d4bf2641775bc55ca95a430ea995b326c68ac9572a68a82646d0990de9922dca91f43946194230e528d19572b2142a9861ab64eb0215e116598cf0cf2d54b6248f)
(k 9 15 0x7d07d2845289d1472a64c861d5330c5aca99594cc604c98bd9934dc2d4bf1cc29ac08a6ae21ca5c5610bfad6ac82d4c7ad6b4a2a30253453430ca6b02504604c3aa65156b05ba7eb49523122fcb486259b1fc2d645d93186b0865cb0b36b88ac9652c29b8524c318d54cbbb0eb788b8b89812d2bb854d77366a0a961892b6519531321b624d6b1532d6998c78565572fcc398630e31a4cd8730d4d60422ebdb12302b882d6d8b02c28c496a5f8e62d633632ec3ae216b565850c30619aa2d4b5ae2c8831ea698618eb5b028a834a5ec61d63604a0858d811815ad910618b58c31f5811816c5715341376057b2ae34a55c6f5815ad892a4362c8825499694362b28b2b02322b8a6e0952b6d2856d3732ec0b120d2b0261941634302cb8c8b1a31ad1b362925c4c08d48adb02c48c4b1ac3ade141614595891450b563571189132c0a9613f037b02c7ad630e605690c7aa60a6b1ec3ac617e34a61d8f5ac5ad3f61461c1bd8531ab7861c5658f5acb286e56b51c6055319f15322ac7ac616373c54d8d5bd9106db0ea58b18b798d54c44d6b16f2c69b854d6f61c5bcb1a96cb863d871bf30e09b16ec085b986c7ad60c363ccfac619e30d7b0b522e34aa08c796b30c1a930c952fc45c6196b61d6f11752d612cdd3))))))
(br 114
(k 9 15 0x153504695595bc534615412a42a4ae99e264b315a2c45b847866d5928e3121ed6b2ce13259d5336cb91590990d2c484c95954c45cb596234a58c6255929a14d61d532e4c7067a9a1662dca6b1231c574a68ad18eac8769721593fc5651707f36c5b93250b0213f1aa36c991b133c17b45ca12fc5bc24cc7145296c583f85fb1631663b0218b362c484cb0250824d611a516d6c4c0b12b39720992cc33cad0c08a336c639721aa2b4bf0d28e63122f66aaba17b62463b0250ab219e1cc2e5810b95746942e48bb0217218e6aaba27ea5926b4aca1592842d49311736c11723c5f972518d5062cc09428b9770bf2b2a998e2ee14223c76854aba2d4a3054b1217eacaa616a2a65f96324ccf55c04da7e142bf855b02b58598558b18cb932cb9891a49d5acb357452ca13fc574db04cb025fd5331c2d22a42ac8b0a92a61422cd9b0b314258b022d56b0598a307d31c4594219b5aca90b32d55d16f0b55745b56917f306b1a826786a82c46046a9662b41a4515532a4574935ac694ae8ae8b12a6c09424585bcff0d52ba2a469589162b58beaa6998588a50ad16915a4795231250a8211e2cc5744792628454c7305095a5496a5fa922de0f25283c96e1335a4ad1170ae99ea99522a613254cb2b02292a083c84cb025c85dd412a454cbb8559775bc5488b87689954cb2b02c48b786a9532eee484c917604a08558bf5745bcbf8f2ac94228e165282b78a0a8e1592ba61ca0adebb84396f1332de55aa63f8bb8575593b4285410b1a825488b33cb31530de30e2ee558fe26645cbf59ccb)
(br 138
(k 9 16 0x3a47b85085089d5745746742ac679d2b58b5a9a2fea985f55b09b33e33c18944d5d5fd6b2ce30ea99261535fc5ad3f15359c66c55aeeac98e17f5742fca114d15324c5344989f2743a56f30ceb6042cc28a59ad65bc5bca316b58c5844cd59159050b5ea6ac65bcc30b33dc5848b94d15651cbf0639320c3264e91922ba5085dd594cc8b8499335acc71661426193a17e2c43a49f2945ac679590c7574264a69721325f8508b330c95604604ae8c36ac22ea5851c6256b3a55d16b16330d4d0a3831c9d6255d0bf1864aac216a6241867484e9662fd693559d2bc0a9aba5197205a9d24f96f0931163ac5191e302509861722d46199e1335dc66c50ab22665dc30d5945c5f4bb97f0bbb5e5fd8917f605530679864fd6b31c2a6638ac8a998e508a99892d45497e13345c6796b022d6b2fa2a4e930cb386785bd5930c2b261ad629ac894257aae18e17118122c27c36ab2578ac98e5082d2534ae8face952099ac6578579472a6b78c72cc5dc27ceb02d2a3b268b85b8ab4ccaf59ccb)
(br 90
(k 9 17 0x2fe5b46546b4d55ac5ad83024889ba2ce8cab82b2831c619ea2aece8a10768cf65c6c4ff27e16e89aca33a1daabaee17e0b9152379a330c594ce95733c3d4df9134dcab99e2bd3330c898debf85ba7e2ca13a7a9fe638324619ea186abaeeb5b120d532aa49b11a9292748b5b121472d658d49163063b16b59772bcc48a96754103d46483d9fea985bcb338228455d8b5ac2cce098b595891653543259d644063b12548b91867a86c5895942c61e5653a5711890c90c951cb595e1a9392b5947525610a39d631c152568ae96667831e379862dc5ac7f97731c165574b333c7714905f9863983065ad13594b68c3b162caababa28e3fc16667a2ea58b58b7157166678b59865492614726c2dc678bf18617e4a8ab5bc2de292c197730cc98e61833fca386746196562c62cb35ac1d2b2851933674336c996630d772daae833ca38c92cc45c325770931367f98ea595e3120e65742e5891526185c59d2ba19257589047b125aca931cf55a42d21d2b299131c13624d492fc525710b91aa30c30d491cc16530ed69771771935959d5a41aa2d2b28c3030d695fdad5ad493221d2b8aba2e22fa54d49026cff31d690579492cc508b297267a960f55c409b45c5f5532e2638c319d33d492a54501cd6116952c2d6624e9574af1693d42d65f56916952c6555d55d8d)
(br 162
(k 8 14 0x39ad633d496049116319eae8578b91664e8c09590b4971354950c0aba564991621713a4b904cb02528b494b2c22d22a652d7d5242fe5ed5913f2fe565690790f5196b49615dca9aba1175f42924c8ad9861d25dd5d5642cc99265491d22c53306d34a5749304ca6661ad61fe15d3fce954d812742d674826461ad6a484a8a9a92ac84e85ad952da595492d217b525591845943b5532d2a5830e5ada13022d661d9552409d604e90c5b825ecd55641661ea2cdad5ac2bc6aab2595690acb02a9aba488ad8bb8bba3ac08524524b3264ce8c30af17e56c36d493a56b07aad632a1eadc865cff0ff59d7d604b699154c5f45f4e95a4137604e95c4a931c302638a9832d772a69993a3023022b2a993a618b88b8b020c74cd7d05faa62bcc31815dc2fd472a4eb)
(br 174
(k 9 17 0x5044f8a116e5c87a9661263d42842ae59c6f1425c83a4b927c45c5acc32cc604625590c255afe0ab5ac604b5b069f859c74b02136a48cb15328c07b5256b0b5a92a09563021891a4354793d405b5fd532ce49820cb4ad66045acc0ac6a48ac81e4f55acab2ccff31c27c6a8c1828d772dc59cb1899aee7f8c19861bccb8992ccb3859c8320c613a450a66558b70951060711ecb311e6184dcc31062ac2cc6f24d6b0932b260c60c15920c2cc6f675335dd1717717765cc18bbafe1feb18c297f03095630d9d5ad4131c504ac996578524a08a0996604ff0c49412dd830c4b02bb8648cb1772cd471592ee618658c097230261aa67586c5812ae2e227ca9989324674c48b1a922a6ab99e29260458cc09425f83fc51d1315365ccb15355c33abb953187625813ac06332ceb17e166678c32bc23c312ce84cd896a42bce960423d690cb1861fe30cf515e32e23c64d811d2bbae20b31ea7f82cc992bc898b4aee2661365081ecff3d41323789b1565785787f8f61a45f9060f50992cc6944d890af0898af1a58924c24ca48ab84a942524cf0992bc2849d30d6b0d4b021926043027f966166898649421eab588f62455c24d713a55309d03ead6a48a49421660ff1f59d32d4131ca90749492b2508af17e2822bca9061942598618a913a5b874857ace1810b1aca166b5b3aa486247f1560b3624955641f4e92845ac559410478ab186b5855966a486756b282684790b32642bc1065785795624d6b18154ce9055c79382ce859b1210609b2bcab3a5590c32825643c8e92849d0c316e0832bc9b17e061b125256b067986ac9422b25947a8aca92559aa18617f6041a46183e8f57044dc6f27eb5b122a6ca87489b8f56243d5695dc26e58d49504a931c91)
(k 8 13 0x36c29ac391715730eb5899b3635a2557731c524578cb1562926147bb0233a18629a4a8acb0ac08a09831815ad492ee0e95acbb956638c21662dc658af1863985dcc3196b781668b88bb0622ebb98e32d4b0504b333c2ccc916b2fc998a69331335dca38b79872fe2bc2ccb794732d413ac0facd81eac08b32bd335342bd4b2aebb8a087a8fa61d8317719e60cc307ab061d2ad8a591e083675770b897d306ada921d25f45f58955d1706d8c355c67cab8abb4a58c186578e0926a6b020d21d22cd1d16250461a9229a55c9f95b3d56b31ca9)))))))
(br 182
(br 179
(k 8 13 0x8b836c7f8ae8db32dc31b2598b487fae21fe36c3fd8959432c6cab20ff5956b64c5356304c9ba1953fccb16b36c43ccd9d61d65f8b59b2a98c988ba9619963d8706c4b93c40d96c4f12d5b9061d6f18d61cf52ec45d4b36455d152bac4830cd51333366c8768999b2d29151a5304aeab21ba18222e574d532c3fceb0c11ea2b2788609ba618ae91736c1b68b8a69590f127cc3365692340f5514c79ba30e375b907aa8a6d8d894d3643321fea59873643d55d18f3958918329a63ca385d8c31b63743fce545d691172d629632e6657d54c34a6c8c147460ca99170d95ac7695d16b39589604a90595831b2605a518f1595bd9b1175a4332b296b1812ca2ca49b06c386e457ab23ad3304b86e9762a58f15b5bcae85497e618c394d58cb7)
(br 197
(k 8 14 0x2f4304db2ca0b333c7b8619ea2ae768eb1693748b0bf2c619e36d4b0bf5acd90d92ca2ca67831a6c95d30c574d5564364b29b68787f87a9653542fce53fd93039452c933fd9331c618c78c99572fca599e2b23c4c083c4c319eb4afa1333fcd918f07898658ccf43c9b11730e66c574b49472c65e82ccf11863dc7595e08bad2be90f55c2fa6d8c10ff1b6639891867a818952d412d6c994d364a91610b18584d95acff1775bd8703958f1712f56327e14563d4716530eb797e2de182b296b3022665ad8f16f3323645158f51d9b07293f5643d56f2ba58c58d6543cb7)
(k 9 16 0x1172d65dc17e2dcf719f28e1162dd8f1767f85b85acb713e5d9ea05ba7e5bd8309996ebb9533ac2dc788bb98716e5bcf530cd90ae9da1dac787f99f2ee16b63d1339428c5acc33c41da89ade55ccf0f50b7294574bd0a516e7287a852d9321e2dcd90b79ea5e86c97e5485485b941292594e52b42b2768c3304db07faee4fcb5987187296cf8548a3b6654d8f0ff0ed44c2fceb186b78356b7aee15d5dc5bd8f5649f86055d18f5656b0d92ee31a5058f54c5dd4b64c54c4ccbbb1e5eca596b0e5182165394c09da52d6f14b2d6c3afa14717b2a6c796f33c3fcc70e532c2de728bb18231c659da2a62dea39d61493fc524c309b3d463ce53541ec4984d99e18f5acc33648b0acade31e6d94b1411862b29995d5dc3645bca298163c60430c6aade3659b18f64cd387aaeea9a1e1fe5dc4cd8f27e31e5ed470d91ee1fe6cce55acb705c82d4b92ba659da05bced6e4cb0ac8ff15930cd563c32a504b4b1e67861a92788608609ee6d82dedc90f32cb29d60b53b4172608b50b12fabfaa628e4f9d616f3c4574b91892d4ff0ed1622e4cf32c172c085885a99e28261ca552454c51cab19e659ca17217a0852f4910c0a1e5c9ca304db1870db17754d0f22e21e5a82949319e459b23f833cff0a49aa13222cd930c2d6679ee3ac31e789da1323dc17f3fc5a9aa14a67a9221e1aa5f97a2a633cd93949b0f115314d33c534c3182658898a50cb33ce50605532d6504e51826d86795e15e64c878c08cf2948b89916321e3acdb0b1a1e619b21455aca98224cf3fc7b8a99d61ca364679e2a49520cb16b514505630733fce517726651c2fd6b16328a728c3364594b193f1fe5dca39d60cb394608a93b4b7794b3)))
(br 91
(br 196
(k 9 15 0x1491527f8b5ac2c596716709361d5b3fc899ba15e5dcb396f564d916f16f3dccf02bd6b23a106bb9ee364d50aeab223ab59b62b218eae88786196f574dd0ff15b5a4b396f31a36c910d50d55a43fc5acc70d530c65aba2ba6d93a1ba0bdad66e977574a916a18359c1862ce7fb0e43c5c56f56cac806391ed78b35ad870b35ecada926c9ea17a2b26085c9810b5aba7a94d2a41967f96a76869cb2876b26b78504c0ade0bf2de608c096f2745bd15167365591cf30216a5750f56c1b21b2c0aca0c75746cab29fb0616f19d5a457581274574a90c92ba5a8ac8b7b0627e186c096f56c6045aace6c9fe2b62c2b79692ce1b21dac0ab217a6047a8cb575773ac5bc2cebbb022d61ee6db1e302658b48c75945bcbb856d4115b6042842de999b2525591871814fcb7acac19d62b22b6302ac9420b398e5c8a12d2b28bb95b133166b58b48b9594bd0b5a7e266b79815245dc4fcc097717761d5b1335bc20d6b09359cd93fce5)
(br 210
(k 9 15 0x5bc5ed951455ac1925489960461ac65bc132c0ad6166b2a926c85eaba064a92372549b2b48b496a3026088e854ac62ba608549ea2ee28a535332ce16561c4ccc38585af11d675415dd631692c22dea0a8e1d358c63c4db1e498265452ccbf1630bf2cdaf1af2bc17e36d63116b7ad66c85996316f152a095d16a679ee23a0c35f4b2a8a29a23a53461ab662c534b598b58c664a28d95958115d2ca1522554d5a4b08618b4b064cc5a5631452c6b0ace6e85a85a465aba1b68a8b515d2a4bd16f165574c114729a182b29ba14d454608a3860ab2ae8b48fa2ca32aa396a14d60cbba66648658b5152a0810ab196f1875854107fac65ed4d16f0ceac656d4129ac183fccdade60d591632662b219d58c8516f0ce9022f5635854116f14143d5b061ac64cd4d5dc584a6959266b385bd4151cd93ac0b79d6b282149f152c09822d4584ac8acaba2a5453b41b27b8cb18e06c98eac8f61b232c2ee658a10d7a9a2ee5bd613656307318ec5a822c628c2fcb1b162c62c6b79661b2b3aca2ca302b185bd93302a38a498b0c5adea08a096527eac8c3b02c1829541052a82b78a0ad22ba0796756f5643b5810a0ab22d42cd6530247aee758c08c0a9a5641b25a54d0bd1333655916abb8524790a10bb98e56ab22b230eb09b22c25caca2d22a461cc70b5ac663d4918718b5bc62d63365413fce5)
(k 9 18 0xae8b493a30429c5a9172d66c8dd028c539b22c6c395d1594cd770d9166b58b599e31e2ba58c830b3ad6999aa7b8d98b30b58cf26d450b2ab2c585ad5919ebb860cb92d6b19ca1963942ba898658c5acaa299e768364578534ac9b2274aea1e2b243c56cd95bc5a86054d2d6549ea61887887aba30c30caf15d2b2b78bb8b2b0e59c604b3ab22b29fb0616f64c5758351ceb060c9317a7f87f9b232c594a29722ca2e56316323a16658d6b3dc2e4534d936c28a475673742deb299b2ee2ce5dd4d30651ceb06c97630e7f9af1ba36d6b574b79670d7ad6b1845cd998f674b598356c32c6da8e0dd03e9926c952a69ea1672ba5bd652c61653fcc7ab60c10eb1fe728d95958316515b2baec99d5dc3642eeae9d62d267a8e1ca05caee72ac6054986b1899aee6c87286cb0eb2813330e649d6548649b237472ad2a6b0207a9922ee659473ac59cdd09996360431eb19772d6e48b490f0eb4dd5b1af51cd916917756cc68b2b0258cc10c69b215b3d5692c65a91516b0459aac586ab2a3325a5771ab2ee182b28608f530c3d4d56a419e60861952c0833cc11aa5caba2d61d6a387a98f58c15261cc9ac66c83046c9661b2c5aca35e61c998db16b2666c8b318658d67515710dd02e4f758cae85a8d9595990535633658d02ccc9ac67bad21b25a43656515d1655bc63daf1fe5c9caa086a8a286c86cad65749b3d43d4db0ff2ca58ce518733635ec19473ac1366c84986cac67a87f9ca0b52ba499333ac1ea26cd930c8f1451812c62c61fe30d6b514dd16336c30e7f98328e75830eb29fe60459459563514e52842ba7a8a28b59812de7a8c336458ce51473acb352597)))
(br 84
(br 203
(br 160
(k 7 12 0x16b534a99b2142ad96f14d2bc352b78b586eb52b4a922de659fe06f54931c5e86f4e934a1d2ce94d3643a4dd5a51d1492260c73a59d57433c5c4cc9b239419e7887f9ca18f3c4728dd1b1365af18f1ca3746db1607f99e78b3a1721b27f84748933c2bcc33a56907fa92292618cb57563)
(br 184
(k 8 12 0xb5ad2574575813fc304a69860de29a7f8604ff3241bcce84b99661ade192196ae9fea985dd5d196a39d62ba29a58d810a1514284ae8bd15d3d4c93b45a41868e88ab2aa48a991726e1dab1b0230258c605531815146045ad452c6a48b1945574cf0ab15d33c6195e748c48bd0c73d42666388b996b3831cff1456642ec24c5598e7a91523aae9171da3fcbe94519ec09420af18ea28ae9fe2d65d8eb3a4dd0a68a4ad6b49470c354c186a9b32186605630b5963524c98d3b023d465a8a2c63ac618bd4543fcb18a99372c6c086a4bd6ac658b58ceaa62a65ad891af26ebb8c33d55d36c4745dc8e8c356c2bc5aac608e9863fc7a8c391d58d495ac5acb4a8e2de2decc86d8659fe30d811870c76bd6316f19566cc099ea9858c759b60c961cff14a2d6678e48eb0ff1921b42e88d3c4c30eb4554d0db0db3a43a4cf1630e954c39274ad659cc3514d9)
(k 9 15 0x2ae8a844d6b0638639b655d6b3d4654bb86e8ca9b65dc7f9eaa9aba1caa6861819e61b0669c1da364c363d630cab36a39890ed0509daa6857986342aeaee19d17759d4528e52c3654d0d0aee3fd5d2de8b8a3833d17186ad8b3a9653459d772ae5bc30d63475891da58d876cd890c966d9d1d630cc90eb3b56f06dade748c38eb59c18675afa0a130c1b25098e16361ccb1d230e0cb61cc759cff0574ff36c2ba6d9d631c8f1d30c35f4cdb1e1452aebe8654d9156b796316352c6255d33d5360411362463d812faa9836d1d0e91a53fc3a51d1eabe8c298628aca85bcff06f4e9475156256b11d1ea19e898638cf3fc7583ad9d30c26c678be9fe3ac3fc6c8cf30ce956c36422a32a78b72a984c8c347447581061b02186c3a9ab182fe75b36192226678624cf1b66187a8749fe638dd5ad5d524302ae833c57ababb8cd8ff1453421ea52d935dc5dd8345c45c45cf5186be8beb120c93646e81f5131ea1fe58c8f36c44cb199e0f1524648c714936c624d92cc364364f530c342de8c7a8a2c4c49770c358ce95ac10a3dcc919e30c196ce8a73123dc619b630e306619d62ce6e860cc497d30c186beb460ff30d870c192618e598ad9865ed173a51d18b16659c474759923946e86d9170b92ce324639fe6c89991732c45c3e8a733c1263acaf18b1d659cff07f8fa5dc2ad6b33c18e25cff36cc353569)))
(k 9 15 0x2c62ac7aad632aa3831d6b4741b2b597d30c19e30c74aee0c30c358c3b51333c8b83a4c71ea30cab5ac3a46c8f515d3ad4716b0ad98e8b8749860c33a4cf47432c728cf09909930c5dc9996b22e649b2a6b0218318332463d4d0c95dcc318f2ee678534f545c4747a8eb51c1ca19e6c9662fc6385f8cf30c28a679d2b5ad20dd3ac6487597e32c55863ad60d91d2638bf45c0e963cd91920c73a56b064a9a7a8bb9d63b4c3063cf12d661826cc32ba3b4b1a8a0c356cb1a3a44ccf5c42ce55cdb0b39572ba61aee2ce32abf9571950c922a52ade19d11e64aba2ee3723a57f2ce5bc5bd7d605531810cb3745d992ce847b0259cbd0e91ba5786e9962d6a4aba0b7a8234ac0ab61676042cec0992302c7aa61bd63cd2ad62eea685ad5b3022cea6ad26c829a5c8ae97a5a4db0b59532f45097e0b35acae96933c292b58c0aa65a4a6967364e53fc1810a15bccf97b5256b29a679ca2ee5c42aec0ad65a416b1bce52eeae9b61fe16654cbb9b617e2d4cf1d66c8b5855d6b1532d650aba6e82855329619e534e52ae1b633c5fc61d6b604ababa76a261420b333c49852c24d673fc5aca1374d9167292534ab9b62822ec604c711733c5a4678c711516b31eb498618631c9317a1262fc6786f4d29b261b02ad80e6c0ad6186bd86cadea4833cb598636c30c9355ce9061983183604bbab655ceb4743743b454ccb06384c996b38a13758114d2d659ca59b62a632c54c27c479d6648b38a9afe2a6b797736c2ec6e8c30a12ce37e08e7f9b6638ed5ad5d1170605712855b0a5a2e30d67117186ab82d2ab986b583fc6d8379861665ec7bb02b58b5ade56d490b7ae22e21feb388bb7a5ac61cb390f30c30c4eb2a186ceb02a98368b48c36f430d67534d93d589))
(br 77
(k 9 15 0x638af1ee0972f4eb1ba15e1d65a9811d316a5e9d2b485e9650ff0c73249d19e1fe2d42d27f8a13d4d50ff19230cdd1da2b2324324ff05fc87aa65dc4f9925a9d61eace97662cd53fc6785d8dd16a7684e9d21ba75922ae82d67a98e30c604ed0ed0674b29813b559574cf11d1866e82ad1d13e2a6474cf05d9575644b833c4f97a30e36b02619d230e6343a4d7aba7598208b9922d4c704f99217a5f9d62ae678cb169149564d50678eb186749ba1d67ba2a3020c343c3d57f0c09d64f95954c0b293e5d8605593a4c363c1ea478c08c718604ab0230274986ac93ebb83d4378bf30d6b0564c31eec094b33c0639d2ad95364c2eeac95b0c7ad62eec9ad24fcbb1530a10e95c4b48a9ac2c38a9afe30e9f8538c31874cd772d6c085a8d2a82a59fe6c831d5931e33c196bf8c095d2ee6798f30ea98574cf0cf2fd6b0c091731c6597212675841897142316538ab1662b65643645ead22d6c095d0bfabaa997e17a17a2ac9d14a34a4c8748a9ba22e8b48992d4302bf8c196b4fcc3aca1b260461d6553454c6056b153594b331c6045fcbba9607d2f42965e922ae99e7f9ca0a11450af4cc7a98e2cc0d79ea1eaaca662cc8798ebb8999965587486bc9b8aca1e6c8dd0d917e74b022d68a827d775740aca66458b33060d522d6b2fc3643a4999835649f0d913343d773c4c3145145604564f111507695932ac7851aee789861375dca709b8abb5ebbaba186326bb98f0c31da3941bc458c3365450d6b5e1ca364788de30c30cbf58c3943b5af44d6b33c27c658c19563065f8a30eb2cc1823955d2d63b4cf51c1966a8659da394748a28999d25f87499e0b53a4c345d7b)
(k 7 12 0x364eb5a4608b59b22d6564e91da2d65245ad692b2b786c827d593a5150ed57415b5649f3c4c30578b51ea177564524acb1e0b32bd6b3c4c33543b41664f8295593b5471152ba31e564f10aca66598c79775bc5bcae8ac9e23b56730c3d46ca2e6580f13a4a32bc3a51d063d593c4514ed2cc2d6ac85acac9b28a8ed0305593a55d0cdab229ac785648b5ac2aeacaee7898644ccf))))))))
(br 162
(br 161
(br 169
(k 9 20 0x1526acab8a721c8f98f0ed8ab61ccb98f26c2ac8faee2ae5dcc398f05491563c18f384a943c19d5750f31ec3827cd136eb3926115362ab99acd9bb1576fcd98cdb562ea644be8c7a2a57454b4618f66db718f6bcd3855ca919a34d7718f25d1f0c791e3362ac6986e92e8fb2e618bb9ee02d4528ed27c7f997334698334b5364b30db9fe0aba1e6693e53861cab99729cc33ac334498344cd27ccb8668d10d12ba609fe1825742e659866956d9865cc119a7f814e8a8a9182b98b31793342ae64d791a2698ab5dd1f18f23e23e23e6c8cd20c19a479a625cc39866d8d58cd19116922a5759b5e423eb8b1a29247d7d08789b1a68fb260519fecbae60ed16d30ccd07699aba819db31fe1b31fee1810ed98ff70ccd3562e6e784d8a943dc95e42f2b997d2da565151750ed56434c87af20ff2d4688ed5b59363c45428ccb8484a334cbc98619a574574635795cc5cd970c334c87066aea366bcb1e19734c9b55c2f2cc975069aae2f2b98ab8bcae62accd7241666bd7376c31a39ecc8d35e436569454365935dccf)
(br 178
(k 9 14 0x2ccb98c58bcb2e8f8aeaae17965c2e5573b4694395590e51da5a85657364c3342bd9334aca8c88335975cd790b99da2acbb63c159575570cf1f2be99a45458c12eb1b225d81ba6799a2f68ab360ed2ec9721e3e5633165f4bdb4ac796730c69cc797d14b1d608563cc116111f19eac833d975e4cd1570874fcbb3b40b9972c5a3e0cd5cd3f57410e9f82458b69c13f5d4b955ca705d83351f12ecd89f55cb39866d8d297d31666c26c126a599b2aec5855d8b336c799e0bb364668e115733c4b98627c3361b2564be9a6336c79c257a2e15d4fc182b9b2e15d5cceb17363c65c28c2bd975cc5cc28ccd0bc99a64cab63ccf17b0ab0b519a4bb1e61819aae9b62bc5b866c9330d673fc1865d831e5a8a722e15e5b9a6069aae6dc8f36c36e2bc4f97661b7e16a0b93b43b4a736c36ccc95933415736d7934c32266db719a19a578ab9a66182ec2bcc32f2db9568f8768a706c94e6d8669867f8558c79a61723a42d4f90a73642d569654172296599c22fa63cf90d929c2ec1fe53a96334e55e4142518b30c99ca5599b2f26458f0db684ac97d34c5d8374f91b619b5e4ff0f95f462d5952d171cf074a2a558ac9a62ecc30b901fd795c4c11593342cc3357939437ea59732eced33d77)
(br 172
(k 9 15 0x1b2528608cd34428468c58c9b0d51a6c69ea36434ce92ec3d46c8ed1c28f98d2fa28c69868aea1a661aae5ec3845eced2aecf85395d0c119a768d15cc17922a64c8b3845f45d8c69935e4e91a2136326689ca0cd5e418d284cd5c45ccbb1a208d5e4e53b58f33c36659d8f076acecf99318f58c63d8b0344c7b3e31e67af233e0a71da3459f69c3542ed8f6cd1f5cc0bb63cd330c31e6dd7305388f9a2b98b988f99a76b3e0ba99e5f58b067aba3b48755c1b2bc85e59f21cc7ace2ae47cc366cdb0cd2c64fcc98d382accf66d7b0234ab5ec3445e4cf5cc2f668986c78578c11a230d673fc34c55c34ce10d93e4176ab9ca67862dbf2ce11ac79b617625c558d330d170cd1b61ca678394cf45c3d48f986708a71ca33c34c1c4cd4cc33d170cd182394ed0e50e53b5750b71a645c538ed076b426785c9da678678af3847586d8cf3dc2bcd35e5ef0af1ea674c31e437e3363351f36c1568b8728c13b4cf13334c2e2768db07334c67863d1f3846c870a2a6191e15e1b653861a660c136c66a3e0b911f2dc29ccd5e4f703846ca962ad1714b173156669da1da6199e52852c5cd1f31e31e8b827d8f3b4db072ae615e5599e1da0951b68f8af20cc308f23e23e618364c333c30caf34cbb02145d8cd47cb71560d91fc538f718f2ec69466cb733e558a71732e45199a2e65da3e6d836c7091e1c28f8b734c13e5d9570bb47c1a66447091e1b24f8a7334c309f2f61a6708519ee5780af66c851732ae3654b5e430c5797623e2966c8af684cf0d919e19e6fc3354b0cf694cdb3a0e10cf3dd9b15752d790d96458d34577)
(k 9 17 0x5757d2e6186574d333c58c0a95c4bc9262e2b396117909f15eb89612ecc3037af20a91a6ab8b9ac6b899ec78b386ad670e92ceb9868861ac632ab3b1eb89fe0cf5e46d85dace068ae66785daceb8857868b4215e2ec67af2b081b6688bc9a66786794e2ed575dc1fe63cc30c3b1e6d8d30d919d0e51da36670aae63d790d958ccf0b38ff36467d8f2aec88698374d933c3946c9760cf384af5845a46e81523345dace2f2ae98636cf50c6872d4b67ccf55c37433427cbb1a6c399332ea4815eab86999ebcb1ebe82ec9f05daea5841ea27cbb6bcd907a9772ec2eccd1826d8c795e1ea19ac7820cc3364ff0b3b1e15eab8d934c52c1a6b0b1e18f384af29219b52c66cc79a6ab99eb8a2e0d95dc5b4c30cf1b66888b868b1e69c34e8f8cd8f963d8708fb0e1c11ca8f8f50bb19b1a6344cf0cd3958f1b21b27cb3ebb86c9b634e5d8d315e33661b3e0b98d936c768c367d7721e186334ff0cf9771fe30c6c8af3358f59d7911708faf21feb9b4e2e6cdaba31e52c52cc78f25745ddc90f71d633c36cd318645c694e4aee1b66686d8d30f533430ceb63cb90618c79b67a867ae67c8e4876b521fe33cbcae618f384af0dd1a62e66db720c363c75b560c338430ced47c2e4618dd1973342ecd117734cf52a43441761872eccd63cc306957b30e63463dc92dc6daee0618f923d8f45c2dcff1a332e5e4bb99e6cae20cfaf218f24cb936c7f87c8bbaf2678668ed1771775e4e518f1da61c334d118670a3e0c7af2574e11b13446e95e1675e45e4cd8f963cbb87f8af45c2f6d7870b3661827c176bcaee6d9170a723e2ecc361cd958467cc3816ec59a28f85e51f33c36cc30cbb5e47c698be83457d2bcab0bc82dcaf5cc8f8bc9b26899e23e16e7a8d930c3d4344d90bc9a28f8cf9866daee1672ee33cd90d967c57a2e1a22e632e6c99e30cff5a54d))))
(br 112
(br 182
(br 188
(br 166
(k 8 16 0xb943c688f906ed9f6c42959d0d2e08d136238223ed8b3ecd82b5b164416b66c7c962c084cca361ccd0e55a41ca568b91322943cb920bf3344c8a5364334c0861ccd302688d92d2724850469723442dc66d67294be8348d93351503454734c19e33e69a8ed18cd99714767cc3b6606d9a6d98cf5dc59cbbaa630e7fa9633e34c1d13657717756ca983fdc30ff54d676ac644704de8deaced581eac8b82684deb3e22a6f421eedb82b48438a3ae25adc930ec78a396716719f21ebbbe610ac785f90e61d9d05dc70cbbb3ecd8e19b733ec78f21c359c1feb3aa619ebb91e28ec58e1b0e316282cf99b29433643d7729638630d672a65c59747c34ca98cb854d8f70c68b2231e28c20c2d665d0f2b4c31532fc34465dc934d7d17761d57030d5b63c3e54734e296cd84daa61f256c65d4b2ae19163d5333c7056b604a9)
(k 9 18 0x2962ca16a4c8e094b525990a0b26102d2ad22d636a2facc8ccad6a499a2d2e48a38a395b5dc6e4a48dcb1eb581b5d10cbad2dcaa61b95a5412a410a2d2604688d2be9c931e7a4de8cb828247bb6b4b726846f56b03490ee8952568b49a10cdad66642a4e52ba3456706d956878a09d1342c98f9234342152a090a5281d4a914a34e28cb290a634cd07cb4219a2a57d04d8c71a710e598ab97e5a8cd97d1f252852c2ee51afa302cdba208f6f5912a430c524b51a6334ad54c166548658b3334568598d30b333c7c96a1572a455cf92fd47052afa3e4548c6b36b58618bf1963e43e4d95045d674594d083688f98154c5dca98d114b6f4c0a8e0bf1b56b0f1ad651cbbb42548336a38dcaa654ad217d5a419e23c4f99a2d65f8da28e23e55ce18bf54cb5952348b3859cd0b36a38dcaa60e0aae47c6d5f455cdc9815ac16a3945f8dab28be96b4542d6468e51652d62fcb53e49905999a26411a3c86d19a588c095a2ba2d22cc335651a23c96a1ca348469f238b6229619e19e698c9b1e61d77067a9659d9b1572fa17f30da51a518f64d9b3020a931e4c9813e56b0d2ace61cc9861ad6574a5ae211a16a7c87c99a574362a58bbb4a574c085fd8131e7c9320bf2a459d9b0b51caa598105193e1a23499a568b39c11a25745a45496234a5a5772154717f31e30e6942a58f56c3e54b1872b633abb98f64cb5a82e28334b10a992623452cae9325982145992617e5586696210a4549911510a15e364cd26d6b06cad62d63645d2e43946695a0ab08719e40830c4d89f63c67afaa985f8c9a827f8a98ab09b19a6986c966a382344d99a2ae8a86990ab5b861a61a61fe6385699e4d84d9860da2c44685899a19a5699611f08b33d4b22a09b47ccd0792bc2d5691b25982cc790cf1665a88b1b2394b965c14916a498729323685795a0bf3948d344d5))
(br 179
(k 7 10 0x362152d282a5b130ea582d4d50cdad6336c3bd22d6a69b23620b32d4d91522e414b2a419644965335b12b5990d89861a6355170d52d65a8c9b0e7c87286196b362549991b217d6745ac5ad473624c9f233aa9b021a6d5a2ac799330245c605b154c1b6c99530beaa631ec98b74cc61aee0d89a245cd31bb3860bf1aa49b56998be98f54d471772a663c694c353569)
(br 143
(k 7 12 0x478479562dcd314d0a958cad82a58f149334ad0cd6c4db06058f32ed1afaa982a5712d2bb986181063ae22d5c92e418631c66ac2cc9da1fe0a95a4c8832c6190ecb8d699333a6c5811995fd5302bcab32c2dcd30b4a9a61aee998525652e22ca5c46db1e3fc6657761c166099644a998729654854b4adc8c9861b1e1477a5a50c35341862e966177534b73642d4728a98c79472a6ce8a3b4a16e64c6c4c9b2ebb95219352dad5a541)
(br 89
(k 9 16 0x5ad8f27e51ca5864c2b553604931530b497f31ea98af65c1527299e4cc08d1e4af17f3943e4cd0cd63d4732c3e42d464c8d089334568d56656517116b3346a86aa9a264d907b8cf0399aa99ad652c355535242d65045d34e67c5fca599f51c2a58f29a133296bb85cd6b14b2d6cd8a5aee5957f7cc292668b48a351cb5ac208d595492d43348908d282548a5165112186504a92b423463d69535a50728a90af30c2a4b55a4a085dd69152ae88b8c33e42feb58bfaca2d6c78bf91754d4921c19a19ab5a922d4334f90f21732d48a8a59cab48d93559d14b0b737264cb90a5b2631e22d5328e15a5b837699b1e13351d7f30ebead208d52c234911ca2a45a981057ad6669f22a62faa39812d6595990a50b519352d9d1aa334d907c86d11a186568cd0cd354b2ad62fe674d399354d497041ee3e4911d60792e4c71652d433ca59521b92e42346694b147584c09f21f245cb29770cd1f2a3b3228245cbead2578698bbad22d4f505056314152c5d1323545c47c8b516b16a66ac20ba2954d3658b)
(k 9 16 0xb28c39522fac08ae8d12820af5dca0b1e31e8b8a0afe31e1aa34caf51cc3ad231e5a415e5fa82326334d1147604f9057ad630e16ea09366c8694685932fe3365fd3330eb58c997f54d490c794768c5a4d33022b65a5932920a0b26302a994a0da524b51da2924693217230e5485c8a9326c7854b0215eb488b9531655ad490b51867a95a0e23d41eab495ad88c08c8b922eeb4a9a0a396a6990a2a4cf95730e51cbf157292688879862fa1b231eb2ac21531a55ad8f2fa2d6c3a9230234d473345a466a9a1621626185b8c72945a47c8d92d461cb19530872a656d8f0d0a92ab8cf8a0b1ea397e268459172821366185f5492d47a8ba15e282dc9990cbb1e5943351716b61d492b59d23c604a0836ca396b2fc0cd63cbf27e5b9b20b9ae2e48d69b9604534d92e4334e482fcd95042fd610bf0bf34c5c8c3604f9027cd91266a87b869a8e17264c9358599069d6336cc7863c2dd3334c6d8c70931a61b29997eb5869d632e618f58c498e197f34d6b33c2d66985ba66bb86649f9a61a61a6504c095e7ca8e358594cf05fac68b8594bf1ee65c5955727ec7869aee18632e63c931570ab9a630c49b1e678f75ac18f66ca30a32fc33e5a95d2822bc9f98f34d4723d8b)))))
(br 203
(br 164
(k 8 13 0xc756cbf9690cd5c431eab867ab612aae863d630db5e411e618c799eab82bcc33a5714742ba6d98f15d3fc52cc395b2fe8b8336be9b30cd63ccf2d45ec63d5b30d650cf18e3fcc70932bc4ccab04dac6678639b60b53a4478b734da50b50db5c433cc30b8b0e47861d9d2cc36d7d14226dc933235469423d0f332568ce973365793343744d8d30bc9a6558b310f2dc1626790f31c2946c9b6c9823cd307259b5f48e98e0b366ccf067afa3a4c319b1d22cc6746e9621b68e85699d30d6911d39a33437231ca116626d9d1ea11623ac795abc95219935e1bad094208b3742a49b1eae08638a167458c2e6638d32bc6185796a748bf84d99e3fcb35756b06757952cb98b9847af2c786ecceb1ebe84d9632fa2f233d8f6bc33c18e5086199ee08e9067afa52d795fc5fc6ac4d866986be8b4b022fa67436cad5e51f0b30ce8fe658cd97333c6dc6698130e5ccc73fd53)
(br 188
(br 122
(k 7 13 0x2742b4610b917d274274a1574574b509d3643544c8d115a698d951c594db0db0d951d4d22e09b2c68faa6a58a982dcd32b47695d0a99a6ce86c88799615e23cd30811b630cb589331c5b8639da1a656a9a548558d90a99321563796b0992dc5c4a996a14d2dcd134c7b8575171565c4a695331c23c658ad1562dc54cc736c85)
(br 86
(k 7 11 0x52c4091729a699a222cb90d319612621e519a25c469214196a59810658d33023490a368664b305597233c811a25a8698658c20cb1730cb5a4a31a6a58d20a319634d4b2e46896513222ca9a9a63451d9d604e50870af3442ca6788745c5c4478d130ccd066966126698c308f9861a649869a8e3fcaf0af1fe6588e8c30d354c55d7314b1a6302a997321eb48bb95358c282b99575accf16717350459c59caf51c59d4d0af16763d6b2dca9)
(br 206
(k 8 16 0x2ac5799a0f92143c96229a5483c93a0cd33c5d0a35344695218622e51cb299acc82dc6590a2745a9f219e2ac63833ccb18e548c354c0cf2accd0cf5345b9933022a4e50db28e5dca98d0acaae9421b654c58ca316e2c628c58d5331c664ae9864784e84e90609d31c619422ca51d5d3a415e4e834c6191a548728619f24e8a999a298a9823c6199a18654aee1527fb7e11a23e6690e066ad6678ff2845d031c6794223e4e8af334468cc8679caa59aa0cf2344e8810ff19e728f930214722d4b03fc8b54cb28b98c35ac9999aa6833cbb8ff5341fe45aca19ed0aba59846859547147342bb87faa6ae8668a511a5745905dc9d342ae8a50d93348115d0ba08b5354b14b3542dccd14b16a6c9ca19a364c08853e418e4e867a9a174428a69465493610612628cb50832a4534a50598851fc678a923428c55c8d23cd1)
(k 9 19 0x23e06791f64d535c4c79810d8aa6362e4ae62c6a58c7ad65941a15dca3953264b2aba3620e51a23fd5360432ce489904e8852bc5dd0f2e55d5342a6b98b9ac65ac575653a4334b59b218d1e43b58118d09d1daa584e8ed605b10d145429ad889d15714d605c55743546c4a133415e4c8b8972334d90be85359b2a6c0aba31e28eb897d0d32965f55355c6e4ab94d5adc903454b302a691d1b15756917108516a7697d1570ff5955d15d2742bc5a9f274bca268ab83645490a2e5670668d92845488a8a91da4cbb219ad882e408b3345c942b88e51f2e482a6558af0db30c458f250850936668b9132455b10b15a4334528b907b0c322c419a21a64789b0cd284644852a54d05089d31c274db11d2a4618429a674869d7336210a5cc3e44cb62a98b99633a463d6b0cf31e47c6cc7fb022e6b5a9a19a3a4214f9595cd0a998d23a594be8a9264142b28af38a1d6768b89652d654ccd1412e2c690a11510f11a2bca911f0b59426799a618a389b1812e430ca907f0ab23c214af344d305f51f5a533063c8718e5c88f98616947c47ccd2ca604ab06194218e5c8b133c19a478c70d1116679523fd535341622745f4a931c5784c9a630ce979465))))
(br 180
(k 9 18 0x4542bcb28345472a68f8b2b161d2b39ba28235a5acd0b2623e2a6de8b9a82549812b4173366684a92cc1feb9a3e1770ff6fcd130eb3a9a28e54c694535bd068a9ac08a3a2a14d51d5d15d354b303fcaeae6a685754d3d46c98114d63d6706e90a18f3444cd770a918f5dcc30d1604c3a9a8f8a991d2ba0b9574574b5594e96440d3326579735dcb897d1730af2e63fcd15342d55308a9a56c4c0b1e18f2bcc305aca0a9a548be8de32c7a85dd672bc4d868afa5495a35a5f59309d45433cbfa961aaae96615e0b3986578cf2cc5756b62c13ad885f5470b554c6195a1732a699861b7e30263cc5857aee5f4d102dcd15cda318b5054d47c23ad885987a91a30ca0854aba5ad4d0678b5a9a4299314d60436c344a09a61b6be84999e548c32b48f1650b52b4504b58b2aba30c5a92613a37a6b4ad2fa8f8be9b514111613a638c337433c6195a579d2e0837ec391e604282ea8a0ababf8a5887aee66c43ccfad6c58bb96535a8f85dd4d133386beace02a56333c34c8f19c74c9996373c33d0f63c2a4574b50a92344889d06b49134452ce508508117ce904999633ca98b309315e6984888d0d26195256874831d3309d15a2d4d30ab1a661cb315b30ca988e19e31c619ba4d82a48d15d085234b50d316a39468824ccf0d12826995230cad0ad2748f1172663c6bb96b17754c1b6bbb2623ebd98120dc10ad1b622e2ce5b8cf1864a8a588a92a5988a90222a3dc29a429a6234d105ba1e1774cc6196b282578469b208b9415dc19c37a8e5acaf11e698698d933c282579a2548364a9196728594b719615e2a4c317717733c7f97f2cd5d2241af21eb1b1e2c64cd77059a66a39531532c64794616631e18e7fa6661c36cd98ff31e6891d15d5940a92babb9fe66c3fdb31c963c2a4db5042826d82cd5d3fcc7aa60ad33c63833c5795264c5dd5d2cd6b5cd9d)
(k 9 15 0xb394b45c664ceaba07c9428b8ccaba31eab88b88b9f2b3afa0748f95f43e59d23ab38b38ed266bb95705c9d2aea8e1472eeae836c7c972b9823cf956c6ca9a1da2cc36461c6c4ceace1323a4a6ae6639fe10e2e6638639862e6bba3e2ce3fc8f17329a2e6be95d33c5f4bbb1ea985c8598cb0f92e42bcc32641151f24a8ed30c12a6eaba7484c8e930e19a8b8ed1c1575990cd365650b90a5184574e90b92d43a42e4a9874abacc8a69f20b958c2855d1af23ea6b9242854c8f95a0cf54ce92d61da3e54d042b321ba74aba5482b4a10a962ccd16b0b590a2a51d19a6c847473462ded38adc94d2a46c46c56711e2140ba5998b2ce548b3b027c82151f08519ab386c4a90873344495a2d6e2b3210a19a254e4a9a6c84286e95315a2d68e952454e96d421418454cab952568d50aea9a29a76834d5311e56b922ae59c9996b0c73b464c8a96a18654c5ab920a93755d3a4326309672dcb58a533411a224cd6c455dc90851421d252b0216b11ea695717d59c7495236a3d4b53e4354734cd365c10714cd2146a831ced0f6aa659cad2ba534a914d11d6642155d0ed23a534ae8c20ad3b4ae9525c810a5ab3219354ca91c91feae9d206a94223ccd0d547472466a9a6cb22b882ad6516536c638cb0f91b205697234a44b3211a6c8e91f2b282b4b934a3e4e48e49d223a534d95c4851930b99d2b1858cb59737254d332654ce95206daeeb28b2ae6a581b6c886eb821fe1a6b581b65098eb9b923222d5653a42842d65dca135e62d73099322b28b988515e32c224a16759957541))))
(br 210
(br 86
(k 9 15 0x34c34d410af344458f70af1a6b381143454134c578eb23c2662046d8cb1727589991708f344d31242825c4eb1a6266332a08da26606f34c8fa824a9122662f28b8d15240ff3acbf19e04a8dea09a674851c60499996758db1a25ac136b599e1265341262f250ad632ab3a1e61840a6656c4c96e45c6782ee8bad21a2b888b96b5e48d0bcad62d6b395b29a618a48a396b5e45ad6909916b30d5b474d30a3afe33abb98f065af2b18b1ae20d15e55b1692f2b5a8254836c5582288114116b23a37952264b734c5642057909922e5045e5812a4cb14119608a474d32e45a411e4ab020af5ac2bd8114247ca930c34c658c08a930d492742926784756b16512451c558bf0930d323ccf2e42fce92143fc5ac34d4711f30cb9061af24c86d461ad6a48e611734c688cf19b5254b069869a8e2ae56cb197733c8f04996333c7f8b30429265b9a230c24ca08679862dc214bf03a96e30c504930c333cd35aca92d41b4b884588f2d62841849d11d0c30a12057d1b579051ccb15e47d791d430233aacb322484ccb5ab217130d992245ac2256516b3025c430e63d9d5948f14b35626cb31170db5ac5f4b50ceb32b29421868f86748e8c22a579524cd)
(br 110
(k 8 16 0x2a45b8c336a29434462db10cd0d596e2acd359c61ac2152509f21711a631d6b0bf942584c33a42ca19d344af0af2ca4c8579a230c558a522451cb28b595d18657932b3ac22845482fc584c75ac284c33a59917119a264548e96442ce4c8b38b298b17759c619326759904aaca0a14cc5f86395e24c6d8559a633c284c35ace909d31659c56cb39522942c25b832c274b734d6717e2ce61932186748619427cb0217f1e428cbf97734416b4cd7311d2ee5f57f2a40b71566892a22e548578ad952b5b1e0d315e688bb9462d64fc5358f2a58b0429522d645c34d4717716b63d8b2dc9d024caf3444e82fcaf0f923a5dccb29a23a639521aa5742a5171a25bace28e1a62a57717715299a3e09d0c72a56b3a415e4a89d30d6915b0548cd18e34c6aa6615e2744cca93a4574c09422fed08c35ac0d3186999d2b88748cd13207fb0e5fcc790a50aca47d49)
(br 122
(k 7 13 0x699326a8b496a28e2d61a630cb5952345690d95659d0365795ac1a6468851b2ac8e29b15c58d1ad09935ac09a115d52417f3e58d5e436c1aa63ad618e5dcd0af28b81f2b5b022d6b4b1e1f25ac1e4c71a64a8f9674674c31320892d2ceabaac86582b26aaba5e45a9a6a393a1c118b2ce2243559d5a4a49810b33024c87c8ae8f2bc93a13254afa0c72a4ed)
(br 74
(k 8 16 0x1e434d9d19d2d25a8284308ac88f2d6c697e2c25c8564b58e6619b22a45a46d8a487c8a4b5ac0ad616a2ee8bac21aaa38d6866d9d2ee63cc5ad2635410d517222e634bb94131d5905ac9323eb09591811c4c327451c39256d612d2565731576440ff3a5411411c55dc5dcb5a8eb481e49d5659d028435ecc9616fd7f326b58b5af661d4916939a10a3a5910b5525655743540c32646a91f1d23681feb59d24ea92be8c79911863022d6df8c3605610daaeec580f2688c35858f0d164422c5789d16509d6048f0578d35dc6458f47cb90d1177186df95d59d691320e9b025c5330d504eb1e61bd20d5186605e95ac30c990c8b3aae856c8f8f211a699a2ac863cb38bbb162eec8ad230ca08bbb02548678428b49812ce2ccaf3dc618b49812742745486890a11ec08b334cf918728223e9982b661b1e19eb585f91f3fca391617e7c8b58cf04c87a7c96616b604b89420c35ad673654d)
(k 9 16 0x5a8996c4748224d116a2c2d899a6f42ce548f90a9334688990da282191316b49a22ce4c90a0d15c45494aa682925a51d142574b514d03cac25a8a91120892b2604f92ba11208926d6b524224a91d4584b585f8c3166ac91a668ac8d91f22d2142a48920cb11f30d6929206130c32d5d56489044936b08564a098e36ce927411e164850850b590aa49422243a85a9aa344152598548a396a30c8f19b31e0a92cd4770c2925a824c5097e6c815e5fad254ad616a3645494a0b334c2ac428a096b24ca496a1a6215593448d0d10cb2821a6214d1234508ac94aa681462c91a2b232c478f221422e524590613e4a51812a456461854ad6448bc8aeab25087c8579120a32157929213e10a28ca507915646ab26899a1ab3a3627545dc51d65574b898109915d085534b906a842a9a47cb95c5c918110229ab89b20d12e2a68b89da14a6689d14d575590b58ac9aa5c430d61334b295d0d52f2302eca3aa48215610b8959354295613342f2b1a3a2c25255d6645944e98d1da09d1b55d14a1da2caae96a748448d510a2f25a85dc591125285a96914246844828ecd93ab48b29d213a0c3275c919aac8504e91c95a4335595ad5d0a11772f22f2acaba295d517b2fe2d6c08b5b4e1335fd9b31e19a2d65aafa16b2851d01848933411ab596ab2a920519122b21b663ca39464299a2922825e4792d41ee34c79234d1674604604beb323326746455d1a2ac830c658b5574234d11ad1a2575915a42d268cd50a106c9c9644b953455ce90d55fd7106998d2ba3c85790a5c8d923453476842aba4c8c68ed2ba5a851d5d16b6b49d16b076b3234489335611992fa2b22feb5b922b25f5d51610cd2fa6aae216b5c4e90d123ab48ab8e92d2aeaf2019a59afe142adb5a2d28e8508d693a1aa8eb42b586a89d0b53a4574995f46746057d565497944d)))))
(br 231
(br 187
(br 192
(k 7 13 0x166ce9a245c52ced13713733432c57a960a69327c84cbaa10a689a61a6ccaf2179344aea8e2ba2ce68b7e45c45ccf34cadbc61a633ad5863a6e21eb3833ece9cd23a68834caf574394759daa38ae8d314b3b4cf64c2dc7f8ada3a5643826747484caf26d8b395b2dcacaba19e2ce5b82b4ae99d5e5591793fcd10679422cc3aa57579564749dab98376adb66618ce8bca1e0acaf2cea9633ac38688679da33aac8dc8e919e2ccff5cd53)
(br 82
(k 7 12 0x59cc58c71960c2c9a665042bcab8cb3459d0214d1675a106695a3a4282568cd675995642144c8e6a9a18d26455c5c90a15261c214d1534764cb6d4748234cb04d96a1368b99a09b2a472a9a3a429a549a2ce84295abc81d9335b518b374850508af2aebc8d9534334ad0af3a57105e4cb35ac98ca97958c196c99636742f21a2ce90a454344cd5cd61)
(k 9 18 0xcc8e6b22684c69951bf64c6dc5cd9906c8d351c32caf19ec9869858c853262b4cf196cea8215e2c66ccc98b333d170eb1a6998679860cf64cb98ac9734cccd0b52cc5aad25e49d23a2825a4bcb26ce813a42b3ada8755592f266445c5aae2e685b8c333a6e85059d186a68b88595cd64ced1591b92e6c9b1a39a36a73476af229ab4829ae8af26859d2a4634734c6859b6ab89990b996611a3885590a1cd5946c98d26c35438996bc832d5915945c5a832d5933261b3a186b099a1a11ab62d711cd56464d610b998b5c45c559193585b514d0d0b82ae9b55a4504ae8ac95d2b6e68da8e939a76b321c5284764cb19b30e382cf85cd9f63ccc876b26e68e68b31996d4264e90685cd5c4a1474342e68f557466c2bc59b1e2854d5e4534a3ba2684a91172e6ea9610a6af2618bcaca2f22f2e2850b42ae8b98b9ac2cc8a38c5b1e31ed08d95a419a998bcb2637eaeab209d3a4564a10a157541675ef1e41566985b8cd51c1b25999e0ab5e55b0a595d2821bf2acb534c19ad9966f1856db330c2aed785b8c319eadac606cd57664d5af219e6ad8d32a56c504ac9692cec7aa61d618f2acd315306b6acdb05a95d34c5b8cd51c2841b68b85996a6c99ec991e3725fcc897306aa3a2e659ccd29a6c8b295d3a445cc89730679fe37ec78b72d43d45b8d919d5cc659934cc61ad22ba2bab99931731b266ac2d6836cb70548b506b2dca313e678358cf2a6638d3033d795cc62c19ac78ad5e4a317916e167156998358b3956a3b1e6986798f2cc4cc4cca32c61aa28c1ac8515a23d790b519a5985b851a8e1472544495619aac9a6ce8678ceab26195e0c72f25185199e2bc36cd30cf30d5715309f1672f2558579860ab204b74cc5e419a4fb1e0fe27c28caf6745a4a595d33a59a8e056b3abcab611a0e523442af26799617952c32c6d8d3214724ac8ceb325a55d14726e548b53d4d1)))
(br 163
(k 9 14 0x67cd1aae54d81075b02302cface33a5c459d910cab02b08ad8c08c0b2ab38b3b22b4b26199644b09712d2322b3b1e0cfb66ad8b4aa62a6d38cf8cfab6d184fa3e2dcd31b612626c6999e14b24c6d8cb3fc2b669b3e3ac57b261a663c70c1a6c9b5e37a6754b67c15ec98d33ad6704f99d19e33a7f95d54d9b5e4166e186886334c302bcb6616e56c32d9319f59cab032c6320cd982dc6319e0588d65bb666987a8cb23e63c6cd8111f15edf956c882cccf4dc1bd5a445d9d19d6043454d2aec88e68cead21d61a657a9a3266cd655e43fd5d0a31fed1b36bd8498669d62ac66c3f82d8999d64f94b0ae9ca2a45e4a32ac284998b32bccb0a98d19963f83f96617928c5989927cdb06d89b1fc23a172ae93227e5a8b383fa3a574ce9a203595ed98de498b38688748688d659d932bc59c6f19a558c08f915e574668ee698bc8ac95d2ca508d794b26c1ca2bd931a22d423a675932babc92632615e549171795742bcb534c0d564c6daf2604b895d54c14652cb52ba3b454c9b1b31bcb333d7f)
(br 169
(k 9 16 0x1690d6aca31e06ab3ac7ad2ad8adb02c386758f0b498730d8159c59c525930a69c159d875c461c47c6046055727c27d876cc30e8798d0a51b65f9813ac55ccf0db0ce93e63427d69126758b499ec78c78548cd14161d9d3027fae639a392d68d68b28e968c6fcb2b3663d810ad3020e9605cd654c6863dcd6641da61d81173665b50c36745c4da99531a675411c90c9b5ab2999302a482b447dcd6546fcadb322b630cb2b3a1153023351f19d3a5b51af33ac6ab2bf833430c930c334c8f15608b334548ab18124cbf0c31523442cc659024f84688792667869869b023ac9b1b719a372335930c6b9256874b0257430c56b3aac811663c9f3ac58ccf29413a3341ec27c792a4c30bf57424cd118d02858f5342a4ad3acae93217e5fc679a758cdb1811416746758d0cd9a26050f76c43d8d0dcb26604ceab2c7864d1f21ed394b18d23ed78c09991c917ec7ae63722b2e185f8931b6b9833d9952d570de9b536231ed3bca2aec6b0ed98728eb0a69b66683a4a919a13ec09861ca27ccb1410ab16543cabb0e3563d4abb5e5ccc71571b32c6bf843db363c15a548b519a6199e768c095d19b33a126c097e2bad7824c5199ea5856434573334c0827952c78ae8d914252c17e6c99a6bd873fd79)
(br 139
(k 8 16 0x6c8c59f266452cb30a5b46579fec399b0cd6dca58ceaba3c9935e45fd4901b6b1b0e64d492ced686b563296b48c58adb1e55cb38d098f1fec391e0c355c61d5b31652cb38b3057ace698ad96764d8106199f59c59d9331e61c0af34d67266c58bc8cfb2233ec585f8d9ba6126c5b0e316c7861aceb18698b199ea5899afe15d34cd5830ca10a158ccf0bcb6658c9316359d575c418f2a5791650ff5e59317917967461d651692e2c7ac62ca33aadafe1875e54b50428cce8cb1662bc2826393a3b462cb397f57467464cae85793ab39a6046b3a678578bf6fc2fc2bc47b3ab284293e6686994108f14b64d652b45744dcaeb020a1674ad93733423cad30d59)
(k 9 16 0xac99f0b362c2e2535730b9a9a518d314d2b2618a6acaab8bc8498cea825e42d4b32bc2f2b996516624d8b024d7155cac9869b85cd5b23a1462cd4d0a30af5ccd108f1ad19323d652d40a4aca498d16556315b2ca55c67cc5ae658ced0af19f56c16a3166c90a2a56350429a1b256461d4d1872a58156c386302c88f95e429a6caca5646057155c5c563054af26742a5915340d5285791d2b8aae2d229ac084e8a95e55b1692e2b185c54d0c8a9a4aab28a8595d323a70c54ace2c219e5357103459115b4dcb8847aae59d4d5e43e4ccaca0cf11eb098111f3446d54d1811a25699d564cd30d8f18709f296bf833ca317e24d8b4dc4fceb14d47cbf868959282cfae6316ab8605652e2618bc9651790c3535672c60c5b2270d670aeaf2654655813363e4b291f5cc33d635643b4334698c98eb3b4c5ace58c2f2b9aba30d7169c5cc30ec09932e6b28ab9672e61d6b29da0c9acecf8498ac946c59a221e6ac604d5aae6185c8bf1a21da67ac60758f72157316364d4163cdb1692f62d2c78b4b0e30e18f0cd235bf1aab9af219a56ca59932c633e66d731630d1336b9b1e0cf52ccdafe2f23449f8aeafe6aab231e67c63d7f0c9926c385fd7930ea58bc97f58c2d2a69711636dc3a4ac85f8cf58d930ac90a2a4b894214d2a4c78c7b6e326c3af215e32d4b0639d24fd5d5cd410c798118f5cd5b0318931ad0bf18e55b26adb0e2e664461d790cea822d58f58c5ec3a5733269f8c98d9874b5ab18cdaba6057f594ff)))))
(br 217
(br 165
(k 8 12 0x1471531264f90f0e513e8f851ca917954c7f11f196598c58a399645c5e4ff2bc23ea98a99fe2cc58cb998b30e16367c29abc855aca29ab0b0e7f92663876811abcb26156bb845ae6a98bbac6057a8ec59632e605495ece8cea2e3b4ed196302578d91a22d5795dcb30d11bf64cad85e4d15ccc5855c1ac59b3abc9162ae56cb998b3b456c5e5630af2aec5a2e4999e12617215a32ca927c32cab04795666861d1f2cc3b4498b322e6782f25298b172498499561264798e6d8358bb8bcb16a382f25c54762c37ebcaee8b85e4ab0bcb3e282c5a8e066a8e54d7955c36d8723c2e219abca8e2f2a9a3e08f2cc5e40635dcaf2cd1733cd3)
(br 102
(br 188
(k 9 16 0xb28f91c413e5882d63c9624d83c93a29239ab886347939463599284d50d91622043c9e513a2e6634b5584634a487657118152426cf91a2e690a2682fcac9d911e3442ac9b2142747cb6211613a61827c8d14a68ac239a4cc2e23cb6210ae29420f926c5482a4cf16b4cc43c55aa6508b597e31e47cab9a215763c16261c285731e47c8a96c414254b221421ca295c90d22c58d7f54d1940cc8f2364a98389f24d88f9961b25f90a3022e66345acd128e3c868ab22b25ccc69f22e23e4d958426cb88f91572a45ccabad630e2cca5054a3e51ccb17e1f22a48f0b11ab2a44683c90a68a9ada8998d319e1a6e1869b5e2addb15331e31ab5a1e4d8b596613e11ac687c94a2a4bf0850d323c458a6b1a688be96329a5dc2fd53137294b28678d913643c3544397eb58d7b02345a70e50cca920cf21e3c9ca2a4c0b4e5082cd9f17e13e688c7916b98db9930a50bf165810a985d524a10e51a23c87c9b2acb3a32a6d4e698108567414208e4589f68cbb82844321c2d6679361a654c5791e10e8f95216b0a94cc8b90e22e266b590222e4286795b22e0dac691e13e2acd11a4734c097d564ad)
(k 9 16 0xad8d93165cccc8ab9532b65cc2d6ad9532e6ccb3a31653455ca995b2e6ce9f20cf3b45a86c9ab0af3dc6796638a29a19eab9521cd354a69b2c8859afe2e616a3b56562d710b50b3186b580b351cd132a186b58b29dacc91216a30e5984f88f166688c33e5610be9733322b5fd11f584186b08af1b24d88f62c688cb032ac79a2b0a3e0d10f2b09660b362cbf9732845c4ad7342fa5698d32a3b4705cd09f39a2b4d164453430d6115a3222ca2bd612ccb98b28428ad604ab97314d3658b1991da11a68a3eda85acbe9814cccc811e27d1f2cc5683c8cb2ac5dcaf344604b597f2ee2ee69a2e0d12c68f87c8d156cc3675591af2ae1636842b4b30ad6056b17154c2e232abd8ec91f605cd5642d65991f5845cc66c5b850ad65a8ad91f30d651c915b2e6d59990db3562ccad8ad91e0e6d785655b2ca8f95abe8b28acad605fa6eb595b2a6c08b2867b363fcc7af62b610f56d7f2f62b6ab95916b5957d67549))
(br 138
(k 9 17 0xb88d904c9612542c2dab32ac8cc86c8a15c5790735590e95e4a516a2557d33a2c22e2c8816ac7ac25ccc5b321726c98d5c44c8c7972428a991acc8d116a1166544c8e93625485c8b5152daaf260410a549610bc96acc9816745e416626cb567569074ae21615945958f2e6cc8b29735a45ac62cbf8b32a64c96960433cb89424aa3a2b65cc12ac085cc95674d0861d71266c89b218636468ac217b2ee266c7b3a322c38c099119163c8f316b48bb8b88bb92a6196b5643445a4a988b2a45f4d509f19b35e2fcc798754c54ccf294344548a52e40dae08365e55c422ca92842e432ca90d7aae33cc39161713645aca92848d5e54d0c7854b3a5cc65ad25846047057d564050b82a68eaafa3699d0b9074afa0fea988f0cb23e26c478a15346509b142ce952bc85fcc78e9674534748b9ad2d68ceb62186c897d0b4a9a0c35a59d584644beab24a93a18f664b482c44aad215e4e8b9952ce8b8a3e13f31c5f8698932c411222cc32bc5a4a93a454c31ccf19d664b88a9284dd)
(br 84
(k 9 16 0xb181a2a998f56c8b95711d2b6342678adb7e2b6619335ad7d0db9a27245dc8e86bd7f34e61d5319d2fe3a54158ca394d05ccc7a3a356322cfa9a3a46508f0cb34469867a1e5683454d15a7a84ddb72fed59c317f64c70db70a9a82cc8a394167ddb1b733eb9b3aad8bb8db1731260e1b1e3c8d130d4d0d345c30c5f85fb222fee1867b5e29a2b4d330e322b9aa61a624cc8a8eab869c64ccc9af2fe67ddb6745dcdc99f33a5fcf519d2fe2fe8e88eb3e2b54910f0cf5f4cf8cfb5eab83b59915b126cfae6b5af22e65dcbf85acad5240d36448f1da1da8f8b58ed3a415ade97d1dabcaae3220cf2b57931e47cb9ac62e617955d911633465cd8f53433c8f85e56b5242b474834cad1d2bc94914923ebfaa6c9ae232a5f42c6bf8e919f5ccbbb3a2fa56c8f0d0aeec88b98a9b225fcb30c7068aa60cf2356b28e4285f89b11e2e85dd9d2d651cad19b1532e6c794730ea682b4632d623d1d0cb056ad67a99f5f5790bcb2a2ee644c597f0ca95ac7863cad0ad3a5790ad275bd0a38c7aeebca9a1d21d2c79ba2fe62ccf8a998b2fe524adb1ebeb920c795abc8e2a9262c63c7a9495f4474e918f2c631ea996b0d31961a66caee2825dc2fd17266344890bfa8e63c1a2a3aeee0b3a2fe63c524e93166eb26b48d793313367462d4d28e13a37e37ebfbe60bbb9aa6b3e3b456af22ee5ac3aaa6a8e16b3a4dd2fa1f35ac64547675690d317930c6fc6792619e30d1f093322a3aae2ee09351d1d11d5f4474be8c31cd67ccead61b230c30cf90e6b3e1c55dd9110f1a6c7af2a6ab62ae5a431ee68e68d1af263d4d18f5f5c90bca9a5f45f4ad1ba2faf69b532ac8851d912ae5fcd38bcae6ce866d7f31e5dc0d35dd1f55dbb54d81)
(br 66
(k 9 15 0x534ac9b63fc534ad8cfaf2b585c8d115b32c76aeeb9833cf70f72fc5e4eb17317e638758c743c22cab0e92f2c3aa60a39d61795acaf2fc1d65f96e30e2bccb0254ce97ea68d699d2dcd916b2b65dcb88a9ab22b662cbca9a63a660b725416e6893213216e6888f2e42645a4bc9a258858a3a1321652d64c96e2acdd14716b2dca9835a2e1f24c93a0de15e2dcd12b4d316b09f3658b2f22b66398726e638bf19eb590f24c0935acc71b64e865818b5ad3f31c932bc14733c4dd6b16b31c930cf2acb51470b4a8e999773ac18724c1815e57f2ee5598e0e622c6397e09331c21ccf04d98e5596a1960e65f8bf98e75aa61d26745fcd799e2fe6bc675375e4c38d798747d630ab05c90ea384985dcab5ac27e3f88f51c15abc99e12a5b8872d413a3f8af0578d647cb70e921c17e2bd1d5e49914715e5ac2bc5c8ad5e5170af08d0af2b4930ad2dc2b48f344d364c16e6c8eb1632bc3ac2fcdb17932c73051cc090e1eceb1b633c2fcab0eb23e658c754c2dc5e4eb06f32c2fcab163177564b598e998605651535fc2b2ceac618b3dc61cb715e336678b198eb5866460468b225f831d931f29b86e46059154d0f0af31663ca9b362c6c3af21f222c5a8d10c7acac5835b1a0c754c678ad5e41da638b53a450450476ab21a2bc99947d7324db7)
(k 9 14 0x2ac658564b597966c2746e9f2474935cc1a222cad14a19e1b25f9722f23dcab17932c0ba3a4b90bcb3a528a68a52ac534bc93211f2ac9d31d53054d5b2b25c466d6b1791d2bb98e2d65346c8ad13e5f821d7715a274a99969982b65c8ab31c5784892a16b2bc990b492a5247c93a172264d909d2b4c302bd6b2ee638eb055af25a4cb11f58c3ac658ab18c3641c47f98e33c2fceb0ad36c274ab18717e18e55996a98ad96935e274ad16a31c2b5b117d15a474990b917e2b4d55e43fc558af1b633c31cbf3a45ac51cc795617f58cbf17f09d5e50f0ac98e9bb3a2d651cb2b1633215abc94910f56c54d630af5c51f24d930c399610f32c32cab3945a8d915e1653948f84599616a7588e96b0b5634d90ff2bcbf068ad654c3457708f1a2a3847d530935ac5ad5b2ee2caa39320b595e5584784e85faf2a388724c23c5f8ad2dcb50a3afe2bd1734c2d614d2fcd116e4884e8c33ac2445688f8a48f92649d05f856966489a21668b9a61472a6658b709323e32cdb09116b28e459172fc61c15abcaee344a3824c5e4772656b22e699ca036a8e45cd30cb07134c528f257834c9b8a12e6ce827ca994a1f24e8950952fc5848f84aaee61a9a173534d7b1a474d960473))))))
(br 189
(k 9 16 0x1812855b15e16a18cacb2a6045098611a618d32e6c5af21367699e3162c2675632dc18156cc30c318c9f0bc95967cab015d2bca35cc16ab096634c2ba5093730ccf17f31e558b766c18e55865b3e2b2c98699932c60359a6b3956156322a6a66578302645594cc3b55b30c58c644e298b33a998b0b26c78564d30d11a65b83f8af18727ccb47c4dc1372bac08ed16a5091f68cc98619a667aee0b3abab4826659ad2c085cd6731ebc859899859ae627e51b7e13331cab0ab1914cc68aee0cd2ccae84fcab17e99b36ac83b5930cdaf26695d27e605653fc2666182fccb0c327c30cb70c32bc5dcac9a6b3855cac99b39a3d46056533a2caf226619d2c6639460af59cd31ac66c58c71456946b8815ab199e31d590bf2662aecdb0217d17456cb715d15aac98650a2e15d34c5e4ae85b9a64dc41b464cc1461a259b860aeb2259cbc99d2bcd18cf34c63cbfa6e318ac870d5927e345910bbab256c535a31bf32269ce1ace5fcceb020d367c6fcff5e437e5dcd11bf4cc47da31bf5743fccfaf2b49561692bac09591690f55745759359c3fda311f0ed56438aacb022b2c9859a9a326b3869aae1d255cbfabac8847c7f98f15d266bf8689aab4b3a0bf34c27ceb2ca32667cb38c9aca5646695e1d6ae832ced33a574ff5e59b51c2fc2849f8bf2dc2fcbc9fe0aeb862fd9d35e35ebc99e0a10bf674bf857ace0bf3fd794cc6795637e5dc2926742d2bf98e19b2fd794cc594a48fe7f9470a118e5b8559ee07fb36c79af26e2c6594aeafe15e604b2ac232611666a925dccf2cc67c2923f98f0bf8d659ca395e558b705996a67ccf067ac2bb9a60cd0cd364ce9812fc5e4bfb1e35e3026fcc7afe31ebc86bd8159caf1af2c2166bf8c08234cd2baa496167422a4682cc8d335790c722a142ae8a93a4cf30d6b)
(br 86
(k 9 16 0x15308b2fc6d9d619e5a82e657af2564d113305c996458678af34429216e689ee33c619220c35249d1790bf5ac5dd59067ad6e185cd4d28e594b5b467282bc6d1222b26882ceb58db28e1471fd7d1772dc9939436c8534d8118151c605591595cc12667ab6302b5867a9216b2fc678d6996b49ca2140d213a214a11660853b4c393359ccb0db28e266a997e7585ac498992d25f8b91a2126678b896b524b509316b2d415e2d25c9a2428be95926415e4294945c344ac96b06d2743449110ac09a6c9819d67cc982db323091208f2d6619170678c627c18f47cc323c6106d6042ae54cad93e0db55c8f2d668af218f2a615361d6b5942b6e4844b32be82d5995ccb88308f0afa6657916b16b4cd81524cd0d103493e2bc729961ca334db0bb8f70ed1a2b9922214564bc94928c524cd1791a25785c96a6785a84c91e0cf64c57a820af18d173020fe33e4988b8992bcd134d4b011ea9afaad9772ce2b64cd6b1af11661c2fa8f8c9b72b3861d7d1b96555b1535cc534ab8678679da3fd530d351dc3034d7728eab8bbae629a428a688fa8e4756707f19ea99a22fa28eab94115753455d4b04daae61d530d30cf54d770eb0d32a61a6a39b6b391e0b715ec78bf372524b99570f52e65244999f2ae698a98bbae62faab82855730c6f54933d6b5e454c54c5fd9b3465ccb5aae2a6524ab99a28e28e31847d533449f96b153525930cb1a6a5ae214728245ccb18615e6988b99e1a1674b894d08b126be86195e6886d85a9a619f36cd119f33c8f14d28e9f85b8698cf52434c43ccf24c0d228ec99a6578f50af18f524c35ad6919b18606f30c735791a356d6b16913e56cb396b51c3ac6d96b0b596e698518ed33c5acad986bb8bb8bbab65ac34d474740993fcbf0cd36c27ccb02b97e61815cc3126878284ed1a2678478cf34d53604a9)
(br 122
(k 8 14 0x1babe84698f1b41b59b11abc8235796845a57d0c7af231ebbb225c54d0ce8a69a22d569068b3a665b731a5c463431c6dc688b71b634ca90a91a6e4a9abc90a2d61aa1b2b5ae2b58dd3623b42146a8ed5e4ce9990d96456706aafa3425f4dd05acd351d9d5a42742757d565930bc9961726d8ac8ce98d54cb29790a999b5e54d31c51c535791790b55f45e559344d352c1aabc859c479722ee5b85acbc9325790a0bc8f263942069b166454d2a434c578d0949152639222ceb5b16b48995f4c68b4b4228ec886aaf25649d0c58996c4b50595872ce152bb8b55a470d7f1596659d5740a91942e9320b59a64c8132699f22a5c533a1ad57471274048ae662d693754d0638b58cb09b92661952126698d10c72454d13a19615611e618b334c991b41733dcb70a68ed5dc2745cab21361672a4ff54c32654c930bc97f2ce55a66b598e2ee2ce9995328e658548ae97210e4c83e5472bc2645ad772dcd321581)
(br 110
(k 9 15 0x56c71442acec09710bf1d62ba578548548af264d30c39fe2bacd850aee26eb598e2ce574bb96b30c33ab5a820a1605650eb0790ab214c716219e282638c097e5aca914ab89d22ce21464ca92961b159cab99a2d610aad97e2bc678c33a430ca10578cf17eb5b1604295ec788b90e19a2dc6193ab3b0218145cb58578cd30d6516b0d53163cb422d6594b8a827c8a585cc9916b2a55d0a996b2a46ec5f5371732b631e475672ba152b5b8a4c81dabe8adb1ea984c8ed594ae82a4d35ace90748a97144dd7d17728ee8b3ac0b3204e95ebb85ade75fcc388ab1e18614d2bcd111515e52cb10cb2e64e8c789d6056701b4b12d657863cb595e48819e579a22dc850b718e30c9d62c5344e82c49316e2acd147c21c33a68b1e37e5754d0c790a5345dcbf8999411772feb58a69a2b98dd8d5947535816746b0d119e15e8b857aee1775356b0af0d119e49b1ec58bb8a3863aa6688638b727ea0a3e548244b118e18f33c15eb597e31ca90b598e5049d09130ce95a45a45fc674e917f57413a74b2a31e56d811696856b074874b02ad8c0ad257433474ad62ba6a84e96b2657d0e91a15ad7117317f30e3356b1734fc6dd8f59549)
(br 50
(k 9 15 0xcd0b15e44e87c80f266af2b8942604162be91d11ab481a246b1a11609b142b58acaee998d133418eb5af2664b4981152152caa2e2f2a0a3a2e24ccb9ab25c45acac9775e4cd13a19a275ad16b0b591764d7915b604a0a3ae282acac99a31ced2140c9ad2b5850b028e8508ab334768ba0c5b021b26048a846952bca3a6b419617e528a995236afa1791771535e5812ca26cc71813aced0a095967c2bd1d17223c9d264142b98c0b220d10c31a254b222e6454a5b162ee2d6c5b020cb15e5ccd159d690c799f3160d362d6b2e6c08b3866b16b89f22fa2662eeb98c30bb9732d6e6b46c08489691cd6059156413a5c82e4851cae488ab620a11a2348f90c266831ab99530d134d4b0a513a8a845822d7328432d330cf98d284c31a2668f209d52c52cb95a431623ebb82158f5cd690c59a21a256d8f063cff15e68ace2ee15ec791e19b59ca56ac5dcb582bda309354c69b1eab856d1f19b5ccb59570932660ba24cc363d9f2a418e54ca50cb1424e8cd09d3e42d6b98d339434c528e519a2bcd11532ae5ac67c67c37e698c366d6b2a6e6952c0af2a685ad8104998e13a6d8cf18134d1d0c093ac6869afa294604589da30ce9)
(k 9 16 0x2d47c96907157913ac68ac8688e22fc5649b16531a4499a428c68ba153604b28a91671815ac64cc0aa6c69ad0a94749918d159068a2ab4b162b2152b4b220793345c8990cd2943345f90a08514a26d1f2a40b72143695245452847ca92ae669a2bca9a2ca1da5e410abc9326b42d51d7141792ca4c9da3028eb62177564234234428c7ad60d1215572a41524294a1730af5ad9f0d155ccd5e42ae6aca90cf866b1ebc991724c5ae25942e65dd9116b62c2a48d5a54d0d416a2f210ac096531ced3a5b51691592d24e85d0a6ab26682a5412942dc5584ead66a85b8cb17e2a4850b5aba534528574a923426c2fc664b32342d65f90a2a422eac94a14ac099a0b5936a496a2c854cbfa920cd5946655d35421408a574853344eab22b2a682feaeab25241e445ca52d6cc8a496a2926c8575492a45d0bf1fe2ba428998f9535812840a5564a69691524281e4cc88556432c5a91f166b491a6882d68e90a1591592842cd6b0ab1fe4d98e4e87f850ad61424e96a294e905986c8aca9a488b1334548b501e44791ab48698c30c31666593a14913a59ad62b21ca575695345ac08f2fc611595745d334890ac8ac89d574c08ba2ba3346c8a92345a9420cd11a4d8a496a2c4658469660b35742cc4e99a448b295909117f1e4bb844b322caa4aba454a1354122ae81563fc9b0a99262bcb30ff284c702e8691024d88f112698db274e90145cc32c32c57ad6548bb8c9b1e688548d52cc8d0d510a8ead216b5a54908523a292aeaca0d118f5dd69534061335495f41224682448d28423c468468f2186488ae942344cd0af0d10d12fccd0cd284851171a253467c42859a2e6694aac8cc94d1c311e11a6896b5a46645a4b316b2855d030ca12342fccd0c323c10a2bccd0bf234d117719a52cb30a69a252ab2c582b25a54d152428a114a2a65dc2142cd33186ac97d14d22e5285f848966b582cd1705d30ca1335810d59d)))))))))))
(br 105
(br 122
(br 169
(k 8 13 0xfa2ee6885496a051ccd09b2a5db2ee338998d9b7ec39561524c8224cd16a618604ae8a91724c8b50a90c996a3558731e4980febbb7ec695d15260463d914cc366bc8bcb1ead8b28c8b66136bcb0e2665dd672ac2ce57463cb59529985c95d1524986758729cc343c0872babc864487605331670b918ebc9260b521c618439665382a4c08f92b2ce85486596a2e4688ad0ad16a53af22966056715d14e10edf843a6651cb31bc2e46d8399662b452cb50db2341726d90e1a26042d4850a396a2ee6899752c2e42ccc1574ab0bb87d17926cab0ab59c438db2647f5fc29c6ccbb8d98a719c29c9b039b6632e4d842aee3f8d999731cab01fcd11cc2cc19ac891e32253aee6d84d84a8b917d2645689d604398b50791a2136ac88933431ca930d1f)
(br 163
(k 8 11 0x2f22f25a85786897229c2a45384295eb58ce97d2da5a83f8852d48f08f2a4344af047a9a5caf249825c2d659a7e43859859afe1728f94e0f2102499792d243a6617224d5d0b9126378bc9712d2b595e6a852c564cd08d2a59f38621c4a9aa4b84bacebf8de11e136136bc92e0cebba3e2ca33ebb88d2cc4c8574b3304234b29692d4112898730895dcd15fc7f0951a210abba9a5c8cd0892a45e42a5692b24684a8b9354af2ac23c5384795d0b4a7eb582147f07323cbb9a2598478c5a3e2f24c88f83991e11a3f9a209959429cd511f5dd5d2e4db1930204855dc7f0732d25a86892e1a2c58d98b516b62c234bd84696d62cd1181316aea7e3262d425c5648d2d25dcd163c172c09712d22d62d22d2b59f26886c8990f9345790a91722655d16919a574b52bcb7)
(br 109
(k 8 12 0x55c6f4c89595dc37a644c9aeeb381fd7707f59d7f1a717955c2e44c95d2f2b28c585d8a316529c56aaeac8bc8bbaba07f5dcd159c564b28322ab91ebb9868f8cd9872ba34e3363364cabab28b395d2feaca7e0335790bca9a6891e0a69864799361d670d15cc0c897d23c992ec0992ec4e86695a47986abb1e0c69865d8705676fcbb85b8c697631a5381bd8b29cb30932da479672e42bac59655a53f1690c324c34a4796d0b3b4a5cd8d2f217723c4caca5db1e0c779cdfafe37a5a4694b4b1e1665e57f65d6b)
(k 9 15 0x16516523d970af1a31a331aac94d2fa479760975941e42e9652ec2ec4cda55647b42b45c89559581152b397b0bc8d29b347c9756c5945942ec9905daca604f9152152b4afa2ba2eda1054ad260464d6513356d8f02254b344ad8a70c8889344bb1b308569415a42b020812bc688a711e66a6608159cb997f5755905d8cd1810f93356563cae8344aeaf2176604f92d2be8366bc9a32ec68cbc9673343161a2c89761a26697b4cc26d5d2b6ac8a930d7706348f2ec8f95b2f62f25a434447cadaba4082345693261c61b721f22ecae96abb96e30e152638c389b0669f223418d5c4bcace5ab3e176b282d2bcb3e61d7723c5dcb68d12f20d531c7d0c71332e5670bc8bc96a3e94e1f219a46844aee2f265cbb96a16ab291e878254688891261525cace13a16a498891f410ab398f2ee4782647304c9f223489099594bb05a57363c5dd7918f6fc524bc8bcaeed78cd9af37e5dd671acaf0498bb04298d24c5d85dacac78dfaee1653264996965caf30e2d2345770fa5a43b9762f2498a70b9b7e70d870d99776755b0ce8b4af23e85791e2cac5b2e8785386349318d29cf918b2ce5b46cd8d2347045cd9d2ceb28605b356d3f2dc126638a931618ebc84d8c5862cbca665490e1524983e849af25b82355729d0f04386392687ace1321761765689992a11a1f2bf926b382a4bb85b912264bb0992ee5386f1263e95e03992a264608ad13ac0811a449a22e431e5a8c11dc234ac8b28b2ace5c8acad24a97612a3445a8c15741dc1dc893348f30d6b))))
(br 124
(br 116
(k 7 11 0x588c30c32a430cb505a95e302618a596216b2bca91f4608a92b6126a998618f15e42af215613249824c7d2c454849986b5a3a0934742a42a45acaf1f455cc130c2a4b567430c1861865892a8e8a996ac685894113324419e24d6b2825485ad8126426415e5d92215e31e58b02619ba0735ad812f25845ac5aad25f4585412b25784c8399262d55307d2826d8b096918f24c2e457b022d62d55751c9d)
(br 110
(k 9 14 0xb989b1772bc504a994729c3666697722614e4d85499314e57ad61262bc5acbb8cd2dd3316b15e3025ecc7aae5dc2925d8cd5fd170730b58f2214af0cc91a668559226885d8c316e2ca1651cd6b09351cbf0b119e302364bf16b2ca5b84d8264972fc9313319e2ae51c55c33d4724d171612ca5b829ccf0de2ca224b71320e649ad6578d6c58b096518633c4fcb10a392614e504cf1652dc55cc30892ca112594b712633e39ad6578255132dc8509530c534b10910933444e85dca3af65ad812bc55c878b2a7e398bf8bfaae1332dd3f25c2ae2bd4d2a61812bcb08d2a92b58c7858ac2b299a2b654cab8a99471b62dd810a395e1362bccf5ac5345885ac9faf65b855996b4952ce824c678c3302ab9731572e6604302578b75256b0cb0a933c196a69622d651cb709730d6908b95e0892bd6b1622ac618695a15ed616bc7d0234af2dc668578ab3443365ac558b59750ab2158117b5840d44692633a10ac098f14732d692bc2bc4997e8b808d5ad7116b2ac5ac55b0224caf4cc30204eafa63c705772d6c0a2e09621c49a8e578c08b581dd6b604af2dc9910f0b59261266c97e0e64ccaf0b28892bcbb30d67)
(k 9 15 0x2c24e97907d07d5e5730c093ab3823c9d14d1f4b08b5ada0e6bcaae14e5ac21d972cc539675cc1f5570a7060573534ab8fabc90a09117931e4fc8553414e42a3a296b6aca5c8378a718612625cbf14d0fa122b69726a86785991e14d4fc5fc9fa920faab82244899e10a9faca538c33341cc4283345394d2157308910a1cd5707d19a244428b3524d10d107d1471ccb707d29c1523e99e1a214e3e82044689d2fc7324c07d604bcb1616ebb87326413f1f439a8e08f2ce10abf9662fc234bb0bf14e549b616b1f45a8b594e67a2617e16a235470bf2742147d0a716b1f4cf26c55c326498344b396d24c24d7952c24ca951c1815349516a2346742254d2a41cc935ac2d433c5ec7d2542543e9aa14d5e4b084ab1a1262d56d2642d6358b32741f48d45c0fa6896b16b16a235672dcaf0518af254608d293a19d1f4a69672a418124cbf16e11e538a917711759caf1cc2d4bb30cd90a90cb51c29d6b15616b2cc51ca733c2d65dcab28e19ea5824cb10fa2758111725c22e6797607d32ca926c4fcbf8c094d55c1471f41fcab5b45b99614b06f1aa584a58fab68594a5a9a2ca132a6b02479260991758d05ac7d24c9d2e451c19e19e538eeb5833c6d8b72a653a9216e998aba2e0b72fccb334e5)))
(br 117
(k 8 13 0x18f32e2f2ab8408b30e919aa390a32c2ce74844952578c08a70fe282cb99d2ce5e43a5816545e5af5fc0fe29d7f18115257a8e3029f9261871592bd8f0970fe1b25953f1332ba2d4bc95ea39731b30d9af223d77126ad85f89995e0d92bd770af2d5672dc54c5f8378bc87717921e21c9354cacafe22a2a44788a8bf1522dcd90b912a11e998a91dc2a64a8a90ad91e8a89724d8f05a8a92fe999572bcc306fd8754c132c0ace2ee37e3f9651e45cd810dea48379263659754c598932e46084297e1b253a8ebf851d8114e17e2fa2fca75fd570c30b3b7ea991e2ca13212661aae5dc3365dc995cc152304598479264c8c354d0f047aae15223c930c385baca3586192651c991532e6a0b1e2ba2aea38668c115d167604995942babf8575655ccc394e2fe5cd414fcdb)
(br 114
(k 9 16 0xd22a65dc9916e0b7296c6a8207324cb1274b39172d624c594ab2ec1626356507d32c5a40e66daca54d1f64c28247c6f0ab23d4b0b12ee316a38e098d594a9b0216e5495a1811a4bb866d812aeac8abad623ea088faa611f62c7357702eb82438bbaf2b2aba33e52cb28b31471662fd8b10f5dc2fd790d92ae12a2dc56aca2ee604ab23c5d4c094718b2dc605770bcaca5dc5dd410995741945694e6da3ea686047521e22eb38c596e19622eab9810db09363cbb8b70b751d1f0931762ac5b91e5686d82b4b124c5584b9aa0e6354bb9652dc23c32cb32ce4389a2d654ca08ab0ad156b286596116536c8714118b594b70bb2a631ec58872ee504349322961cc5d85051f25cd51f56d0b697e2ba3784384997d57429c43b2625d4715d17e8b8b287718103fb26a385a887b02b588f94e498604b5aae0d649a2e5884fc2c493604604cb05ad0f27eb285cb02ae86592e2a65744b98f52454cbba962ba25c8f058a9232ca92ac1652b47d22e15a29c589176045ac29d5315745c47d412a42ca8b9812fe5f45386caee2ee0c98f2b297d2b458af2a58b28a929255d5d33c9b0d51810b152d5710f17f0b299b1fccb51c43d4931e5582bab5afe15256d8f05a9b2a399e15d19b2a56b16b55c3557d29a14e265470568569322e5811761662e55d594db44c5dca39530b588f524ab06a855ad64384382256523cdb08fa8e292b58ac9655dcb71572ca046b425956b5242b42d63b936ac99e3e8b582444688f2dd472a6688bc8871b628e43c5642cc8933d6516516e36c5fcac95733ca9a9216d2f2234db16228e5ba3e1566594e1aa17903e93629d571dccf45ccd)
(br 109
(k 7 13 0x5d8d39770a91772ec7d1472655d0be9322a42a51d5e4694cb8418bb05498e244ab09318e568fa2656b09905da264e8b295a226548126c9ae643a820604ad0ad5947d1592756b0b595309a428d292a2cabb8134851224c854c990d24e82ec67af22f2498a3132428a92ee4384c84fc875c59711f2cad289d1f55d16b34a13a3659307352c5a4a90bba3e23e4eaba04aad2aeacaa097208f2e423e4795a12a1465c8ad5fc5f88f8932a4c3)
(k 9 17 0x9990e5f89996623e21cb50730d992665c8715730265c9b2c42bc2ba1b4af16b2fc931652cc2fa16ac995e2a4c085aaae0fa15e65c950af2a4932c5470af2ca2cac782d4af5f42ba4285c95eac82e4811521025f4af47c2ed3f2ee2c2c396716921edfaca1ad302574851b324d7f16563c34a2ba5ca7e1662e47f5cc0952e4790950b2b4aae84a9ba428409222fa282ae9521021cc2a4aeaf62249d09d1732caae96a5782feada7e67c5782a49b15e67d7d1650952d454a1e10e2bd8f5256b1b310e21e47c24c8f2e425c25c594438debf88fb1e2d664cc095d43c63c5691e4daa608f2a4604bd8c985aababf8a0b1eb28548b947c4745acdd0dd59c302b5afa5745f4b52bd472ac07947d5317f2eeac8478b11152d49315d5ac5acaf0870aea3eac8bf89308f0e26951f5f430255c6c91eb58ac967266126126bf8bb8872fe5dad65785188f8b125c1b224c8f15347d1507d0da21c2785f1571dc23e2e92e5d85d9330b5976ab8594bb59caf63c950ad15324c32e8f8bf15ebe82ec4486f2bc15a579262fd6b2a4c30850af079172d292a2446088e95234a24454ca90872e41762bc2b25790a1766c92a1225884d8af169162bb9522ca694b90850912045c4a92b56b1f45ac4789317116b2b42b5530abad6499520a95f55d15d1572cac79770bb17756d5918f302575530bb05d9ba2b42ec6d69434ed297b2fac08be9712a415ed2abab592a618214a5ae20b1214811971475a45fca3ab631e30c930af5aca914734a2a656cb29a563c69454ad64a85982bd6b6955d504cf))))))
(br 182
(br 77
(br 89
(k 7 9 0x61c52ccf1772d67b8b59472fcd90c71b21aa334c33d427c8f9531bd1f2a466854972172b299e7682826ca8e54c334bf18e7587b92e43c5f9870cf52d6507f8cf54c54d470cf5dd1f0a99fe19ec78c3ad6a48a3852d4133c61cb7364e5)
(k 9 14 0x9f16e0bf5acc99c51770c35ad870cd5d4d917716533ced19329230eb28d916555c55d7739455c3226c8578d928d471335dc58d1710f32e2ec5f8f7266b5851cbf19e52c930ed0bf30e6c86a8d93d4c362c35413e6c95d51c678574d51961b2668a93d42245a55d2921f49086387d2043fc54c7d0ab5dca09526e82fe62d3317f575470b714732c5f8c70b11526e9fe26627c32cb10cb505533ac354658658c7aee54d690b730e4ccb59b2153604a9064d3319e6accbaa630e2ca3557d5ad493942fa45ccf19661c1f4cf17e2ed6b07d45ca09ba19e2ec5a8bf05f99eb59873640fa5fc31ec391e2fcd930c2d6358c38b51863e84b8bb504d53e59d18631cf531e5d93e2d63dca395e33c0f25d86092e2bc2b4c73fc51cbf0b51827c8a385a8c794723451ca9b867c823451ccd2fcf707c99e3fd4b02ecf963c7fb0e6c8595711575741a4ad17204fa1eab95218e2e260881063d533043fcbb0c131e5a8b219154d5d32c1824f85495731c43ccf14d0593056507932ccd3b4386a98d90be93e43ccd16e5dc6cc6c82fc9f335473ac51c58ccf2a60644cf54c931f2c08878678bb29658c771812962ec304cf24c2e43497eb28c7869cc716533d530c719e2fd6b52452c679871472d654cbf36417e4ccd18bfa96a38d9a2e09314a5f94732e1c35f4a5afe15a2a42b47d33d5314b19e43d7732ce55e419a61861861aa62ee5b8a98a99a914722cc11930a5af2a998e18654ccd32c1e45c8b194b0c0ae2a98a5aba608b18bcaa6668664e1aa62fa534b88a9a825dd0f0a998e55952679da3dc51c6181bcc354cd9087b2658c64c63cd398756cff28e32614abf8634ff65cc78a08bf18132e525652ba224cf1471a764c24c4394765cc7996a983fd330cf54d773951f))
(br 63
(br 109
(k 8 13 0xa332cb297229a72866ca59871f4429b21da608c399f11355c54c2e55719f3d4b2aee14b14b51ca9aea574b914a1763dcd11172825acd92145ad4d0d11a93b4c12cdc114b2cc5b9b22fc3e45b8e517e4c8758a68cb394768cf9ea54867ca69ea3fc3dca5345b92ee54c6c99754ca38cfad6c086057f3d4322a997755c30ea6aca5c82e59737251d536041f26e5472ee658344a51532fd572ca60af205b91a6c8468852ec524224e52d653917364364f90a59b2bc82ccf734414b344d9504a507d0dd1472fceb03e8a5364f905b9ba22e469ea29a7287a87aa9a689522d62f252982ce86e8f50e50b73d4769521762dc5f94a1fe608b283264397754ca3af25740a939553326a08a68a39532ae728c71472a6609da5ca3e1ab16576c32d9f66cc38bb96b0b90ed3056564c28e3fcb32d619689b8634e45d6306c8c15e42fd6b0d12e4172bc84397e64499193296604ed54d67)
(k 9 14 0x2fe304574bc9fe07f92629a54cf52e66382a6b99522d6595792ae2ca2ca55d7915723cb933c7588f88f96751ca98a993216a47cb38304b318159d5319e5c8c091f58c6096717154c54cb296a7f8a98cba9667c304ae98166c75a8e15d65c688bb5dc3045d99ebc9967685d9492ae22e5ac2fd531732e466ca9a920bb2febc87fa922e565049aa6ab98e0bf95b2d6c0859ae6498bcaae2a65ac5985297d2cabca9267814a599fe2ca54c5f8b924d1f03e4b92662fe59d1351ca085f8898599792e57f23ea982acb917321d7732ce50c71763ac294ff18711f166b98bf2dc7c85e4a533c21419e599220689667b8eb176528bc9322688985b85b96a16a5d9ea2e405aa96504b33dca50a532661ceb17432c5d85b9ee17632c7b93216e4f8658b73e42fea09d614114d28268b3a1ca2d67c8bf993504b3072b363367c94b5e4cf1f415227c694b39fe2dccb0a69fe1febb96b2ec51cbf0579135e416e3585d8fa688b911e2fccf234d90b5a8e34617e998a4ad645c55cc3a9acd82bd330ccad6b982ed332ba51aee117525650c709333c658bf9562fd530910a536421c759522ed410558b11a232c7d14a7c8294bf15617f54c7f9652ee638638b717e7584cd470ff54ccb176b387f87fa820ff31c65aa615332d4747cdd))
(br 70
(br 188
(k 9 15 0xbf17625c519491522ae6684789f057b3652ccf067a262ec534cd2fcd90898cd51c0e6608ad9171a551d9d3641b267aa61b2a69960cd0cd32cd90bb17e579aa1aa5acd51762cc364b72e4528a98d932c354cf16b0cf54c5999a2ae19a52cd934414e668d111514a334c10b716714e2dcb9364db3dc1e42e4598a71026680ba4f99a478a930c23c7f9761865c8e18ff1712ee51d9b04c9fea58b88f9534cb36429a61ca597617230c5399a28c23e29ccd2a40a71325d8a69864787f89f32c354a69726c9b61b619a1466ca9a264186a68c399b2966db3e15327d7f14d14d364ff0bb354879a27a847ccb17e33c54c5f8cf1b951cc111f0a92fc2dccf0b73654d0658db54c21e6585b8a747d4d0a3196a396b04596632c53aca6685fccf31e17e19a67a8e19ab58b28cb14e2fcdb44c334a58c997616e2cc574bf14d2ec36c594bb64d1f0cd14b595490538bf2ecd93fce507916a39454828e5ad572ca6d855c5c5652e4cf16b344c10d104faae43c30eabb1e28e28e54ca947cdb054a3e19a4299ee283c8a985c4b959433cd13040d2529ca372714cd32c16b55cc30a91826d86083354b55ccf0e519a37233cb2982658549ead89da18230c172b28c79ea6686697f19b54ca38608cd15261cff1472bccb05c9b630c65a1e15332cb28e519a5f8cd9871821825f81527f8af32c538bf6742a4335711fe2fd4d364eb)
(k 9 17 0x54cb2b22186b585fcc7987336b38c38d3ae666ca5b16117634b2b2628e8fae223e23e5d88fb4a36e2ecd28c5ac65b88f875b3ac9a821b21aa2e447c6e86e9d618b3acd92a42440b196e52b3a534d96b42cc2951f31672a8205499a75833ca93b45343b56723e6e8d51870d5152b387ab16d88152669d63742ccb28b59527698238a33645c695332d6b38f68bf17631e8a94b62c8f9b2b8b72047ccb3b415eb391f3741767699e344ad05285c96732c668b598608b47ccf3b41665a9d660823e5c98b3dcd50b38f5354d907a8d968430c728cf18736c304d90e55ad650758669cab2b621b2305710e518634432e66ad6a9a4222e22ec79470e55ac30c75b1618f6e43358b36430c6d94747c594b58b59ca0896cd471773acb35859916b1a568461cb58579ba0cb59cd919e2cc364b98f50f51b26ab161b232ca598228c5d8cd1ea364a69a229a62ca736d710cf15e45ca68c7a8e0cf5ac52c6da8ec58658e52cd610394cb70463d8b0dd67419e34a658b196e2fd9d0a717e2958b3643742c6ce98b364af504f9036ca9b5665c65cddbba22edcaee68438a2662d59354c33a99b726858f1973622ce176bb9a22a63fc15e5b90f5dd330bb06e95ec78b38f936472a2e1772ec8ab0ea682bd8b0d287cb1ec59b21ee15e1b2548b53e42a49f8c9854b4a6c9d6ce87b8e51d65982d4e547d410dd19f1415fc2bc1527cafece8bface65823d7717f59cd909986a966bf9ea346c8832d33166bd8b38d98b3a6668da522ac7872a3ea3ad21b22ec5a84c9b61b2618728d905d8cd99e728f91eece83dccd07a9766a86797330e72966342166dcb2eb58b28b2b3a8b86b58f0c365c6d4d599767419ec7b26a98478b35c549))
(br 84
(k 9 16 0x5f88f304166618a6827c6f06f2bc7d32c5f9b20bb8bf30c5dcdb0cb52cd933401246f6747d0c353452c23cbf0c35dccd364cf08f95a22e0873fc47b2e51c5dc59863a7e23ca594e15d54d1f33423ca68b915a5d85dcb718616e13e6583454d36c5d4a6986669b27a82d67fb3619b3fd67099ad26e4c88dcb3259d770539b62fc3fd670b5ace6384399ea98998bbaba8f88b82a6c0a2e302b5b3a7c85b85b99631c4385c4a532e8f8bb5040bb5044996b33c5dcdb62cdd0d11621b2bb85895316a518bb364296a494d2cc62d730b316a2eeae82d4b35051f0a355c14a688a71ba498524a31660872f2a9926504ad33c23e55d9b034a9a588a495754ca097e14d1f2539170dd29ab5829d4d5dc608348bca3e24cad0bb2641f4316b992621e15ac98bb96e8fa826d8a98bc94d33c2ac5b972176a085b99a2a650433c33d5314c2a6bcaae2eca50679792957732ce5054d6731c59cc33163922eec5ae62a6ab8a985dd5336c61a3e0c9aa65dc8533c3fc528c10bb9b65c8dd0b3aee5d8374a51772e459cff31c2d636cf5334334ab8c3a3e61b7218618666c69cc8aa6d49991671472ae5ad9b0c72c461b72c0853431c1fe67a3e42b5211f6a58f11f17361c2b68fb1e0c75cd8b6e54105caa62a663828d5333c2a633cb58d2618504b917631c604604d130c55c54d9b2966792629a1472e4a08bbaa6182528b395330cdb1530b943c43cc315366c66c5fc9f52c2cca9956678cd86196354c5c4ff31d1f1532d62ec0a31d4a9a9a264428ad36c0ea54d4d1822ea5696b153214c73d5793b408f15e99851ab6c78c38b98ad996a099b1735dcb39fe28266cbb9b61b20b32b655c3fd67534295776e45a9861773fc25c5e49f0de21c25c8f0872fc5e5570d95058f099b8614e33a99b362f22faceb2e5cc5e5415fc186498a72b687aa61961bc55c6c86d92e4f859a7e09f36466ccb2bc5e4ab84fd333645797e15e3654151ceb)
(k 9 15 0x899632e623e17e2f2c396711519a2ed6363cc3089af2678294d90c35e430c990d1132d68d53fc23eb3b3617956cff21e47da70618ff58d971a318719130eb19860b5664ed0c3226bcb1e05ab3a2ccff4fc3b436d790ff2f289aceb28d997317916a17919e47c87b46ad97359431e66847ce55e462cbc8d11ca644d9040b4a2ed694cd7705786ea3e32c2ecd95dc9f98708f9762cac99690f71ba3ac294e55dd8f0bcb4e3266c99708999e34a6c8eb1130e53fcbb0d930d8f0e49a21b2728619f25757756c3fc12e7c8758972ccc587c98b2ed8f58d410af0e51767f8c78d90d923c093674619fec39790c359d5b1792ce33d7b0479861ca5f8ce8364e563ccb8b30af59cff18b16667ac68b87a8d90759b25f8c5866d8b0cd28cd91263168999e2ee4fcaf0eb2820993b433cb4af28986583787592e598ab0ab12e3184b926d983658b2265e5a30cd1d60eb15ecd9b22fc65a66c78d99a347d470db0f562c61c30c524ab166638b99761b2729fe1b65c87f95e1ca5f88982fcd92cccf0294f9292ce98b34e1496745dcbb09330cc5b0e1f223cc5b2e32e3945caf28785d82ecdb5ccb19130bb4cc598664c5ae61223b47296643c8999e24c24c5d95e0af11e3184389995e4985dac610e58cb33dc3d456c7a99a2d430ead8933644ccaf0f515a1dc6e9762e4c363d6b)))))
(br 189
(br 91
(k 9 16 0x16b186ac86697231e2ee5ac632e626651c833dc3dc3d49f98e5cc658af5a45ac5744898e099ad6c79eea48668335772d67b8cf3e41fed197930e2ce30ead98615b30d1728e0d7ac64cc5984cd8f61d770b318119a2bd3351cf70b31af1330b358d8f3dc61ad61462d65f87bb5e17e61c579860c3ab66186195e26628c599ee5ad8f0b18fa44c2ee3e88bac62bc2bccd28c2263e8a326c26c29ccd2cccf27e7c9b217e2e61cc3e533292998999b21cc9b3162d689858c7f8ae99ebb94728c6b0f72661ee1fdaf27ed29b2b08d535e5c4ff0af0d12ba5191333c1467b8574a333d8b0ad9fe5acc798b30c7d18f0c359430caf0c35ac28d3f16b33c2bd5d2842ee558cb1862c65f8898ad9867face2ee8f9ba1a22f247ccb031982182518a933c33c564851ea27c6bc59cff32c9f8ac8cf47c3d4a93341467f95927e47cb28b299e1ea32d770f55ac56c3b986639da0cd524508c70a397e658a3a3e06126c1dc2cd1f334cf16309728428d330c61563988b19326c1aaa495911f59419a638539aa3b854942599fe728579bf0df94d2cab38a70b9acecb8c3ab616629a595734fc58d773fc58cad8ac9da316ca9790d9ab661b1e1661b228cbf51ceb)
(br 70
(k 8 14 0xab99a2d2524dd1aa3640d55e44cc9f35559292668524cd2bc548594a69591524f8af364f508f96719d0ce99a2a4a1059a8e8f9ca136374619b27f97e0d5524578508d951c518b33dc63c3342c2669da0a315ecda8e4f81ea3fa8e0cd5dc7a93e14a5f8af07697951d8f186558584cd2ba30e5e456cc33642bc538dd3542f2b283c8a387f304aeab2769fe0bf09f12c2fcab4cc7f8b395e2f215e7a8a11ca5182f27f9ea564c345ccb0b59362c628c26c26d6322607d44d6b3e4d90a71933445a55d0f95ac5ad1337428c1fe51aba2ba89855b262ba51cac8a4856952b596616b1575345cd655e43fc584b19135ad490c10faac99a728bc8cc961334ac84584591326c558ac8cd28cc11632a4ed0ac9da2a42cc3b4a1334c333c30e5fc5fab60c32c2b294d0b298616730d4d36457461ad216733461cb3aca63d791651b263c32c66ae6ac9fe1961961793345f93e598a351ceb)
(k 9 15 0x15919108fab6ac996998574b1aee35e33263d371567699e13e14a6c8182ac93e768e91331822fc0bc9daad8d927ccd06c9d23747687699a6789763cc315915931cc1574374971652d46c9861865f8b298731e8999356c0976cc4ccab31d3f3fc1fe17e4f8af4cc6789b8ff0cf1ec9994617e334768d50ed33c0e533c7b17eae9660c13b4748dd1ca1812fcf71661da67956a38394b18cb8ab1326e98e1333946e9961592c67299e1fe374c306693e2c6679793b51706c8524d53941eccd0a49d26e97e0ab5942fc15699a7e0d7aba7fafe6a8b0aee0f72ac2acdf9774cc7b17f45cc70c717e6187282fce53343e47289b99a3e8b29da1bc3b577165292ae8458458cd3643a4c730c2ba5f8e92f20d91ca3b5df4dc2c2bbb5eb185f8b286c9f237476a6e8999eb58b88b39ba2e274855d9b33c3642e2619d23ac1d2619fec786e8e91d6bb81332acdd1572c67698e1b2394cb0ed1572c6bb8b1afa678b89868b84cccb00debc9d63d42f2ad9dac798613e1d63b4c35dc3b455d79179179284e50b1a2e336bc8c314a6c99e1b21ba8e8adaee59c47469d675e41d6ad875ace0cd3d4ed30cff53428c5746c95723e6781cab48e91da679660bcb367c84f9ea3367299631e2cc519d6a3826c578c0aee749171da162292638a71361565785247a98e334b33fc5e4f181f4364cd3e4748ed2ccbb8588a69f28999e0569422ba5799e06f2bc748a714d33cd91ea19e31ebc9813b4c35aca9)))
(br 203
(br 91
(br 181
(k 8 11 0x29299855b1e31eb99ee2ce31ecd93730caf03dd332c6c78db23c16a1ba2d4449ea578d99633ddaf02e4f531c3b4d12e2cc87d30d492ca17631d6937418c355332c67b82ba4d926524e50b2af252420c1fd1328411a5d9866da1e1421aa31a5cc4e9b21aa3648d18708331d693d444c334c32ce6e85ccd9292729fe05c942334db0dd1425d8438db1eebc8768e51b22e60b66c9ee5986c9af0af1ee31826ca143d630dd0d92e45745d8d51823745e4ed1b24d92607d1ba4d8ed060942364639b61da498b344ccf)
(k 9 18 0x19a574a316619d4fcc597904fd71282cdaba0cd5950f23e6d8b8824ce5504282ce949594ff0d128275c8f8a0859aca1caa69fe2ca1763454d6cd6906d8d1266a687686da825e56563c5c4d391f18611f2cc89973266c78418b2b361d6598bc9ba3b455ae266cca98f2fa0ed5e46cacab982bc8316566ce198630e1b2b2b267f8595931652bc6193345d6715d186322a68b9837ae267868d6917530c2d4768655af11d644c35c42cc24d7317562c1b6b9b3a0f7675695042e6ce91f1a91b25c4b4b16b2b1e2e6366b886182bcceae6a084b9af5c58f0a0b3a1da8f9795945e4525af61cff06c8595792e29b99e19e5798706e56733ac39793fd1758c29230eb29731731495f416561dbf1932fa8bad2ce830d6559c6a46ca9a169675413fc878675651175f4cf1491415cc1baa097d67450447ad2604b3b1ead821ead81f2d8acabc91f68c3b4ed85799a1a55c42a420ccd1cf1fed2af2b3868b021c95e432c6d9811ba4c971282ae8634cc95d674c88ceb02ad8ed95d39e2d5695cc21e9b96730c1661ca5a4ab23eb3b2621e59c5045cd696745a4caa3e3e45cc879bb5e43e4b487257335ebc87c9a25741f26c8d79ca1762a4ae8aeb5e6ea822ca76bc62f21762f2e4ae64dc33431a1ed9831c2825e5cf5cccf18f141674bca1e6d847d0f1416bc9b986b18728b19ba1bab48cb19d364ad86c854b721b232c156ae9ee23ec8ad221e2bc32d693e42d2728cd9b2bca9a99aee0b333c32caf31611333c9fab631e47c99ace31612ec983647f44c519b604c9ba2ce998cb2bc62d3f3ad47))
(br 101
(k 8 15 0x15328e29430c14e3e89b33c3fa3a19e30caf0af1791792bc4d8c333d4d364be8cd0c70932a610a5348d13230cd93d41bc6d86959d3fc2bc7f156264458af3fcae9330558a520d1759c14e7f8a0926508a995d30e5051f19515345c142b89755048f95d33cdd08f88f9b6126c7aa611f2946da8e45c1fc1fd532ac2ad7716316328e336aea2629a4d8574a69365d5410bc9462c6296a99362cd7733ce509705cc6f186bfaa65dc30c53457ace56c58cb3aee0b60dd24cc70991fd533fc07f54cff51ceb)
(br 90
(k 7 12 0x618a08ed2cc479261265046755347c0c35e4ad11f5c45e4ae97d394a10ad0ad5c4851793640378fa33579364ba8852fa7c99e1732d630cbb82ba7f92612e26c558be9268faa6748d109333c5c4f531c31c7f8c30d951ceb)
(br 200
(k 8 14 0x1572ee2f2b39b62ba17366ced2f2678bc8364bb16931c6daee33cff0574db2aecd8669622ae678668cf19336d7751c2b6bb95d17758c1762ccff15eb3a2e16311f0751b60ce669ea2ae569da19a75833d632b659cd9534c305699e36c2ea768e963c6c8bf87fae6ae8638b999e6e8d38c79b90db5cd635343a55b5041da6384189b1d60ad344b319a7f87695623e1da2b4e91ea3ac47ccd14d364c30c70a7334688b98bcafe59dc30ae9fe748b31ea5ccff0c328474b5206f2e43fcc708330c31ccd1a28f8b995d29aa08d90689fe478a08cd1a219a4b8c363cdb0cd8a11d2c08a697d1b53b4668dd47c39430ce955c3b4728e90e91da5985099a1fe2b5795cc3a4d933d53)
(br 68
(k 8 15 0x17529a578e91a219a7698628214205adb5534d93e5712d2574be8b597d1572d6b881ba1f57318655d7133aae86751d19d574568b4b2a1735757118f2c65ad75504e906e8ad5a43654d2ba1535257d394085126b9ae255c8f9da678ba8b186757357458cd950447cd08d90bb94d2ecf506789323e748d950461ad21f2186b4afa33a5f4ba8c30c354d49085061aae5094a21c608b919a3fd730ed47c13f534cd2ba7a8b191d1da428cd12a19a6eae61868f8619ead48b38a690a55c11e669eada830ce90c3534669b25257136c2ba6d9531b217151c5c43fca754ccd1711b23fc878af30ceb)
(br 211
(k 8 15 0x2a60b99b25d8a712e7f85d82e6d4ae22ce5758114a2d6bc91f3023d55d03d88d5c443d793b4b90a31666883fd670835ac5fd632ec7f0d10cd2cc54cc125c2963f8ff27e539b621e2fe59ca992e5246c91f30c1fc768bb8518b318626d713021da3fc54d811fca107fae654cb1854d810ff39eb989e4987482c6b58fe72a922c62e65256b43c5c4282b19792e23f8bca9a56cb59b221e8f99e2ce2a62ba678ff3a428c418b58a09fe7485ac5acc33a4cf284504b595324c59c524b58c31267483fd6b5ccdb1531ba8f854c7f8930ff126a09795cc5c4ae96747ced11d28223ab58b58ff1266e9b21795cca99d62ba58c2cebca9a2c6b886d8ab126b58b89790c347d533d4c7)
(k 9 16 0x10f23e669860c31daa99170a996b374b985cd5315358c54d672d67486e8a7364ff31c58c5f455cceaa6bc8bead628e2e6a9aba22e0cd1866caf21b2b59f22d22f25cc6697d5ac8b85cd795341b2bc8caae6a98a699b2a6ae9ca2a644c5384995345cdd17128e1865c56b07fae6a99da678574b59722e65d85996711f18f24d730cf5ac8716b2ce7f8b98a6ad2518a386c863a92b5a2621e47cc31491676043fd7323e11319c4bb1e30d5319d31e28430c61d5352463d7358cdb0b99633fc166304674c73fd530b319aa38a99867584746388988d33d6b0e930c30d530eb1ba9086c9492bad0847461ad6cc8674e92ea1866ca821562d6364374c70a7282364b9182282c79b60b35ccca95d33c19eb58b5a3a54d490e914e524c305cd411fe6d8c347d6905085d8b33942848f9daab9c53563423e54d37223e1bcad21e11ec785dd1f31eb99726d871454d4d1f42c6bb9532b415311a5cd9d2cc54cad39451cb5953304394f933c2ee3e56b163504372b5977282619d217631c618598c3534d95e42fa6195d0f534430c679730c347c2d636cc71867a8a988ba9a6c836cf52ee29a469a2b488b8374bb0e931c2cc4699eb58b59860d15f55352431c1ca8b87a8e930c30c58d773b5b9076986186a694711f1ea30d7714d365a111728ee8831ce919e3651d0c71a218e6c8b98d933d530619b236cf95e42bc58d75017737eae8fe6d976364664ba99e0ceaba7498eb986c9861ca16b1fe5d9d219e6e83648f9766d86d9a21b2638c35a45342eeb196b3a41fe569ca1fe6885cd6b0c754ced5e54111dbd)))))))
(br 118
(k 8 12 0x644b08b28b0ad647cd7ae632a2e4b2aceb88b5a82d482b6c0861ace548db3ac8d2ee30d670ad1825cae2182b0b72085344ae8bb9524c8645713b22ca2ca19a428b52256117111f51c22565304302ad85cace5944495a28e5acb2932cc84e8cd17317132c5c5650cb2b4791320993d55d147282302b59a22d63d4a391f28254af219a08f88531c5d95a334b0ae25743d48f851cbc999134db19e0c33d55d3041965688509f2646045cc598731868f8619ea6082151f1ea5185dd730853d4234cb2ec32c0f28f889134c08850c13d4cd34559)
(br 117
(k 7 14 0x56c58cb4a6605a99a30d0f0b332c6c8e09732b6335592ca5a4adb3a584c5b1e0cd14636459ac6d7aee13363ccdace0bbab22b2b2865af22b663d4915b59ccd1872ce2c6b88b9aee112285653740a6aee99ae661c4cd630c392630c3759559cd93fc4dc5045398b4fc5cd8716763c63ca0ac61ab1eec7aee6d8bc8bcb165dc2828999363c15ebb9674cd47)
(k 9 17 0x2d62d630ead94217336456ca15dc5acb98b5b0e292be858587594594b596963c66436569372bbb3a2c6322bba3e18618631c18730cc122599065ae244c499912a431d690b9a9a30cbb9652d66cace16b1764284499a1632bca90af316618548af32c2bc678c32842bc61845cbb96b2bc9f976b382922d6b098b0ce91ead96309989eb3986c78b08bb26661ace62c63d3713358cb99470c30b398699aee57856d8715b63cb99630c359ca397e11356c5e5470898fab583e857b1eb183185195e2cd7707d1ba2349b1792b65ac63d632ee14eb98449666699e6c8132469653043049d06890a284bb07d05e4cf1f51d18613e529b22ee59cb185d8a761cbc89f8cf14eb58c3334db3e408faba608b993a5c8a515a1690933e45cd495ac2d23eac629c51cb38b0ad630ea49322ee999ba2ce29229d6b07c91629ca49ba2d61495acdb58c604a4a66668a396b04caee2d67c95e16b17358c8518f5242cd1f36cd1015e49ad647c2bd670319760cf18c8f95631e6588f95b31e41aeeb98498db2d631e31e5ccd08674af5e5af065af2878ac97947d7758c26cc388f85591f5cd7716b62c5dd7916b59c63d474ccd502fdc30acb1699b1e1af5e4ac9812c266c999462cd77049b5eb5a8e61c4ccb598756c166e1ace36662c8f899b1e31e1335351f19e5ad7711f31e57ae6067ae63358f08fae60d15e45a8c7a82655af5dc5dd8704d84d9665f86356161d6b58cd93dc2b25c428ebc8204d12d65e430c495659d1632648d17716b63c6755916b51c9d1592ce17756cb387facace9470ff5ac3899a2c61493346caca09330c59cbb0c356c58cf71695956b28e6e8ac8bcace2b229c234d10ac97661aee11a2ca59cad986c78ada2e0c35dc18e508af0c35e5bf0b959c59cd0b5e15e1167bb1e2b611a5d9fe1269fad618f32d473545dcb98b98c359cb18a3a3e1a261cc5866ae69f85ccc5a7e3dd6b36cf5)))))))))
(br 144
(br 166
(br 117
(k 9 16 0x18f28618a2a614224c524c28d2e08d989535662862b0636618a5c8d91ab1b24ab16c0abe2e2b3843c43d8f65c24c594b957c21ec895f60d6318318359c1b37058357c284c597732e53af617743ccf95b19719117ead96328660d8f68c23c2a6658ae07731432ea9ba616d6956760c11e6287f8c511e18aafac61812c6af88f62c25c548f12c6b38628d30c514a54aa6498a48d950c3fc25c5ec8d1fec498f1925495f284334648ce9b2478c19ab1a954d6707f95f364648bf152628b28c18c5694324a10af98a695812e55b1811b62dc619972d2548b72da0a154cc52f67f82a462b2e3ee6753f60cbb86198b1653020b332cb2bca1b624c6ad810cd5958b6cc2ca62aa6352c1abe1b619aa485dcb70a530c4fcaf9b66ca865386998905b5812ca5c8b294934c2dccb3941424b8c4b4a3725498a2c215374c274c5604625432ce302c58628b09861865b94a2ce312314a910a634b299104e98ac0a3a0c3306a18c52ce62d6d364172c58c495358c57ca98a118ac08604d95dc624315810a12ce315a5474644c08b9214c9265870c1ace3062eecb96e0d3605531970cbac6c39b61a628e5b86e986186316a3b2e21ebb95e28e5f830e5b99a19a548c39632e65dc6042ee5cca9966cb88f2a45ecc397726cc918718732c5798a7f865832cc5b02392565732ca6286a4c2a92302594b9181564cd054b02186a49ba292292cb8e08f2b22382c2860cc762cc3b0218161cb198b59460c31cbbb92b9992afaba0d35dc30eb999d3029f8ce83359d5dc5b5431732ee62b1e169173312302b495230e5ccb73242a45ccb733433a2eec396e152578bf3642ee3d88d314ff16317e5dc2b6bb8675775b461d6367c6742dca1316187285770d330e2fcc50d350d8f30c19633a5b4bf08f34c62b1e31e34d971d333a312c08c519d302cbb0ea98ba95d18b2babb96951d33)
(br 120
(k 9 15 0x498468c5ad63145095d33c55c31aaf9262fc524524a50a528455cc533c24cc908799e578c1862b1e19eaf99615f1f4142a4922324d510f08f63c57850ca50b914a4699e2d6604c3abe6c8c782eac7b1231ea49a230e6c8cb8694d15f55f0b594a314cf0b90c50c3a86529a12d66ca1e312b3ada618cd8469562ba4f8cd8b69a227ccf0cf1b234d770d30d10ab34d472d631e5dc6755d08d166b599e5781af3649f15ebb86cad628609f3648d1693158f0af34c5acadabe1430d96f58f1672ae3149f17e18d6ccadabe306579a21aa19618aab8af0a73648d0c5057d8535462b1a18a57d5b2845dc2858f0ea18aab9722be58c63d6b0d15dcab94a67986ac82ec63cc31962be2b2508c395f32c9b0538cb15e468a487717e18665936bd8618a10b3976b98cb314d50b68bb2342eca915f1523142a44b95f30c931732925f85490a3125a43f85c8558695a4a92bc2bc186624a9afa5484f83f966458bd85487d624b695959ccb3443142a46293227c5391a2945c9761532665acbf26c2fc6294614216d27cc3ace658314d12bc2b6136c38509875dc5dd676242bc59d8709d2fd7b1675b462cb58c5b0e59d5f0bf0a716d2ee59cb093ec398a619b20ab5dcaf8af98a1662845b4cb8618b357c8b5ac5acaf94e33a23c5995f17d5b4628af3441265255f18aae99e7f87f813e5d9fe294644b18bd963584b898130c58ccf364314678679a609b6e4b8986bb818ab597230d6d0c795f0772344d98627c5accf0b59625c9120e8afa5ac40857ccf2c56d16361426d810c291a604704ceada7fa9219e34cc90d516d0cb314ff0bd9965584d97e08f15e559a631e13e5eca733c28c63d4316331463455d9d30a46846abe15d284ce8c533c31e999a35b4c3564cd)
(br 123
(k 7 10 0xb7694b68b35ac5ad7b03e56b2dc3e4c560451c558428d92dc47c9709f60533133133604b71a25eca18bb35435426c59cd51a25bad65785acc197b17b5cc51d432bc6daba2ba5acb59332ba1626896e25cb596e5745d9aa09943cc795d36c50cae99e5cac609f3646d83065595e2fc37424d8f2c62ccb70b70b496e5d9aa0548c523d9f36d6b060c9b18a6a8cf5751d)
(k 9 14 0xcf2be4582c53319b2a634a61d6516619e34ad6b685f8336478b3524ab8af942b5ab208d56432cab34429c688db0d31a22d6bb863d774cd5905896510e1a6b58ab3342b2b59b6b68af8cb0afaee2846596e36d632e42be668b909314e1fc29c9b31c5b8bf0bb932302a99650a71661b24c85d8cd3555f0214b333d7b19d20c559873065385948b172598bb9325bad61772dcc485d8b73642dcd50b70d95ecb697e2925b42b246af666a662be3125f8b90bf29c57cc708519a19a6055f0cf1fcb30990b391ab69762da55847cbb8d92b23d8ac9692da176bb91a1266a84687318124452b125b9a27f9ca2be19a6985dc6e8cd474b70d915f0b367c2868f8c2abebb99a11f334c088faee5c89936c334b189b0c59b24685f3342ccb71522be538b6956668fa0468b729ccd1524898111e23e5399a2da314bb1522beb19726d816e6c8c688f17e63c930d95951d067aae669a615633433c5b9b257ad615e34c32ccd4cc16b604930b19962848f9522ca0eeab8b5a3e2be509761522be244478ee3028f99a302152604cf16316e2c65ac20d812a420cb193a668ad9536046687d63cb3863d8757c2a6c08c09464e8af9535ad1d1c30cf1774cc2855b2bec08669812f6b5819e6992a57cbb5642a42fd6b30e1b634a61cb709b5ac7b4605a5264668fa3156d36450cab86c97e2f6579670cb1421366cabe16e36423ea18c516e66847c972be5dac60bb2bc2744386791f22421c4495e1124d8913357705b8cb8bb19761c89089136b589133447c57981176244ad5b4dd30cf9))))
(br 164
(br 117
(k 9 13 0x2b67f817aae99636c5bca7286c18574ff0ff19b5bcb70db63c2f227e5395d2dd8359419ab18c7ab65bc61c61d5b28632e56c69aca56d875bc69aca2b6bd963286c785484f9432de23d8760d1d30c5b4336b789fb0613ec78b7af2574b709914e6d85bcad96e11e2b4698a163c60d4330d590beb1e2ca5f58709d5e45bcb186e97d6056f33a33ac08cead22fabcb2e18765cb4975654a919d0cb5e4392674cda66bf861866af2b784ccbc90e30d975b419a4758732e2f25b56f50c65c6053318623a1b5870ba96530c32c32c874cd8f34d530a716f19a5b82659b32c1665b97e1652dc668b134c32c4c8cd0b49522dc5ecbf9a650ca76542fac09950c0aa6ba9591a55bd3316f0b719537597193306bd8c196f50c66cbd9a6aea8e2da27c286be96d2cc50ca11651815f4b6b821b33025a4b32f604f8b6962d99661895f5530a10e62dc49b06c38b489f17d09f1b6b6b0ea194e13215ac3823ac3bcac48c4b5e35eb08be8c1969654b6a8630e5bc61d6d2f632ac28e0acad8986192306658448b29a62c6658c38255af30a4c992f284c8c199634c9b0a1165324c706930e668c485ea86312508c33755d0669a52ca0d9475c52ba428d08b16c41ca598851365b4d92dc214bf18631c474729624c8594e50be996788348ad9866695a1e26946549d2ba395895e55f)
(br 122
(k 9 15 0x5d8d1b0e1861472acb530ca994717d2a6c795f15f2fab297a69830cd92dc27c5b82b4d330cc70bd16e17a264a915a6d81a5b116d2b4cd15904cb02b596b6ccc3ad65bcc3b0657d892d218157c6256b2d2ca82d6d98d2b0ec486cd891b6f686993215e5ec6985ac9b57c5acc39692dcd55f409b09b30d891a61896cc355872dd6b0d35643c4548d3366a9aea32a15f34c2f4db0db1866eb120af34c990b7956564375475d418e30c9b0ff2ec55830c5d92a61cb71472fe57cd33555d05d9b6364668c718618730cb196e1561bc6d8b719523ac795909b51c30d5334c36c604d30b5614beabe47b5e17d2c4f115e4d826c9f2ec274b70a9159186b68b73442045b98e0b12dc5499a16e57c578c317637885195624a96fc0feaf8afab661cb709f1632dd93474594cd0b70c396e54ccb0a531c26cc35b4d90d92be23a2da6c8c707d30ca915a152668b195f2dcdb11d0b691d11a549a23262dc2be5ba3a5f4ae93216e4e830c5b9325a82ed5f16e1325788d354668ac9530c357ca38bf94708163cab0cd36c264b72b4d35e406d30ca911a2be6a826cd52ec57c4fc9b2ca638156548b691a688b732c16b2dc32a5b88d204d533423a5b49313e15316d5ad8730c1fc334b6b0e5b9b21335fc5d45590f2bea985e8478d98de55a8e0e65b9a616d3642c66c96e0a517a3f88d2ec3443788734c344354a7334619b6598598365590d51b23755f16f19aa998617d0ae9aa12a2dcdd57c1b24dab261976049ada16abc8c3afa1ba5babe2beac8af86188763d5315d0d5156be97551cd31870baac6688b1aba1765bc374c3abe27cc336d43)
(k 9 16 0x3554715d33c2ac5bad617a354d102bac48bd9aa5e85ecc1aba468cdada6789f0aea8633669a8e78867834cab0b533c52aa61661332acd35ac15d57cb685395d2d6bd99e15633cd30679a6a98b68cf27d591652f22cace8ceb2a16e22c5e4a7614294871b633d531535ac14e6798716eaf868843ad6cd85ec589875acbcacab69ca0cdafa6b56b09f1caac85ad6d54d8105896e34e5aca98b52ca574cf1b6b199a28e54c2f65bd470d509b1aab5b1e5b85a85b9aa678a98306579532ac2bc5f926b59ba0870c717a3241f5895ac2f55d2a429cb596e6da3a2ea2f46244d85e97eb685ecb315d2d65f4a98b597d5ecaf9366a8234af9522fc176af96608d564bc8bf1532cd6d3440a733430a4eaba2843557d57c60caf85397554c9b0a39a254ca91531535e4afada658af88d0cd15914e46af2019a46af6c2845afa116b6966b584a8bd0a55b4469a216d2bec18afac635e59aba678518b297e06aafa5f8679660bb5ac61d531596745ac63afac482ed955949b13f2de5945657d30e19b2342b2c29aa32a66d7d17d2c45bcce97d62414e598c3ac6b2ad65b80b129d653342f6ca8538d12c4a98caaf22a6c39651876257d57c2cc6246ccd130eaf8599871892be5cc559872c46859b5ac0bf4ccb5a3ea988f85d8b35ad650ad14e0892f49b05397a5b8458ad234224cd05399a588a98b115a68b3a2be2f6cd9890ad5641cd530a5962b2af2b69ca7f81b233a6795211ac4867867952b18478d50d93fc33ab197b33c9b18332e5e56d19734c17b26de52c230e26c2d5615b42f25749b58c2c234d6d2c55f01aa4db0ec48c3abe6545bc5bd7d133356c78c4af260c6c4bcabe0cf136ceb2eb68afac6a9830abd91a16f674bcada3caaf8c79832bea185ad5730667c5b4bc97b63cad8ad8aeb06af936ac9e236cc3)))
(br 172
(br 153
(k 8 14 0x9f4dcf50af0ae98e26e5d9ea62861af60c130c12e4f976a18345472dc2142dcc71fe30c5d8c484e975314a1b3a0c3674d297b3341862dd9b2e6b69b217d0af62c59cba97b30c316a392631e558619a70ab5ed772d631ea99ea698628c915327c5d93e55c25cc509f344bd96d15750c6c9860ff3145ec2f46c98a5b4c32fc6243456d32c2a60b91fc4797b5dc23d8f27e5582b4cd2faa3837ac791e619a67884985b46399a5582f4ab09f98d21ccd1266986693f2de5b8b686c973624bd9fe7286bd432de3fc2dcb6943186c18479431a527c0894dd8f2dd77010a5bb3627da50c55dc63c324af2eea18bb9a6a3832d8f18f2da4d8ba96d3142fcd354ceb)
(br 161
(k 8 14 0x11f1753466c825c5b4cd47c3346cb062c632aba8d19a763469d7717560cbb3d4758c68c7b067885791f06a97217a2ae57ccd1867c8ab9ee2e675b2a5385d9ee34d7d0609562dd9d1a92e436ccd0f71776342eec699e5787887887aacec698618d34c634bb474684156bea8e54cbb91e2bcc18c79833c4c31ca16e7b814b60d9f23c6351f36c30c3c4af156394cf68c2142cc67cdb19e7b84b9a615f3d4b19762ea1b2c69861473dcaf19d33472b2a688af97716d0c5a3ad28afb2a72d8b32a6741a6678e567c34cdeb1ebeaae64c5f4af99558c336b68cf32abd8bb8654f557cce98f6341a23366199363c66c8f98f51c34cb9aae31a1863ac9f57d755e42ec6bcdb05eabe1562bc5b9aa2ec6685b8af34409534d5f060abe688bab0661862c3358347ca385dabe6d9ea18651c172498c1986af8a395e7886d99d2e635e3d5473ac1472bd1f0af3dc3c59d33d5d)
(br 155
(k 8 13 0x1e229ccf05dad60b189f33cbd192789861862ec2bc5d95d33c7b9aa3ac2de539b6668669862de6a861ad65bc639b216f30cdb1a27a85cda70b9594399ca0cd5bc538b996f2eebc9d60c33543d4db5740c35bcd915e14236c6bc6059d2de6c9ea15d2f4648bc9b275b125b8bc96b19a0cf2c6bc858c36d816f56b614334a58b0b02b28668c998167595063ccf5e458d950cd1e2b585f8cf30d8d0c32c25d4c317e27cd90ab0cf674609b61b207360c5997336cf70ad96f30c5dd8d2ba15e2b6618cd33cf118f0db5e42ded1aee65436d5d3ada507b9b630c31a618f70731eeb59b20bb93e5bc5798631c6d9ea2b62fcb78af15b27c12a5799e7885398f2ba5dceb624c51730f560c6347a91d19a5f4d117d2b6614604ca98f634c305fc71d8b635e90d498f634c099518d5d5d318d69d6b16f0ad23a2ea6c8e28a1335810cd2faab8be85d5a73ad735e40f162cbc9865cc5cceb5755f)
(k 9 15 0x8eb0618e3c431a399b6628558ce9b65dcd30698699b67a8e50db68d7d0ff1b633d6d0bb98a34caf8624679363946881827a9321b6689a6be83fc36c234cb3d5891a630258c32ccf9a6af866ccf19b32ca98af9b60cb57cd36ccbbb1a17f1535bccb06c99636d1f0cb55c6749f19d6f56d0c98c51a6bbacabc834c18931cff15e629aa0b31a66a98357c2ee18954d7f34cab099312132b68bf8d5132698c4abe6d8674ff0ce97a3242ecd526c2bcd30cb1a619a3065e95717267ada31a1aa625a91716855f3c55d0b718a306af8be9a66745d433acdb02196a58d9872b4616e33d9316f31660ca711d265a506c8eb474beabe2ea354758728cf2b460c1f2355d914ad29c31cd66ccd5ec2ae3057d2f66044742cabb866af664c3928eb16d294b0ad0f53057d29cd35e4694674d30f51ca57c67cc597715e69afa16e674bc8ceafaba9a20870bbace5e8b38379a25d44c8febf95619d3544c95e2ee2bcb734c31455c2cd7b33c2cd5f1a52f6336c58bdaee699e22ee1a6d28b72be6d86d8bd9aa16e5ecd13dc57ce18d30d318a57d811815946959d3ad5d51c43c5fcc197b70c698668c5b1a2aeb6abe2f6346ba857cbd9fe3946ccaf9b6c68c1ada6886246d97635e2da1ccdb60c60c930e52be2ecb30b92fc69c3267a926181394b30e53262cd6531c3c42e4594cd15e3722b6d98b395e7a96e16733ab28f115e558604b90b959466814ec596d2fe3664cb1a31cf536cd35ad3f))))
(br 176
(k 8 13 0x18a31a306be987634c2996af9fe18757d650689a354c60d87066b0eb2ada47433c7f8eb0ff1792ba75b261fe4742f22fcc53adb30c0865b067f8c18c0853b06bc9d6af829c5a95d334274ae8c98cd16e539d669a8e0ceaa6b685dcae8b51a2314cd2bea38c355c17329cdb0db0e55cd5f15f365953125c4365653fc18b6cd5f1b31b351c6cc6d8d30c55cd5f29ceb05b483364638b69b60f90f95956d3356b4fc33c3125ecf74742caca8d98d2b26a39d630cb1a6e15f2de6c86c461d9157cf11ba31e1b630d5f1530b7abe619f20c32f2ab96f0bcafa2dd875dccd04fafa356b682f5956349f3655f28e5386caf209f2f55d0644d957cc30b90ceaba3146c8d3654bc95e759630ab94e2be5ccc786495e758758cf09330cdd47543)
(br 178
(k 9 15 0x1fe15d58d5f3d413663aee6a8cf09916d18762d5f16d5e41b2538cd2ba14e2645c8cd5e4c536c1b336cc58be8be926316316bc9b6af8a99567a8af17917936d7719e698624312b696a7f8c08304c49fe19d3fcc4936b6af21a65c9ca2d632e34c65cca97e64c698cd8d3604afaf20a736c69ad66ca3a08f94e699ca0bc99e5995f3fc2cc32a2be33579364cb0cd2be16e57cd936c2d25b8ab0b519aca8608d557433a2acaf5ac16abf84db0223a335b3056b02578568ab99a52c5fd5d18f64d7709919aca8498439753546db16bc9a67a82be6c85f98ad985fb262d216ec0975326698c099a0a721417a314bc94eba864d696746cc5e93214e66b2a326326675692f21795fc62d5f34d5d3ad470c50bc8db474b19b20d9302334c530c33c55cdb2c67b86183142bd6b2be6194b28e6c86c98e0abb1e6297f0c757cdb3d429c57d633945eceb4dc0db34cf5024d83312af9d61b618e7f834d850b35b55f07f8314d93ac5ccd319aaf87a8db1d6a3b2a538654d90b719551cd32d424c32a6042bc56db32dcf52da698e50729767f8db5ad3f)
(k 9 16 0x17a684b1abe2fa4b89b5e4b4afa6a8dd17d12a1aa2d461926698ca96317162c126698bb30cdb0d51764f8654dd0bb36c5a85b4c334cb716f1865f5533d41b64f86d8bd0b32e664ade0b71fc0f65b86e98634e624db3d43249f1ab2846357357ceb15f054cbd15e649d60498b757cf534c1795bcc49ea6d8cf4742be2da2fe2fec499e2c60c517a2d49333c302b1976af9fe788db0d3153065abe316699aa49854cd32ac5f45b41fd6354c62c61d6357c1526258b5c41976f4d38d4b12bfaee6d8af86295f1892be5d9aa0992a457cc50af976c49b67f9eaa583742fa5e4f534c65cbf869992758cb8bbaf26286a8354c318e7a8bf9d62fe1575f48f9ea69b121fe1fecd96b5b5534cc1ee8e8316312ca9ea604c35ac759774dc5ec2bc32c1327b9aaca98b08703f9568e8af31619515eb497f1bc8f8af2e4166c5af26a85796e698a18655692f22642e58b34c27c699526d9ea1e22ea47416e8e93269b020b31b634a0608fed4afe0d56a4af17f5a4204548b55e416e8faf6699eabb81a66a82acce8c5a866d8a997715e14e6a9a6d49ea3243d43c5770b936d793340a918a658558cb855aee5485191f0a36057b33cf1054b2e6d82f2598cb3c55f3fc70c54d972ea61410ac8862ad23222d25fd972f51d1c962c5a57706f11d1fe5fc5dcaf65da91771750378c62bca9069aee5b8b89b619a4fb5209f2ee60ad22ee4c85dc99177305793d413e54d952ee1f432a3366e8c634a65d7717f35a2f6378a1aa63362fea9b2e2a6bb992d48ca97b0ca8c53fd971ad32ebbad25e59d0990af32426c324a99ba1fe2bd7765c13ee1abe33664c699835ed813ad47))))))
(br 142
(br 160
(br 108
(br 180
(k 8 14 0x15b1f4a92de62c674cb865aea534cf1861472d44e8274b70b72f48515b28eadafea395f3069f86589f6942be2eea39792b65ba2615f2dcad89f3064795228e36c598af0b724c2dc9f09f2f5930c28ba16e42ade758ba8b5a9a5b45b82a5472d6152b1b4a0db65c5dccbaea2eab68c2b120931365b9aac98c18b6a8e33abb867b2ea58c4ade7b8578b518528e5985c98557c8b98f0d551cb58ead28599471b6b784283eb3a534a90499662d651c732de17e42861832d9d2145ad4d2a48b15b185166b794916f5c41f4534b90ca274a92dc2fc6d81b6c791e2fc9315e19d2a4cf18f28e10a6d93e30e2b6c796f28e5dcb714713e15e2cc932d632e5aca396f2ee5b9aac99c20cf6f4618ce9122b66742343fcb598f2a58509f275891bf0a91864f84489f22d5f0b90b96f417c618cf2a4d304e87318627dd3314e9)
(k 9 16 0x65cd798f6759358cb78afa960c1b3ab18b8abe5bd892b210a64c2d4c9b3abc852d5f0d5312b7b0a0db5ac2e663dcd067ae2ce8c4b6a2e25cd7917117eb6ac62da56db71732dd635e5891fe36cc7ac6cb8c3a861fe5e4b1ada2c6b587087fa8631eb697354c17ab6ab20b73ac5acd31732cc22c758b71a62cd8f57d6f0b78c4867a86b18618c299d2e64589f57ce92ec18a65857cc71662be659c21c2534cf08d185274629b631257c50c69ae270457d853a419ebb8629b67ba96c68699871795245dc67c42a92b88a1ada1a6ac8bb8708af9d2619930619d269ab60adb1233ab69792a456c8515f60c17e315895bc5fcaf9830851261265b4a9326c78c78c7b2e2daaf9770cf5e4354c4ade5b8b798312631e5bcb75ac2dc5c44294233a2daa69526d9c22de5ac64c1bca116e6d82dc5991e2bc5fb1e0bf63c931d31716bc35579085674624bc952679ee2e269c30c5e45dd9d17254b121fe2bc67a8606790a2ec224a92855f0bd2f2629d2b18af85bd852e27f8524ad99d6245dcb1ae213627d8533c58cbf96d16d2dea39c20b95b41c2b1ae21c2b79b617f51c5dcb199e5bcf752da506394216e32c5085b926548a198615f31c548b716330c13650996528224ce97958c32e5e4b995252c5e5596242fc4f85088b0a11164d99e14227cbb186af86189f15e2cc57cbb14b0a1322af99ea18548930d5274d33a42dc5bc186b7abe3986585babe54c5e4b699d6b4ea8ceb325c42e25b97a4284f8bd16e2dab1b260b7306b19790d2b3a16e6eabe2dec283f9535b45e4c59852daa6952758ac8c7ac60db2f22dd9729a54c2dd6b2a42a4b78b70b75ad890ce95216617a2a59d64c58cb70a95e56d3dd75))
(k 9 15 0xb19366a858c36d6d1a6dc83ad632bec48d10b1875abece9890eb17ac5875a8633a509ba1d62be63c5ac5d8eb674bd0bcac65786d8cf5cce92a432c17a6285e9721750bab2ece8fa15e629ba7b8d30bf18b18d3f2dcbd374932922bc5e9a61832f4af98e30c24cc505b8bd18ccb3ac19d34cbc90a2cc28e598ce91e29abc95e16d23c6954d16b09523c30c7d6740ca5faf2067b266984296e5682b5992cd49051c7d3068999703eb3a2b57932ce1197057cbb6748913e024a8ece9632bc2ec384af0af97634c9363c67458cbb2ea6146a463d9d30a2bcbc9a6b98cb8ca9a60c3b3acbb7a3267b47b59d38414b2dedeb2e0c3194e16141cc6fdbd1c2d2a9274858cb716d18a5cc5cc63c952e41792b4cf1660d65f9520fa674568ce92a04f8fa23d9d1242b57916612a32a694ad04a97e33c8f1862dcb595ace83e8638ba59952a49c223d9d63cc1b4a2b451c5bb265bcb98c514918a5789f97a32ceb2d42cc23cc59b61a6166b9851c5b96616e5cc2a58f5e4cb09534a1612cc56b0a65464c2b4a95e5493841f4569852f26a813eaf849849b0a708709b61366a8af976a483f8bf0c29c265430a3ab7aa49a60e131c51c5aca39c26995e09f31cbd3a41932de5bae632c3dcbd3149d5a43ac548db1690eb2a436cc738419e749770a151c3a4314508449d2549b61527b85dceb0eb36cb72f43ac748e12bc2a417269829ad896b6a4a90b35a4e10b497a2a42a4cb187152629d606d95257cbb18a34ce90715a92d25ace10e13ac3acc52d57308706db0651c60d5f3ac678d30b735426c5b4eb2d4688c19890549d62fe1b6c198e18e344b50cb98331c9530ad78b986d9975fc386bfa8e2c2b79660b728e5a8eb50c2d62a45ab12509c209b31c2beb49aa0ab31c578d338418328cb49761363acc30b4b26698bf8bfb0a306b18c49a15acc72a4e95255d))
(br 164
(br 174
(br 116
(k 8 12 0x31cbd8428bb15e1322d64db26648af8c70c35eca109360d1726c58d5f31c0b1a2e639c25985acc717a6d8af97e2865d88b86d91728e34a68d6f5f4af9a64e8578b30c730a2d6c49a12842ac31caf0c730c26cbb0acb26699aa4885d83fc4c89f614c70d32fc1951bcaf98e33c4c90a1a64686d8b18b1b0a638af94727c2d63fcc75ecbd0db17a176678619a630258c64d6b32a624624a12be1c227d7d31c7d07f8992ec24c579860de1746f4931326382ccd318322e57cb595b31ce1254a9)
(k 9 15 0x5ed93306142b584384394216b21cc4992354db0d53341422849f2be618ab31c2be58c284d531cb70a12cc306186b594251caf0268af8faaf8af2fe508285af25430c8f16b1565998e1472bc558c316e1664c9a64e8c185988f51c2cd6b11709551c27451c956142f2a38a38fa42847ad630a24d8918116930ed4a9a6981f44fd89142c1845d8326430cc196357c3062c66d8fa2554d1a93060fad095b5acc72a428628e2dd795b42f2b69a2197326624cdada5981264d9a6c196b2262beb198e2266784f9861521fc2a4ab2cc7d17907d624a11af0992cc624a11891c4654850911836642cd69584952d42862d659ac216b2846bc2ac61966a682754d18ebc845ac2c299a7085b85349114d2a4c715f32c618b782f49d1790952dca957c5bcab05985ba9a708b49921325ea8e1792865498669811e2cd6b186332648b762417944cb71865f411e388850852dc23c995ac2fe5e5b151cd32d42c63125344288f34c214bb08f2f2214c498e5482aec3b125e8638bd1524e9b617650c31cc49432dc31caf09b14e6982cc1e4c70bb245af1a116616670ad217b34d432f24e9aa7a811e32d5f2dc196af8244b71961226d9662bea184c8afb125086d84c8adb1250b065e8bd8d328666c7f84db062d216e2851504c96ac385a8c396e2cc5090aaf87f85babe34ca184985aabe2867f93614250c9527412616a4a98757c1c44cafa0fa30c34824d8757cad81bcdb255830a1afa30ec48a188f60caf9fe32a66c1bd8351ca93245bc428698d597e15265813a5996e638658b324c31cc357c16a638bf15b12a61818eaf98627ca1054885284db60c2bc598549962fc2fcb52c2a39c21fe14eaf8c39791796154d1c96c42cd61334eb))
(br 108
(br 180
(k 8 15 0xa92e21361365c4b7176b58c31ad1976558708b82dc8529ca904d96e2bc53ac630c6485390a1c2b5840a9a548fa136204bd16b1c26ab3a17135e30cc38e22da0ff45daf214604c3845ca93d54d0538fa0eb2a48517ace91e10a66c5382ddcf0c366c60d6d19b19b63d9d23c6596f29c4789f1762a4a58b88e207594ece90a12627c618b726c6a8fa5a81c4811921a11c4a929a1022a42a433c9b0712fce11f214633e4f89b09b2d4c92141365a9aa1ea0f5765a50bf0f5695c50716140c195f6fcc9b66d28c9b2a6a94d275791731f20db1ee16e638fab58af96b22c3d4b68b5b3a5a86147307f1527a85495e1aa708548af6751707106ccc97148529a16a6a86948508b16e6a94d2740de5a87c90a3559d5e431c4d98629a0eb2159d1172041743e8812d46aae25982a4bb15f0af34c5e8b345c13eaf8a922c2d65498622e33c4f8bd07d0a92f4c35c4e9)
(br 210
(br 195
(k 8 14 0x306cf81af624a6926abb662feb1a2e1761cf3668996e60c29c9f0759421c2ce85fc70b66bc8e924c27c69a86af824cc709334c24c638d32265bad619660c60cbf0d998eaf8ab95b2fe33a1366e8c757c33a53ade3e8b8ae25ecb7b1e5945bd830f90b737424cc757c2741dce12fe2356b28458c63cb595f1bc3d4c71570bb58c6755b09f2c6c1936312b791e18331ed18dd2dea185bd8f18317163caf926142b58a53a4c30a91796256368ca58bd1c4428284b1986748d55c417ad88d55b4146b794b5941a2b1a9a11e2fc33e4797f2de29c5fbca15274ad66d8bd96b2ca2f65ad850dd62432eb185baded78594a170424c26c5eca130c5bca32261465fd6367418eaf9655e452cb59652b658c8f05188b09b2858909b186bd95f3a4ff)
(br 173
(k 8 10 0x3eb0231218eb5870abe5bc5fad6618d9867ac616e7f831d5f2de61a2e508af96f0b79862de5fd815ac312ab96f1712c65bd8f68c2c65b8930b79867c84995219e1866584798110a5f9c28bb3a312312bf87858957c73d6f1573022bec493219ebd90a5bc2fd810bdb66654c0932e2830c7c8b58b72d44916b2be6ac34ccf2fe42b3a15726c384b194264c30d7b2de6aaf231e17932ac496b2a452cb7abe2be1fe604a92fc152619a63460d530d795ece9)
(br 63
(k 8 14 0x14705b94e594b18a18e955d9516f2c63626255f1895c46054d1632f62bea5a862be5bc6391e2b257ca394d2cc57c6e9a31fece9a218952c5bd930b99a35bd811812e65bd5f2fe0bf68ca18398e11d2698748a15cd5705b9462fc5bcbb1a11595bc5bd6533cca8b89a729a655972feb1a2e19f30231d5f063abeab875ade2de2f6af8acb025b867b666797b44d5f2862be5ed7315f5fc5656f15f0db51c67aaedf831cbfabe33c31cff58c1242747106f2be4c8a393619d57cbd96f19d58c853e45bcb1b26bc8d78ab9bf2fc3028b8c0a8ecf870abe1a62c66dafe063abe5baf61c215e384d35bc36ce90db3fd6b)
(k 9 16 0xac91ab79570b7b46b1828e63d65306d196a3122142b2668e92340cf58ccfabe60cb55e42cc4682ed6511e5e84694e0f95b423d892d43a4a545c6043e56d08d2feb186e8495bcd107bbd22dc3dd590db11a7c8bf87c91a2dd890c496a6982d49b16670ad62b257c654bf99f1c2c0ad616e2cd736bc5ace92861896542beab99e2aebfaf264c5e47b97f1171a267833cbf2be5d833d7922e2f2ca8e960d631172be2c65b4afb065954b0b70d114e678625793fc74af62be11e26d650b70b72d42fc8d1fe36d6b0b30e92bc32c5f8e928c534a90e929447a2e2f6324ac8f908d14a2258929c62428ca69893e4d16743d0a389b99e3fd7b19f5ac63c9bac61bf5acb68564cf5cd5707957b13758cabaf2bf8cf8ff52c2cabd85798f1fe67d6b0cb99b5b4c49792b2ab86987f98359434cbfad611aacade1b333c5fdc358c2c65951752d9d17f061ad63fcacaf60dfaf26556b0a199d63d6d1795fd5718f22e33cbf8ff58c66c50d832d65656f724530c7af60ff5ec1febdafeb59431ab04d99d79c3a4dd5ec30c3a47faf614e605b331ce78bcb3eaf86fc9318e37e5645285d8d5926c799b30c63c63cbc9736cc30c52b3667823c378c730c689b60af0de57c539860a130cc70c334c5f8cf8bf36d6b0cfb46126d99430f934c36c57ca512661a2eab8c196b0bf45c7f99731e57c61431c57b2e1b130c8bb063ddd70afb6669c60cc795f30c2bebc96a16a30da308d3442345a8674bf38463d731aa8b99e3623a4684d535e5e59558c55c5cc33cd3ac6312aba2e1a2bf8ff11757d4b1a32fe33c4687fa960e116a234a114619e4784488f3459d14b7b41fed88d89b61fe8b8f2b1e3cabc86e9af396b5b1219e1520de374a530c30cbd3a42847486d85f9fe4085b9171fef690a1b621429c8b16b224d55bd71))))
(br 138
(k 7 12 0x13e15e26c46826d792a4cf0af93e4c8a18a917130e5ac5655f26c11e30a50b4630e4d91a61830ccf15f2cc5d94a09f16614a53abe51c35639eca84db0eaf9632de5b8a185b963625a31a650d8f0a960caf9867585a8b896e34661ada063ad6312619d22dc2d6548a734c595432da6d8a1861cb729c748c90e924c6785094330cdd)
(k 9 16 0xb58c98cd5e4ac9890b71c29b8b296f2c65ac54cb5b5e5a845cbc8d13345d87596aaf8235852fe62468a96189132b28c49b15b42cd8505b9ee3843dcb50e10b5625171a2ce8ce9d22ca57c675bf0d5334b78cab26bc87a296594286b9ada19abc8d31857249b8a589b91a0c35aca916329615eb59c234d9d13f32652cab96f66c530a719533a6883e88d2a45b465445d65754991172d63a4a518930a5946d03448d14adeaf23122a67a8a39ee5a85bc655bf16f2dd792da2f25ed652147f0af9d231260c6256f674ca84286fca596a64c5eccd176ce8991d2b28b79655b4674af96d2cabcb0e05eae2d88325b15e415f1bc63aa60a92bea99ab74c715af2642e2264a91a62feaf9d21c51730e1192afaf22d6d783e83e55f3d4b89664282743eb9ed886bd5f2d656d8906bdd51f418eaf9af2746e839aecaf24284e8852cc9918715b0478bacb9525ec64cd308513a6fc4fabe74b2a0afa2ee783755f065a2eb986eb0e18956c352d58cf57ccb9a31872d633d7373438432ea993ac29421ad3d4de80772849d57c518cf73428452865d5315326c5193ac2af219e2f23f9710b8af6624a30a361cd5b5ea68c198711728e5acb304c9f261c42af2b684985b9423240c730c1ccb7296709422a8c91f42dc1832e2d0baa0aa708c91f4a90f71d25e85b95f2f62a4a506494216e26ca50a114a1d2548ea2f5bd08b030c8f09f1c2458ba5085093615226ca50b71e429a5acb70f957c186b59c24899a2be5ec4d8d31c215f2a42fce12da2c63fcb707334d1708b9c25659908b82fd1716f2dca1384bd96d68c2a428e59ad6ca8b68e13060e158c7fa2ec39049995e413e0b357cb596e26ded3322e2548d329c8567581))))
(br 180
(br 90
(k 8 14 0x558b72da166ca811e4986f32461823cc92acad0b7152bc8d78e20832c65b9aa13f2d62a4d319233a5e4c718605b8fa5e4d304f8fa6181f51333cad15f16109f6747d2542b4388b582a56b6746b2fc0715e51327e18eb5855887186398cba9659812626cc719534c5f90a2f2b68598de5bb46654c385baf269868d8f2fa2b6bc99e0922a4bf07330cad05898628e2d6c795f030c7d2b57d71434c2cca9054b1e678c32359d14b0c7b3ab7ac2479c21522f416e0de5988f14716e4db2e28ebd8655af0ad18726d9d17d16ebc8b357cc917118613f6745997a047aa6c78beabe10ea3992698ce8bc95a09b27c9f8fa0fa4a8618c18e6478bc82dc8523cbf0c30e65bcb3384eb)
(k 9 14 0x16b2dc7586e99205e4c7993594d32b430cc916b117049986af8d8ad6b296218e1865d93e18e5ad7b3a43ac698b59631d65b97a07d2f2324cb04a8d28fa648bd30c0a70855e4619ea6486197a69829cf70851a9534569ea6d8c386498754c0fa7bad645c19616e3dd6b1f5af3741b66386745890a534569a61810cf1f59d0855e42bcb317902147d6042548f67425424c4d90ab598e8b8b582b4bf07d15a65af2458a682ab3a34a1b57914d15a59986708638db176af98f2d612a49b6665caf8e16146fd951850fa2e256b4a2f65e98615e2541a6618cf18e1865d8af1f4bcafa2acde89f28c5996b384c717d36c5e87097e30c2bc34aea857b2628e65c2fd6b302ce81f5a55f4e114730265c5bd6b6f4d345c3ac618b5976459d25481567b9aa32c2dcdb0eb0b59aa7a9a603f9a6b581564dad66386984598e45c8f1a51c10e6478a92de619c20ad3246d8588bd9ee6a86488b85b95a698c3054abe15230c9f15e6580fad290a534c704298e15a69856cad29a6191e70af216119622e2dd6b18e30ce10eb2f431cd52cc136638bf176166708648af0e131c15e1b663ad6d28bd8639c2ca8bb1f421c58826ce11a6638bd0a907334c31ce12cc5f41f2b58c7afa6995e1a66d82c4d32fd173a49d))
(k 9 16 0x2dc6d8bd8be9652f6a19ba0ab0ab50cad0ab1aabc85e58715642858d9530ab08c18c3aca2f658458ad622ec285a8cb16b14355c895f42b42c4850c72a446af2ce9c20db61c438a194a2c42dc306af8b7674b516133a61cc30df9d961cd88428c917f2c458ca3675793ac34c538698a10a15ecdd0549b67b85f8c71662d657c2146154d33c63af22d6a695b08b11ec39422cc26c50826da32b5790ad12219236cb5942ce859ac26186e9950dd0c318e0d2519422c42c431c5f94242b3a8b8638638d615a18e489660ad6748f344e115919551c6555f0e154c5ec6555f1a62be61cb71572b21fe2dc6755957d7929c60cb78638e165c56cb71a61fe60d7b0b333a3745e8c757c3856130ceb604cd0479430b75ec2dd630cd605950538ce96e366a184c85399a4fabe16e50cdb61c19732469aa60c0b82654b70c7302508534a51922dccd57c6daf23125c460d6f15334c13e60ca95ecb6869abe2de2dec195f50c18756c19a3b9ab5bd8f0c7126af96e6186985d91615726c5498e1562ec5f8499a636d8714304dabe63823cc72a42ded387316f594c3858b0269a2e16631c31cab0ad36c31ca90c72bc5dad6142067aae54b121361663245498731d5f11a2c630eb7a8616f15224c7534c31e57ca119ebd9867482dcb530e14eb581362a59d16e31ec38fa16e509ba16e335790cf1632dcd53dd15))))
(br 166
(br 108
(br 188
(k 8 13 0x57c63cb59c26687c8234f934caf97615f22e5ac234c31fe344cd5ec5b4b69ee3ebfa3e43e4f515315327461c4594ac29522ae63cdc88535a1527cb9230e16e26c67af650c26c63abe6687c87c9522dca18d31875b4344214f957cbb5d454caf8b59531af0c361d710bf5ccaf8b899e708d1075b1e136678698d698635a758d157d7b0a95d51504598a2ec5c89d0c53e408f1f4e10ba8fa214628ab93a10a2746291ee48ce97b5ac30c59cc78b3b2e5cc6319757c54c7c96723c63d6b76c314bb2a56909b142334628a51320a1314284708da1c24cba206d1f4284c51c24e812457cf52141a4c51692a64e8cd2a427413adf8d4875b7eaf82755f384142afb2e1921867099aa985299ec284287d18d3141662fc4d0b30a12dc7d15b3565a4c28c295f54cc30348590a2b48afaa66293a16d28caf8cf049b0e57d53744f90628c69ea4c8a534581)
(br 104
(k 7 10 0x52c52ca1aea4545eda514b1430469125b99a7c830d7b296126234a90a317223429429cdb52c28ca93d4176488d594b1764c83994b06d8e62dda5234f962411a5d4bb99a3065d8c48d2b06a59bd0529ea57d8b3167a91e50cb387ab2246852c8d3158d5646bc528d7b9a644b68548e685badad58b6946c58a98dd0b72946687d674634634f931581)
(k 9 20 0x1f263c63d7155cc19432a606f17ec7ac62aeb48b698533aaf833d6326e54cbd819eb196926ec79535c433a63c4dcc56055b19d35e614ba96d19f624c082ed893025c4f916d5a4a9867b36abb4617360c314931830b498a33ac4ae61f26996d36c5b81f2c596e60d5f07f98a0936055f54c3ac6da8611e15f294b69972a423c4883e88d2a4bb16722ad687cba660c7f98f56cc286298b59462d6d0a355cb186a457d8556c57d9754d8106d0a113a7c84e9af615910b6952152b38b396d3221524e9f2b48c59671672a64f8508cd1525f82a5630a959cff047b1ea1ae261862d8115327c14ac08549922ce2b65b58118917e54b1e61863d770a90f96055f2dc2a42a46ad852a6c098d3fc0dac089d10a2ecc6b224cb0e14a0b718ac0b5a5a430c28652926b88811752d254c294930b9996c09520b96345d428585624284a5ae22e2548ce8628a335235657d9d1ed5b430d532a42a46d1d118ac28cb96d0509465bae2c08488b699d2a4b8ad27a8c48324c7b12ab8cbaf60cf6256318913a1972a5b51b15b46c5a95d418ac48b896ec68bab222f634aad8bb05b99ec6ab20ad866b0a57cc8ba619ec5ba2356d7868cd4ba665c5ed9115730ec58c5ada30ed7bda0d5b9a618518afaa6c293a18a0fae88a167581047b2e21465c9108f23430c9d5a4f945c6a4604c79872f6ce96d03e8a99ea3682759132e314cead2d682bec6857d9118a5b4d7b023b8ce9a5234a982ecc532218a4e8a95a4f911715b2dc61d811a5302c88af9a52ea5cb0a0c32341266e89b17e30ca90cb96e30c6694e0772a4b496616e18130ce11d711ad28c8af650854cff0af3dca50bb18f6942ced2b1a334b95c56b)))
(br 102
(k 8 13 0x9130cf90c555c16e34ca721427ccb142045ae65b9aa316382c08e099d17b5c4186c78db2d6c69910c0af628d613e430254b5214245c619926e85b8af867851a8ec08b9aaebc9870c6af22a42d62aec6af2324a10a932c63caf9571531b44e9920c915ca919e508cb604579860618f214254af22ae64aba1962a432c4f8a395ebc9a27085b85b8e09750b76055f0a51fea985f813e3c94a5655f16e17b2be509fe53af215927c5b8d09712a464aba1c20308a728462b02548bd8af99657438454ca918a32d8107959461cafaaebc818aad94255d5904b93e3fc7730ceb)
(br 174
(k 9 17 0xb9857857ae62fcd51521aa2a4cf1470c911a6785092a1965b8c517e30c2d25c9893525c9791f4508ab8a13146a45958925438a5ac9919219250b0227e1922c660c93196af8b595e15f30c5e55355c9d31c0c55a4c72440c59791f557057d79284352c592ac085098912a13ac0b0a63952057ae62dcabb5e15258c65d7333c24c578852fcf705c96e27e2fc1a92a58157c5ccaf96e4982a55f32c3242e44ab522442e42e4852dd6518b2f2ab85b8a3aee579a67084c8b71521526d8af85e4612d21a65ec5bb02428c502e6af9965b8bf1732bc508afaae1362dc62cc492a14262b024e8658a32d22aebc8bbae634614257d8515f1f44a85098ac09526485dc62cbf51c6a4a3854ad2142214604b49526487058117330ebc8e1ad25babe0c92741924ead22e6604a94fce13ac2dc5a45b98e3122e459c639792d22ee4f9522869f9b6027c9f8da13e5e47d31ca938417327eb49927582e5691470c0a8e9f8a393f2dca934c34c3fc69b12352172c48d48d35a434d792a40a9af26246a569324a93ad5f0c08d098b5a461c324709a165c34c70ae21d634d816a457c2be639c215e698db5e4a9214f5)
(k 9 17 0x30cb91ee14317965cbb16d31cc08648b96245e42dc8f0fa3522dcd1186699ea14333c658d317b5c4604c705fa2e3fc62d8161c2e2309535ac62462d81344dd0a19ba17954cc93ac18663863af20e15acf70b736c18a619d618134c618628539a630cdb15e2ecf905c90a32c08965d170c729c2ea0cfaf24994e39853af66984f8af9a6618699967a8b59ee1a61972dd8b0f916e2d6ce8c529c2ec8b18128e31c34a69b2e59c5da2e6e8674d48b9b4a6987a98e1575e418eaf9ea18e499670b32bcc30bf22ce10c533a0a99c2604cb1923157918b18a0bf54cafaf230eb398675952b486584f84f97960413ebcaf612ab28c0ab262431457c2857b2c615aba9692a40e62dd810c524c9530cc90628c7996bc863d870c0942af986179264bf15319655cafaae634ce9650991a2c085cad2bc83255361c192c08771530ad94231645abe499862d2186abad66385c861d8126460579063c93594c30cfb021a9604c492a32cd134c18eb58b496309355cc30b8967254c08c52f26895e7085c828c54b5218a7596724c428cb36c384c78759890eb16ebc8d526436ca718f15e3556b3dd15))))
(br 172
(br 161
(k 8 15 0x2ea0b333ca314a2dc5da2e29c14b2cccf14a19e674609a2d2868aea0a133c26d755e4619b22ea55c09b254cf2ae52c5599e14a5eb1a0a336c599b219e364c305cd1511552c52cd933caf1a68b85ecabb4a1b2ba98d5e424434d7316527e6082f65cccf19b2bcc118634c5daaeae9d21a618218d57cd30bb36d5d0b70d12cc4f8689761752f25b9a609b2ecc3364f50b896e183304b29572e6ae82bc698c5147304c1aba364991712ba53869b460d1aea57d8330ceb)
(k 9 15 0x1b62da1ea6995f634674b68c696d624ba8499a657cd919a0b30b33e4659655dccf96f1f262824ccb57c32c59862946274d336431c604ab98218e1dc4999e31c27caf304c50cf04d982c09a615e34cd9060b022cc6cabe74a2e1835fc3a455cc133c62c3d436c74b0a5cd77157302bf98a1575ccc58c6afe69831cc118130674abe2ae1a67aadaae87588b0d31d21571f2e2b4a302ce8698c793630adcaea6c82bc5a4bd95717d604d33a434cdb03057f2ae16ebd9a636cf517a699c92f4cb1d2324af8d3226d4afe7a869aae60834cc170c5ecbb95f60429ccd3ad5d06798218a57c678b715f2da5f9b231621c2ac49b02302578e18af07d10a2441f462926c08e9364d30c09a65b4db45c38a675a50369ea2ce604bbb4a14accb3a08f6956d364c119a2f2ba8bdaba68a8e18d2dc6d836d892f631aaf87fb466c97519a0d36340fa5b8c69b66c86a86a8635692dc638699a2608498638b310a274ba98d62c264af34cb736418e634d336cf504d98e36c364d30992cce95ac302c18638c518157ce9183334688d51570b58c13a56534c34c609573022dcc496d36c13e2dcb695f31c15f304b70b751cd30b719260ceb0d336cf55753f0f92d63547b8eb0c68eb5745bc3ad5d36c28c574eb18e668638c30d1186b78b296f31a64c344b78ceaf25ac2bcb7ac630da53e4382bc9d66c96e2ae3ac45c45d811a2608618c099d1cc6058d11752c674674c313e669b213a3ac7a8f7031c9345c6a8d10d136c759820db5ac634c0a2e2b62ecb7986344d96241b63a58d0db6045e4eb07599a4e85e45f9b615e8b84d856c732fc579860c76049f0db186b79b21821b67b84e9d23ad5d694c50c10ab9826782cd7918d08b5bc6047a86f1cc4d9861865d9b20b18b19ea49856cb730cd90e9574c717305b9b2bc9d605b9d65985bceb30ccd57d37))
(br 176
(k 9 14 0x62ada2da6e86295d0629826eb12182af809f57cc715d33c9b06d84e95f31d17181306ae98a7487495f1ba69865823cc745c31cd10d12fa22ec195e15715e594b92d433c36c678d31832bd17196b48c2b0216a668cd95318760d5d38404795e5a9855a4674674b5181654654c09a21812bd85454664bc8cc96a2f2c099a19a2d46983158115734caf09d19a65aba093374604c12bcb5a2a5d4e934c5e4c08d33ac31e62ceb2dc0bcb3a5a9855a58115e302b58d116a1a2aba2a067916c099a70b661690ae9ee628eb454314c1169182ce86986756919d55cae9c25a8ae87cb32c5ada18233c598cb0e909d2ae7088a8cd594658bd34c29c18abcad2758cc8ab8e1196b4866aea5aabea386186499a0b295717a33ccd5d4f91632de3325a824d79332199093254b52e4cf02cc5cc8b5e4cf18608b5e4618d12bccd0668b88c32d46daaeae9c2055ca75d46199a2d470c6888f18f2bc26c578c30af344cd026ccf55d5d384d30679c314a34caf0af19e60c5cd5d2ee57cbb06db1a095454cf0b3ae6316ababa2bac388a95d22c55c35a2ed8f634ae9861572ed65304e91870af0892f4c32f2186608ccaea18732460c60ca9982b98a9aaeae8618d310a1a6578579922f4b50af89f5e411e57d791922f226c9f55c2e6ccaca2f4cd3ad430cf1b336c08b893454cf2bc5a95d30236ce11810d116a334ae9c22963dc75b66a3815e2d463ccd2ba708dd0c10af176c79d2618c78cd8b562458d7b0930e130db30cd986186d9abe678b28ae8cd384db55d37)
(br 159
(k 8 12 0x36caf8c4b0663973026d8322628c5998ec08c18b72bc312b28b982dd8b604931472bc36ca3aae6986484d8b29813fcaf98e2fc50c1832a58b1bc306898c505eb065498e6d8594850af16b604ab2be326a39a674832444c2cd6b18116957c2d654ae2c596e352c098532e5fd6916916a498b496ea39a61222be5ac5a4b731c254af9710b751cd33540b735460c9d5a45a4c19520e22157136cf519b0e918234e5e8cd5c4336166d58e19713d444d812dc336699ab24cb9abe18e1922f4628c124c1bc2a49f037952638bf0cd29cdb60c5c4b28b28a70c92bd83183192c08c198d5ccff0c915b34cc198151ceb)
(br 155
(k 7 13 0x2ad7717f36c5947483a5735c4cf28e0d784ab125499e5fcc70c9334e10bda8e7b8bb9d613a19e548be98a0cf65c709b619e315472be74b0219a177604eb16a1ee3027595ebc8604b899e0cf5c57308f17d33cc31953021866bcc59a36256b065cc73a419a618c7384758b8ae6af830d8b5e557)
(br 161
(k 8 12 0xab8d88c597d55cc39c202accf2ec5f4d33a573173085356af9653ac2de648b757cd30d330c688429b62de57ceb1aa7a875845cd318632e62c34ce157c6d8eb55c2d42d455b2e0c508b3524a98233657c913a457ceb5946341d6618324634b7304d357c32430ceb60c31ab79b61827f9eac48748558609d22be75aca0ab30ee6ae6c8819e69ae60ff17a67857ccf5ccc10b996a708654e955c31acb96f2ae6d82be699521766d8618b91a6609ea0618db34c709521a65e8698ff3045e4cd3ad71)
(k 9 15 0xd30d35ec2844c8699753d4b50649ea75834cf506796a5595e152594bd8af9653accb0d08cd34ce195f18b5f557057ceb324bc85bb9e36c13a6c457c57932e79c218234c2fc608c997d34c9b3a43566998317932e32e32670afecd97d5dc0d7afe699ea0996c4265793840a3324d32f274b46c083626482ccc93045e86095f2dc214af34c7b85b4850c190a2f23e9922d43243245bcd31b6599823623246098a75815f34cc13d4d50c115e18255c5781f565324d30af992093254d30af315810304c93acbd3a42cc658b512a16a6485a98a16615e274c9064cd3594b918a2fce905485793a215812aee28254d31966a9c2b4833cc5033ccb0873123045e8fe31c625572a462455c9f18929cc536c0af275a917d1a9714a93557733c354cb19236c3557d17d2be60c60d73085605c55a46a42da244214a933c57ad2d082ccd50ab12a428e28af10ac0b325c457cbb8704e696d2a45fcaf93ac08605772bc11e69aae15733c3255f595893841fe5d82a589054b126483243255f5a4d50c53fcc70579aa6582ad89176688b48b4b522e61972ac1fcc9a8ebf95f32454c5fc931892ac5fcaf5f4d3038469ad2bf97109d1a63fd8917f17f1c4428bfaea30e479526d9ea1a60c15945d833d8b34d690a90c12be182324639feb286396516533ca16245c433d651a6578af8cf17636c3245fd7d34cb8aae1825c45d8be9a6b981165f56333c2a46d9761c20a933cb309d57c2a6498cb95f5f5bb19758cc70c117d166548af8af274d309b1a60559c2638be95f34c9d325813a54b)))))))))
(br 138
(br 164
(br 117
(k 9 14 0xad96f35e5b84f86685fac62c65b81bcb75ecac8d31631335654330c35656cb198634c12a61a86b2b1e0c363c5bc30d8f18758d65165286c1816ebcb1eac9b619a31c698668b29b624ca718319d5ecc09632dc5896e32ab296d1953565baca16e5896a2ca6d8d5943126302c193e19d44c22c5b8a10db334b316d50ca761c32431cad0c915ace8728d91922f6aca9a1b2b685384f9590c95949b335790d318e181374638b51812b22d4c90d319537464aca5b8538b705e96eb29b60a11812dc60d593246d93eae8ae8458d319a2f6548b76545ec5bb022fe162ca8b79bab182e2b09b2b6986af8529691695b450d570d32be2ccc982cc9f5eca194e3025b49917f15f44cd4834c60d5f2f6cab362beac8bd95f60410a386ac85b89b604c916a2f46593e5b55d1692de5b42d2588f62da16269b361625b8598b72864fa66a386bc9f16d2fc2f24cd7f2de61c7f0c4b0e3120bf30d8f58c2f46e9976542d4478c30db186598cdaf25c56d2a4186ba9810975a4266cab5e31e266bfa8e0b9b02bfb2e171655870db18610eb6ade69863c2eac784fb7ec3b2aa182f24fb0219ab18b1863ddd6046054d181675870b517130d6d0639161161b66694e1a66185b4d91922ae6696a2d2664d59875959557d53)
(k 9 15 0x2da31208d286286d4b1e2956d54c61c2fc67ac6a6863d63192049b0eb1b662ba5b49b09b2daca8679625855f0cf1a25e422cb303e99e549161164d85fc9b6a414d33ca928419e458a157d631a6b583a88b15d2a425d432f62ba0a12ecdd57ce90b599e324748dd1a914ab68b760428e28e5bada1aa13733d6316eb585b8ab96b15734429cc75b4db1731aa0d56754713f19d286a39561a129cdb02ea54aa6dc9a12945945958708766caf96e1875ac9985b96b26628e559871dcb116b28e33c5ac871b63485b96b08b33c6dac67282c42c46dabe15f1a658ad672b02668b58a1aae31c48813ebd8d793650c354364b695d26d5f30c234534489aa1b2578c905088d2be6195d2f4cf09d15a2f4d33c47286186199334c34c678558af92a61aba74815a788af8cf534b698636c7294a18f14ebc8bdad61661564d8ca89b29c33d4316d0ab26c50af20f25b863a66728438998539335ac7934c6c99aac82de1fc47956698bf01fcd48cd5bc5948f2ad6b18f16d2fd530cbaba624bc8aeada5ec26c4695a312548cf97b26c7d17b0d35bca704daf650ad6179534ae96d344cf05a46fd7b142b58bd8bd942ae8489bf0913345094e67849976af8548c386f2cc2cc47932152bc816167c7d1325a4b318eb584c89119d37eaf8c48bd196548af891334a736c06995eb59532be36c9d0638db2a42ac6d8ca98119eb58b2ab231e619a61a62d55f2b434cb28578c318e34d6b16b36c34d470d52be34d59574e90639262da1664c8b694e6d864c9b14e152b699e1795b48d1d2334d903eb125ec31e2a65ed4d0d95aca91592d64d986186186459935b40cfad6a38b599b3125b4acade2d61a257b1e558b7986698166284539aa2b2324c19872f64d8d92c2344588d330d5f3c513))
(br 172
(br 159
(k 7 10 0x4cc8d31e2f533354b2851abaa385c9651c25b8ae8126708c899b4ccb760cc702ad812e42dcd91671d2b287099a31e3846c9652bc3a45b8558559aa1aa2ccb70ab1a6b29c263ad633657cab8d916d1c229c31c5399ab582ca1a670b1a2cab6ad64c8e18c0b1a31c595130c7044d8131c9338450d57574db)
(br 163
(k 8 14 0x1a6172728af15f2fa50c2f4c515a758528a99e21727285b95a3556d0ab1d6604cd14316534cb9074aca578bd196b48748d370c5957b050cb936c678cb15e1961ca5f8af3855718b33612ab29d62fe5ec59c5ddaf0e966cc583059b615c107593e6155f0e12be5ed916055d0899812f4354c08e92bc5345e9b217213e5b4e1191394395850e12da1c2c0ace658cd9770c5b025b56f0a9b722dcb697e3025dc9f1af0708c52bd9b16d2fc66c9f55c2fc384af1773142eecd96e16e59c9f09f2eea182fdb32e2b6b1e75a6614318b34d650d354c54c4f9e20cf574604d33a416534ce92bc16656c4a8cd59432c26ccf54c2bc9f38517)
(br 161
(k 9 15 0x22cab574608db0cf3647286799a0cd0cf364b31562dce11ee13e57ceb055a2e578af86d8ae91a334c117a29c57cc333c3366795eab8bd8708af45c9985e98617530c999d6c781368b99b33c45caf2be156c788f98f1ee384db1d6e18c633257416629ccf16e72863cb92ca6d82a660c5ba3eae8cd3dc2e469845ccf266598b71562aeae9c208b99e5745746997d254e115d3dcaf17715f15f27d793ac5743ac9530c790ab8c79ca6d84587295733455d5d33c334af85cb1e698af0d31772ac4a8ababa708ab8579c234c6d8d930c63c618c7b06266bb8508619b2af9d6478af8708bba2e0cd1d6af94e6d87596e2bc102395793dc19f1b2bb98f45c45d75059a2e63d8d18f2eebd88b88bafa2f2c6aae0d922d950af29ccf055874b82368678999d65e8608c79d63649530ca50ab18f2bc57c2bd1708b5e4cf0cf0bd3642858f30c33c332be8ad17d31a4a98609f57c12aaf986ae9d22ba27c12e4f9866d83358f18f2ae22ccf0a69b219aababe728c19773dcbb)
(k 9 18 0xc31d21d269b660c73a430c749a6365890d91a6b682ce5e9a67282fd8f1810cb63d890c29672f4d30a518f27d6d3ac35eb39792ba2de47cab8bbb1e2eeb3afa31e55cb78c78c494a386ab97eb69c21651ca659730d90e13947b83857f31c364c69a6a9831aa9ade0b299a7294e678be8a70e519f3856d36c1c26344fa3eaf854d7f15355cbb8db1a71735dcd317f0c19728fada18e0c72aeb999e3365cd7f1772bce111f57d5d0d319a0d33a4af0af02bab997733caf3a4c50cf1ca67d6d0679bf5cc62c32d7d312cf8478cf17d2da52aee0af33c364b317132c69ade708598d357d1752c1aa3155d1962ba69834cc319eb88bd98118130c1864f8bf4ccb5850977604618815e42e6bb8c34ccb5855c5ad1f30c5dd33254c70c70c75ac28433cab99a619811570c35dca35c4604618bba662e6b59a618157c12a6184f96b0a16057716b59c2fcaf86199eab98eae86795d05c44aa66c798330c5742acc70ab34c6186199ebb8618678c35c4aead6579c205acbd96930261899b12266ea92a7082cc50af60b1b1e55cc31795dc2346a833ca130d6b3845e466c6194ab6ae26c8bb85c9b633c2cec1870ae6ae8ae8cf5acf703225b5331335c428462ab661b1e59c1a661aee57c55cc785dd8118157c57d75061abe5dd57705790c59916fcab869d5f5cd5d3ac59c1b6bb91767c5745dd791811775cd6b0e155ccf16b0d326416e47a662ee8bb1e30214ec8836d571c1392b98cd8cd95ac0af2336284ab84aae6ae8b98d345d5f3954d))))
(br 117
(k 9 13 0x39ec0aa62b65b85398336d8716d1b630cdfaae132b38336c0abaa38316c08698b75dc4ccc3306df95e14e12a2845f8bbaae192579861b6c18538c3183133286bbb0e4f8c0a8ecf838424ccb27c0b71b64789f61c1792da6d8b713ec3b024c8142b1b063224ab022bc5dcb1ae209523d691375e5970b1b0e4dc34d5324c264648478c393ed68364a10b091e6292a0d92f250ae230e54ab6618644b6a8e0c551d6931213e0d623c6444f9425b8cb5dd5b27d812ae254bb85cac61912556909f2ee2bca918b15b2ee62dab177704b4ae261832d6d11e2da4faa699b1e1692a4172508b0855c8f1bcd91264a86c8b6b922ce50d890cfb021b62dcd32a650ca70d918b6043643158119f316b492a33e2dab495261b0e0b915a35a628b28c3324930c92e45b932116708a72141b624c65cc355ca9081061aae18e12661b022dc30ca938431c4c8a9324a11ad2ee5b42843699d0a713262b026c814a638b324c5f84994e0cd29cdb1652f624cb7395790b2af233ac59732c60e1093684a385b9b65c8bc8499726282dcd0af2508c58b9a6e13e2549b325815755f)
(br 112
(br 192
(br 108
(k 6 9 0x4cc314c35ac6196b2e5a90c36b5372be172c3861a66ea86385c9865092a2d214a2fd531ad33c3aa4a9863685287d12ab882845acb32642e422ca55e4e5)
(br 100
(k 7 9 0x24c688ae90a0b92157909f18a19e368c32bc15eae93a15e10a6d86d05191e1865b92a2ccd30b592654c508ae8b2328dae68499a2674850619361861bc30c6d2849d04e9261868f91f322be8478b36a46d08f96e4281b4992ba11e28cc32849531c674cd)
(k 9 17 0x2fd5d01f4936fc24cb591611624c9515d2dc5741f44e8459864a9426384a84a96e6983d85f916264e50a118a4cc3224aad6578658ad88fad613ebb85cccba3ea998e2a6126638a312a394ae9ee0519531f4d11ca0e547d6d18b0932dc9534c5746acaeac2578574b318a4e865cb313f19e3e8a115e0fa2848504e95e628274498850cf142b598e0cf62c5ac8f16669851d5d2bc950a50851a619f34cbb8fe3dc35e62c9328c7d15e6888f8b58d11342549d394b96a418e18e4e91f25428c9995d1a26996d09d194254e509531436c519330d99a131c184d33443165baba3e8638e52940fe6884992a0fe5b8a99a115d36de92ba704a9afa23e5b98e0fa126528b724454c8b0db19f5f4c79460c50911f4d112a574f706d1964e85b8ab0c72cc5dc5b9a636c30e8f9967293216e2ee4c97d17763caf6242145282742745adad26435ad9942638628a12bc6d0b70d30af8fa6397219e57c8506d10a5082dd5f27455caf5742dc4985284993217216e4c90a6385b824c8511e5c9a614a579a21562fc264b702690a0c722c9d0855b4b90d1132528678c713a509ca2d609f2947913a66af20c70792cc65832d5d186ce93a13a3e8658b121418e4e92219e15e59857cb331c5f8348af1626192a0791f40da28cc7063a3e5583095e2ee27c6fcc596e15e618f24a85785acc70792bc5b8492c4850b30b724c30caf0a311f2ac69244d101a4d12bc344c713a13a1e55d0db1860ab33c6185596b31c69254c50d10930d128c0935acd131c7d0af0fa4e823e6184291f3446bd5d58457cc7b1618f47c275ad0a395f2cd5d6449515f04792a47c8b05b92a689ca0c71f4c58af1cab6831c22caf574c52e569)))
(br 177
(k 7 10 0x4cc33d6b36430dc918b2665acae8a9b0ed48a98d4aee30c30e619b2b08678549861ca5c811a255712d6619333659123e5f8af0b961c18ca914367d6736c61b0e4c85485bb0e6885795316e99857d65575890cf1962bc6d8c396e187254578579526185b822c2ccaf63cc34cc2dc6bc2ae65c6f22c6b55f33c364db04595e2dcc35ad69)
(k 9 15 0x3645acc319d2a42d6cf854aba61da91872646c9652d6575a9186b0836499bb217357499b5230d9114b17d2ce5c5b134619ebd830d5715eae9336242e6af831d4b30e8f86caca16528d8f05f8638c699aaf98636d570618cf55d6b5e41a55ad8f1872d612663abe31e0932ae578a334463c699715ac55d5d33c3126896b0b7594db06398747c254d911f0b73656b17d55c34ac78beaae57986b48d48d106d8d561c68cc3aae2fa618a98c7afa2dd3362426633e68b121ca214b91332a5910999b12d661c619522662a6624c39520bf5ec5ad8730c2dcb594a6cae216730ea5865c67a96d88356674db2bea5b3e19e1867258f02a59163cbf19752cc38334c357d570e4b1e33d7b5e431ea9863abe28e1a6c7a6661c1b2234a90b16b4c316730e57cc797317d31e59d57345695b430c574362bd95d5e45e43625caba5ed89061abeb4aca16919a284bf1690ae9266784c9b65acc70cf34d73099b1e5ec18e4face65827cc91b618627ccb1531bf27c6d98eaba260af6c4cf98731a0c930eb8aba1734ccc396b161575c93220cf1965ecd10cf0cf32c6daae15b55c6b45b9b22bcc309f15e2dd3319d2aeaeb1233a1b623e61b5e1b633d731570c347c55d8f4cc2e667b6e2d61b639e285af1af5f430d5f55db11af2fa4cc6bc99986d586995717336c4ccc367c2a630c30ca998e4f8619b62dd870ab0d936c698cb1732ca578be8cb17d55ccf52c33c6285793a3aa2aec49975f4674b296e19e32cdb0b757d5d5e434c0d32e4cf1732ac5b85c95e0fa6586598aae8ab8b599e31455d8f0c759465867cd31528f8af30c27c32caf05f4ab2bc619a62fa638578cb0d347cb74cc19e0be92a2684a98a19e42b3a578578c314711e69b1e0b994667857986ab84f85b9a609534c4895630d1f07d0af2241f49f32cd15a577)))
(k 8 12 0x1523448b1815acae8a10508d16043455708b22caf99e2fc604a1364c30c7986658688cb8c7a86314c32ce5785e4cb37a14248813e348af0c7b124f8fa6595212622cc53442bc31e5795630cd344c63c898a195b7ac54ccf63cb586b4d957cc30cb17955c679520a9345690c7ad255dc11795c4c35f431e65aceb68c086041b6c0a3e32cb95b42dc3542dccb5b45b4a51562ee6d85ec54ada1a4cf5e40d52dcb90b70b92be2fd170b75ac57d5d36c67ac62c22be0db604d32e42ae6d8cb19ec48498b39965485f85c9812d6af8cb056b026a4cf093266b6ad231e57c2646743f8bf29cdb0bf2ac2da548cd14a67af2899ca2a62e6b585b89f34405bb025cad60f255c14e6d952bc8d15b46bc36d5d19e2d62a4d119a1aa3340b763cb936d8758cf7)))))
(br 164
(br 174
(br 177
(br 175
(k 9 16 0x504758504b316a708708e930c33c33424ce131c334c31762d4d50d6b1223eca8c49c9352392d683a4598db72454b2acb8d20dd2ec4e87098e2d45fc69da150465432acbb765fc31da716ab285b8bb17a1a169c3747086e9b631d972a43849d1973ac386d3844d976c4d49bb2fe5ece50e12d65ab123f8c29652de23ebf83a6d89ad0eb6ecb70709422dc1c25bb5ed299960c5942ed9569c664384e1b121c2625853520e923ec4b0209b2ec758c321e1d2638354c72cc6c4619c92d4244878c716a8fb2acb92a0b30db2fc5d8b299e183394b72441892a45b9fe0b7334e50b3604bf96b32e5082f2d39664e824cb7142c18c49527098e19a1b618e2826db2e548d396619569c594e52dc3857f43c31c5ac17a7289144c354cd33c2ccd79febd867863ad644c594c90e1334b50bb0a90e19423344e8a9384c709b3c45e4bf8708669bacba1e34218ec18f15ec3a460ce12d4c31891af6542ca72b065fc32ebf8bfb06619d6ce832e639660eb26c31cb30e52846a96e0e547cbf0354728a1674685791665b9961fe5d843c759960e17245945eb8e6ecc70c72fc5d8384385951ca638ff354930384a943c282376b297a758b28d533469cbb1410a15946a98e6d819a4d9bb60ccb860ccd37434ed08ceb2e142c19790931527498e1bab781167498e374bb0638b53a51f30d87)
(k 8 15 0x2ca197594e10c3aca61818e70b3a61d89187087b0ec4a9a03854136c625595fc384619af5bc1526d91f61c282d785f8acb5eb79970c347cb760c1aa7b8ac9ca35e65cb79c215e10f394548b5166cb8bd8bd90f694cd1972f6d789b8a965c65d7f0a969d0f1666bc2bc5489b96663865c931665a9c2678d796f1ea16e6685f8cd0b731c18e70d892a4599c26d861c26c54b3a788db1ba18717e4d8684c72a4e91872de5b8312cba1e34ab797f16f61c5fcc1833c655c935a87b2e2fec385aadece84ccceafe5bc60d971ad61daf384c35ac69ccb831ccbb4e5642ed655fc534684385411412dc385652f6d3b0e1892a430ccd1872dc1c2668c396eb2b060b35fce19a70c1b865ed8706397b2dc70b5e0c761c1c25ed872cd975acff0a928618e3746a97f3d43346a8c33c450c654a93a428c33c5f96a09361c65412acb9462ccff1792d660cb99a733c5acb299d0bf60c599795fcc738517))
(br 172
(k 9 18 0xd31ee5e8508af94336c5bcbfb3a34c26cc915f0b712a1a6ce89b325813ac2be6397b055a8626cc90af34ce915718e5ec0923b97f0c7063afae08e0afe3c9953d4d502bccb0ab33a60cbf98e24826c44ccb2ac6187492a2d65fd9d1843ac15e748b30ab32c9f0af13ece8ce95f30c60d89604e10649d63265bc3457f0ab93326c57ad6604e10d314336c0cf284d50d530ce10d5157384a18d30c357d9d0c33ac530a18d31867a8a1b3a1a350caf9d63485ac2feb58a3b06266b7b3a2d66a9c21c25ac68af610a698344a321e6d8bd94316b28e699ea5599a1762ac5785d98634c30c2ac624e916b674ceb125b4af874ae65eda11662e6624bd95f2fe5084dd6b2feb282ad3f0b757c57c2757f2858331c166af8cf16b4ccb294717b312b79a616b1475fcb784db062fe5bcc367461460d9d534cd384284a184d9432da136ce99a2be51cd306194233a6685092a7084e9d2759220c491a6885eccf0cf2fc688eb0bda8e6992a0bd3ac2bc2ecff344668518a1af66786588fb2a33cd577c2f2688d516d26c5bc66cb5a66698c1a8613633c51caf0d11967faf6558c18ab05e57b68d6f30c2f42de5e4d12346242da6a8cd1d6c19362de1d6c1abe2bea18b59792be69b3a788284284870a126cbf04e8a12acc704e9361365096e0cf5ec5ecbf98e21cb30ce91a19e51cd314717f5ac3556d2acaf86985fa8e57c2cc34ca736c2cccf1a318e5bb8e067ad660d9d1bf1c35fcbd8bfb065586aabe4d99a3262ac326a398332c60c2cc594bd43c5ac2fda3176ab9b61575acc70cdade60ca395f33c136af8b316f2557b44c2dc18e5b8af9b6508cd05b54766c26c5bb065e9d634616e33ab796d0bf384a1b061761c226c5998e5bd6b0eb5cc72455af617e1a32fd7b51c2e675866ceb18ee1831cd55ed5f0930e128cb9851dc32cd7f3fce5)
(br 137
(k 9 18 0x5953f3ac142534b2a7e7096e5bc05b97d5ed372de7085f59b3a4cf0b793f5941d2b78a690a2ca63b2e61c1c2604b6a7ec19b615b0e95cd4105eb0e30e66aca17ab79fe1e23943526794215618e5b8ce99e19a31267942708639b618e18e6d81f470952679d20c76fc0e131c56ccb9a65586d97e1972ca7096e3a66fc3859730d0f17b19509b1c2ce85e8a93a4394b331cff61c0de1acab126708a931c5e8af0504e131cb70f11d211e284e130c3846d8e52fc31c728639652f6708548674a919a1425a9c21c259831ca91c274b2e67a6e19730c26661b5e0549b65fb7eab8156708e92f6678728cd36c16a70986624336678334b303796630c5a99e708624a936da90709561d2679891860852c2cd8d51a530cc4b5269adeb58cd98317b3fc1a61ca67b36176c1b421c23343d4d32dc654c38b7b5e17e36c384eb0eb32c618b70cb19530c5b96ac19971bc0ff2d6cdb0e33a33a3a5951953ad830dfb52bd8674cbb8abc83849f0990bf16e70b3665d8121435261cbcb7e2d6d786bc758e96545ec33c3357b60475b3a33ab6b061961c260cc30cd1d65b85ace533d9726c65c66d7930a0e119e3fd9b60433d7d30ea5abe0eb0af32c2d4cf136cb833c6759756cd199b0d50e933d6b06ab4ab79a632630a3825fad6342346beade1d62d5831935e466d8138473cca85a96b3521cf60d816bc2d41c2c09792159b09b65d5f1a30c08ceaf2af96f66c57d970354cd675835b547)
(br 182
(k 8 14 0x47c156d29aa38261830da5674342ceb3632669c66d7f23e23ecb9872cc30cb58d59363ad7f6859730d9d23e13234c5aaf2e496a6199b1aa1e24d8c338430ceb6741aa7f96b61cb370c67436d8732aa18e483adab50d730638c316a668eb0cd0b72d475b3ac1abe1662d62dc66cb31d62ddab1a130c675970b75e5c31ab33661d4309160d5f07596e30cb597915f60cb5624306b5836d7f312af8b730ed586dade1b6cb850cb733ac182cd33306b59c20c497f30ed5abe30ec19d6132078b3a6885b8cf1bd2ece51ba548c399d354ff5041e2458f51ba06e99e7f9521a632c2f4c1943374eb0a18599ca7f97934434cb502f4e53fc578b516e6a84c8cd95f3064f8cd91a0b59a330670d7f674c2a820af1365a8699226a9c234a102ba8cdac2342384d519b0d29c2354384578eb1bacdba233660da10eb6b59d0d50ce90e33abc8b315ecd8999c36b46933547)
(br 192
(k 9 13 0x8b9470c30dd6256b0619baaf8c48c18c357cdb16b17f30c12a61abe51cd30a389f14765c6195214d2a46d8e91ba29a7297b624624c18bd9ba5b84985bb12312d38d3b3631cbd96632dc30f11d2374c30e498e18e3a5ad5cd5f3fc66cc1866c30e4fb56e18d0827cc76ad731c330c5cd9709b0c909b3349f0c35ec61ccb60d5f032cd30cb65cbdb3618357c9f51ceb055d730c35ec1d6b998736d9b1fe13a2fe61863afe7f8c366c30d5b0c7061b0eadb1235a30e61b42b5830cbf14d3fc2846256b4fd8307049b31c55caf0c3b1215e3fc9d15734d7d19a8b855cbd99a35e7586985585489d34caf0cd3fc2fc4f9613ad9b51c0e560c499423060eb60c60c9f20c32c932a430e758c38e62842544fae65b85f852cd59a12a58934c34431c758bd8eb624a90ff1364e8438eb2d25ec3fcc73941ec31cbd8eb6744f99a5982cc6accb9420936ac9d31c698cb8cf2a431cd58ce99e668758386ce94233420c50952638478639426749d60cc357ce1)
(k 9 14 0x4cc26cc31af374a38cbadebe854afe0c75ad870355c965cbf98757c66d7b0af98635e99b123e85acb7b1216b6242a57f17f0bf97eb58b5ade70a661223ad5f15f1a528e99af623d9d0375332a42de5ace52dcbd95f1868f8af8e499b0e4afec393f04dafea38336e48c357d7b70c57c3551f3121aa7a8e19e237e70ad60a916e0bf5fce15ac3c42fce55ed3319717f38431d8507098e5497b0708d531c75abe2d6535875ccb305cceb5f465cbaade62433c65d655ed430d68579aab585b8bf9962fe69a8e2fa2d6ba97f30661860cd5186af860c879335ad890cb865daf30d6b18759436d4730618636c312d79a6af91e0870852bc4dafe45c2fe5786d8b74fd6b0db0b734c63abe2be0b51e2274264a957d87070a66bf98659833454abe186b28d7a8e28e2be6a8c32ca698619b6a1816ec3b065fc0ad99d2869f96ec197f5945f41d25f5ab70c6ad7b06392627c24cb335612a6b5af5cc32ebe8c3b565cd4308f1864999d2dc30c24c6498e18e674b76fc724254e95f4674cd0ce8e97658760d5f1831a5286336afb5e1a56bd9319d2be3a4d28c996613e326599c2bf8c182bcc919ae199b5ec1a633a3a4dd66c66d832cacba8e75861afe6255b28632ebe85fd4103557d45d975cc0b74fc335435cc66c674d2a7e27eb9b065fd65066b06306be868859b2ebfa8e066ceb70c2cc324599651aa67b2e33650cd151d7b065dc32e6ad97b0b299d56cb9b06c3815e6a899b121aa32e61d892cc6193633461c31cbd8bda66cd8c3b12548bd84198e30e594e50cd30c12a2cce535431cf52dc2dc1666697e1562a45fccb9651aa5998e1aa1666695e70ad62d61a1312342c2ad618730d7d065ccd2cd7f70c28e0f630dab0c3685c35ec674394d78eb30e1ca2759d2dc14e2a59d19d61ccd09530ebeb061833ac30d7d50c3ac6386e8e97242442cc60daf31cbd8639653ac955cd5f3fd95))))))
(br 186
(br 105
(k 9 15 0x1222d4bc8a99e216e33a1f2bcad62d6a98ab9a70f95aca69b619d2f27c8ab1b315619623c5a94321d9b51ccd078a8e5ac23c78986578a6852caf2f430cce93a05695e648910a38cb2bcbd93a16f30cbd3c472826d47355332d62666a96516529d6b0b2a1ea99562d65b85949b1651125399e45c16b224a71a26d87896f23e6199aac8b28618a705648963d6f36c24c192b790e14e26629c931b6bf8bf96f30c066a6643996c786196f59463cb6823d6d24cb554c64c5e4a71412dc1b6bf8a719a2dd95049912162604cf9972de658b74cc24c9f8588cd5b4654b72d5473ac5bc29a09d5656f30c558b763c55c5956f36c5bc3fade23c312878de728568bf0d1ade539b60e52ad8f16f1e243823cf10b55e4c318f2dc2b4538b517d17a2d56f05949b11e2ccbd364624a90e5334cf04e85a95a558569862ca5f4cf3a56b16b16b6e4b085a85b93a3345acbd3e419ab5aca26626c67cb786699eb58b535433d4151d131871a251c36c55ad61a229cb707caae1874cc6f56f54c5a8a9aca1a35bca986b4be9b95bcc307cb2acb8c79975956b19f32ea38a985793f2deb582ad530875ad330bd0f92ca54cab2d4b370454c61d971535bc655470b7a8e19aa9a662a65a8378b30ab186999470ab32e2a6a38db1330dca6666986478cb96e15e2dd6f5adaf032a4396aa984cd7b18f61cb795330c5bc6559f0af3454750c2d64e9532ca13a5a85685fd9554dbd054cab1862dca396ab686c85b952a68548b2887b2a2665bd532ac6e42a4c92b2618b29b6152214b70af51ccd5e4f5)
(br 161
(k 8 16 0x18753433d53087029cf95359f36c2e68b8db58c061d8f5b4c19765bcd916a29a30ec78b2ac66684b9d2067a82c794d16f0cd1413565e50f63cbd85bd8f61cc1ada789860bcaf63dcf119b19529c47ccf9b64cc33d1719f1ee54cd133455c78847c4daae6c8bd87899a17626c789b2c78789d261ab233e36c3442bcd5b0e58d4d2b216ab296f30d8f0cf96f30c55823cc32ec1b6cf93e2bd83087986306c396f54ca3858cc330651c186b6b0e5bcb71471b62dea99ee7a830ea69861ba2da6da8227c36d650ac9862b2d78d9ae613e5346db0ec18c18e1b1e16a5044fb5e5bd4709f18330c30d57087986b783249f186c3aa67585183f99f2de33e37ab79a272865ccf99b31ede9e22960feb99b20bc95615668a8e2f2c7af60b19832f66e8b2b2e6687a95231e3a6c19973c4b79862b2186518d9165282729b62c6186c18cb9836bc30d7b1b35cc30d6f3acff)
(br 91
(k 9 19 0xb785ad7116b0dd605872c616b61cd399356c58c58d1f5bcd90f51632d66e8eb2a43fc2ded4ad62d6c0863ab258ce509d29a23e58c58c539b62ca31eb59337042cccf56463c4cc1f4d95659507c9b2c09ee0cf1467c8b2a3e6e84cd590793e4e53340d92c65299a2d4294dd15b2c64e9860a399a61cd913a8985ac2c650850ade619b22d66686caca2b631eac96f2ca61c61ccd8d39aa07d284c3acab58a6a82729fe0a936c30e4fcb195b31ccd0478b35bca38b2b0e56c5acad9592743357936460cb496328e6e9ea36633a2b2b79652e6c786056f2f263cc3b362c66bc5656f19516a5053f60c3365c5832b6a39d6d288798f2ca51cad93f0cd1652de1064cd6b3945343d56b32a56c2f565364186ad854ad6146b78ad96b2ca669ba7f83065cd95594eb14d1d6c08548499b228c534b59733945949b8b5b5e668b5a1e0b78b5a1e7c9b2618c796f0c343c335af122294db030d8f594c19d62ca0b35c56b1655e4f558c0cd594ad9470cf5acd913f28e7589f90f1d66d8b58b32f23ac6d98e89b2e1650c75acf50b59ea6186558328e758b28654e51521366c8394b33346e866986b59fe1654dc60d1f0d10c35943343d4b3186b5b1eb1828ed290a64c3ace50c7af26bc3ad3f23e66ab2bd865d6b27e10f0f721e3746db1eb1861875cd93e46a8669b63dc3e4e55ac3069f843cd91cac7ab2ce89f98f23ea3869cdcab266d6f0a0b2e312b78e199b2dea38fe0d53dc7a8a391f37463c3fd3f28e728acade558e08d28d2b3a2266a8b35acbc96f61d6d)
(br 77
(k 9 15 0x29a6182d56359455b1e17e22656464c6186956336666959594cf06aab230cab5ac2f21aa99ab23d5470428e50e525cd50acb4a365651862d630cf13fc5047f88999e1fe3646798628e55cb1af654ca9061d530f15ad13067cbd9fe78b521cac08adab2196324eb03e9aa7a8a9867ad6061d53364ff056cc3364f51d64eb5a0cf3643a48f8adab22b27898615318f33ce531e354c3306196a99e218f30c63ccf3a5130c72ca0a95f4e914b35452cd92f6b58b59162d6508b5afa2b6ac836465b0ea99e27f863c63c7fb0ea996515356cc19d60a96bc6a9ea5e81ea56456491354f10c79861527a87aaa62a67f9b21921927f9d605f9aa2a6639fe2f2679caa683a45096b3fcb18eb0284cb604c3375890abb1e5acc383645accd4cc6ad532cc2cc2ccd951c3dc66b061fe45cc18788669ba364354e518333d6b1570e55fcc1aa60dd3ac63c598bf36454ce50eb1f2668365413554767430e66814a6799a19ec99e219e54cc79471fe7282c4cb28e334eb0618b570c54d0f2961863fca594a61cd95e436450472872ad62966c99e28e33ca99aa1ca3542f4d93fc5acc347d6d)
(k 9 16 0xa385999e1fe564b587f99ece8ac8caa8e5ac3adc10479622a6688b33fce516f28e22e54cb596628232a505472b232eb5b3a6c854c6d9fe37414e7f9b28f864cd106794a3fce50a597631cd9162bc8a08364f554cb596a1ea534b18ff0bc9951793ad4707296644c7aad62d655cc366c30e67d6b2a62a65ad8116b33c6a4d93fc6d82d63e9fe7485ace506394264ce944c31e6bcb7aa62a6749d62d654c4cc75b02be97a17a0bd54c23d6b6bc5989d2f27a8578c78a98e935e8b9410db5acff0b1a82759ba1ba1172b636d9f3d461c6bda90bcb0e47d5b3fc31eab95b44c47d6353589074ad63342b463ceb5345f434e6388b962a6867a8ee88ca8ca96b3d41b6ca8c317b2e2b485ad695f4ff1690cf32ab5a26cd87f97d067c63b7a7f863a263d43fcdd5ac55cb1a9ac482e650ad6654344748cf0e90dd142ef9fe0de9fe509b6b182f46d8cf3a513505970e51d1312504d91b60ff32c638db19e598a095364c6186e55329a668cd866db95ac51c60d7f0ff5bc4cc4cd6963d530f71ba1ba759930c79d66da82ce8c9829acd94b36c196cd865aa67299a32614d66ccd30e75af208766c22c334e51873646d82ad6b2826e9fe19e3746695e30d1f5b4a9)))))
(br 180
(br 166
(br 120
(k 7 10 0x3065ec30e5f4bd9fe30e58cc3063d6b34cbda26de8cf15a2c4196bc9d630d5f0c78fa0c3324ad1976accb9bf57d9d0649d65895222615f5ecc334d810d10b332c5eccf18731e57cc30c315a8786a8d10c330e58afa1521fe30cad162bcada0cb9b234cc30ad35427c1b4c31d50c36f48d054996429a22fa2b42ccd31d537a5f41f5812a46cc2d654854936c099f5e432c6990a648758bd96d0b357ccb2c4f5)
(k 9 16 0xc18b691ad283847584d961604c92143e4910c305183996670834c709667a8619d61f2384af6049506d89f18613e2dcd50afb3e468bcada7a8d79fe5d860cbb1fe44c758e10eb059ad631ce11a90c7384ff05b8a08c36a5830b7186bdac6d286846482dcc930ceb0ff0c33acdd0c90d92dc2c45b98e2f2364659161921532ac4d89f31c658c796e33a65cc39669985b86384995a4785693e18e5986c8c747c5acc795e619c2c093a2822dabc82b56d6946a436c7fada5d834d1311334458b020b12f24b85e4a7604eb0b115a0896744a88f8c1885302b59412b5a50b15e42542b4beb02689c272861cf52da3fc50cc30ff02da67aa62ecff0b144ce506e9627a816ea089f3acb68cd9ea6c8b691302cc63aa63e83e962b5865d532d627cdf99b4cc36631eb68afb3ebc9710b1ae2c3816eb8b6ac1a827083d4d9067b2e1548989513a2b4e130dc905e4a08c357cb59bf65c2d6bcb3e0689c25f4cbada0e157cd794733e89b365cc58c708a08d5aa66fcff19b5b5870688dd5b457cff0bcb7a2f2b68588d15f4f50b330e5b4226deaf22f22f28796b15761cdfb3a26630c68afa70b1eed818f5b4d91caa0860c6a46acc1ada306cbabe306b5a8270868860cb59c2898999d6cd8b18eb0eb60c306234e15b4c36943ac4ccc19871472bebc9c21ea26616e28e31d6b19e3e8a3857b7e6881363e8ca2757938444ce513315f37ebc9d6588c195f26668cd998705babedf8afb06382b58fa0931b4ad0b30fa47c9d38431e65cc18dead61a17555f1f45683655f0da599ea6182d66189f1627a872a260a38fa47c17e8f986b585cd6b0b3186675bf3442d66199f61c2dc638ab9869986fd470c338a22cceabe21e38adfad6bc9c233e19f51cafaf275b3623e34619ecbaae126af82c5b361c3947ab1e1ee3ac6999216b68cc38d18d99bf5e58f1c108b5e5970c78db2fa5ac7d6a466ccb95f16b61d9d38553604a9))
(br 182
(br 169
(k 8 13 0xcb0d32c42cc698c32f43fc30cbd33c63ca18cb99310a5997935444c32cff1865e4d10bd19d6f417ad98da2142f4d53642fa6e46e4beb7a0f51b5c52b46543acad6c45f42f2de8c31a23858f67465432ad99b9674282ce99517955d8f18332663c5e5131793d5c5214a907f99750417a75a66166688de8569d6bc8ce854af22f2caa2615a354688cb8d55e415abe868b1e1a235579674e139424c6787c9b25f59b2e660ca383557933acb8ceb1e08f7059305990e15661ade70863cb3078b1ece8708c7b3a2cd6f19731e31e38abeadebca260d32b42ad6f3d46acbc98311e27c21cab97e0e121d6f3acb5)
(k 9 16 0x33a1c22c26759b0d32de7c96a3c4384d514333a3560eb60c5d870b56a1860cb547c16ac7b3aca8708f11b12a4349862861663fd7f31ed59976cc65d633061a1306d99433d42a4349868b87285a8709aa186724f9654cd85d8d50b11aa78b5ac3818e30ce10e13e4b50e13940e11f230cb72d4d9072b4205a9c166dc533a709521c516a2a4e10b53ac7896205b97d3e4b51e216a7287295a1162d47a8f12c4d55e55f0f10709332265f8d339432c999d62fa5a8286688cf17d34cf104096a674d96b417ad88d90dcb62548e50eb0d13c4bc8a191f2f2ef90a2263ac3acb11c2b083947f0e52acad0cb069956708698b32f2898eb2d41d636469af20d8bcad29663825e4d49e250db305e48716f44c5e4688bd17e7f9ca1fe6c83445f9c25a82d5333026942b5793ad9d66c5f45b82dc854ccca8345433c42b458af23643c42ac399c22bcb535433a384688f568c385170d90d9354568899cabc9f2a3832c9f9d615252c5d85e90a1a51ee5eac26c828e4fc873ac2ecc33741c508f1364398f2145e46d19d2f21132fc872b41f4306f695a715a52a4e107585ea8e3fc6199619630ccf0851471865e9b228e34c7f8c32b450cbc863cc3674578675a915a7f9a27882149105e55f32c63cc39a93fc286d4986789aa30e31ede8c299534a3442b4b10688c795ae295270870ac210a0439527095a244588a197a758c385bd472acd53940d4986c78cf093344f105d96e33c3c4b79866c8e517f3666b4ca8b995f15f52cc38a3adecd8c98b71793558305f90a1562cd6f63c63c31e6790a28e5685696e549c21ad5fc6ccceb1e17f51cc78d59265e46acb72deaf8bcb0608f2deaf98330ceb2d541))
(br 178
(k 7 10 0x89b7a654195694eb1953fcbd1631a53fc7a9ba05eabe5d82b4c9b2a758c98c9867a96296ceac65f4e10b5b7a6a43a56b5ad6f32670874b2a5683a4708c9b2a56833ce12359d44c0c92dc30ce11a6568b795f2d6be9ea5a86541932359544c2965bcb51932de326694ad5ace167415a899950b758c758d2856ade70b7a0b595a709a95f4e5)
(br 190
(k 9 16 0x1d233aa9826cc316632c7495766c4f95315f5ac2cc8f9866393a34a3a416e6993a3e8714c707d2a46d0698c327421c4e8da58830c6d9a609b54cb588f9865495a16b2a6569ca0699471c24ea66166af86755f30c64cbd83c45e94e1ba17ad28a765ccb1c2df95b17960ca193a61abe66c61cd7860c9d57c2f2e48c19ab57d8f0c7b92cbaa6ca8df86bc8f32ea98a984798614ecb8b157cb53ac1622f4698af83e9a650c0f157daf15e2cd95079162bc93a6a8588e10b32d6336d79521a6788a38b50b50a9695af15343c6943846996ac786bcaf0d32f2c7857a862d68793a0c727cea8638b127476cb557c162af8af9a65e4f165426c57c6396a186698af91750c23ca18e11a618e2c4b32f24e8b58a1b362864f8cdaf254b3e569ea0bf38432cbd1922666e83025699232c674dd1c23a49d061d532f65fca903a5972f610670952b58598a90ca952a98c357cc70af9aa3a4bb133083266b585ace10e95eca1b7e054966b59431810b35ace166c1126784e85f95a708bd54c1c2b794b32a32a4b8bb354e50658cf19d344a90619a2162678bc85689d30c54cd132c2e23249b1626aabe17b6a5433c4ff0e11792c42cc3e9a213351c33c63ad628e698c3858ad6af95a0ad1d2de80cf5bd536ac156698e67082be3eb4a2d6c9872976ca8648e10ad34cf52d431e1aa2b4ab1866986a86a86d2c46886544999630cb507aad61a62c5952b55f3c41472c451cd51861aa6d9a62d65b83e88f16b2ccbc8639aa28e5a8b79867083556f54c16e698a706d9ad34d6b0d31c2618788d28bb6545a8788bb61cd503d5b335476d955e55f0b50d357c2ac638db5ace927513)
(k 9 14 0x36217b6c4ff0713ac54c73ccbb2a50471465c54cd31c53848f195226a08698e15c5af18f2dedc8c75ac3857119754cdc8c75ac65d5307596ab88488a59c230d4174c654a0af25986d8d316b18654c2fd4116a70a3e5682f45aa8e1b651c384eb1fea086198117b3fc30c5a9c2b59d20eb1aa4e87a85db2acb816a7a95a1e21a444c749226045acc30b30f95e4f5274d30ff0619e2568d29d61b62c234cf11b22f26a8c09d24e82cc9d0d95e42b4b53d55f047c491cc1663028fac219669447d9319f5bc30d812b42de599aa1662d4639d24e8398598e927491385ad0788789d6408c095a141364910b58ca95a489ca0408913ad9509144cb50e91333fcc08cbac630c2a6488758e91ca3c5951951e2c095a548a082a651b9e66cb196a3943565a85a8de489c20c99d23945e4adabec7865aa6186b59e2ca834d472a637ab585aabe488a58d9122336504619521aa729c20f130c186cbabe31e57c8b96b385630910c317b33c659e21b9244349ca152709fe468245ad064a8e2bea98d7ad6c0857cf10c93acc315f22e63cb5ac60d55ec2ddad3fc45cb58cb94728ce10d30ff5ec1923fcf157c0d557c699e26183c46915f324eb0788d23247f8c32a454c302a994776c30ca9385950af9a53acd4856ca985e4f157d9535289863c2a55328e5addb0a96946cd4b385412759d0a994e2bea0865c32d5f47c47d7b045af6749fe302274c31ea13a28230d1f0c72822a4e9384dd)))))
(br 120
(br 166
(k 9 13 0x2e26145ec3355f5e4c48335470bd9fec386aa7e0af93666aaeb68c48bc97b1ea5acb1058b0e162bdada07aaf2af96b0cd2f6b69362da1fe5accd5859f0d1b123d466ae2cb99d0c3b3ab686491719730d850ff2be2da614c4986da8728cd2da678c386199ac1ac6061ae2b197d05090f33cc396336428c5ad7b33cff1633aca51610af8c3615632fa19e45c7fae266834ccd2be1862ad6b0c32943fcb5ac6898354688cb19e458bd8234d943cc319b143152294c31433557d0674a1b4626c811fe468a535665ca3b721862d645c9b0d530e30e61a860c32947056b0b351c8d5c4cd5b42da5cd572fa60cb187f89998628630c4ccb33446bc67ad6bd845c68ac65ec34583625596945cc17944c678ff5ac35e19ebcb7e1a2be99b56433c66d6b099b1e619795b42b65e5596257b07fada18f21eb68adaf6619532d6c3867450d7115b2e6c4b1e2da3fd870c319ebd831e618b599eb6b2eb1b7a19214a334cf1622ec29ceb0c3ac22c4cb1860b332c678d90cbb3a688cd2f2b685f8cb15f39e6483fde51130cb3fd5334432cb115f31e13a588bc9a26187f96315373c5899e15b30ca98e517118f62454cc914a6c85788f2f2688294c333da32a4061ab2678af9626682cccf13e648c3867af2284cb0518549966187b1ab0c357c6793e0c957d5336419e539ca4d8549170851862748718918631ea992631254c619560ab44c578c32c42c4cf0ab1921568b86498633ccd34d81)
(br 182
(br 222
(k 7 12 0x19323ea98ff11f5aca3b622862dec79810ff47c63d790cf5ac8531e65d632965994345cbc97d0b30ff5bcc799754c4ccb7ab23267056b05e9b234c58ccf47d8903fd7934419aa99d6179344c30b8aa62faa38bcad66995a0b19fea08b799b56450419eb7ab2c78cb8d119730c6d4d31972f6678a09c5372e48234c319abcad611f19ecb8e88871b95e57f14b0871fecdade32621eb196f63c5fd7154d9d)
(k 9 17 0x32c5a8cf1b92b2618b586d19d286688678cb2c452865d8717d45c31eb7997286a9867ad65a8548a516272b1217d2f2a99d12b2668654b322e19ab58b79861472cc51d4334428edc9892d5610b119530e598b5a3e2be54d9d2143ac5f86889f32c54c729620cd22e589a61a62acc32b445c26cff18623eb582cd6b2b22d62d55f13317b64d7d17d5e59d06c8b11b419658a66336bd8698c324433c5acc328e5a8a631e2665ed6b22e16aa9850ccd51cab35445c5acf70b1bea1a252b3a066b3e8b8c32665acb30d91a633d1f0b15e58117b09f2d6505a909f2d633d0f1791a234d7d0d11a66185648564c1873826191f11f27cad7b433c4f82f5d130c2055904f8cb2d65e8196498fa5ac4096aa0834d3f0bd58c5acacb362824f90a0cf5acaf8c30ff7442f2668a51a2ac89f8c9ac6a091a1fe1a6618878cd57c34c668c35acad67457cb58ac96b1b55c59b1630a516a2f56f5046745ed4330d610710d31572f64d8578e25687a9022d64485ecb305ad332f6ce9360c35ed432f24585bcbe9865a81865a9b230abd861943225a911764c20429d6b040ad62d6ac95f14c2f2acb3a2665ec4cc47cdcaf6b58e8a8e5584f8ad0a71642b47916b1862d66c88108133c9b5c45c45ac8128e4499a6ab4a1a951c5ecc31713722ae5ed473341ca548bd88d334234b10d52b4ff0b13a25c451d7f3066a4664d68498ff5c43fc6aa825ad8711f3022fed9af25c4c08bcad6668b791f624186a191f19ac18b5b0ee58758d34fc30e7f93f07faf25bc5e59757c4fd6b28e4582ad6b16b33c49b26368618c393e33c6a93f11f0cf1962a46c9a51aa3e87f9ca1aa3ac6196b2d5a90c32d633d0f0679022c42c4cd9b95ac08d3fd7f306a983fccb983204b5ae22e216658a8e668b58b599e24d932241aab58548e519a7f8b5059aa619a7f95f0cd60c335477943346995a1ee2d48f615b1))
(k 9 15 0x58c8984686195730d6b2f67f861a264686191758d8926c17b2fc619fe1927582846c9862cc5ec618b533c8d05a9aa2cc618a111a65abe0c30c31ca14e6c9fe2263fccb234a909d22630cd303ad5f0c49b26186055f32c6982ec658c357c699aa4eb5a2f6192af8af9aa2f61ea65461abe65830d130c33ac2ccf534cad061aa65c430c67ad650458c58d6b0b1aa618633d6b6f456456517159186b58f56958903a4c30ac98658ccf0c31fe6aad62b2a3af62f60bd9366a96130c30c5a9d61a53026199e034995675b10c3604cb57c2b22be89a825ac8b8c334cbd07fb2a33c19e30cd50c326d590ac9aaa385d85d8b533c0ff29ccf16a5985a84f94e7585646549f5e45a9961925645bc59ac261abe2f60559aa53a8e57ca98cf18645cd333434c4cc32a4daae6a8b5b121362be0c357d950cf0bf65461ad6bd8c48c328657d6f3fc584cf830d5f2c2ca9d60bd30ca385857b57c32a5ad7b15f55c9b44c2e6286c799b55c32ca193313330c33da30ad1d2caaf60cf34cc4adeac8bd826d5f1a61a667caf9aa2d6c49ea2d62beb78cd0bd9922c5a916b0c357d953fc0cbaf2af97b15f56c30d6b26c1aaa39a6898a18998748ad30c68af61aa30cd31330c329450b12acb322a652c54d6f07a9a6b5844c33cff5ad7b1432de18f30d7b15b2f6c4ab2de8a991716f0eb56ca92d606795247d5365c19e26d6b5ec2f632c4f9a21366683689d19a618618d12d66786585498675abe17a14e758588b59568986885e91e3a4c3058ac2668b58713d430c47d532b4d36057d)))
(br 114
(br 204
(k 9 16 0xe105a9c25acacac61812c6b586985a96b13270aa616b3855f28217b4cca0ab25685859b0a1354675590cbad61a65395954ccd15328231257cbd9fe2d6b18cd37461cbd82ad7b18e5e48b15929c16e50430892708b323e50c3924461cb5912568e9312056ad65e46d0459c2334852c402499e32ce158c2ed5919a46b7a19a5ac38416f5ace12b458b7a0e15e41c2879a518361d6b58c4dda92b2ce8b1865d411635acff375651530a9b0e16267c57cb593218957cb5953344e16040cb15724ce1344354c48b7aa699ab21962c431c354b295332c604cf26c26d7b0cd0d551c2deb598f2be5882d4790cd2242d4b133c354569b6698558b7a8e10e31d6b08757c32c5f8a998e4982d56b089344bc99e1322b4db385131870eb56cac8bc8c495361d5f18759415f5bd9f5ac32a53844ccf17eb5857c5b34461d8f5ec3846a8d118e2ed333fd7d0669aa0b3354992d62a6588af8b194365450da31434cc57c65cb35ac2d43853318118115f58c599c26942fcbb5ac14eb599a8fb66067d6b66c66d5f2a62f6b2b66bc8604b7ac216e2d65bcff16b5f42dcbea8e58850d5f62457cb796b594724438439665e5531fc564a185aaca1664cd5304cd8f32e17d4cd7f2cc2cd815ac51c5f5532cabc9560ad24c24c5bcb71fe6a99b15f31e2dc8f8ff163296bcaca1b657d8906da3e594624705652cd6b61c51c36ca3b4e63c1cb745870a55e55f1335645f4c3861d652c45ec58b725642f6b29aab58cb8beafe57cde84cc892962deacb26a98c38528dd5f461c2dd6b6f5896756d)
(br 210
(br 127
(k 8 14 0x1832f6a68c0afa0896756b0b197b535870beade2c2a38678b718e6057d2da2a4669662de6dad62d62f6bc99557c2deb58dd2be2c657d4d6247b1610c1ac65ed891590cd5e4335330a929c2ec99614ca8bd859ad62d69994b16b61d6d2341875f55f17b0c73842845399ab585bd7d2f6ac8bdb2a0a718e11a5d8a63a2c3ada18e2d630eb6a6631e1b238585312b18398b690a17e2d65994322c5649b5ed4d3545343662dec39632cc52d1f2865e56d5041662ad7b0bb3642844d98e2be15a2857b30e30ea5af21421126682857b184334bc9870cd3a2564ad1e45bc654b6b0e52cd929c5fcc38a150565)
(k 9 17 0x2dc5f5791e42b429c50b0ab58469a211a2f24cc8730e15232c51c6d9125edb30ad1332245ad871332acd515f2f215615661c9b2aeb59f2b68b797b0ac9b35ec2f63c8366b5af6d894eb68b697b5e5651c906d8b71c4a3b622c2ac8d1152ca8d98b59f2c0816ea6b065942dc68abe26631c1e56508b2ca67ad62ca6dac60f957cc19470f95f429a26c568be9327cad60d318eb584ca9ac48b599f5ecc9afea0b9227e5edb313f6541415acab336998af8b7a825ac599b323c1836cc604b35acd18d9863a7e2a4b7a8236699a3e165704c182cc9357c15aa086c9666db0e16568caf8528ad1521f2c0ad63445ac21d9b4cd9d1c52ca16a6aaf2b68a38c1adab69933125ecc289faca5bd6b059adaca860d6d504334ce86aada2b5791a20f91a2a68992fac0ab2052a9a638bf1af32e60c8f96f07c983534a08c1acac783658323e1fc624b296d31d5f2dc22c468ceaca6245a8d132a35ea08b6af26783125b54d15aa08c4af229a4c9b6b19c215f1a6354b50cb2f45bc6596616a4cc5bd793025f87b05f8c39890b36545b452d7d5e452d6557ccb24c1815bcd35ac32c6a96517e21e2ca5f56f5ac604c72ac5ec29454af214a19d5ec559653345b41652f4569362cd7b1523e8668a958c2cc2fa87956b7ad603e91ab28b08ad38424c2a56b28eb68a503856f5acaf94b5f4b504ab025ec6746aada2f6a682965ed9d5b48d344cf16d0bb2fa1b2b2b0e31c3645e86794a2a421e5e95611e568cd17e2ca63ad61122faab83656f0a12f2ab9960d95bd6529cdb44c6243345faca63c12aac9875bc5b54105e9631952f25baca30e2dccab1216f30629ab196ea0abe0384ca96d265875942657902cd3f5b45b4c1ac6a09b617e594bc8ca8b093f5b54151ceb))
(br 192
(k 9 15 0x147067af6b58b5b361791b36759b57c33a1c266af219acbaa61137446982b5792d63d8568913e45e55929c11f57cc716e0c3b9aa987fad65e9321c21c231c54cdb57c17aaf8b71b675854cc73fc32ea987f99518733a75abe564a7058abe29423c54d9d07333e8f8a9966708589530b3624ff3444dc26cb330621c6bc5f90f0b35ed131b30cf1b670b3e2f61c26246cce1af6599feb5afa17333c364cf96631c1f270870962af8589475ec14aaf99b16e3e42be7596219754ccd8598674cbb6663d5357c13ace8ad2c4e15e457c7f8a9863ad62a67f8b7385870dd1fe6bc59b122c43855331c5d815a709f21c2c485e45e4c757c8faa6658bc86ccc3966af95334c2c4384699662dc5dad64c854c54c58abe7584dad62d65ec36c36d790a12f22f65899eafa260c3abea99fe53833d130a91732dc58cb996644d890ab2d622619ecf8f616647c2c68f9526758938457c264ff14a0ab70cab9c23355306908b08544c23c8f8be0d367c73384b18a507b334b13454d18333a11e2c68f8b3306af869cd88d3b3a7143e5a157c2f6678990a3a9acfb36bc85f4a394d2be2bec3b3a16238aa9866a9abc9a219b6746743e4cd96617b2cd7d51c3e4c4b060912dc7095330e1fec48d0b368f87c8e09a133acd844d9b715795ad6d)
(k 8 13 0x5ecafb0a3062c6af887ac65ed9d55ccf1872ac30eb196eb58b1836643aae539b617f2f2ab97b51d6d0b5ac60b75ac5ad6361d651890b1aa657d850b18c796ec98cd1835bd6518316f1b6af86d99754c4fccba8eb69d61732bec497b0cd5e45bcb186aaf617b5aca98b9a9ac48374ceb5265466abec282d6ca99a30e11666ac615f58cbb2deb285acbb18334e282bf9730d52c27258758c2d657cb99769f8c399b1aabd8bc8c196561c2ecd15bd6d3fc654d9866aa637ebd8deb121a6a384899519aaf857d870cd58c2d661dbd2beb787f8b5ade64d7b59461cc48c38b187cb0eaf8b5af6ce8a999b28e2c65bd5f15f61cc9af22de5ac58cc396f57c5bd5328e59ada2d62c6b68c2aae37abc85b457ccd33d7b53513))))
(br 108
(br 210
(br 166
(k 8 13 0xc309f19ea38b597b55c5ec2aee49336758f0eb31ec18c78b5abe7f85ecc19a2306306c7847cc355d6b16b061ad65ed8f30699ab211a57cb59613520b5a66ce8d998347c30675a863fd6d61c2cc579c230e758ff0b5b0e1baaf986e98d0870a8e60c7fb5e0af8f67086196e1864fa3e18732ead8618c1b0eaf86195f5ec57d736ac0af2dc4dab2334186c18ab9b613ea39c21b631e619d63fca30a91c21c25082d63e9c26185aca11665644d87095e3fc9514a67b021fe32c6d826d871fe5b88b95e2ec61c60c505af23e3a6d39973fc6d91731e518c386598711f31c5f9fe04da3e9995f15f50447d8760c35e11a7b96eb59170b70b723c638669662fcdb75c10a7f8cd1521662bc9b14a1522fcaf98619a7b82e2cba8231ec18578284379365b8a90a130c5f8b35ace133d63)
(br 182
(k 9 16 0x5ac5ad931831ad2cac38b5b26d8863d717145c4a38a090a26457c57db11655ad871332de6a8b183e4c78bd33e31e5fccd6856b0c330e5656f042af6604b7a8ef29660d5b2a594cdae604faae5bd6163c594345475ec5bc67d4b2bec182de61a82356af98361c63cc395f0c32cc2eca73554316b0e15042d461ccd1571366182fc8d0bd16a4d95e1f2334c394e6a8618af86aad666b621631861f2bdad62be5bd4119365457c6556b61d6147c19b3d5b31363262dce11d61762dc578bf0a7136c385bcc38408b73341f4c33e424c5b9472d62cce12d4d50e10c396e33c578a73347108d0b5354136469f2d883e84d0f90c316b64c6d16ad886cdb12342967c9aa1b33d264cd561c995e427c2a4c30b509b204ac8c33341ec6189f1d4b51410c326c19e5a9663e86187d224e11332822fc5997a19a0bd3347d0b71863845ac5b99a2d651c9b2d4f9061aca6e85b8c31d6166708a3861aca2cac38b8ad66685c4b737419a7c9591472b25ac890895044097ab08ac9411416aca396b2940a9125d117b0ac95e1966686797b26c493e47b845cbf1862a40c391e5f8925a9c2468898bb0e152c5e889051c9b0af96e4f96a17111351cb59593e48d09b20430c6789f08d29c89334d50bc8ff59417e5a85fb367084d9aa2d614a70ab203e9522dc31c5b9362fce10b73fd411832be5c4ac85fd63504eb2159d)
(k 9 14 0x58cc3058ca530c5f9fe44c142618b58899525f82fd132d4e114b11e708af9fe2f27ab3e6a452d590385ad5fc60d590d6afeafac62be061afeb5847d7f1d2afb5a146acb0233a564565896f49d0e90c09d258cc314128e758479bf3522dcff074b0211a3a4bb296ac97a058ce145d9d09b06391f2dc7f8c36c56b0b5063ae2618c38d6ae2675b157c285590c091361c56422c469c2b58b196ab082d45397957cb58af85b8cf26d630bc91ab883fce12842745e48d0b59c250ab26a99a1a957c45c30c7fad6b18f519d0c33a44cb026e8618b78f75647f8284af17e2c65a9c20afac6cb84d8b7ad6ac867859ad633ab18af97b3a4a58b5ade89858cbb30c5ec5ec9b2862dcff2f43a4cab5a2e230ebc84288d1423fd7b44c2344784488528c30ca158ca58b596f5659d089851ac60b323c9b5ad63384146b19f2248bcab2ce8a18acb3a655610af8af26c564a714b27c44cb19426a8fa09b50c15e29c8d354f533430cb587f826d6b3342eca18cd1d261ac62c6ca8f537565)))
(br 192
(k 9 14 0x7c8e913e57c7c8af98630c509c257d530249c216e30ca11a6acb3a4e8132a99612be70b5a1596741b332e4e97b6745d0bd3a5bd0549d2069932d68af9533849d1b457c16e2e89928430d1f0a99fe30ce937457c35eab86557b5ac22e70ae217f30c8b8a71a733c274488a96555f09b04e95b30ce15645c4af89b0a515227461cb59172f2509c2a9b3a1875acbd8b598715b6555f584cd17130e059b36deb3a1711c266d9d0af8b35c44caa64281b49914a132294f50a52145e8b8852ba2ce8356c3abe0da2156b2cdc1060ccd9c2b587fb0e30e2a458ca530d1f0851972be16b7159b30e33642932bc8384cd947070a2eafb3a19d68457ce15ac67587073cb315f744e188ba96ceae2166385613356d06d8c38af9f2598af8ff6244dcbd850abe61ba63121fc61860cc315e2ec9516b61daf16b0c357c0a1384b598627d8747c1665e55f336266708bc96d15f266758ff039b0e2da999c24f815f264cb15f36cf51331332dcbc9c27c82f2adba61b4950da8fbda1424e99d0e12b666abe5ecc36ac3acd399b31e30e7f9170bd9ea3fcb685987d1575e4e11d64f8708c196e45c3d47096336cf916316e15e8b9471fe3d8c391f2ae2e2cd97b18f2f69b95b30ca316d095142578c49fe2be618b58af3dc26e548cd18f2541f42842847d183254c30951667cad60bf2be5cc6187d33442af27099e16d55c47d9704a986c7833a7fb126cc142e4b2e33a698d9af2c386c51f18561c5983d5c536236677ce9b5abc87f87f8c398670b3aaf85f8eb1793fd7354d4d)
(k 8 14 0xb5af657d6104d9426a8488a119a3a4dd0dd1d2de824458ca53fc2de565a71636cc52d832d61d61a75e48b9593855f3359d19d0b716c6757916b6f416c385375647a81fece9c25643fd7b0a5b3ac483859d1baafac6468214ff1863d42de214384b56748d18717630ec983fcdd5bdbd02965a91aceb5a1793ba0f526cb3354192c38bc9c2374851b35840e116ec394b2be898af97b0af9862d48b96b3856316b5659d19d2f2a199ab28ac8d514b54cb58ca93315731ea998929657d433d4b18b993f2be52cb319b2be8fb6622e16e2ed4310a2865a8b1a3e1611b4294b5b12214b31fc2966aaf20eb57c5fc45d5f2ca5ace118f56452cb5b12ce84c99b065dd12de61865cb79c26a99b57c16a166b59aad688f85dad65bc65d93624326ce8cd0669aabc8b30ff2ed6561d6d)))
(br 102
(br 192
(br 166
(k 9 15 0x6884291f1a6488b58910c954c618214d30912dc27ca908f2f257cc736c589ea14e344f71631a62c616e2c56d2be8f84ccf926c23ea995215e33c1465889d2dc2dd5f1a6192548fa196509ba09f54c5cccd8cb9ab57c14e528c954d7904faa651c2dcff4cc32c5e46395f162548b195b2dc60cc785657957d7b17b34cc33ac3dc678c719b0b333cb9af21fe63cb5aa6366c384d9362b45499e21e5b8c70cf2cc2cc33cd32c463d530bc96e54c2845599e4585bb0e3e863cab1620c254c9f1531ec54cbc87b11e5185195e6885782bc21ed398eb58a32ac31ebc8b316b47cb717b0ad33a28eb6b064f8cf84fb5a7f8b597d31e61d534cc54c19223cb58d257c9d0ee30627443d5304f84e90e64b1e5ac27415cc757ca1157356192a98548ae8f83e84d88732c27c770ad23c2744f8ce9852443564e93611623c27c690ee56a3e308508c70ee1ec18e8f96e58809d47c61162b595e2ae43c3366bd9f2f614287ad621e284d5afa0ab0ee488d187b2f250ab22bccf30ce1)
(k 9 18 0x1b630c2f275aa616e1525ecaf9ba28e66cac95f0af95256457ca130c152619995ac2a62be619428b83486388b22e5093a70865d5302a59529d5f3ac54c57c54cdb30c4cd590dd5ac8b86385087b0ea518488afab20b32456b0db284284b5959274c338449674564186a98ceae2cb867ad626c5ad7b0539d611630c8f9baaf86d9a62d60a154c8f887abe0db21e8fad611624436ca13744d9867095a1d61d6af8dd2f61f2698e197b15312232aaf847c9d564c3385610af9d62f61d6af9520a15ac1162c89985fa2e5091f2cc5f8a113613621cdd2be54aa60bf2be356679426189d1f270857c519ba18657ceb09f11e1ba4383745d05d45ca10a906e9524386790f28c4f8fa22e2de6acc3274142274c32c4e11242c4758b89521d64d823cc32a66981f4a906d3e40ca5885210f1f4458c30e447c4789f184e115f2960d157cad91e3821b659ad61b650857cb59c28fbb22f63ac3826eabe1862dcdb1a616b0b13e47d10f16f21ea988fabe6188b1a270856c998d13846555f1a6acb3a5686aca10eb2d652cb308b47c296709b63d47106acadb2aaf870aa65ec57cbd94e0a314a709a22f63756b5857d17923e3a2c28bcad60ab5e436d1f684382afb0607136d530db1d6a3859ae216216b2ac1f2e8b0e1864ccb5ae256bda0f91225b8a99522a62a6be94718757c6956b37451ccd8cd8598439babeaa62a648848abe1662fa684a95ac1a620c45ca31d4b117d28e4ccc38bc9a55ac43d5f2b45e467828c5d34455d1709b4cca516b1a214abc8afb42429c2058afaa98c3abe5c4eb6741f23855f2fa0e147d6b5856d))
(k 9 15 0x2a617954ce11472a67f845db92be2a6c1ac62b62de655532c632a61c3859d57cad0ff19b3662f6ca9632b56b1170e130c29c384c32b55916b2f633aaf8afaa6d88ca8caabe2c6a9853870ad6acac21591e4bc88b9023dc204e116a2c6488205130e158c5ad5967416b564e108d1b657d63284d50afb3a07095a68ab20cf8d344cad0e133aac850d532be564eb5bc22eac95319d1950c344d87068b3aac95b2b55715b33a1fe3d56b2b2bd854c30e5aabe5ac2855744c30d591b62d62f663826d790b150d573d4d55f45e42f26a9b157c5e57b2862f61462359d16350cdd06d8d55ac619a60b716ab18bdab27b88b96b060d3f33a63c43d6f5ad5919530e2de618de97b5ac21eb789b98f2be61d7b6746f46aaf28986185ad0f2b4102324ad0ad5acb515b33a146c390a16a33a1fec3ad60cf2b4af986bd8488618c7ad6bd8ce96a6aac67085a8ad99d15f58d790c19952c65b8d293e36d8719532e19761cadac60e161d6f30ceb5943541226aad60b53555f2a622e65cbc8af98f32e18663d1f06aabebcac615f173594a3b2a2e6b5a7e2e65e46a88bb1eab8b288fad651d7b0a5b0a5e4ab97b6c5b307a8588d137410ea19952d67087a8e15e4ad09fad6594a994709fad6c7ac22de0f27b8bc8b50b52c4e116b244d52ac3621c21c26a9661fe8f8b1af2b28bc8a188d382b79970c347d5f16511f2cccb8384b33556b61c31c61ca317d30e17f54cc795f30c5ed0f2f657cbea3e51cc39575ac5bcc399f16f55d17057ca56b4be82cba2bc9c215336cc78b29ad16254d6b17d51c345593dc2fa57d790ff2b2d1858d5f61ceb6756d))
(k 0 0 0x0))))))))
(br 108
(br 182
(br 201
(k 9 17 0x2dca198b0d559445d730b763c5bc5bd170cf60c33c7bb1e24c45cc793e5ac3e4bb96f2dc27c31e2f4b33dc1fc5e8a51361b6599ca5cab22c627cdb16f33c8b852aee2dcb58d58d533a5ad7913f63c63c33c9b15e2e2638cb0b936c5bac6c686783e9b624c33e47cbfa964fc2dd6f634b31630c716e8b8584a533c58c58d8f1970cf45d4b24c0b92144ca966d82cd6f17752d590cfac663d6b69415eac89f09b1632a4b7042b5a31e2a4c399f23c930a908f2342cc9316110a4f9b6b49c217f33c58cdb16530eb5867aee16e33cb085bab608f33d6363d130b70b896e5bc2e25bb1e24d830b707296eacaee2b64f86d89f31ea99d611e296ce8c523e18aa185788b08f1432bc5b9061962e2578ce976b9824cb70b7196adb0e0e120c4997ec784985c8539961362a4c714b2bc584ad96e3e817e61d5b296e0833cb517ece91e13227c4984c9d61526d85f936628b78b8865b1ea995b0cb34aa5a3e16f29c578b750c5b0bf34a2eea596f0e09aab485f99b296ba8336ba99d52cb496561d790a1ae662cbc833c5fb1e126bf8e5b0e65d9d58cff)
(br 135
(k 8 14 0x2ee5ac3c459868b4a6141265997a15b2dce50f12de2f2adb1e050ccf63c932d631ea9863cb336c5bc6e5a52e263cb758cb906d8b719d65ca90e529a58db105c84998a2d457a96c685acb7052b0667b1e54b3a34e6286aaf2b185c842952b482e427ccb60c6789352da506984589932cb719e2fd6f38415263858ca59525e4cb17e2d4628b49630af976ba84d8cb52c31eb19692a4f91e2898b18b1b1e4fcbb96f05993e2d2548b496e35a18324d752c6d28c1adeaf824d752c65bd530b79722de5b8548d596369454c4cade598548992fcdb3ac16b6958731a036952af889aa6b487c833d9d29a31eb4952b182cc911610d1634991532c6528a95bc29cbc94d2ec5d40fabaaf22f22a5691795bc5dca196f0a531ea984dab2598369752e230ec28c796b2a54d05adb9175675ad1520b5b2edcae21262e21aa598cb33c314bf63d633c4c3)
(k 9 17 0x2cd6316b4fc6342b6d2ac6c7861ade0ff71c166b1b1e5ad87067aea63c5d452d5f152f98d55ac7f8af99e2eac782a45aad24698d1ba5d83fd8728e08d2a58f6942c618a469863dc694eb2f431ed2867d4b27e63d8d5c59d056cb52eac784f8354f12de2ed8f3145bcad8ad96f63cb5b4a09f4cc3fd1318f54c6191e0f10cb6345dabe5bc5bcafaa605d3854b2cdc115f1661712e452cff15e678af96f2e2618af9762be63d8750c27c15e7099e29a63cc39711767f8b79868f8b18548db8da35575175724a58394d55bc624bf86893f2a42cd850c51972cc618da3546156f0d563d690f488d0eb534a914b5c452c3fd8733a30ab784f8992a4c5177161296bf8bfac638e6ad870758f758d8f0c31632ccd58b0b1eb7bca2de2c6c798750c16b2a4e12e21fe72a3ed28ea2ea56c2041c2b49ca3443acbd0b4b1e9998d6942be758ff15f62d870ce8d2b6e3dd8f0ff0b333ac7b0e57d630b19c216361ceb5c463447c6ac6158b57c1f5750bf0e557d870c397eb1b4a39861d8b02d55f62c62d4d5a463c57cad98332e63d691c918f5a54d07fb0e0af0eea6b1e57d6369434aaf9635d4a916305dc7fb8a3acb190a6c458d7515b30eb08b197ad2850d5f2eec5829d873556f024d5b2be5cc5854d394395632ecb70b0b4a2c2a58cead218a2965eaea16e6c46586a9660db3145785996aa581746a96a245690bf0732cc584a687d3144483143d0da1662dc7d26452b4a03eb4ad896916967423434a598cb1f54d2a4e10db0cf1832ee33aafad25d8675630af976598658658cf1b65db1e0498b7174a95e5750ad9aa19e33aaf86db1eb1863c6d5d5a505e99e09b33caf0ba8d533cb31761ab51c67996a5a2605f9265a89914a1f417e19eb195f5d4a68d2b0e1162be318afa2656d692a4584b48b4a9a29a16ab4abe16e2bd632ec2b661c50d632d2c7858d872b6d28baaf22be66c2fd872cd6f30cf9)))
(br 166
(k 9 15 0x32eb596916b4fc5a54b16950cad850c8b2e6af87095f0baabeb995b284384b2863cdb0a934a5bad21522d2d2ad62966c4d28694e15a55f0152d29c2b495f30c1c265d6b18d0b75d43c45dad2b9828636663b7e498a3176a58b98c357cff62c15f5d4b71433166d85845496e36d690c5aea52854c50d5f5d44cc31299976c385b8659652e4624a18b76f5690c4aa650d4b3fc1e2ba9a531a0b59972a4f15a4c30674e4b2e5ac32d792962dd6906da9618352ca52d62d6b4b4a0c517167465d8552cb5b1a70aee186186a18789360a93c4638c32a4508bb3fc5b89b1f43c4af833cf12a4314624bf176284ff16e4888b87faee186c783fd4315265ccf0912dcaf1433162c2c6828626dbd30c21e61b1a7882be43ccf30da52943c436c618b72a46455f0f10b30b732c62b4a57ca53ac36c7f8d299e21e618a1878b1e4d830c678db176a191a087b2e5986d8c319ea198b2a464415278b6aaf8af872b22508322a18c5ac21613ddaf152d296e12a1425498a5c86d465d9d2e2644a90c4b161f2da8c5857d8b35e1776bcc5b1e4ab22316629610b5bd2322548679f232eb88c5ad2ceb4a39a0c715e7f8db6754b38563)
(br 198
(br 110
(k 6 10 0x5bc62943142af99eca946b196e2be5f8508c532d6f0638c52954b0639362dc5f862996c99fe16e3fc42832d9318a57ca50678b763cb19760cf3fd4b44c2dc528af90a186163294b75bceb)
(br 70
(k 9 14 0x2be2862becf9e50bb6f4ff18f3ad610eb5e43ad5f32eca8d29935dc0e65c8bb0c33c4c9a262fe1e24e9a51a52ee57c3e49d67456caf85d95f61430a6e55b6958f5640d6314d50bf0c53546748564c214c9ac27086585199e2fc146708b71a6ac8ac95e12a2d662cac9c26185b862cc315336dad3ac2e630d5b0b9ab613a61abe316c38b2a867fade0d35bcc98c9875ade0e12be4296f564db1933fc44cbb4fc2ee6d8cf196042926678cb17736c34c538f70a132c5d82d99e1a2bcab25c849850ccf564af0a10689261264f88b14e5c8528b92d424caf0c51ad384529960c9af25cd892be5d9fe09319e6589b0bd28c538af17634d1352c3662b24a9aa362b88d986792a372b89d23461435cccbae22e21cce9624087afec49d25cc2558b065d895a4c397331ea1819ec7a8662cb9ae2da8dc9710deb722e66885bdbd14a2ece562439436d713a57905796f2862e25b8bb354354254e169464caf8afb4a74b2216b2e6628c3a8619e7082ec5a8cf50c3123fdd33143e4cb0853858f5842145c44289538457c428d156463c15e7099e45c7f8ac98f14a5bb2615e17a344c31967883fc8b95e36d4b089ab22445286795e3fcbb67563)
(k 9 14 0x1fe1268b8db0af2643147093e17758cb715b09558c58c57d5923eb58e90e10c35ac2dd5f5844cb4a14a3e4705b50a5674564951b533a2b24ab4a172136284b712a7090a15e0c49ca5cac614211e628bf0e52dc62d853ac3acc30379172cc578c796b06f2bcc31962ee32aad8b0ac6614c596e7085b8539b62fc619feb7836827c6d3145d4369860b914a629690c55644db0a1fe4a8d33c41852e46d8a5564b19172ee638a30b327c578499a608f0fe5989f18e284254c29726d820cdb0fe2bc4f9967085fcc744c38450c284e136c538b509309307336d9331426caf05786d13e709967fa960459e24d831e678db50c6455f2e42e41e26192636c30ca5314694c996e11227c7b8a58f750c6288b9a62dc3e443c26d633c412a274d35bcc30c48f110a4d86199150c36c36cf7314698214f72dcb956418627cf116e18f2ee4fcb72a627e698d2abe4286b4af9b62866b46b58b2dc3165ba7eb79d60b76946986d84299ec983a55f2b658cbb0459867882caaf8d333d4b44cbd)))
(br 186
(k 9 12 0x14b32aa986dac6584a598a0db44cb18d29d630d5f1131866985859531658cb715f31ca5a265dcb08549536f41526b5d11f2b18a99432be58c7c8af95252834cf115331654887b822267c95f6559d19310a326a58a10d298a57c3154b0c53c5850af1867cab221e618af50ccf18650c30d5f26c36c6785f8f930ca90bf172674c51a50b890a2a4f72de5b8a182ddb37343e43496f30c3c59d50d433c4674f70f7314698f90f72dcaf56457c5b8a5069b6e2be39a5b8acb3ad290a03f90aa395318358d93043ca536c618b896e2bed6ade14e126a385398628e4f9e2758758cf24d6533c459360bb22ca598a34c24c6195215209b2a4cf64c1122be4899e1a62fca918a152619f20b19d6d28bb0c22be5496e8997a0733fc62c69c61b9ab185b9d63dc18ab099615f122678b785c4b72a4eb0549d650c58d5f2942dc58c6595215248857da71972be6594a7f8b09530bb2eeaf8314bb58cc37443fc8987f83f96e6d4b8b166442a4e962430d4358c5a547061a86b2b7a2a62a6758af8b70af9267585d986c78b7852b2631e5485496e7f83fc61a866242e65d87f952cb85dabe14a30d6f58c31c658f91862dc9d654dd)
(k 9 13 0x113244694a50b49e23262f2789d6ca9770915a4b4b12de9e215f2959914b694ff05b0bb4dc31eea8bb5a43c45db7a2ee51cc994b2d2d2ab20bf19626c54b2652c52c52ca9694e10ac9533c49f8564385770ff44c52b4aa583fc548ad98678a261fec9b2a2d5130ff3541e5a514b62c3165995270861873296acad24e82c25c9690f12de62d9516f0a5a26b49c26f4312a596931617944d616949d6b41e2af8549892beb483ad69169695590a5ab20f71d2acad25785acafab2618584d29d6186b49bd62c52cb7aee1862be564c3b4a8997a0ba2643ac585996542a4152c78ff6544ead215f2c29b94a18956c63c74ad2de9ba0cf05f9c2428e88ccab22e2254e16945dac62263fc3843fcaf6642bc5dab2a582d47095964cde874b4a2145dad22c617756418aacade16e1d2898264674852dceb16b1766182ddcd2e5636942e45bc675a53ac0af674d51d2acad25e8b182144c92233adeb321436f5690759ca2de5a48514364d9537565)))))
(br 120
(br 101
(k 9 16 0x7fb26568c989f08d30c6795234a4cada1a22be5682b4d1132b6ab20850c6baac2972564354ba86a97564d6d08d13a6985b44e972654c28b6aea54832654ada11aacb3a2c8bf8b98c4a9a548b995d1735355f1bd1da32652c7156914b5d487ada10f6f42a575534534c48d319557c5a487854aeab6b1e0a96f41d6afaea655735e457cc4863c9f2a45e58f16a2c457468986b485595318633ca915eb68af8458cf17a18f2a4d130d630b4abe17ab683caf2624204619527580b56b41fcd12bab6ad216d1e57909d16211268b120afad2366ad8bca96b6865cb6ad2a68a699757465cad8bb58ca93fc2f4ae85748d34456ab2ce8fa08b06558d22d5f0b92d55308b1691531fcb908919e2644096ab68498574d154ca9068c8b5b45494603197a0c6956699a20bb5b55d2e5591771fe51caf47c19d2d22c6c49feae87f96353417f3ad531532e454cb99fe16f3fccf08b51c1fea982acff33c33c2bcff62433c5bcff18618651c67ad2458a5af217f64c64d6f5642c633c2ad6f63d0f23433c2e2b195d3fc24c5c4ff54c30c534cf2a6c787f845a26a3952b684f8b190e0cf3522a56d1b302346f33d6343c3b57708d564c30878696745c8c310e31e4fa26162172468469320fe568c293a07d116234cf2a461c29d6f10e1fcb53fc1720a95d57979c575bf0796ac6cd470b1b5ab79d6af88985e8b954c1fc2f4eb03f90e5c8af51cd32cc1b45d48102f5691f409f44c7f8c308990287ad2b68b21fe5b4618618b6926759520aeb125d4a9089b2a5b424cc31a93fd691a425c64c690ea1852ba2746922c266898af1d6408c6830c67b0a5d48b16d5745b4ae9023cab20fa31230a43d612344e8768b695933cba9161261da0d255966ae83e89d08d0fa2755d2da4f85a4b095d1f44e97a09343c63c678ae9da45a9a1fe24ca92e4c5)
(k 9 16 0xa19fe2ee08d2d4ff58c16626d632da3145aad608b3155914d0cbad658c9f9775b45645357750c29430c5a56b0b48de5aca599e3e9522b4d10e90c55641e543354352bf8618cf5dc449a61715b450c58c2a4b95b40852a4b9534cf0a91aa618678a393e6284489f067ac6de8f71772da58d4d093176569a229a2d615aacb7a69b1e02a42d54333d8f24caf8bf18a15e37a0fe2bcb934c214234de8b6aba5799eac8b5a2616d0c50a90d24f98a2c25346cd791fcaf976499a218a10a5f9aa2c65341a95b4a90c6b5264d432be5999d1662a56d18a34e6345aa861cf13ccf96d65c2bae799f57c2d4d395f1fc9333c2ac4f85b43454d2baa1849853493224a933c5f8c50a19662ecd52bcff0af92675ae604695e15d2e42bcc51364f99e0628998c557423559189352b695f2ecd502fcb30b327c5a493156ae81a4c517ec69a208d18ac695f02e4688c5112c691ab481465a4a922411622459ad22e4214a92d56d0af85a5935b4b55d41a2b49a716617226c2bcab1732ec172b496633a548674a9286624912242a4449460b9a8644828c672a4286b09725aaba679fe04aaee2ba2b4598952e4ab19e69a3e0b333c11a688ba96933c748ba887867a86458b4b52c78ae85cb7a31eb48af93e26413627ccf13218f3443449f5a4264d543c354b509909f33c6a916b69860d52bc1ee4987b93619d01a563674f709327c9b0930c996b674b32e6b68bb98f50caf33c2da2de5a5772bad499334c56cba89995b5b4b196b2862b6af84f99e11ab78518b6ad212218a34857d63286c78499a6c68bbaded486745b4cf2344d8c78c1aeaa1a1e61ab211a31e18f2ad772be31e62d4734c2e4ac8c3314748ae9750bf15e698e91326aa260ac96f21d530ba90ea38c33acbd))
(br 114
(br 127
(k 9 16 0x4a94316f2bec285bc50d5f635790db15f2b216ac699e3757518d2c631abb9752f2a683aab19992eaaf8398c5ada19ea1b2627e0fa5d96e29a3442eab196d14d5a4cf0cf374a90e11796346354318b5b54b0c58bf38465cb31d232e54864d8b5b4a185b99931a31a27ed599739e3745db52afaba18e2ea52ced0afaea152cc9592b419eba9ba3223261725b8c217e398af88d08d58cbb18952d8d15f0bb0b95d45f8dd2a457d8d05c943312c6a96a69421d20e950c50cb92beba8bab322ea2c654b2a1daac850dbd1c2b48598e919719ea182ccc70b36355f1cd12a70aba1aa152678598564b32dcc9b820e15a58b5b4634548b90ad5a4392baadaa690ab982da708d20e15a41a56d24c384b49360e12da598a52a41fc2d6b68b6a6619757cb6aa64d85e4b9b1a49a961362965cada29624d693841a45a48515f2da4b966638639462be5a4b084999356c12ab98b6ab65dcb5aba5bcb704d90a18ea595d04889e0b64d9521c22d48b0c9ad214e12256a965742ea3c96a0ad9c2b48b52a49316905496aae85aa965199e05a43fa862e8e12e41c25699e0b9384284b9abe6384a81fca72e42e4a32a42545a4a909361cbf36c5bc2d433ca6ad2b594b2b60d9a9631a574b4ab6c493614b326bc869d9316a4c8b92d219336ca90c722d6d05d3662d40b5575a9142b996957c2e6ad9750b6ae6ae8b595b5a4b7863abe5b9768f8634b92f216e01dcad1e4634a12dd591d215b27e5acb71aa36cb96945e42b456cb59632e458d792dd9716931a1426d8b493f176638b48a11a93a43165e4b71b65cac619936c5b85d9d25e57357c214214a3064d692b45999e3545645985caba29ab48a5af2284c70b90855a45a56f2ba5f9c218d2d25742ee56a961a95a56f1692d4cf0538930c79462145347f2acdb16d2ba5bc4b9662dcb950d65)
(br 117
(k 9 13 0x528a70d992e574b30bd183594c707093f31d7309fb1623cd31932de2da2be5bc876ac21caf96f5cc1c25f85e89334c57c2cc5090e65b1ea985f8a11771832deb998f2f428458d79061ca55bc166b1a1ebb99630e1968782f265a1ebb850a7e2ee61d6f59431e34c5997a3863562cdb317960cb199627e37e336d5aba60c574930b31da2b250ade2deadae635250cb48c3b162eabcacaaf96e02b5b32b65bb2a5dcc59a627eb68dd594594575590a19a6b48ac9695b4bd17915f2da5e49318f2de2f25b47d16f2ccb715d28457c1bd6f294cb51c3b4c694d1872fc2c65bcb31532c256451d8b34ca195f15f13f5a46455d2a4172c88c89523dd6d2f41c25b57f04985b8b31fd5d14eaf8b486a55f306ae8c5ada9f861c1fca12e46b457d3f2f56f0a10c2166c389f8fe2945397eb98132598e92f41d25e9423665f8308a71263b4b795a09314e428bb8d2abe3f9931635bc384244b714250c5bd5f3b4b91770afb2a749631635e45dc58d5f62c5e56d09128587594db)
(br 112
(k 9 16 0x59b0a1595e48518b2a415267a9a16634c6a4b49595742c25c8d55bc0cf3545cac615f2cc6389f88f2e54b18b2d21aaacaba4982dc9b0b4a9a5c847962428c68ccaba53457450d636c4a11990c2b323e44fd5963414b3e5990b19f2c699e2861f2b69636c43165b86d48533c33cb315909362cbf0a59221a45c9b6b495ab285c82ccdb5bc21cdb0d31fc4fcab2e44fcb718b2f2638a595d33c32631aa599e5685655f29610e5496622e2da308acaba5f9260871562da698698fe5c8c598e2d227458cd129a2eec696d0d32be0b95753f62cb70534d331a5b95a1da2ac31a569635e43e8b68569dac5850cad254cf18d29a574b697e428614c694d14d10aae9b61526346354b199574cf1591a9594c28aeb1a2baa698e10a2a45655d2fca15cc1a6b78c986dade61c6a47c8b50852a43e4ad0b95e5a55b4595990d30b52cc26ca50f92b4294bf06995a5c8598db1a6bb85bd771772141a6bb8e65bb1a14734c6382144995a056a8e24d6d2a4cf0a9054ada5c8bb861d6d2cc5c8bf2b4db18d29a15ab696eb482d4b492616e2be4d98e2fc24c24d690548e65f8274b72e4639b608f52cc38c799e17217231c9317e6d9470b492a5b9a6c5a3e1732fe5bcb32ba2deb28ae8cc879594a11b32be1dab2af20a99dab78b78cf2be2f22845bab658d8d2c204295a344e2af2b486c4ad2d2635650438cf52cb49c90a130ad2a9a0a170433daf18961468ababb8b48c78308795e58d0ad594aeab22de11a2de568fe13224c52abe0e658ca90872c6678678b49ab37ab78d58c6b1ec981a4f914a2646ab9238a356594d56946e4d2952bc836c5691a2dc5a48708716e4d8a5969152498369b1264694e48a92951f5b4cb)
(k 8 11 0x176af98f0498ed0c59265b96d31c17aaf97eb28b797f2ee2de6a4bb0872dc1cca11fc63abe0bb1425d9691fc63abe1971fc7b85dcb58feb796eb282145187b90f146b796e2ec5d4b487bada54b1e6d85085d8fe2be24c2ccafb6643c9326656cb7b1e1af284bcb065b8d998f54c60cb78b785757357cb68fe0de24c3f9526d9961da5b4175286de830b1a5e96d0bb9631695bcb72be0b35b4d332d8f0c796f5a45b4a18b69a62de5baea16d5bc70d5f575730d30598499d262cd35a434a69b1a50c5bd6d59559))))
(br 174
(br 72
(k 9 15 0x23e5944c82a4214624af8afab28f98e68889847cc49fe6388f8c517aac82ccc72e4166548bd1732b2508b92ca5d857d9916d0ff674a90b3624b533ced1653546981775cc58cb92b22beb297611f30cc73b4db0b333cd78c49975fc5fd8d0c4aeedfad616618e2dd773fc5ad8316b31a60d590931a6a380b3674b529a1a62bcd55a434c2dcc71b64c8638c55656505a85498ece9420628b30b310acc98e2fc579320b3664d30bb9836742d45786896b0fa19d29a89963284c585096663b525486986297e0af314c58bb87d3163154d0c5274c7065cff16e62c5798e59ad20d115f284628b3050aca57cc1b3a6389984eb065bcaf565733845fc5fcbb9470b72fed58c1a7eb685b8b19772de3069f9b6c48b7a8618627e0632245485996ece9b6356698c198eaf851c51c5dc8f3859d2bc2be24cb916d16e2da6e9432f40a957d3f31c5dc2f55f34c2b25f8a10a12dc4fc639667087f8ac9c20a1384db315731591a92645c82f4d32dc2d46a4b9132306b4abe19d57d43594eb)
(br 78
(k 9 14 0x758bf8ca9c2d48c3997062a8ebfa261ba3ac5c8ed1422c2614e10e12b662aee0af9b6c58759856542dd772f436cd48698db6540db57d950e96a513034ca944d7706d9d622654ac6169152759861ba1a9374a905dccb98e30ca93841126e8d516b0b596e3fd7717751ce15a42d67094702a59731cff3a4af05a4db3ac6986383c831569384d50c53ac2ee709d257ab21525dc2dc7f85d952ca82a5770385850ff374a95fda9065cdd195384ff0a994738454cafb2a89836c44ce15fd775a438457d691890e4b86709695fd5932d9d0ed0c73a43a469a261a6ac8af057cc73a4658c514335457c629ba7f86989f1fe0ac94214263abe6d834d3f2a45a4ac8b92dc57c498b73141b6b78c6abea19d633a724d88a904293202bcafa9ac29723c9590a131615331cb316e050b0aa697232e65952d48b59592ac2acff1e4cb9132d64984993e6382ee65cc73fcb595e0ff3162be64c9315f284c718a6d8d33a42d59712a1566ead6254cb95e18b3a4b931c2bcd30d318b2a462cb92dc3fc5798b2ee0ff2bd972cc22c2e4b716b5dcc507f98a5dccb8b332d6938573036c62976352352628d4b122fe5cd5f31ce90c516e2d6549ba0c53fc76ab21d23fcaf0cb1ba2e46d8d35dc16e6e95930d1f)
(br 90
(k 8 13 0xa944c44c89047cff2a56d07fa3e5ccb9058d5f2da2dac49721e4cb0b2ad62bc30c3ea260bb1a52c6638fa7f8bb18e50c548c53fca3b2a0b29633b44c98e23e619722ca30ca39a6748f70ff0bd34c6284486293216e548af86198a5c9967582ee34d471fe2ee3a56b0bb96662c7491a3c8704b4838876b0ad89a93a47b46a4e919d1d26a8f226416617e7f8499da38207d5a5a95ace92e43142cd85197322615b11bf67442b32b280793b4a39d21da5c84cb32b28a92842ac2acaf0468992bc314a31567f86794210a14621c4f942768688991420cea6e5a4b190a5496e1660b331c698599a254862c851435842ccb69aa5c8af9a758c352598c28a1185315992642c61fecb9132d6638af18a35a5f8d33a4935cce1)
(k 9 16 0x3747582fe8994218e52cbb9852cce106e9fe62836caf85bada75827e6db1228e5c4b6875aeed489b85cb4a5dc5dd973a5132f42c62d26199e23469824ca391a708469ee1c230ceb18a34450cc18d30d34cc899631fe070956b584ccab3fc4998e126759ba0af3a40febf90f15e27c57c6da7e75843ccf0deb2e57c64443c4f8fa679d234c0fa879b62da27caf8e93ac3b436ceb625132f416e126899d60b19424687581fd9718e6d86796e51c7d3843acc50e11133ac65c629fe6e996ce80cf5dcb716918b24cd30898a133d7709358c5796e638bb8d30cb0ccb2e32e665132846556331cdb0bf98e2cc578b48c7332bb863b16b59c22be1262cce13b42645b829a428d6163664950851f4e10952cc6285583159724ced0c52ecff0bb0b19da6d8d11a608514218e3e969534e12e40ba5c8638638933fd63013733c7fb7a3e85d90e2e5972be89831c69a265dcb195e04f96b44c59849ac6638bf16b2bce13a460c31cdb2da18336c5fd5344c5fd77286332322d48ceb2a27e18e5cb4216eb78ccb06af9d6b98768e918b2e45fcb98cf18e2e4628af8a6b2e6e82e6af9891a4ed6a45ac386679972d6618dd5b51f))))
(br 180
(br 78
(k 9 14 0x47cf90c51d6173654e96b46a83159531658c5cd592f43dc0d318ac9b2a2a4eb15f1fe1a6de9d20c53dc2f4eb04f98a34ce95659d1d51616b47c85b943143674cb98b1f2de9ba1d21a93a45bc3fd4b11f31ce91120d32b469704e11b43546d8dd0ac98b47cb0857b1e2962ee23e6d96b64d733849506d8e9564bd0b727e1ba097314bd6b4eb0254ce95e2cc5b8bb8af314e10579a66e82de579c2354699860d322658d7336cf96340b93e4db05488531c69834d7714b1a6c5a3e1fe2dc6195e31e1a68fb4a1525dcb985e4a952ccb38418ea5832ce110e22631d8b2a45d9ba0b3384204af0a932c385a53ad4d06d98e1ba6756108fb3aaf8366c78a92be758bb1891c2b7b2a17352c5acaf8638af1eea5b3a28e0e1386ceafe18d3ac698659c2c7b261d236cbb5641a6748c79ba0a938573027ce151c3555f1b6374cb44c36c27c15ea591f0832a4e131c3a4d51d60e616e2bce1374226a58a90c53ac6a857d1f374cb3fd85)
(k 9 16 0x6d9f23ac5ccb1875b8262cdd6f46d4bd2f23521feca8e11d6296c58708b991f11332dbd2b44fcc597ac28ca8eb1972be3fc50caf9d66e83a88f88fb4a2266591a3140926548d3a43ac24c51caf44c7f9bac28b1863caf93f3ad952ee5eb3a19658cc58871856e46e46d62430a1a5bd2b43459d047db9177674ad0ad63da50cf11f1c15e4cb06f156679b6352a38af8d124c56cb734c6746757931c853845e823e674cb3842ec2b48f893384c30ce98f3845e99e1c2698709ba7c833c9311f37447c58c23cbd2e4db3dc58c498c78ce85bb1e62d3f2f41baa38a397a384af05eb4a16e69513093314cb3ad6d05b4cb36c27e758af1fe6e8d10eb0eb32c2e6b19ee5c82865baee316b585998715f0db37ebbaf26582cc34d8b2bc6f4ceaf2c7833cdb19b30e65d6d1db5ac392b6b1e30663cbbb3e3fc5dcaf96b296c58c1869b161a6bbb4a8f80c190ad499d36c3448f9873064fcb71bf1a233cff1831c965d6b19711f2f2e4b1ede808536ccf0cf47c33cff5dc2bd8f1c961dd51d51b5215ed5cce15340d53a42bc64d6504ab26308b890a0ff33c69a9623e549c20d332a748d296b1fe3263e44a8c20c347c615655bc1d23e59d36a428b18ff52ce16348d02a47d0a92e430cd33a4091634619f21933e59d09f12a3e585025445adeb294b0b18e619e4294b6b41262f242b2610ab794b19313e1dc61634b908fae6549c25682bc5b893152758b18a91532ccc78c282b4cf17e30cf90a39661536759715a17e2b48f27e54a3e18f344a191f05fa3e23e2fd9d0e2972c7952428a587c947234688c78da579c2b681342dd3f3ac3ace92f4b5))
(k 8 14 0x624b68102bcada6585b4b28fe2da26ccb0b287b2c6a58610509021e4cb314b908998a57c31c614c53fc5945e8c50bd58cc31a6748619f23dc0204ed5b479172658bd0c73a4eb0c505e9162dced29654c2858f33c5b4c70bb12633e5b4cf5cc2e6a69533742da8f9b614a6586755f3a4ff14d0e954c19e34ce957c37415e6e8bd34c659f21730b99766eabe54c5e8a698e6d854d8f0db2beb99da898b9857c5cc5ab1e2f4cf0a315f5ccdb0d995f5ccc73b428c5e828c5eb1e674cf0deb3a2e4c73a45dc36d8f06dae6af8c70d995f5cc322b9b2e7f9ba18e1fe6e996b186e9852e65e42ee63c675796ccc50bd34c625893666d8cb2f2312b9814ad298aceac62e62bc294bd50c32ca98312c9aa63065b97ab68658898a52f54709f98f16d7257318f32cbca9a2f21963b5730dd196c78ca8cb67432c9308b1d25e8638cb2855f3aca9))))))))))))))
(vacT 141))
(vacT 131))
(vacT 130)))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro c hl hr h0 e129 e130 e131 e141 hne hav
  exact useF (by decide) closedS (by simp [e129, e130, e131, e141]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
