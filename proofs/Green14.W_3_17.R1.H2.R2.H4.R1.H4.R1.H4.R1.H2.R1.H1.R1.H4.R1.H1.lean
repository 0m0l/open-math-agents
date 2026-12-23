import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H4.R1.H1`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1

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
theorem closedS : ClosedP 4 [(129, true), (131, false), (154, false), (122, false), (142, true)] (rootF 4) :=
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
(up (br 160
(br 180
(br 143
(k 8 13 0xc69951530bb5ecc5aea2d662d853843c416ac59a61c25ac1a685870ad6b9aea2ea768334ef1c22d434c5a85d8ef3345e4ed0d33c5752b55705a99a3dc30abd8bd95f18562d671855ac0a337a5eb0a14615a6699d5ecb6a8e376152568d317eddaf21995e58b2da1de15270851cbd3c476b0aa9aea2ea0cd6545a8c58cbad6baaf2ab82a4152a998b2f6214bd5d43acb50b597ac2ac26585c8b115a35c59cba8bc9ae2eab68ad2c25a8ba9861da6582c5571753b45a9a612a1732ea2b4952d4b08a2825c5e4c316134c9515aba95215a2a61867696115a54b0a708a28634b52ea2b4caae632a28ab3b3a10a5d462c6754538a332caae60cf2dcbe96b2b5790654952d561334f3)
(br 158
(k 9 17 0x31e3846b8cb51c19416e0d763c77996a396b16716eaf835ce117e39c77aae0fb38465ac65e8754585c563c3eda330a1a36c46c4b0b1e6146158d2dc5699d25433a376ccaae76aea17532ca5038c658d746c32c2155f5ad85038c810e357c5f9d634c7515a5e8890b399e15a17a658ea5487385f867aae34c166a38cf32c2dd672f48506995232c112658cf214ed05b9520d355c58cab99e5e92a19628e34c5b8bf18e33c850bd34a3a833269aae1ae7992a58aea1f62e623634cc7b1631ebaaae18557c44ad62eab38ba80decc8852c41a69d91b17562c9555cb30b10b32545d4bd02251b0895d4fb0ba9625985acb135d8551c3721672dc6845bbcaccaea2eade8578911622558d58cd53c41e20b15cc5f9672dc55c778b3ac679aea1632146743bd730ef55cb58b0b1659c2bc5fac62ceafaea658c58c592a2f43825ec8f157664c58d72ce1472f4a16ec1ae508285752f42d6778cb2e662cd363c5d4cc84497a285630c585d57b59c950a11125e9662d6b89aa6685856d0ab963704b8b1a16b2ae3168d88db2ed885eb12d281666a86aa8e8d8d1aae31ab086ab2eea832c59ac60f32cd971470cf16e51c58c509aa5e8b0abed78d087986a9c62fdaf0cb2cd730d52be2d651d9718f5ccd70cb1b31a5372c796b2f58b062ce358c31e65b2eb8aea0c7baa1e238da11a13ccc48c798b6f57559cb5)
(br 176
(k 9 15 0x2ce548b396e1a61a6c19670cb18b04ba36778eaace4a86590a2b4a93842ce2ba33ccd0cd3ac2fce70b399a1962b4a9384850e31e634c2ce66859d8b2dc62c77a3670838c6999a0e1335672b462c6c4a91fa5883347b96e1ee8d9924ab2a1c225438c778e71c21ce25c7792a28c3bc6b9921a11d4684952fc254b12f40952cce11d61c219e718c917e7e8f304a9c2568408bf32ccd05f9d60f72f45f9ae1fa708fe99a0eb1de5e99219e384ad06b97a3343ec25cd71962cc668698fb2b4e11d438439c7d8538cb3ac59cef2f4850cd0c715f2cc31e8d9de1de558d310b14746c62cb735ce111b059a362dce11ce35cc9254a95d42c65d4bd1671c53aac39bd18b34c7baba15616634de9044ace5f8489e519d224225752f4156ea9951d532a5f856966ae8c933461d85354372112d0ada30e18d12a1aeb69eed187b98d5cc173254d704a9eed7b5a1aecf8c697d19a3e2aeb16e28ea8e2b425f4de9ad59c51ceaa362b45b4d50bd2ddaf0eab5e5e57306e5d56bcbc9960c934263cbd1b975431a8d92a6b8d0ace0bf1d632d730c7ae6598568b30bd5e4e316d12a1765e9ae196b3b5a06499e63cbd62d750e7066b721c2b38dc8cb0bb35cb38ad6b4a91af1ae62cb3aba1ae3066abaa35a0c935c35ce175495654b5)
(k 9 15 0x1dd0b76fcdd8156a9b762f66498f7545eb3a5c43b4788204ad3345a8788ef1c2548d98eeb3663c2b5ad372684bd0d51e22f43c4708bf2a40e1215531522ac38d5f3359d0204c49c65e830c813b435a5a8b10e32f46a8ad3c43c465cd72a56d32c3766a86ec659aac78c78a92dc1c2659da153354c783546baa65ecb73c58505e5997145b5ad0e11c6ca8332f29aa1aa25452b8a19e3bc196669e213f3c45ccd73242f616ecc98f254649aa12a2a4254c78a9085325993854567465416a3555d7158917317332d735ccc915a17363cb7384254bf0dcae61925f9ae1bb54cef0bd0b116a2f4b70bd294e306392a76833c718ef0e49c6afaf6332c59730ef37a17a718639c22ee65aa6ce8528196c797a718ef15335c648d51dab6aea7e815ec496a0ad64d9518915ac281daddada326c29aa1da0cf2b435476adadd8708709da2f6678d56142a666cd9af2685735d43b43b4e105497338456a8a2ea2e6a299a0779dadd8b33559d3cc1c2cc9bd0ad19706795ac799619eb98bf5d4715c10cd10b15a65c1e656b161c2b982b58f0e133d9b08f1de33ccb0679da5faea2e217e5c575197664d567557))))
(br 102
(br 159
(k 8 12 0xc6af219d5cc19eb99de2f2574e33f45c4d50c91533ac54c33c5b9d6b98b998b38c6a84f8a51795ac5ccb732d7519d2d65740d3156a2b321a27985e49503c9aace8bc95ab995d5d51f0d58ad33aa295d10b1455ac57c5acb9a8a5baea1632ee5ac664b9abeba86756b5c46855d3546445d59d1995e4675ad19133c85aea32c2eeba96eb18ce9912161c642c5cccf1732dd7916b5c54507086ab12e097516b6a55d3f42b42b5951955c458cb5aea2eac48624ab0ad2d4baaba156ce9e6b384a8cc8afbca2e648b1a18b5e41de7eade0c19c6cb98b1e6b1b4a16315d59cf36543f46656767549)
(br 117
(k 9 16 0x10a0cf3255566413e33c2d6aab1e54d735d454c1c6325535d42a64385a8bd33c35cc90c927d5561c284ab17518b2ea4f44db5e0ccb165d55527a2be5dd492fc32a6ccb5b7626c4f48517e67d556640bd29c5faaa2be5989b5d57301125faaa35d5d0d7155574b50d7b160ca17a22435ca90bd26d555cc478429661520816cd8b2fd755841952159916f2f65dc558664a767cc4aaa584b98b0826d9909f1535245494eaab0e192112b985e8ab0b52a4a715323c156a396b2cc102a9864a8e4daeaa196e0a537abc837abc952ba85d4ef0ce9aeb9aa60ba8ba9aeceae6af95d1732eac58cc85cd475d419e2f28c9915d45d4c6ae6655531535c45cd6b50c1836655716aa482245a83bc5f8de9ae32952ba8ce90ab09fa0b591e2ea2ea5085b84e9564d858966b78ba99ea18448ab95d5cc55c9b2c22ea67a3e1421422dc54aea3362f25842dc3aaaa4f57515d149142aab0e5a9ae7985f885155155214f10c31065481947f1552a4a114717554c554555755cc5d44f8a557c41830daf27a57ca105e58b54c5d55f0cc93e30d6b2fc670cc95d5545557309e9553c4194a15d42aeaa84f8c316eba97e044aaa788a11552fc851550c316e5fac24e85e4ae87798b106aa9615aca9862d552a62aa5b97e28e16e51d8f0c7947554ba8ba9424f8a98c316e5fae60b99865f85f8d731647c9f0bf2dd5f22ccb)
(br 103
(br 186
(k 9 16 0x16e54c675571ad17b2a6cc95f5e4162598418bdb4635ea99733bc2cc63c649dec58bf0c998b1943249535c2d4558b119d0ab254d509546c254a30d5079254ad38d610bdabe079166354509c6b183c57b17b66c2cc50ae62e66baae17e33663ce30a955d8b4f463c66cdd84aaa6685990e31b43bc224e31ae342b9aba1725e8b98af9c6b19c6cb9a32e60de2fd6368c1e4c723c54c2844a9731ecef0b99420de5f8459ae224d566c5cc66cef2151b0c59c6152778d0ae65181ece11e22cc0893c58b2fc6b96e2e666c284ef3cd5507088597b2dd570bb15d2acc596135416154d8b2ee5ec54c3b59b5ccf347c2e60e132e479da38c38cad6bd9b1e6b185851b1af62c6bc384718831af61d615ec684396b0b5eb984799904583791e8d8ad4f59b63c12ab08bd3266643bc799632a4cd82a5612ad770b51fa2e6bd96151c5cc3aa518518deb62458b198e67c5dc7b66c58466db162c3ccbb9612ec51cbb99b2e2558cd86651916310a23d9b1e6d785e8c7ae22a5bd0e30519c6cd9195dd7b5540b091924c418f35ec63c41b1607791e37976d782845e8519529e8ad23208f2eccc88b20d9b0bb2362b42f58b34c45c6859b5cd5706495629c528a1037956478cd946322588ce99110e10638cc9224324385ad2e20d3376ccb225e45495a0e125456a3231e16a378112778de6488306d17a3424a87095269864956b08cf8e99bb63ce381eca706492a558bb10621daf5cd5350c3bc5cc2a44a83c8ab2cce11ee35c7696e32a1de5d8cdaf6146624b995615633638cbbaf63bcad50c1122f4651e52a43422c2bd855aee3787096e2f67682ac79644950a90a9384648bd112ce82dc791922d42547783c9c6bd82557b17a4494a156156718ef152569fa1c65745e8644bd92a5c5190bb2fc1243c9421125ecf10a50796842ccb7095172769566a8448b505996a5ccbb3161e2858254f11425dd7b3cd67)
(k 9 17 0x332a495d0cc95a1496645255d46cef0b39de7e82ccef2ce7b85b9e62e23629e9e20e138a429893625841522de44ac26258d0c58d746cab8f35740e32fd61071ac28c83857d50c665793f4956542545cd7d2ce58459c1e64a8e315ab0aba0950b32ceae9c21612ba8d8ad38c0b1584d73cc2b42ce4aac235c254e33f44f4f16541c6b194927a575a52d41432e25249eaae11238c6254927ab1b4a2b4a50aeae62e634c5f4bc99947d570d797715e356bc85ed77664fd17b17b685571ab3322b4b88f364d675142dc2beae871aee2c65ecbb9e28d8664b719946c78aae332798778f304a9e2236cb9121433c53d1431c22f60b7665570b346cf10a116e79ae60ef0ef5bc3c57346cbf2143bc23ce3091166708719460478f2469e6b0aaa0af96322417e57cbb9632fd992245885287193d684916342fcafb3a2ee34251d7365549044b3ab38b993d04f56363d430cab32514ceace2862fc5996e27a59ced5c430e558c78b7091172d0b1a30e292c6b2a31e2243cae2b08b38cc9a12ce5dc32abb967514950911120cdaae28d9928a4aae611e1191e2c792a2ce59af61e23682fd991125e8d286f4f128a286d29122e455ca15c5550d094238c59859ac213b584d70d08b733eb0b162e62e65f8778bf67c2ee5ece316631e5ccd76ed550bb1568f838a655af624585bd352664585a119955d67574d5))
(br 89
(k 9 15 0x50c3cc63d611de2ac77ac22ce79b2e09992ab0b221e61deb3b160f359d1f15e7086993e2dc51cef1c62c2798b791f2ad435d459c58d430fd5843bd5716146c384cb0b392a5b84a8b73cd950cb078aeab388f97355c384719fa16e5f4b59e6a28ae816eb88bd5d42555d58419158d750ceaea6556150c6542c444b1a2aecca9219117aba85ecc8aeacc8cc82dd5f5d59d171332a28c49755756735438c779572d6574674f10b75d43c4f31610ef5ac2bc779e6b3834c750b73c43c4d50af3cc3ccef32d5505853b21621646c5dcd52fc46c7e8b19473558f38c55c31a6a8b9aea514ae84f861996aaad617e5cd770b996b2f66a861996a388c85748528a6491b17a9d9de1772ac1e4d505856f2e6aa8d127a5a86a8b08b70aa956688509aab786aa3e3bd673cc28abc93d0ceafa55cc4ace58c05b9a6ab94319946c6656b21455cb1b123326aaaa1123445ec31eb99962ac2aa68ad6b38408d11122553d5d4f168431a12a1fab3b2a694524d50ec8b3b22af8b3a7a27a2b56303c92a3442ac698b52a5615d447caf82be5acc315abaacea28659890cb5d4b084a9992926aaaa708d70832e619623e2d657ace5a8b99567986655716350c344429332ea2666a8408891a265aaa05cd7557c57d7117363ccb4f45d4ce86aabe33aa28798ab1961862acd52beaaace78823c7e8d557c57d170aface858ab38d93)
(k 8 13 0x1a226c8f8156a19362d626cc304786895e558a113e47ccb3b41aaaa9712ea1fabc8ab8a9947555430b759cd70d713646c5b85c4d532cf708f16754c1aa47aaa0ab58cb395e1a31aaaa8e8ae659c568b998b3f418eaaa36af9c619662c16b355612fc50832a6aaba2e2a28f62ecb58b591732c5b8f35d5670d50d52842c2aeace675490ba97e0ed2fd571462ea798ba96e2925d4cb0ef1c23cd6147c0a9654d0878b3a64575064871a32645756641aadd99119d332645756342eab1b4aa185e8a28e30f75d4d5068b4a5d4549c214e31c15d5acba9aa5f85d4b517e659da17e18e5184f9963245c46896e7886382dccb47c4f87895e79aaa17e14e1965f8af38c59c57c3d9c628c5b88f85d5673f4bf17519d59ca48baaaa659da2922d65d56723e50c1e478936292658ba83c95e554e33545ac5d51f0a138c4d871a362aa659ee28a69446c6aaaa2aa51c30ece991316a9aea1753547e8cb59cef29577)))))
(br 126
(br 179
(br 159
(k 7 9 0x624b55b412a5ad5d354e11966a4e119e2fd6b32d793220cf64d7151464c678e109db126a8b6992ca8768bd19219657cd50c95159d0cb0ab62c324c91dab1855aeecd865abe19e798538d70a73856b058ccb9e2678e142d75)
(k 9 15 0x15f32c619da18e216c785b95e7182dce335c0fa2945a99216a2de63caf96b5d457cc7a8a70814a3855f17ac98c996e7186acb71995ac5b56f05b9f65ad8f031cab5ac3c4c318945c0f2ae8953ccc7b426a9661ab31c32c5785297e5b85ecb70a290e29458cae95f2d4cb0a290e648658529565f9da19615a2d44a95e19631d452be0cb0cb2dc5e95e57c3ec65992ba9c21961992ea6586598e2cd5f0b30a532c4b8952bc1965589716306f12ec78ba8b357cb738c32c3127895611221ced0baa665145d455aba58cb71452bab597e2d61952ad7b28a0c7192558af055a8632c970af12e79aea779aabb8ce995199356a295d15d58c2facd8664c89b966ced04b8cd97e658f375cafaea03c495152ba96a1161527694a28a5d45a8788bf294c90a50a5332575b5175254bd08f08b2fc3e8488e214a2448919912212258cab1e24a8ba85587196a2fd5d1e4d568450c9d97b189574ca9ab276624a18cab765ec676646d45842faa297b675ab19530e2d55d07097b55cce8a51aacc8f20e30b0b766b8b34ec3cd7b1962f65b4ca98750caf15d1aab192a2f4294ab17617e3cc4794a2dce32d43bcc93222162dc5582c4549561525aafa324e10b117a15e5a852992658568c93762a45d84a96a112659da0d517a2dda10ce9c2be85e49515a2d4ed0b10ed254548bd29429c588ef3257b5d5af076aae17e2c671854ac215e5696a0ed5c4194a90ef06536a7897a17a0e35c43bc7897ada8ad295751aa2e22b419456952a28549b56545e46a8789710bf2a57510a332a2b3ade86a82c4d51522b4324b512aca8bc8c9514156708d517a2b42b432cf13243246ab4219619635cc963d7502ad75224ce96d16d1715d45a8bd38c32cd72942bc518ad05d4952b4254b538ced64ccf))
(k 9 16 0xa9191342ba85485496239c6baf22ba5181d6a9a8a294bf0a516d694bd060c32d533ac16e6d4b69d658992b98b88b8ada02c5d91f627ec892a6740612cc7d92a5b4ce8a3755735d4d50ef06aa7eae82c6c695d1732ccd5057cb3354e30b535c950d56943ac55c35e67844b1213aab96a60ced0b98c597319660d5f18b58d3f1572a62ae166aeb06d0815369c67146316abb06bb9aa5fa9218f0a534a6557955c6356d07599216b5c4d56443ac588739bb0c94645f45895a5cccf1bb0d5465770639ce38446cdf8769765f44599e35c950df873ade5987399363c64439d8f18f332754c895ebb8538c892a12a11637b36588bb956718a384199b0a396255b6acb863cb30ccb26588a75cc2545a95a67ac615eb586586a9361c2568294c738c142bb8659d618f33c5297738c31c67b265882b43b4e3116678bb0bb9c633cc70cf35c9554d7502d4ca8b89aac88b79bb0eb1aeb98b99de0bcb0e2e6a399e16ac79c6baaa651a861960d73ad8318d6443acbf1832cc0eb754b50a317e2cc3ec7598e1d616e5f99e2da3262fc650652dccb0950a91127599335c1d4ef08912a33c12a2c85f895224b538cbd04b9961520b52a5772cc1f4329d60bb9525992a2ba16a4a8ad0b50da1144487d15a194a933ce15d405f8eb60d5d0eb6b48507590a5d4a90c1aba2ee50c718d71664a8c188937a548d6864dad254ce85495aba9c2ca8718ab8c92cccf8afb2216232471828c5a8bf38c890bd1665baea07960c2557517522448b422ea16216615e718fb60c2cca18d7aba5c45e8b75d438cbf5dc970951832cc2f57564c0e30621849516a31e5748915d12a3caea175255910b72fccf35561))
(br 120
(br 161
(k 9 16 0x6a8beaae18e1a239cb52ae32634464ce329432d9b6bd630d151ca98d7ae65a8c70cb35eab99e0bd31a5eca9871ada679572c431cea8639960c73459f19d15332d8d068996ab86786797165c568b69a25a8b89992c5770cf1472dc558f32d62ee3ccb599619e34417ab98b532c2dce354c5b4b13ac1a2d08a391719eb98678d15dc2a41ae738cb17133cb51bb3543ac6797a05796ebb8eb19e19e3ac8b1cb2ee3ec63b26688678ed19228e2bc6796a1de63c6fd7b2f4e35541a2528779d614a71822cd108b16eb98528b538ccf54ca30e30b52f654d9305558f2a6718d51a63426886a8e30d3664688688e31a6a9b3abb8c697b1d5362684bb85a871af65cc7f05ab2e5cc2d4d10d12ad9f0b51562eebd9461c61566898eaa8bd9970a922468aae33217b685730b719d64cd117b38c2f6d0af2a999e4aaea17b5d4554b596d63c2eaa38aab1ec9862d8f19612abe8685755ec6846d5710d18dfaf6cd971038daf3265a8c7057b5e6f57b63d750b55f5630ce97a17b2f49915237a6a8b504c96abe82a45e99966cd097105ab360f6bd8cb63d75554cf0d9aea0b72d44e8bd17510a2d4cf554eb4f42da6a8a98192ab99633e558358768c932d7b33c5ecb35d433e5ed755dd67)
(br 158
(k 8 14 0x155236a385ed5f0af3cd670b518f5ec6156f079b5e1aab786ab1eb18b79631852f6baa8e0c9ade7996b59c6145c4c29aa0cb5ec5ed6b0c69963a2bdb26baabe0b5354d08b98b718f59d752faab96618b236236c988d96e1a15cc2156732c0b55ecc9ace5bcf35545ec1af5d4bd97a8d8ba92a1621c6264c6b5eba8baae62eac5a365a85a85a9962c4f318b0b35ccb385a97e6aac619618532d7b0cb2dd5f1730cb1af5ccb398b5d458c1ded78d0ace255755ec2a416e5492a12a58afaab99e05b84eaf60aa97ab9a8eba99602e65eaeaaf99614732cb55ac5f45cc1965eb32196d18be8b762d7555ceb)
(br 170
(k 9 14 0x4e9d662c2e658c58c850b55bc5c4be97355ccf19f19f54d8546c2d4ab97732c614b9867ade5dcd50196cc9bd274eb5ac193664b31936f464ccb17b5dc5ec10a59b326f58502544e9666a8cc8d50b72542cc9d34433c2cc6b8cf64cb53cc1660852dc5e99e326326bd9aa13a65b32abace0254bf61432d773541c66744299204a90a6486b85a97e5299e0ef33c58ccb2f41de35d6f0ef1aec3877af6196c98529361debb9aa8d86a85a99e799ee1b75ccb582557b2e662daf0bf3acbb84e8328438ea1f4d107599254821ceb02cbaa678b89d50f733d7704c99e1d65b97e1d65c4852d4344c28428710bf2a422c990bf085132439926794721c4d8439a21af21d731c62ee35ea996b2fceb1665e99603bca33445fb0a35c112518ef09f32c2d4e35dc28c5a868828cd138d7b2ae4b8d88b502dcbf345572f65987798b05394ab985ecef3163787798b17b14671aee16a55c5f59b68ccf46c1961d66b84499733cb50438eb2ee5a821dd52744a85a99e689e631e59ce49892e22545e82244ab426646957164c2fc274b70518b396ecf9450d15ec6194a14a638e29993a22ce51cd2b3e63c685451532f6d88c725d85147332157665731a12ae2f4bf2e20ab67c658a30cb51463b0a15746c254ab09932cd10a323e2ce77af66785f816eabb42cc82dd57344b88b98b58b732d850d0aaeb385b9671676157b1a10a31c959d7b64cb335575)
(k 9 15 0x7b8c98cb2f202ccfb5ccd50eb0d89666aad616216e32c599aabdb0aba832c615730f75b4d50cf0d55b433d790cf1a22c421cad0d13b46e46c4bdbfa0ab34c51b76362c79aac2aea1a22ea5a834c2244b9a235d752dc2c45a99e79aa613a17e6988597d2f63ac3445a8bd6857505b8cb1d617b2dda15d45d4d30d71a6c1af2ab8c282b5852f22f267577166a2864d5f0ad2dc55a8ab585b8c295642c9718619212e38c5784e8a71c64396e37632428a439da58cab5dc1565a96610a10a2dcbe96a16a7699eba833e5ed5f1da30c67aeac48ce8cc857d3318e1ab704d09bd514ab1bd5ed852da1d56bc558b5b42c297151465c665853722a6d0b3e1bb332c28295856857b19f2d658db50d1342754bdadaba85ecb5abec49aa08f92e2bcb304ba8a354cb0d531c1662dd1f1455bc5153f3443263262d6baa7e6154535c31c5897d0cb3b42cc589aa1122ea689732fa5a8bdb12679e619d32a5f4cf06aad605996e11212a68b428599e31e05e92ed78a933ccb5d46659355d67))))
(br 162
(br 170
(k 9 17 0xf70688eb2a417e30ceb1991467093aba80bf3ac664891715dcc28ccae628d75274ed068aea044ae2ba9da5a81ee7d86197e17e332b39dec28b387b8a52fd771850e1664b31b10a50a533c2fcc990a1922d63cb421664eb32362bb8cc839cb90fb0a13dc77bf2112cc8255993627090a5cc518bb17b2e6579c61bb3b4bf1ae1c67d8ee9d1166316c79de1b9664d89c23cb0a16a68aea6a8bb8bb9de39c664d08cc96b2f635eb996e1a2274708d51de1a2664ed32d750e1012a6ab327099e0d533ced59d570ba95238a33225454aea4e85996a2ce614614bab422e65dd6b35430a5cd750d319e5482e575354152ba8d516ab39da13216a6a99d05185eccf2ee4a8d096a548b30eb1664eaea689e62ee62c17730a659da3445cccf0af9f632cd51ae16b2a66a8cf152344649de2be0b757cd50952d4e35d42be5ad851572a657ccf2fc5dc38cb99971de28e54caf9730bf5ad85354614b99ae0bb9aacb85b97d5cccf3dd1b)
(k 9 17 0x7796b16b3847b9930ef3cc2f662c344eb33268575306ab80ad1a26149d16a2a5752ba658708274e15d47b8f305aaea3ccd15ac1a219eccb5e2ea2eacc9621d6c1aae09515319e33ac9b323661d56c58f615751855acab9aab98214529de56b8abcb3215ada8bcb522ba345a12e25f434410aec9c2c28664ed13a30a6886641daccb0a4e9c21da5a870952ba8384910e12a59d0d5827e7b92aaeb426740f70796acb99ee5fa7e0c72ac2fc913bc2fcfb0cb1ae2fc5ccf71f65284ec3bdbd1e42ac852cd856646157107259125464464419e7790a4ab3237256827464c9307790a5283ec852dc5cd6b0528e276b32c282b4254b714a2d66ec5990a3461ee429921af65d8f664d0870b92ceaea6a8708ef0ad17b196768cc9aa336ba835edaaea31ece9950d7b1ebc856afa7099eab8c9825c25cad3845a996077aee2ea599c26382ea30a779524b82a4ab1969f8b796627e4e89f96a688b58b30d125cd71750cb0c5952ba9da64c64c2b468aea5a84ab3a6786393f19e0de2de274ab2cc2b4ba96a18b17b2cda11933b497354f359c5ec6659317b0b99ee3a23dd7b35476b0a04b93a34452b0a0c7b3a6453f18f3761962ec5b8d31421476ecab3842dc558cb3dd853545e437628cd5614ed54c2b46889f9930ef5dc0f25bb0a6841c265b1e30a16ebd8bf2e67b9aa0b50ccb0a4e99676ace2e63bc3bc6ab0602b599177254cf385750c997d385671790bd99eb386797e768eb55c5d4be85a8bd97525c69867b3ebc8ba86595a16632ce11850ab0c29564a84b99d2b4a917732612ec293a16e5a9a219317b2e6ba92e2d4684bb956156b89aab383441a6baa7e3265dc972dc224254971da355850b50a33b4cf0911da2d4614d5685531832ce62d5d3cd1f))
(br 174
(br 72
(k 7 11 0x75871a361d62dab5839cd505b97a7597e31e1a62fd77079b0e34ccf0b516275ac2cf8da84a8ca9855cc12a68a3e79812a2fd8525c3453f46c147614970e30e31a13ec975843ccc2a3e3161e68fa7e6ab0618562430ac49a20cc9c25545aad66589f9850ef19f47cab32c5a8bf18536a7246d5995dd6b3545f4554daaee2ee2ee6a8e89c2ca86a82bcd516a7186a9e6d083cc70b5635625cd50cf61d855840bf684cf55d67)
(k 9 17 0x2d617a354478a338c658b68e49555d4e70ba94659c689e6236584b988db2e236c587b9960cb0cb2be718f35d432d6159c5d45d4f747c3547697e07b91f2ce658bf07697e3c9aa2c255ce70685552ceba82f46595eb08bf38c890b59aa2ea7085791b2be718e70b59aa5f8709ee59aee0f31572fd9f0624d13cc55ced02dda12fa9d8e19ab30ec78d7aee0f270ac2b385ccc49ae59c1aeb99670d52fc354cb584f7035465b9268435eb6af6b398b0b69da8f847da15cc6bcf09bd0bd2e64641325e9c62fdb104c8c219664b92684051344768c9724f0871b626843106a9462645b8509731c6768e10ed3cc7955439c54cd716e3cc59c62cd73841ad8f58cb39532e66ac6597b1b162ce30d19c931670afab0aea6781b15cd1f5d432c62cd0aeab38cb8bf2e68d817e7b8f347c6588f9ae0d51e6c4ace2cec5ad69f8c18688d72e6ba86b8e32dc5cc2aa5b45bcc7ac251868a3e19e57ccb5d41268f8e311f32cb122c33c5ccc316e5f8ba9734fceb0e10cc9da658342aaaea2ea7085face6a82dc65865a3e26c5acbf175664d53dc2eac5817eb09aa7d9ce1f61f66a8a71611e61daaba3e2c21aa7b8554ed1eeba9962ae1da6583b4d51a65b97e11f34259c798cb1bf18e33eb3869d734cd995d40bf3547096e32c79ac20f23dd1b61497157161051ac2ba8ba97e6a8f7175175354345673cc554554d52ea7086a89517506aac2708f22c2384f70d52eacc87086a4e1332b38d13cd852cc38433e768b519938575067cbf051b0aba85cd6b30a624f747c624c28b5aeab39aa46c35c5a8b98ed1a635c68a3e79a7e1621626b825c30a589ae2eab9999344f30b09925f80e4aaa5fad62aa2c56167c72454c3258b584cc86658f16b47caf84f8c316e5faaa23ec28324aa8bf665735d4cb3ac9d))
(br 84
(k 9 16 0xcf1610b099ebb93f46cef13f0cf50ce725419e5984583e9962cc9f9ae5a835ca18ab9967794a0b103296a26ca350c33c5e4b696265832c52aaa5f833ca305896a0ca5f96e05f90a4e996b09d62c259cde8a19ce568a18294659ee6b88d8e733c6989f832c5f8ad34d7709309306f54d8f14a17e64864ac21432854733c50c19267996b39de1360678a5554b597e192b08778bf19e1f6afa7a6585386645accb5545cd610653245acfb2fcb7067a862fc324a3996519d65e82dc39c9727e08d9de4c8a316e6792a1967581d4870cf12e12e5b93f25411f224955acf30cf08739c3cc9513f16733cef2b4286738b705596647c6cceb19e4fcf32d432433d1b1d60558c91167799e658b7294d1089554b38653cc2fa79ac24f42d679b0a16161435c652dc16232858b0a65828e4789e87b33d4301b43e99ea19670a1554a31770b59a27593f3cc33c9f96e5a82c2aa96a6148516111261450ca316146c5843ac225472c42d675a7a6597a1421125b85591b21454c62d6116146d8508f96e63c2dc518b08f31fc578c28d323c3cd1f2cc0cd9165187b156a18368d71668d99ec9831d6116b3441a2a18c58ab584a303bc67a86b0a36614614b75dc47d3f2542144b8890390ea5993f1771935842ce2a88533c9f94619234c50c50d9d2f247c5f56133c286678b3112c988fa7e4a8699672be10e1de39c6992ab0b0a06512a59ccf1676153d2b4e10bc8cf067ae6a99e61af1f62ee77a3619e1862f667ae679aaa2363456d033c8909f9566882f2bd99eb99e6b38ab84495759cad06bd1b1de678eb4f45dc2842acb50559de2840f6d794eb984a8ab65c2844a8b52b4146cd8de9b90af6858f0daac6b8a7a6781a129c56ae667992146254155324bc9a12547399e3acd10cf295430eb2fc28e57c699f617954cef0e10c319e8f84b825c95344698cf554f3614ed)
(k 9 18 0x811a10c68fa6793f0658fa758738b6955354b99673122c4c69ad224d11612145b45b5672aa12a1a2da868aaad08758366759e612a679a2b0baa0d71ce2c27199e0e36d439c7199e4486b8449c6286554e768447d3f0cb087342a18a195528c554bf1a14f45b4daac27597a2c20a363c648aa96d5bd431432da8f8b09c62845e8bf0c597a57c47c47cbd27a2fc9d32c3b455438d670af32c6ccda9af50dd517a1a28f87197e2e23445e9d6bb8316b196d0718fab09672f43cca18ad1b42ae58d3d28617a3b5670bd1b4a102dd612f4798ed254cf07591f0d538c38c6a8599029e8758708b2b086a8529c6b386b8e313d2aa584eb32cbd0bd0e31361d6d68ca2864a9921960b3284d51ae16732e508ed33c284b08bf3ac1a55dd551634f42bc67a8619eb39c6b8828ce30e111712a2c4d516e28ce31963e99e1aa28c28ce32cc5545894a19e2dc33d4339c18f50cb78bf23e519d622e6cc4a9e668862e48725b52da5845e4e48768852f24a96133c33db91af0e30a33b44aaee040adae48950a192a5b59127a19678419265b9212a4db6a0cb3256164dd51ad12a9f833c5793f1ce5187192a16723e6a826d7313f38ccb3dc6e53d0658b733c46c679c61126e5775843266b85996709533c9e84cac2718e772427e718c6a7a7097a2ce392aa96127a13f38c1c6aa9613dc9e97a27a76ae230864870a363cc3b4214dca860e15ec73ac23cccf0cf16e3cceb27e1672cc65c50c33d934f4ed1ae2c22be9e9ce3ac5dc9e9671671555dca98eb50cb09c6b88f21612aa0bf554a193d3b4810b0b5a07699e19275b5a355551b447c38d4302e670a363ccbb8b99da06d384bba86ea99e06796e64b424fc950aab2e35e50c7595f4f4b0ae209b15338d430658993ac648d71ce1d6634b707d12a7185b977385610b318f38c4a8294e32fc32c409ee1462fceb1c2aa83dc71835c990fa24835c991643899e3ad3d2f5b1))))))))
(br 120
(br 158
(br 181
(br 117
(k 8 15 0x79816eba93a2a42dcba93f2d4cb0c305396a1752c49d32cbf0a708513a22c9f27cb7554fb3365cc2dd5f14e366594bf5d461457c42b169f9965e8b88a90aa93e2c422ca38a7214bd17e14e689821821527689507d09f3045397a6389f82f4ce98b286d18aa9435ec555715d40b717a4f99616a598ef0b70c596e7697e147156a18b885b9472f4cb29c8517f0bd1662549f04f8b8adeaa9650bd254a70d19862dc5891e1da2dcbf304cd06f31a274182c28b9a7e7982d4ba8c14fc51d852c4d7)
(br 159
(k 8 14 0xa71027698517a65862c6c5732fc2f4ca850947614cb2862cc5a4ef35423c2d265b162cc7785a5c114e2cd7328669828429cb32866985382d96a6b8d88bd0d8b0a382b8a8a2441632fd8b1aeb482f4cb1ae5a9aa5883b422cbd0e617ab396a2cc362c29226a8c58931732eab38b3344bf0ef16229c42cbf0852dc162a293e658244478b756c23ccb14e0ad1aaa2b821225994334c0b65a95f0b70b52be4f8cd9266a9aee782dc668c1049b0659c48827d832cc5a4bd2da6a97e0539da438bd0bf42c1b12ccd117a5b82ccb75a42f49f32c244d88254d55142dc5e8afb1628a355c15a4a19a6d1865832caf50c126cd9ae2eab38bfad206bb625a5655ccf3)
(br 173
(k 9 15 0x17e2bccb16e1f627c578b884a8e62445797e166779aa0d29225158534c0af32c9f1f666c6995f1ecd50d515f2cc930cfaea34d0b17509934cbd0b68448f62ea2cc791672bc699aa618418449f633e57c8f0fb59c5997f2dc1aa59859aea0c35a4b79756142f5a5304c705f97a0af166ba9aa165704c31551f62ccb71810ed0af3545b8c35d4cb1751a95f430ebab42b386842cdb11196a434d9133ebaae218216e186478619de1225f82bc69a4228e519666a817e6aa8a658768bd08f16612650895175224489aa0ed694598d29866098e16d0c70a3306a2a8e6a9aec2b9e0c11a60cb3ec5bcd32dc8f0d51a61121eccb08f19630459cb331d5f0cd0618b33ec6145d4bd32cd50d531c3042f467c73182182618cd23c1cc8306099a658b334c9f10b11b1124f85551b1122ae5b4d52ea6186a83556d30cb309f10b13e6a9820b31226a8ba99a1124a8909a612a6096e5f85e8d1061aea668334b30b319a4f8d318e2fc2b45e85e8ab93a598c2912619aa77b4603558170434c6ab52a28b886b832da334d7d6c42e2cab7a17a3169097137a7446c581171242d48cfb222e2caaea19659d6505d4bd16e6585ba42d28608d715f2fe13a6b86095e244d5614b1)
(k 9 17 0x16a7695506583dcb297a2c4b734cfb19d33434c2de58da309f0912dc63b1e31e1eeb7b7613e63cb7b2e7d8afafe13eb99aa16a1426694e19a2422f431c950fb2b4589aa7785d4b50b109563cd535c5d4c59c10ef18b5d4cd0b535c334ce95a3822c6b886b983122c29aa448484b88b898b5d434662d7531a58cbd3542b4668568cb2ea5e83eca11626a9a60b55d465cc1895354d7068aea2545d47996a0b734c850ef31613e55477a321de65cc5ad21692fd7f0bf14732e7797f6445a4bf97531ab98698fb2e65158f355a10c30fb1a332e5c4b68bd65cab2ce7782f4fb5bc5784f8af1f662cb38c757cd50bd09927c132438c73545b8af34c2beb898b17359cd717311e3461aac6abe31c35d6f1732ce579a2c983441227795f32cbd0d12be5682fe638ef2ac2d263863aaa7d8a28b49865f85b8ef13e2eaa3ae60c75d55f02c5452422646390e6985ed5518d186af85f9464e86996717e2ceb98bfa8e2ce5fd5f2bcd50275552be254d528e1aa589aec29661812d4aa860557654e285e8388d31ae4a85cd5718f554d10855c57517f068aaa2f58f6940f33457b1752f66a8799ae2ea18651c71cbfabed89810a390a555a50d535cc761415727c638af32c57c6557330a63cd706395f30c4f86895e1626b9f62be2f4abacec9827c4a8b717f18557cb30c1b0a5f9aa1da18f5cca71732cc23c0e647b462c468c9510a7d9a618e1a6b88a908b2f4cb079b1e1e61bcb30c331cd75a4c1))))
(br 118
(br 106
(k 8 12 0xaf1a60e723caf96e2ea678bf8a1484b8aea1466884f936618a38a3aea2fec195f17f2be4d98ead85b83d98e11e73823caf16e9f8254b716a67834d3b26c31c5d4d13054317330ab9aaab9acecd9831692ceb1a5e2aa2d2afb162d23025a53b55c60c2bc4aaeaad82d4c3044986388389562b62c66089726c2dc4fa42bf97e09730c30cc116728e58c185284595a416a4d9821a2ad8ac975254b71852d256cb197e15b60c56cb4a8e2c63055f31cfb0a3afe2be2eac298f1635c48918f2ce0f359d592c655c2c6c298b57c17b3ecb990aa392e2ce58c62d5f28e9f83d89f2bead861891156122578b896a2ea3e85f85a9e64482e6579e64c84c8578c2ae628c57cab173244630af27c8533ccb)
(k 9 15 0x56cb746c1ed4304dab66384a8d1aaa5ed2f0b755c5d54312f0a12dc5d5432145ed6729ccf06795519955cb1a5e5f82ea336a19ce57c4b96931c28aa18adaae2ae4b8a1a7e698ab97e17557c2046e47759916d20459d715d56917517513e1f6a390a2ce57d456142865795f56ccb2b417130657d7515ead8ba98e3cc8117557c758afab62ea2ce5fcc5ad29f84fcf35c4cb0af9965f856ccb30c5544c8c72ce3cc3023884596315e2849950cab8264e31422de53a3634a5c4b699521418f2c6b89122e24c8d195f31e38829c50a8632d2108708729c5f952ba99e5a87981124c8c2b3a3a8d28aa0c72646d55419ec88132aa95f6c5851435c545067aaa2aa3692a1550b751c3ad570b756caf92a15b2642653f1d6224750b703a94e97833d8f50ca95d427ea289f84babeba851cafaea5155b2b4d117d2b25c4b48758d091214e2fc4f8d10578bf254810229025084a912ea840b320b528458c895c575169079ad2a28ab8b4ac657c4fc759020b762d9917159d752b24299a1992a41f4a713e1525c46d0ba8b395f31cb49521b45ec33c29c1b4b39c6978cb1e6b48718cb3ac59cc71752a5852142f62a5d52e2362368cc99a36218f2a5d5063875aae68b3210e63d715d428eba83457555d9515534215733a448992eacc9590dad282a57521410e698cb18610aba828c5b9c61c65eca71962152f058d2f32cc70d10baaaa659e6c28ea2aa26cb38a190e57c0c76d54332ab1837828442a8617329cf32ae6789b09b31c6d2d4c1))
(br 104
(br 172
(k 8 13 0x1862865b8c98eb30a9785ed432f6978a193631cc10c116a8d85e8bdb0a30ab294519930a4a9322da66557095132c68bf89511b614b78abb06ce831cbd8b19362fec692ebd95516a27450d91042cbdb26bfabe5982454556c30a488a18b35ec55ca18abace4c8b197b254cf1bd18e55c5a8deaf6609aadf8cc8deaf60a36f42fc9d35412a2757b6143366445fd5f3558d0c133a182264756942645b89f9aaa28684c9b1a201694c12d5a3067b4228c50ceb09d1aade84e9bd091355851431435eda50c2a3650d8d17b5945946f4d52d587)
(k 9 17 0xc396e5a899182d28305a55ec286b9b1e15b0bd4fc28660b1e3a83058f2559d15f6156519b17b31e0b527ec78c799eb1a860fb17f35465b662e65ecb70b31f632cc2b1eaf8254eb31e18f143594d1b5e60aae0bd57d5b06f18516ab1869ab630a336ad9a531c1c43ab72a3aea012a6aaeac2abec686a9bd16a33463c694bd0c12d56504aa5e3cc6ab0a31e51d7555456c0b70e34bdaf1a6af95b06ab9e2f66389097b58d470cb04a99eb1b1eba82e85ecc2a8eba82dc5bcba95f33c952642545a89d1226a8a198563d550baa8e0c751cc79aab6828a9792a19a7988d0b731e5a8c7863a863cc668c796aba8c982dd431433cd3f30a56acac88c78d78758cf5ec68d9357c6bd951af0eb55c7d99551c55c38c5b99e51c12a67b264fd630c9abe4fccaace2ce66c1d633d2f18255d5f0eb1e61ce5686c53f1825b8cd0379825e85b9b133d435940950fb16e6a85b996baabec2813b55d4717f57cd55b46744c8d52ea28e6546558f09531c55d653042f44e96615757c1124a99e15757ca39826543cc5e8cd595930a392a274304bd3ac35466b7a12a3546549d61555664336b38468bd19935431a6a99555d6d0d1b360cb991346a18fb63d63066aaec18ab8fb30ea3863d2131a55cd1ae62ae51d6d0bd98608b1266a9ce16e30c6782d52130adc85b98e18e6a8638d52554756c1c66fd9b2e661d675d41aa304adafe2c6c28d18bfa8e30ec7ae61972e61bf58cb9b1e68e0d0f328e66aeaaab420798bd2cd432ce2fe2ce7997509d50d550b52cab195f05a8bd5d456c4489d3543545d4b513a2f5550b50a197a6aac6d08304b50b55542d42d4755d4a285a8af9824685a88d1752246099a2be56c58ca2a7e0aa5995a0ba8b56bccc9122f425cad354b719b0bd0bd2ea6a94550c5142d4d79456c46c4c8aeab2864d751aa0f317a5a8799935ec664d5304355850d796a2ea5e99eaa86785fd933555f63d71))
(br 125
(k 8 12 0x3acb52c45696e2f415ac28b495b2f4b18618b75ed470b763c1693264985ecc12f65ccb361458d692dd5f1a10cc92abd9972c65ccbd5a43765cd690c7ad2b1b0aa38378b7030dd12c62cd8551d5b35417551c67c5f56f2dd5b0d708f51cc105ba8e0c723cc1355430b38568d716a17e6aab66186a95b2ea1aa63d7b2c615516a5e8d51a634637663cc19aa4f84f98f35d69069b0a0b52dc13e6a8b530c354d75a56f51d1b05e89d5ec2545559915931e2e6aa8c7a8e4b8c785145bace18f5cd590b751c97614d50554555690b75649b3540e26a986608388b516528e302ac8baabe2e614ea38b75a4bd38d2f)
(br 97
(k 9 14 0x2ca5e8b295a614eb1822eaad87d0cb0cd5943695aad91e17a32d851ae3a81a6ab95aa2858c8d8cb2f460aaa09b56c33cbf1472b66583057523655cd72d455c6157f0c11225b83889168456c30a4795a0ad16a3887915f2fe4c9732cc6585ccba932304d751cd50b3b325c413255d5b27428e678d8ab62b62ce56c81152485752d456c2cd572b40ea548adae26085c4c097556cb68adae63365cd6719955c6844bcb7171674a3aaa6ab2a1a609b25e25e65867a36aa97a06d2f43a99a2b6568aba8a1a60c160cbd0cb1b32f55f1d6b3962cc88915b33ab88409422f41d4c133457c6995aba8508e711b2e6679670cf2fc0c1564a399e23c5b85f4cf2fccb2d432c6842fcb728e57c890bf284274b185c4bf46c6843daeaad8224ef1570de2764997e08b2842449f1322e657d4732ccf04d91e608c1817e55d5b60da10bf9572fcb996e1855fcd98b395b2fe5babe2fe13a2dd5f16746c57d575645ec555731576bc5fcc2abe35e8da8e599aad186156912e19e2d26a8eb4bc56cad06b9aa608554bd9aa594b386b95b57c146ad8d751d7504f8aa85099e5f85d4cf23d5b05193a2d4d70c19ae56d6746d87)
(br 195
(k 9 16 0x5e8da31a4b85f95b27e6a8d715f2b62b214617a48aaa071a8e5e8b156d1b33c0da28ce31a635c6a9753042c45589b0bd163354bf0594cf14728c9f97a2c4569c69782aa71a5e2aa2ce156b98b9ab25ecb1a5e5d4cf0ef1c62d28d83045ea36aa97551ca70ba9822b456cac8b897b554bd1812ea31eb88deab2634d505e84284a9822f65e99eaa94ea185f8a3ab60d78ac97a58cc104285e93660ad23ace30bd16338cb98b1ace2ced78b99673165399e2e22d25e9aa978d7011e2dcbd38c6a8b199e978d764c2d25f89b15b4fc1c65e8952e26085e8d53346bcb69aebf851cd70b4aaa4fc6b95b2fc2b2b98d706ba8ead99e0d727e5b82dc479822aa51ca717e5e84c81b44a9633042f448932378b110a0bd56d7531a679c68d87387382bcbd214558b696e13b2dc9b0b72c46b9820b73accd0e70e756cd50d891e5f4b6b5a5c4c79671bc3aca706b9aadc86a8a70c10c11aa508ded1828eb7b4a588d290a33651cc795b5d413235563634cf50cb5)
(k 9 14 0x57c9789781d6a18b3304182abab6738af83ad4317d2cce72b6ba98e27e2be0aab8aea66828e5ea360a72f4ba8b73042c62b2c09753043165b9d6979c6196aa9712f657c58c58d7d62c6bd730c0982b3a5e2aa2b2b18bd96f51c5c4a3ab68d97d605592aa17ab68daae260866c5f4b7a8e419164fc5f4aa853b368da8601ec3594e32cbd181254c131a1a55a51b55c5c47588d95f2dc554a182cd4315b46daf028b5e53afa35e35e35ea19671555cd7d17ad086588735e2ae8db1eba99e02cdad17eb48b48a11962fda115f11b5a45645cd6933d8d19b071122d08c12d2c08c784996617e32d5f5d45a46083da7e2cc9b2f45d4658bf1552ea56c32ccf1ec5a4d0966908508ad9362e659831d5b19e17513c58cb3b425984d97ed78adb060cf2d2c79590ba942d08678c12dcbd14330257cadadab89aa1550b719eab8a385cccf1a6ab9624a82eaa38b2a7e5b85945ecb755c3322557515515551c854bccf095304cd13f28e55cad0ecace5542c6ec8b69ad302484d55fc34233d55147306ada362aa978b988d885afaad8b995b51c3cc5cd2f0953048daaad88be8c11aa08d305b155c2e6d0835d471e62ae56ce7204055335572549085f55b5c5752d595)))))))
(br 161
(br 170
(br 102
(k 9 15 0x2cc758d12745083ad912540f32cc810b3284284cf2d43324649508f17b38c2d5730b532cbd1a12242ac438184a51125b829ceb2f4d10b71662ac5e8478529e62ac8db2e38c8cae208f1662aca50a717531ced0890a516a2541bc89344b7142bd9711222d45d48933267831c5196a2dc4bc5b9965eb121a85a8b70a31962dcbd0cb1872c6ad8538c71961965b9da2ea799120a32f41e44496e1466483c95616a29c798c917ac39d62487684885096a6785999208926c3c88112217332c4d93a1366882a9665b86785b9665582cc464b71172ac638bc99eb88ab8c719f2e6799a21121e668b320d20d268a42528ba1660a5166478cb16331cbd1172bc2cc7594e1663acab1e61d626c29c5a9121993acb8a325b85a8598419873365391235e11ecd8d315616632e5588f0ab29c69af2126284528af11b29c2d45e8af28c11c31956c39c614e2f61425aaf22ee2cd175cccf21432c6b8c71172bc5b80da6b96a31c890638ab9ae3bd7112a322909992943b4448b99191ae1ae4496a678378bf9712ee8b8d32d613655855cbaa2eb98c4a66599aa1d603688533c5baf60ab5eceb0cf19244875ad65385e838ca35ec33d571711650cf5ec4ab6236a2e0ba91238c695735c4659da1da1e652823c6f2f4294ab0ab2bc55c4a97b2dcd118911e31e4bd714ccc1)
(br 144
(k 9 15 0x1e61461167994a12e22412e225751b10975d471294b70c896e33c33caf05783196eba94a4c8322a2868aea4a831c4daea2ea4a8af28c5ec2557d0955641541d664c55294d2b32326166a2875489136344a5644990cc9561125b8b311733c2cca5196429921661322ea658ba96e196429924e8c38af0b71ce3447109930e6785c48b6c41e66b8649c632e678f316e29467b42784c89a22b633ccb0c797d64438dd92e22b6d88ab97332e38da1755750224cf1c62d663867996ba8678ad9ae1c533c8b0bc99e5793250873828e4591238c22451d972bccf09b1c6648579964296a16e1667384d9a614e6784289b2e6658bf8af12f18e758baaee15e214b30538d2284488bc987264cf38c5e40b72d5a1196ba8326e2af24c85d4598eb1c5294710c994a6f4996641b41b4d29321165a83e83896abab620ea3324c97712ace9a25e84d84da2e09b6653309b61c2cd772d61665dd7319316f22c5985289112e5b8694e2b2274417aad8b313a12e254cf08b295a15d42541965eab2122c8b3a1161222f65289d64c2e6d096b2cd99344d5)
(br 151
(k 8 13 0x5b826cb73447185782bc4b9a229cb705796e2f45a8a338d7707196e294c905e8cc9aa5b816a7694e2bc14657a6628c5dcb52ca5397a0ccae69984a8c784aac64d9712d4b738c266559ce60866c5bcbf95660829c71b36bb868ad6638608d88891973047185eae6ba838d7758ccb08904b96e2ac9b17907daea61c28a5d495324b738c304559a217a2dccb1991825ac3456f0951993457531ceb1871752de08b29d8765c1565388b196b98ba842ae65dc156bbac61321223426bcb51d64289d8ab5dd8738c122558559c62dc2e2c39634ec16eba9961a30bd5c4bcb0e58c20d6f0f35cc8b344cf)
(br 172
(k 9 14 0x678c71792f56306796a2f42f4d5182bd82d4d10b53040cf265793422eece97a177674b89aac3833cd09770bcb3ede8518cf2f4c116e324eb04c9a2c88ea8b6ae21d95e4b897a5ab0e58c2e26a8cf19222e5acc78c7b263582f463cd56f45dd8717746c2bc8f8c399e63cc128d7b69410a2bcb50b515e4a8a509915e688b99772e26a82649510a2d66a8d134d451a3057b0e64c5dc6858733cb507185cda13444d96ac7864c6798f2d463cc397a0b561cc79a25184a835c6492a5c4b50d092a2cc528b53454506a92e12a678684d12941a131cd13046846d4d0baa1c6254608609a233dad2d40d132c678479c6a38609771c65597acf835c6b4cf25460833cb55c42d44d85a9c65e86786796a648518bd18235a30eea8bd34a5a9a21821c65e87985299e1325e9a2de8a38b99e62dc67996758b5867828ce32f40a533ca3345bd0d6b4a65d5b1a519772437665de13e2d6aee1da3ecbc9a364d7b5d40e31a2bf9bd304304cb0d10c11a2bd8deb0e678d18fb04d8fb28d870739de99b2614a12a264c90b727447c51d7f068b0e67982187304bd9750b75acbd3ad99)
(k 9 18 0x1ae39c678c719261c3ac67b321aa35c5bce726c5eca28bda3615ede85bdbd32645816e528b5694deb0e05d2946ab321aa4e9a213215e33c2f667a365a8bb92a1a233c6494a718678408cf0cf464608cb2d426cc90e70b533c294c1196b98b899935432c54c9b2f416a648cf14a3045ec136c7b0e3ec1965cd475e4324ab2f4e30bd99e25c3241c4ab99e2dc36268471102ea86080fa378e2a38ab1025e96a3b43248b83791f18e678638fb12e5b8bd88b1c62dcbd294304224b70770fa2259314522cd50558e764c9d34431efe8b717a68c232d1baa54da11a172454c33c7599363d7905e8c7977765b10678e246463c298f629c1c4bd685ad19f0539bf6b4ab99e19e5e8d1b5e35a6c433da163d892d4cc8758b53aa1d51a25b8bc8d114a2843acea8d1264c708b95331eea8cf2d45503458f75589644136738f33362fe64c51d8919e3cc6c59b197064b3a192eab423aac4aee1473acadaf2d68c986c4bca8e3cceb0fb68464d9b6643acbc868b222f2ccaa60bd3ac356d099168c685790ab93664d9b03acb751cfb63dd30a994a18f3243ccd13ac64cc10d1b266788b86fdd133264414a304cf6c58f0dfb1ecd8cc8648c16c57d1b11821a2c8aa6d786c4c8a8e19ebe95356c774d68dd8d135ac48648d1645775ec95075876baa4a822c2aca9b263cca50af254294b7193274d1068b3e6a83ccb316e2ee638638e730464864cc89a25c4d51ad2e23445cc66ca3b264599e0bd1422a64a99e12a688b79927596a06b5bb2ac3bcfb5dc14618e799a21de649d633619b6fc769872ac29c638c91c67598228e31ec38d7aa628e54d790cbb1ed191b04596acd99ee982d4a909d1d516e5a9a20c71873ace313616a6c4b89a25e86899f355bd0d5067ae2768b58bbb2e204b996a09b19eb997a38c0fa6085b96a2ee3ac9d025d1f326a38a38ef5dc5b8a399e5acbd344cb21d75)))))
(br 162
(br 105
(k 7 11 0xc885acab66c19615a32cb129c29c5ac7b2dd530cb14e588bc99a3440da5895acd8539731a2b5aca0ad2ac689171574ec5656b2cc2c45b8d51652422f25889faa65692e0e3264b98a70b98b99324a85b99a2a57933c0ad324931da2b2738cf1591a22b42bc67a421a26696e13216e5696b2c55b)
(br 159
(k 8 15 0x2b60d15e4c0ab259c59cac8b297f0ab5dcb8a2e16e16e668e712ac59567197132e678cb192bc8598ad15e136122ad84b9965b8ac95b39c244ab0b39565bca7345911931175fcc0863c6458b18b32d535d42a6c8ade1965955b2ced785e468aca1db5dd592e2d28ba852aca0a96e425ecb99f5947a42add75dc5958f5e4334ed1ab2e25dd675cc32c6b81626585599253ae6b58568688af14e12f29c29cab3b4cb0174b52d679853a2e6b8ac95b39c2b65e4b397122c3d8ab0439a2658658d11da15632c76aceb9826465aa65645e42ad7559ca733d9b)
(k 9 15 0x1c656838ca507b2cc3bcab16e166569921626b8758b72b62cc5699a2e61af0e72455b17364d812e26a8b983d8ab0d62cd171da6782f25899e0f316e19331ab396f33c652d416acd991344568d50b717d322eb8cfb36b3877ade336b999e0645535e432632ace2e66899e4b8b28558bfae6b58678b754ceb0cf2cc0cf245d716f1ae45c659f666d5b6ac8b0d1068aee978bb9171a26684ecb30719561a27d8cb5dc45c6fc971ab0914ec658d0af612255af22eeb999eb388b86a8b314ebb8bb94a2422ee4a8bb8cdaf66897333c3b47d9710711c5264d164d59089166b58322bb9da1a24ecfb0cf0ed1f65bb5e3226bcbea2e2b27396b56caf0b50ab33416ad492a3525683ada918f3b2d8ae619e63db517d3420cd45c254cf1b15cda936ad78d99935e419d5f52119d36ad6b720b515a54831e6abaa4a8bd8fb16ad68758d48c7b42d78d799e68a321da2bc648d50a73441a25388b9c6156cb98e1a2738649961c6354688cb11735c73b26023cc745daf1cead812ead8b399714e458ab45c5c5a30b532ebc8bc95208b25c5599f15b5e4d11795cccf66c63cb88112295af63cd10558fb2940c938c638d53ec344cb5dc5c4688bc8769a2658bc95667ace0cf5f42425b8eb9a134435e9099ebb890b3639d5b0ad05a8ab16edf9a20c7a3268b6212133d1715b1733ac344cf5e55364575)))
(br 172
(br 186
(k 9 16 0xcba5ebd868b1e2f656d9f0e31716743469799f0bd3bda91bb1deb6aee0fb254768cf96a1cebb9975c4eb19e5a8c918233448468d71294764956d45959d5f419a1a65e8cf65c6b4684950bd0cd6f5fd38c2425e86e55b342bd82f47d2d4d10d693f0d133c75b7a1c5344344cf09718233cbd1f4754908df8325d56842f5775ec27eea96a4ab521a20a3242de97a34d9d12118f1212d4759a20e72d46ed771a24d8608609212d4529c61ce1aa344d6aee2ee67af6b6b0e23e27ecb84dab604bb2e4d98233c34661cbb98264c1ceb68909a62f55b0659fa2f439cb54fc56c25cc127e4d8bc98733da905ea5e3522dabd8484952da5a99d61c16d2d4cf0bd305bf05a99e254608a53b42f65e8d6ab60a52f633cbd64d7938c56c4fc2f6c993f5e5e50af09092e5e8d094a3264fc25da917a2f26796a3e8d69a101c4cf2d4bd8972cad492a09525c528a72aece82d4952ae674c11871a317a678bb84599e38ca50e719ead823c873056d3459b0d68bdb0e4a86b4b52041976a4cd96a16e7d8c7ad619ec3ae232e63c12e67c7d6e43559d12a14a33e678c166c28cbdb0e68a321824bc8f87dba61666588b9872f2bd85a8689562f26587685e84a9a2bcaf6678bd9471ce33c5942d4cf9565ed171215e416a55b0ec9865cd09e632e23ed0a8e342a986857963c63d6b32619e3bdcb3ad73)
(k 9 15 0x19a3057337a66cc8b3a302be98d0c0afa5a85e8c919a2f23265799137a2f23ad870d7196344e693a19e8d85eceb1b52e6c9afa19b30ec6867a42b693f2d5c50bd121324214cd0e317131c6b9820bd3324595b33c2eece96d3440cf1da61ce35b406b3056d344324718cd1a216d685c55e433c768718fadaaf60b7344664c70990bc99e7182dc99344bd0b718e17117a718b69a2479822f2648e619d33433c664cd214648d10488a7344b8867b324cb2217b1cd484322f29d96b4b88ca19238c6785cccf764d69212e27190a0e26b8352719735c4c11f40ee0fa719735c5b50c90719965e8c71ae17a678598eb1874fc5cccf71461c33d931935ccd687197a60857867b0e90ada2da2f661c9f8d1982389a25ab4a0265812d4950fd6645285dd991735acc908bb32668664fb3045ac4bc38d172d627ebcb4a0c730423cd31962f22f6d298d33d190bcaf6b997a31a17b6f4cc8c9b1a388155bd19d332528c8b1a31a1b49526433a12a4baee5ecb6973304d159413632268b322ee36acb8598345775b591045991344cf0e71331f64b86899e8cb1a35246426d770e68c9b522ee64cd17556d61c2e25dc9b322052ada1162ee8db36c69a20c115e33e5dcab3445dd1b32e26d871712fe1f6bb96b4659d0c396b1323ec99b0231e3aabbb3236ab6ae62e247c778cb0578ca2f45cc4cc9732d971871995acb69ae326598679770c11332cd736a4196768979f61f6b985c4d72da2f6484a161c7706bb0e11e998fb0b996eb5a321e6326978978af5dc5dd5b0b896a9f93623627e64d8706b2e2ad8cbac60b74fd6b02f4ab09092e578ea33a5b96d5dc33c46c5b59964c304751912da5baf61773b4909935ccd1694d5))
(br 178
(k 9 17 0x31a1711996751904fcbd992cdb5214a65c518798b725428c3cd9f2b5915d40a333c79b3616ac886a4c8aea664950f31755dcad59c3ccc899a0eb5d4d2a5e1e639a6743cc304b7334156bbb3eb984bcd9b3a63c37a3345289567467b36ba8634ba92a33432623d3f0da2b4b513f11e64cb194a0ad5d4668ba94acc82d4eb35e0da2957763d916c41996c5630fd60417ad88c8b0217a5e8ad0cf4bc9919a25e22ca5664694668a50cd664d164c4bc645773ac67cb3ab61d733663c344c799b5ed991a625e66cbd2b6ba8156eba5e37e1a6cbaa63aed38d8aee386332d59bb63c6449799f0fdb62bb9750759bb66414ae8aeac7ae63ae322bbb4a1fa1622e6678d16442e667b3e1d73f433d9f3345dc79acecda7e19e2c4be97534adeaf23221aeb38344ab31e18e3bc2acaf3257719115b59c1d62ea68ade37e21c588a32bc1a257acebb96e1732dc05a94ac996e2bc34abaaee688bb82ea4a96e7584a9822ee538af3242dccb4bcfb0b18c10ceae66790a12f695bd13f34c14e608478a719b254644b32e614e5899e0ab33cc713f0a333cd10609626b86795b12f2ce35c1566791ec985eccf67c64c5a97333e9f96eeb85fcb72e618e0b75d49f8af3443369f9ae528bf9752ce59866d1b1672e645868956322498b3991193085295732dccf71459c4bc675751ae34466b4a1e6182718cd13f35c69ae617b5cccf0cf1bb19f29c29ccf33463467ace27e362528da99e2e2ce8c5af2bab361ae18b39d770d72c466cbb99a19a52845847a3667b22c7825e569ce33c254d71a60a91b125434cad5d4cf863a5e1ae1525399e6085b8a509533c5699abea2e0c8aea56c2c62bcbaaee528ba8cd2e659831cb7304d11ae1de56c609a60bd15e14e324cb1e619623eb996e688cd8d12e66b8489a69f8ba86ba325f435c659755cc27eb982dd736ec16eb9aea668bea5e1562dc254589ae31c664cb19915666879975345913ad6b)
(k 8 13 0x58c162c8833cfd485a50cdba61c6bdace2c6116678658cf2bce2857b4a0cf15eadb0e0cf0cf38cfd1a5304b10b8ab6684b588db8ac88718678cd93b38db559cb50c7b266b4cc8bd0ed2d63aa28e344d096b6955b16b58d910ad3221d52742a663d932eec69a261d6735463cbb8a3856ad611228c3549d1f65195a28d530a359ca514716f54cc796a688a395375445cb59770d08a533d531af1d65dd8f4859101a96b4e4bf6bb86a5ad312a385bad6adb0e2a638a3b4cf0bcaa6c78a98c49da0cf6fcd18c163c6fd476bc0a5484891361670bd484cf182718164a310e174b533c28c2accf242529a2d0855da95dc28e67c344cf28c16a6796b48435aa3962adb3631e51c5ac5ada10cf45d535cd75)))))
(br 162
(br 173
(k 9 16 0x13e2dc30cbf27e15a5785f9a615a588458578ad33a9093f0ed34c6899a16e1ec2fccf0d096e2bc67b5e0cf1943d9520ca1ec858b11a333c61b5a16e688344b719230cad05685e4ad15e3d83d96a908d130a7681da2dd212b4589a60ad344cd5d40488a5614116bc8b3254cf18e19e719620c28f22bcc703689531ce32b428c5f8518a975428c569cd0fa675ad32433a5942bd7d0599863b5752042d65a48b1af2bcbc83dafae08ba89505998656b5a669fa0ac9911ec4885b8dd9a524459b0ad58c2a7e35a5641f6ac8a3614564951174843443459d0d16b55919d0956b490b02d5aee90b4230ccd87dab24fd852441da908caa7ed7afe1696140d75fc59b0a9fb0630a14714a3b468468afec2b063225a45fd816bc0715fd8512a48429448497344912bc69826c528a39662dd2115a0b3173675211a92324a82bc568d628c5f89534422e2d25cc7db62a38294fb0a530d5919b6842fced615830649f612a16e8b8c375451c5b85b9bb1666851718615f565a36146ecd69da15a16635e6b89b15a8b83e84d9322845698632276a423d85682bced614242568909426189534d7505ccbf18e18e4f8c3342c282c5210a1162c281ccbf2541bc4c9662bcd317515e2fcd10d30598d72541ac4a84a86b186e4ab21f635d83162c28c08cd7046042dd9d0af9732cc478619dec28ce99b2ea56a423d8ce8d30ceb02908ac9a209f6846585f84f9de2aa658fb5646758318159d852456b354346bc811e9095a354c30bea42768d88d18464cf17e8b8aa9daea85a99d0cbaaad097d0d5604dc9790ed06195a2c59b0ad5f45f4b56a5215d433a5dcc18aab4219d744d0b362e6caaea19b5d56534557)
(br 140
(k 9 17 0x2a46896e2acb516205e5532dcaa95f2d42e65aad60a92d4c35d42e6166b596e5fcad16913f67c30a698c2ae6ac87458560c4fcc1ace1732d64a859da127e2aa59daf306688af8ddaa65643458f17334c2e669ad615f344b996b60d855d42b29f82fcd10b72546bc5f85fb06c28e208b15e528c2ad25d42c4ac855ace9fb7630a30aaab4a1755546155f2b259d8f5fcd508b99e29c5f8c308b0ea214cb09f8b5aea2bc951731670fb255af2ac58abe564b32d630d83614d504a99e488254cf0b5ace5645ac16b59cb30972fd83614d526430c2feb48b39831625d425c5992a5ad85354a104a99e169254ba8af9592d6306b3b0a6a94a0cf5e4a915a0b3b56be8b5ad21172d64aaea5e4cd3f45542fe658689660d15647b86a9626bad616a31e33ccb0ceaf232a30abcaea0f763d6b5cc15a538b506792a16e32c8714668a3ea982946b96e2d42ea6896b2cc5786b98631c2cc2cdaf0970d722d833542e6688b314e1a25e57533d673cc12a2b5792ea0eb352ba82dc9517e60d7919a2eaac85ed7f684d10cf59d57)
(br 143
(k 8 12 0x85aee2dc5babe7b8b315e4fd7f0578a35fcd113f15e34d9335455ccb0cf02dd773ec3765f82f659abe7db0a2d428e57c4f0ab60c5184daae689aa12e5ec51cab0689aa1a25a99e16a8583447d8ed5ed5f0ca9a21a2bc856b0aa9996ba8678c92ca55c2dc2ae34e5d4abae65899e2ce64af21851475d4d518557cfb056aee54cbf32c5786596e0a5614c70a933c2a4c90812d25e4cd3b4fd0b985cd935e41b15d4a53456517916a16668b060559662dcd105ed752e66794e1566a8c28cd9a265ace0d714e588cd05b8cd5e4ad0cb15a7682f26b8cd1aa4d97315a5a86588b0cb0952dd750b72b42dcab1a668aa60bc868ae6d7868b425dd7555cf3)
(br 179
(k 9 17 0x1852ee0a72ac5cc5696e9f8439a25ac5396e5a49f96e21c344ab2d416a5dcd13242d4c319a10e4fc4b8ab18676aea18d0ed5dc5896a1da4299e0cdaee4fd6b5fc33c33cab17e08b2fc7196e0489166793230a25cbb95a32c38c32c6883b4528857145399e45b7a33a2d2568a50a725c6ac5286ad9d14e60d770a564cd109d99b38c10abc9966795e1961a26483ecbb9a229c62ce329418e52b0a0c932d690d596e07696a438ab32c618659924b84b99b1955cc55862cb89732d4688a932c3457b1952f654cd197317366c2d4ab0429da6594e67aea0568a721ccb16e16b3161c6b996e0b59736acb732cd10ef09538c6a42b5910cb15e2959d344c919719562c5e4c5b5664c2f29db4619262d73064b16658b985a996cd85cd9b29ccf4fd2f05d4a75cc2c5851730ad19e15a539da6585999a19614a5dc5d4b329c2e65d48b0b364cce99e15a32d3f3441a23885a8a52645cc6886595230ab5aea6b9e613f21c1622dcc738c16e6597e30c3263365ecc9af229c25453aea5899e35c5ac6b5ab0d72042fe5adb55c419ebe93f2d25e4950c30b3112c193b2d61665e57b2bc684d68328ad5c44a8294952d653aea66832c811ad35c194a90a91ad194cf324fd0a50c288930ca116a0da568af0c9a165cc658fb27659818f5d46b644d10368955a45d4cf1954fc4fd731ab30a1de3ed2f0655856ac68b3a31e7b8bf95e32a21632d532f668c25cfb5d5af068b42b589e0c8966c985f8ef166bb8c8a7e5a427e5f8b30bf92f645ab052956578f70b35ec25c2fc8b1ee7d96b615830af1550bf1963459d5dc22c22cab1862dc57814a558b72fcf70871ee7d8b5996c28c28bf0d1674cf1855a416b32d850cb32a674d14fc9135433662c3457b33d57)
(k 9 15 0xb710e33d751921862bc7b87684d96e1d6508619662d62857719eba83dcb71a333c852d43444297533433c264294af08918b64465aea688689562dce31de2ea294bf0d587b2545293632c3bc4d83dcb738c658ba97e428bb8a529cc90f716b1421922f2688bb99ec5867ae6ba8b98658e2578ba9321ee32c62cb79731ee678c599717e5cd750cf2bc852d42243dc22ccb1742f2648718bf14e6790a10a579753352f0cd0b58b50b532cb9b62684344bdae2baaae03b4991592f2b98a95d45cc951a668818659afe1125d4d70a55cccd1751ae2f25d5730679964285d4bf9166896a79830c9716a15f5d4b312109b6146895e16b6841ad5ccf717b5d56903dd3315f62cbd93b5fc1126585b936978c58d8ae65ed756bc4f0b8ad60af5ad850c28af5ad7308b1715cc1dcaf0af2424d8b59ee1ee1664587b88b2dc30c2856b2bd855fc5fc57da31f626c5ad970f8b0ab9aea3d8578caae65bcb485dd9134212ab48579a2bf8d09695ac1734bcc89591732fc2fcacad6d582bc559960ef5acb99532fc2fc7d96e7bb0a48868971342ab87789b0973ec16ea995719e5acbf04a8995acb334cd5)))))
(br 157
(br 170
(k 9 18 0x5f98f0cc97ecf8f719959c56c6b9771de2fccc85f9770bf68d6907d8d89991335a4bf21457c6083bccd1ad37e39c5b8c32fd6968c5a46243245b9862d4c78ed33417eb4b224d858c58db12fccfaeebf9aa0bf33c2fd630d196535c7785b8cf1893044297ecc8166bf9865a41aab186ab3213e30cc1335bb1671de1aa1322e27685c46f3445c4b5304624b8875b324e8cc9a65fb3eab861da305eccf2d4648bd0c491e214cf2d45799a718678cd1ae6881265dccd2d46bb2e1ae4d866afe05a99a719663bc0d55fd692be2d2b5816abfb620bd38d6958c214b88cfb46ab97e3320d755c2d58768417e15e2fce31ae5a8c35a56746c1572d4cf1aa1a265ccd1361a232e5acf70608ab99ecc96908cad255cb559c5fcb296b0b559cab826d7f5a4cd35cf3026c332528999826896e2d2619f606aa66cc861d7f3acbb84285a8a359c25d7733c6c5630c12ee19eb3aae316182668c589b1715fcd50c15dc61cc599eb497e0429d65dcbf04dad26a84599a1992fcd109b0993acc31971a2679de05b8d199ed8ac62fa58cbf9712ee608325af17e17a16ed783dd33664c10215af1af68c5e4c497a5dcb50d0b462142f57724459ca333c1126484a97a3125f85e55f0bd5dccf3ad870cd312136136bf8648fb1dabb9821f619e46c58cc12d45e4c92156938d2f)
(k 9 16 0x1bb0768c354cbf674d506ec5fb3a6aaae0c9376f28bf15708916a15e9085a94619e589fa2ae5f8738778ed1922425b9362ae162b597e6ab4aad85f9bb1c6236ab86441ecc192a0956bd9d3f4254ce8d32ceabab63222a655d6762c55c58d5b5e595016a679fa19ab5ab62ce186ce8fb2d632a2dcb596733ad187996b6443ccab96b62cd51575e4035c5b9622fdcd694ce9aa08933ad299a34a354b55fd190d10186c3a5e33a60b5ea996b16717e191194334ad0d74858719a30d9d0ef1aeb59a93f55b097b0e4fcadaf216b04795a619a6304688cdaceab8c397719530ead8fb0bf2ceb597962c2ae38c484ab9ae2ae59d7d0bf5ad5b15b3457f079ace2ceab97f1671faad86bad68caca0d75ac5f854cfd2d6c1855ca5033d9b55c714c78fb32a2ae76ad26a80b146cd7182ab8ab99e0bf55cd52d446c1ae2fc619aaab8718d72d55359c55d651810c8b4a6a839cc909096a594d705996a678479673226a9fa1fa35490b1219558c594c11a54855756d6d))
(br 159
(br 173
(br 178
(k 7 11 0xac85fad62b45accd0cf0cd2dcd11952fcb98ad2d62da5896e33cb5035d6916d17a75ad62da254b530415e14a324bf05a9825b9c613e658489a62d60952d4b702e8952da5a8992c4d71912ea091644ba8952d46695933d1b1790bf644b38b38d70b517a5b833d172f2668614b72c5d70b38668b122d7916a648b68d48deaf25e8deb0aac83246697e1852dcd75acfd)
(k 9 15 0x1aa33c6941aad2ad61476943556b3f4b116b16b1d535a2f4b50fd5e4b15d45ac18235476b4e1fa3546559f16ab58b5b3ad28688b507696b32c5b9d61522d43558508b16a5e9faba97e17922e3b5850c19fa354b5b2a16a1ad306719922f2324d717a16a6085996b1ae1924d8ed3543b4d35d446c19e3246a8c19ae8da2e28e5b46485e9aa0b719751cd70ba9ae2da5b9c628e65a365a833c5e8e3196bc8648cf16d32cb53f422e5d4694d551cc2afe0d35d46b8d50b76545685b8d36156b2c43f43251b0bd12a5b84a85b9ae2f48d8b68fd2ea67a365d4c497f216122679962ea654b69aa5a85b8d316a16e6b8ca9a518b614ce9aab5847868d8905e856b4e6aaea5b8355835fc33cd08a519260c324589ae14a34ad08c91666aa361a533a2ccd55ad171a732a60c254674c29aa2be65aea19e16758cd51836ec27ccb6243557f1755aced2fc1da0a12d4e685aa2ec49791475fc3b59d69433ab8b2a1a3734b89c133ab582b4d519133a8b8b98b52dc51ccb0bd0b50b72f4cb5e4674ed0d1b3ab5aea66ad218234e64445cbd3f475464d711931935b4bd06b16217a5b4bf46cb5045cbd3f59d0bf1ae17e5a85a9a2b582443b56946c1a72c42fcbd12a678d70bd32cfd61461c5b4c28c3b228d83f58764c30a768d1674216c3afe30a23e674c297eb59aa1a357ccd98702fd6d2d45b4cb30a6759f04f9961965b9d61a92f26755f04a9622d66ab0a0952d59b16b05fb36bc97a16d2c447cbd0bc9852f4ceb7a1ae2f4b561cfd0cea2e22e68d8516d2d42d58719d5ad695d559))
(k 9 14 0x19533abc83dd4719a60c16a658d319abcad62f22f25b8b59962f2c286657962cafaea1aabf83165899e17533c62cb12d42d65a9822a60d116a5baea51c2d43dd755accb16b0b896a1aeb59622be2a65a96b2fcd55b468cbf8778daafe6156b1a530a346b597f0fd5d5795645ac6141793accd17333c324d73f45acb7179076ac6c28b1056af266996b48bc8fd2ea0cd1fabc975644344c2ad616e3f435d6b5cc19aba9a6bc8d71da0cf0b535d790bf0b733ced3f433eb985b9ae6156b07e8ad08b33433cb55e4334ed0bf30ab5996b48332ba86b9fabc8ba8a53b42e6cf865b22b5adaa982d23ac68aea3f5850f361c19e35cfd0f36745b8b1996bc8bc99b19b68cc3afe032d755e4d29a21965f85e8355712fcccada1aa1a277b0ab5ab28f85296b0d717e0c597e769a332c689aa2d42d438a7eaf23456517334633e33edfad6ba8cd85a98562d690d511b1966886aad619b30eb28f30c9b3a1565b465ad66a88db0acf866cd511b216c381de6a8cb6156b18514e644b5979594fd03b51b6156916d35a6d4b556567))
(br 163
(br 170
(br 106
(k 9 16 0x28c598da19a4a832c5b9f61f6334b30cd35c8fb3223e2f67daea2f631d7f3461eeb59ae0a55ec2956b2b6778bda3e12a35c5e84798608713a4a96e7d8346508bd5a425c244f70f72bc90af60ee4e9962b22421f6acafe5acb3065afe19b23c1ecd70a332c254bd56c196768d8ad68f86b8c317a2b65ecc70cb2dcfb11f15b45c5ecfb17b0cb5adb12cd75021cb70f72ea5599619612a5b9f61a33dc518c735c5d4b32258508f1211ae1a66591f2842bc951752d65985286788f95e2b6619421867d85a9ae16a12e5e8af0af334cb1942fead86b55b19b614c9aea0ef166bf86699646cab9935ec3b47daee3b86652f0b3254664cd225970deaf617b2b6bf8b499962466432cbd5accd46405296e55c55cad96a2ae6386598f192bd86fd7b2cd7513a0c111664c644a513a3326448928c3ec77a5e2f6acb4a13a2fe35c5d55b2d456ca54843105995718e312bdaea342ac8baa421752b2bd8bd9222ea44b4a1226582b65295e14a5b8b30a55d5911a41de47c7d8ad9212d659aea33218256c1f4b35d57b0bb92e6597a688615b11b15d42425d4b36641752d2b59962542d2659422ae242b59752cc2cc22421c952dcfb214156c39691693ec17ab4996bb830c32ccd17b2d2acafe2fe1de65a422d2b587d8cb4bda30519571b12d46157b5d4c98cd47d73)
(k 9 15 0x6385b9f66885e8d356ccb8d72e62322246897b33435cf70f71912d45e8464b997a1826899a2e668c65c8530a10ab4a4218f1b15dcd111f6ec2ee688619f61467696919e718d10ed615790ed1a230ccd5ec30c908909a213e30ccd946186344cd56c33c5e490876b0a30ad885e8cf0eb3ec3ac19e5e9462d5b1215cf5cc30a768b519a23e5e83acbd0c7484664cd65c1996c49098573d730c311f21cbb8b70cd31cd15ad7532c31266823eb996e2d65ccbda42cc8909a62e656c27ccb11f5ecc10bbaf656c16b664c4b9e47cbdae62b665c5dd7b1790cf2157332d7555c0ab5d4c39776bc16eb79f61f653861d691f65d4bbb2e1920b738cc1186344539a318ebf8558e330a344ef05e4855a465d572fe5dc31d7532c2dcc287d9a332c5dc7d87d94ecb82f4cd1a210a649deb58d1868c55b36678c1060b46658658334f719eb4814e688cd1de558c299ec3aee0bd15e32c5b9821f63bcc90558cb38ccd0a70892ac66ce317532ccf215734bc175332448c132cc286155b196698ba84bccb166cb85eb0a678c28669851bccb9ae0cbaee6585dcb73ec6b833d7719aad823cc30d711e5b8ac99e19697b4668819733c8561c32eba99f04299e2dd8756c324325755fc6c4c384aad215ec9aee0bba5e16a5a4cd8bb96d2d2f199ec397f68c33ead8af8cb99e429770cd99ed197f17f2bd7b38d1b))
(br 172
(k 8 15 0xbd9f632c6b83557f17f35c32c35460afe14a6bb0a14a326614cf5e4fd0b4ada2e6d28b1af6ab832c30abc91ed28d705ecd1af2d2b2605a4d3304658cf61438c5e96a18268a3612a35cc983ec60cd712a2cd851a28d9aa0769aa0b3354fb1a235c1667d9963f5855fc2546b8355ad1a234a5e9f61f6f2860ced11735c5cc6a9421465e85e94a2c5a52c67d8d10d12cd851971ad6fc3543b4284d517a2cc589f6c29170c291e38c354d761c61c658d53456d11b18519b2f4cb05e8b13f466c66ccf32ce30679963bd730b5061b7233ccb18e68af2baab604e9bd5ed8530e1853b465c66cc38d28b35ed852e67d866cc3af65cc28d5b3445e458c3ec68af6c287d8d1336ad8bcb2e65aea1730bd5e42f5a95d42944a8d70990c716e7d82dcfb30ebf9aa0d55d4cb61435c6a97512a12a35c254cf6142325a876b0a65b4e7e8bc9a31633325d57b55d1f)
(k 9 19 0x1923342b5790334fd65433d755cc0b75d4a71aec28ba9820bd15aba82845185e9622b421c569dabab0a162c88cd32c6ecd68d6ae605e95a65b72372d08d89b919b33e6584ab427186bdd564415e5aa422c4bc9cd3f4b18d31830fd2c51b0bd3041912d5211732f57569417a37a9097512acb8735a55cc569aa2eabe85cca91750e346dad1871d535ac18cd734754d6b22ca88d85e45e4a110a5e85e94a3b431cad0bd3541f66a8d89822c66392a2f269aea1ae1ae2fe4b9aa46c2cc67c9523e60b0604299656831c31cc32843bc9515a2cc1da508c3122658d7355210de8c15ac18261d9f0d560cfd0cb0698d53ec8bb622f2618d29796e5752c58556c30a304d318535c2b66787185a9aec1858b2a2f22f2ca99a7e82d5a555c19a60d5b19f61419acc9855fc6946157f6445cc30ec2afed68d6999322322c2b2a6aa320b51f65acc716b15a2d6c295332c19e19e17a7196a7e838cb517a608b495a1c1182368a9294196698d717933c1525a832435c592d454baa35a16adc9792f55b5d40fa1de2b4658b35a4ba9812f41ec22c7d1b422d993543541de6a8e31967e8c1afe5d5852c42d4b595706156b35c55ccf0b532d1f0e319e5d433ccb21461461c59ad2644615753545a4c088db222365ad871a72d655c30c658e309f61c5b8c399e8db3e19b152a98bd1a23522a4c38c397a2f268af61f616ac388fae6196428678ef66c1f6689aad685e85cc3ed9b30e309aa1ae3ecd16157556ca31853dd6d)))
(k 9 18 0x1aa19635c77b2655c6556b5b45645ac64cd55b58503f46ab0a528858c699d5ac4bb0e32257c32d771912d6c2ada16b2beb68b6b0a608334718f31ae3bd8b09718265832c5f9aa655575a56719b2da5ac1aeac8c39915acb4b0a2d2caab60cb1666a86a9de0c93bc7597e0c79956943ac42b32b98ab0bd0b7214bf0d702144e973614deb3213e3bd932cc1de2e64fb26312c3ab66ab9e1d61ae186ad8de32c10acc97e608cc8ad9821822fd6731c35c638cd05eb9e1562dc8532c2dc61d89097186312186adbc68b8b8b662b642d9b31e0275bf615992b6366c9abe0deace17e90b0a2422e6d096618961d5b2d2b59aabf8618cb04d9995ccb384d9966a8c70c491626c6684497e30c648668c938c2140852dc55b0a7d8ef1992de5c49b35438ccc98e5298931e655730f72e2c98c9abe5acb789f19609b17e6a8d10439562e64d82dc21cab214f738c30a5e89d32d9905fade2e266461ace5adbd30408b2fc779aa30c28ce30428bf22ccd0b98ef354618649c64d8c585b8fb0cc9aa5f8e72141c6b98c326cc10c11aa32e5cc9b32c59cc75a41bd62cccae20c719677ad619962c65d6b16b30426d875a411e718c497e32ce39af57c346c386196b6657f09b5bceb4bc3169798f09b25e346166b897ed8967062465d712b6d28d799b1ce34a5fb42e793a34a68460bc205e99615f2cec9865921274d52cc32c24426c851966aad20bf4bc2be16eb597e17e5e99675829c5ccbf4bcb3982ccaae0d51d61524f8508b5152b483345593e13e4b9826581165289d344a706f11e2d23ac60ad60c3b2e5fd6b27c6cce58458c366c3356b0c162c66c9b5bcd73cd55)))))))
(br 115
(br 161
(br 144
(br 170
(k 9 15 0x2dc1324e85b96a28cc90b71925786884c96a6385fcfb132344bd055b0e0d538d1704e9aa324578b18d538c6296a1360933bcab0ab2bcd10bd16e17665cc53ec9705ccc513335423cd10ef5dcab1712ee5f451cbbb7619351dab26c2eec596f2ec354355771773245dcd15ecb30b0ae65c4b717f17f61d590b51c6be8beade042ae627d930b52c2c38585875bd472ac2d463daf1931ac5fcd7956bd8cb871ac661c214bf84f8a363d7304997f18f5ec8f0bf855ae642a5ec983597d2e616ad0ade7d85bc6b1af1f6b99761bf35e37e558bb0df98777ccb9f65785d4fb5fc1dc5edaf32eb7aee6085dcb0861ce32d4bc91717718751cd12ac35438cc119734635e8b9791ec1eccd93231e326499a22b22eea3956bd84c8b52eccf0fb18f35c2de2ea274fb2dc25c42b0e13a519920b9859a66ba84bb0e6489d0bd0bd63c31e5e93a6b8cf26416e4e84e8c796e9984e8558b092ec3839ae637abd9326284496108f13e65c359f613eb984f98f2e611e22451c9f5bd3330430428c6cc4eab2305930c165419ec9aee182182c985e88f28d8f344eb)
(k 9 18 0x61c61cbf86859735e678182d795eb9b2a0718b95d4654c90b534462b22097304c4b0e1821c62cc4d8bb2d43f4c55cd6d0b31b5342608304f96257d04c99e0b52e6b88d89955f4c102d4d0afa5ccc11a61da678d15d42d42d46899e302c38b89826aa7a17b3146a86bc972d436a4499231e1f62dc6ccab6bcc1097182c982d4fb0b709326cc52f61a6559f228e2eebd99e0951b315662b2a31e0d163cbd992ba9d60af2545b8b686992a06992ad48b71f64eaee16e759935d4c9177133254b90f90d799232ec78cf1631a65bc679f2ca87c9871815dcbdb6a18f5dc5b8679f2ba8bab265a860416e758f95bd950f907b5bcbd8eb63c2c65bd950c79476544edb50af2ddaf1a6bb83e475b1e16ebbada628ca8d10b796632a68aee19e8b9930bd99ec39aac8860817b6bdb5304bb8f92d45b43bd7708bada61d8f3140b5304c98eb63c63c72ceb324182c78eb6cd7505b8c3b1ebb815e5ab5e51c3ec5db1e5bc63d9330434c4bcc781ed8f5bcc53e41f6bb8bb0fb304c906bb1e344629d6caae60651924e84c8a911734c4e8a30bab5e608f91332e49519705ece308f5d4c118e325af0c7982c982e4c908f3046b99e31e31c5d8438b933c2ecd30b198e4d9f25aafab083b57b16a2f219e76a761722c25a8c12ec2cc9b0bd96626c4f85d9de5fd731972fe3bc3bc6b8b933d9b55c63c37ebd85b5a563cc12fe0c131e5799b2fe34a77aee0c107d993254c91daba94519731e5fc584cb99e0c163cbf87199733d772d57d0688558af66cbd92e09f1610af5dc973ec3545b4b518a5fcab30438a4997516128e28e478ef2accf1c517b6940fb32426cd72f468aea75b0e0c5694da8d528a0b5684bf9661661335d57b1363eccd85592ec984bda50b6a5e1e65aaea1e64f83ec9f0852ad930fb1752ad7f1972febb9821755fceb5cd59))
(br 186
(br 162
(k 8 12 0x23219ecd83eca90f92d42f67d9921f65c85bcd898f644549a2b28bf8d6afa336638d317d336d78be99b6e466cbeb221bb6746bc34591372bd8d7868b22db99b1a6bbab613363c0851524a9920b73e43e5792d47d82dcb531e68acab982ec354cf0ad13664a2e27a768b509513a6883458f2fecd97355c1a6648d52e2724d897135e578b89a6254b504db1e564d10c89921c2325ad1975c4322bb8b33449d0708ed16ad8834dad0eb63c5ab421dab89520ac92a428684953844cc679aa1662a4d166555)
(br 126
(k 7 13 0x5cc5cd8f0d4aeead99103a8b996a548648c10c115a324a96640a363cfb0c95e4bd594595570bd16ab88102c797d0952a464854833c60b5e4a96d2d5d51471732fac796d18f0cf22e19299afa12acab5ed683ec999872e460ae20a392a5a8c92f5610d709f13a2e6cc9923b4608678c72544cc4aada2545b4c10955ecc79f612a5b5871a55c43241827db4acc9aa099694194c92e65e82e6d49872542e6448815b4b896a12a1825c8b55f559)
(br 96
(k 9 15 0x1771552de2e2ad98e31e31ed7a6631e0eebb88b8ad8d1ade7d8ab31c146b085e8ed555b10c9aaa31eac8b7ab69987d96d0b314212a6497a3b4eb27c1765184a95905eaaa584a33ec2c251b625d9af2c20bb554bd0a31552ed6d1931732ec63d77564344508ccada55a662aa2f4326aa9a20fb193345552e64a868ac275831268aaa2eec399b19b4cd5b74c1192e64f8ed08f344eb33608f68c5557156c5bcbb55c1aa3ecc71d60aaae26aa661aaab8699571aa688345593b4099ab2448cb9a322e62cc3ac2aa8ac9a25e8be9572b5bd0768ad2bcd11d43b4b890a18e4e82bc6788f344d50aab1e5e83aafa18f5c426671b3213a688aa8aab1e5e8c7afeac82c24785788f5558f0cdab251cad863aaabf8718d533ca315b0b997aac8cc9471331af6258f193332ac86bd895dc3ac28e5eab617a1e6b9b5ed8aaa15523d5718722e35e2f577584951591423322f468b4a5f42b24a8ad324345634bd7b1b118f3ec18e7d85b98f345191733245ec2ed8f1263ec648c79a25684a97ab28598aa863a7a585711722b417a978af27e7182cc71ada2b4f917135c2ac2ac8913f0fb4bc930930932ac25c5b4932bc6b18f21cd104391215938c6b06b14621c1775546b1f6499a219e5bc3458f5843ec66da91a9564688d78eb1af1ed6115913330eb097a312685552546d433d612da7c834a4b9895545697d2c2b8b26025d872e6b689517d2e6daab20e35b456ab63625643ed8f0d365435e2b4715f46556d58413e3b825c498a316e3b9a218e1dc950bd0ee266448559db362b9843993344b305195e16316655a5e35e3ecad8998f64a9c62c26baaad68b18b1ae22b6688b197a5944f5570e317f6a55919b2b263d6d1590fb1d6c79b518f2b4a383e4550e2beac20de03d8de9e8639c6b887192a27a38cbd09eae21567195912a2f48506f16e6886d58f1cb5c4be9475855523cb5)
(br 84
(k 8 14 0x1732ae0cf58cb530e2ae8c87c8eb063ced55ccf5f41da3446244bda12d5735b430e518cd816acdb46be85f57b51d3d56c0eb63c5ca322f21d6b98fb3240da9f26cdb15ccb50e11922b46c41736c58f6d4b55f5650708ca3445e8c78bd2da19e6983e56f25e05db1e5999eb98c785b9a261c61cd36bcb50d301ec8733cad13a0ad68c5c92a13a19e4a8c785699e5a9c2be91917d0f62ec7d84a9d62ee19eb992f1a35f4b5075851b26b9863ceb146c384a8679460cf28cb55f43ad2f7642cc5f52f02a8d12d455c9528da1325610991a216ed88893121a63dab62ee4b88b9332cc3b42dcc91ae344eb0991ae23ccf2545dc2acd11d62647682a8b992a2d4c921c3243245d9d62da6385d8eb33d2f03ad8f21cbd0ab9770f64a8648ca2f435c136584c92d4254c70c73b42d46489916e6885a8d11da67823c9b2f45528d55)
(k 9 17 0x5786a9122de6885e8c792a1361f43b84a9466482f58f35c2aa978aa95723cb29a2758438578d16fc1a2d6adead86ed592de1bb564bb055ade38c254bb58c66d5b4fc434434e30ab05523cd108f2f456c5d9ae678c79911ad322b08b0b6a0d7b1e4397d2ca569f204f9924a8d11421922ae688a125c26c21c4ab5e5bc6957f56c1ec1f4d70d11424799e1463e8c892a1d42eeaa8922dcd10650ba1921746d159254b90c92042cc638cf0ea5081945c9573543a8815c43119130e7cb921663cc214b91a226c56c5e91e097254b717b0d7b361ec1ac4d87b51c2f45f0a333c2544392ead8bd8bd8e20faad96612a28d772bc23c5984c9b53e4ad8ad82ac8f33d9b34c18f34d6315b3445e85cceb2b61363259b5953f6c45643d8bb07b23c23cab0aab5e31628d552e20f62f5592c2bd8354bd1a655b261b364d91064b26be9660bd2fa438d309b21daf18918f21cbd0cf34d550b08d1554a30d317a0cf6ec870fb585630aa936ab8c8aca1ad33668ccbb1e37665ccf2feacaee2ee0c9aaa0c6c395edf8aaade2aa28ed88b8afabf8aa9611474f443b5e1a35f4b2869aeec88438cf1465fd9b56c2f24a8b08d32c6da9f22e266cad832aea9b16445cd79594785594fc610c92b22c232419eac8ac98e1d6594e11593242b631ec99926b46bc89585d52540caac661c89354326b09920d55dd5b2ae30eaca1a35e61cbeae22ee2dead8a395961c26d7317331eb097a0d3254bc844ac208731cad0c71a6b69f2c08479a127e2f6b686b5772fa2fab8ab633621a34cb6b0e36a2f686afa1932cc75ae636ab8ab2326366759a131e18f3857d0b315a2fa2b4c72da12a699f236261d0d1af5c56117d11e3e4b8aae08f18e7c8254f934c6b8c959479)))))
(br 158
(k 8 18 0x68ab22aa3b57317b55c654c79715bc2b468863d3f19e5aaca1595ec2b4578569a6be8c8adeada8a0ad92a22eb0957654284bd0da694376d78609660d8982d7ac60759826b5af58409fb623059b56c3056134c2f6ad9972e6ab83059527e2c67d886b222c258c7555b61cd51ad18235e5eb0e23cfb156609a31876f433da117d2cc6453f58c305590cf1a6305576d41731bc68cbd0bd112639820aa1b430456cbd2aed89320991822f55b625a52d463c6bd7d0953ec2b4be8c10c13ec5e96ab286a88b9a30d561c5f435d871f66096a0b89aa12a6096aca93a1571323ec950b099e166698ad8b358c9f9652d4a909d16a1527687d8ed2b456cd551581)
(br 151
(k 8 15 0x2b21a23c22446886ab321a2bcab227eb79716445942b57b2debe82d53f055a7e6895919eb9872c654eb19eb79992fa332b8867ae6aaa8a356b2b225f4c39492e65bc565710c8aca3556302b467b765cc61ce3187625635b42c6d782ecb9b2a1a36ac2649d5f4f9062cc5274eb0de98a3e467b0eb085a82ec2edb509162c5f56d3142ed950b5355610b56942e6daab21f6b298232e18ab29732dea2b020ad33c38c63cb30a9684b527e1712d4c11910fb63c63d731911f6648758608cf45c3ad795f5650bd9811bd61cc516332e5cccf0cb8bda8a635912c616ab986a823ccf2d58716d305a106ad8726ccd8d5afe38d3f0b319e28a594b91aa2f4608e284d8b5695870bd8f0b22d485f57b65cc50b52f6156598c15cd93564fd)
(k 9 14 0xcf2bc2ee13abfb7aad93f332a28f0987302b686a8be96d2d41775bcc396a2ee3e58f605610c90c91a20d14fcb551463ccc864a7e7eaca04289d33213a3b45a96e6488b9331ad13f332ce96e628674913445cc17f6453f33a628578d30f24fcc909d34418abf8bbae6cc932048b3a3bd770bd9a2c8999155322b883eccc92e66d7f07daeeb99aaa28ea82c2c7baabe8b9b4a0b09821826d4cf1177157d0e30c163c5cdc50c14fda52d43b463cfb26634ac39aa1820c9b6a60a2e336bcaca16a2642dd9d1aa1aa7689999d3154560411716a678952f42d4c70bd0812e25a8950c88c24fc254791225cd452e42925b4b53322fa172bb82cc812d48705aafa61c9f99928c2f458cfb332b29922da1731f428ed28bd18f5cd6d2d44a9822fe5dc31a5ec991deb897a3bd772da1c677aee56d7b695870b31de63d3307145eb9a0ab64c9f95b5b5872d405599ed296a19e304ed059b1e2ad335cc664b195b023d6d12ac79827d9aa0af25c608bd9ad2e22551918117b2f2a28a29a52e216626655b323cb220ef102558b538a254136d2adac38bc8c9b3a177166a283d8b312e1933bcab136d28f2b98a48a48ef6f4b88a292a0f27649130212a6f59909528e60afa047a32678585773bc61c64d791195dd3f0af13f2ac5984b94726d7f1872fe64d731acc53f559)))))
(br 151
(br 170
(k 9 16 0xa399e2e67d8cd97e18e12a999660689f6999d60584d12be999473ec58c62d332fc14728c615330ab64cfb16d0b7664ab97eb989985185d8c7b362ac2acf74cd732c631ce33042ac1f612a1f668982b996368438cb999e0fb2cc1732cd3338d9304cc5eb46346af9473ecbf9d65a84ed7f32e16f4cc2fced62c156cd838cb0a6630c7b8bf2ca5d8664c7a665c58b5cc38c39699ade31e61ccba8e12e28e488c50b30952dc5944a97a324855cc28e5e98f584fb0648c53ec18731e648c38c1315d50c964c3245f96eb99630c398ac58b197f4eca91730458bb16e305732fc63cb893b1712fd8b1bb2c265c2eadc8649823725b8ba98726c31ed9995585730b990ac98b7b164ecfb03058f35a30e12a2acc119b2bc8505db1eb0864936b98c3a7631eb19c65aad217362c5f43057355c1f62fcc905a9826c462c304fb64cc2ae6b78778c38af3145a8bf17a0ac96a62982344fb5bc5d418a7d92e22431428c5b8af1567182dce32c21f63b96a1922d4bf30432e72cfb1af2ec62cab2cd730d18eb35e598182629f6c28bf57d332c62e618730430415660ae6cd9c62cd4748455c2fd6f0c2ade64d9717d0409662fd6f2ea17e5f4b797555d8b0bf0eb4ec1de9d92e19932e9d966bf8664c90c51563442e4688c53ec3543458526c971851b15d4344384d56647b83cc4d93a22c5796a2ea2d47b87b8d5186385995a4b30bc90a3cccf5cd45)
(br 158
(k 8 13 0x7d9650c597e2c62ccc35d43bc3bd6931c689522c628e6a8eb0e30b35cccf18b1aa9f87d8cf17317355caf96617e9faea13b1af60ce332e19b33c5f89b5cc17a5f8d562c45c6a9661862be6a86a86aaeaa39f6b496a2f657cbe835850ae65f8ab9612eac585a8af8b528e5ccb1aea62ce30d18b557cac86a85aaeab09f618619b5ccbf08b8ed214b08b362cc198b2c651cb99e52146388bac27186a86958b0d551cac90a1aab09f6b49822de097354688ef5ec5ecabb2e1f65eccb8bf66c276af99b5fc2ca5a5af32e2be38c59868acabf8688af9aa594fb60c09b3443b4d557cabb161362aeca85086a8cf62ced186157654b3070ad2166614d51a23e4fb5cd45)
(k 9 17 0xb496ac5ada19eab8af969584ac8b182cd215641632d59b0ef5ec33c4d8518b55ec2d4ab17b30d730b52f618a175214b50c91a53549b5ccfb5a40ef5a41952d5695ccd59563ac1f25a8d51831b118f3047cae6ba8c38354b51825d5730b50c11aa2ea30c628c12d5ad06a8c95d58f0c118ac2b06b49f6b0a8e51417b51d7d13b0c12fa2fe5f4112345a53057b0c92fac198b3ed6f17f66c19216f3ec71a76b28b789facac197b61c04e98a2c26097e17e304cf62d571872f631ac187b8568594eb0b79a53f53f3142d4d29613043b4d51453442b4c92fd8b0b51a215e628d50b29922d4274d1185314344c28b096ac39d635e64c485850d5664224b28bdb0a2fc430b55846146ab02608609453e4fb17f1835142ec09b604c6a7e5ab1602fda32d53f3f416ac3981304e357c1222cc68cb09f6161354a308b166ab83ecb35ec2fc9f8cf22d9b2f62c25585f93f2ec314609f60ad1327c8d526c32a68d7d19264cac8acb424fcb32d427e654b50c1314a96043ec2de2ecbf0e3176c58c28b50b72b2629652c27d98216a16a354c909d31430ab78694fb1e662d931a50b55b4b29b530abd98259a420c9873694be8609875ecc50af193304305a119e342c38cd8ab4fcb50afb0234a685592e21664fd8d354314768c330e304565a70d518abd8e16143245a8c393f31461c38cfb305653f46642f2648ed33c5647b999614314689f232a5e42eced4fd455cd49)))
(br 126
(br 164
(br 144
(k 8 11 0x285cd189574995f438c8d254c11922c657cb99870678ca46835c7d05bb4a1c6be8ea31658cbf3045f464952b282be58cb31ae6487199e0bfabe599730952da5f8b296116157cb98d1aae6b8da8952da719825a830ab2b0e0cf61d6316f6946845dd6d0ababada860aca2ae64da50bfac6c2ae61820f22840ee609f6c28649650fb615610d70c161435ceb0bb5dd7317f0b9b263b9610acb4ac29661da58c305731921d65b97eaf98a19e0af97eae8e33040e34ec5589d93e6084f99e30a26d7b61c5dc8b8d784cb0a45d5f2cc61c33cd71772fc694b32d4d5)
(br 172
(k 8 13 0xb998715d2341f4594793025a856c1e4d71665ab4a11a6742ec5789b1f44ea8a648951810b3464cc97d06bafeae8c084a9a15745cda509f871b26d2ada5a8574b316d2d5653044fccc84b8ad9761a34643293a4c8409812d42325997f2cc3495b0b3204af040ae61f6c396a48813eb98c3ac25a83b9321bb3ec59a32608e282444cb0a8c85784c9821f6bb9850b556cc39995f4950eb10b64c15e4db061735fc1d6b98c2af6af9662be5cc5fd831a558c60cb787f17312e57b267d8559de28a5f42bc31c4db262dc31c4d96a675a5059a3266dbd56c7916319b55c2fac18b315d3057f17f34e1823ad575cc0f2305a71220f224460aca30e594265a52d55b2fcc51a30b32b62b6c3b4a0bb99360d872f616aad8315875cc990c53b45cce08d7166ae827caf9825dcbd8c2ae634a615631631732de60b2633a33a69da51a558d5b3ecd5)
(k 9 14 0x2ee2fe0fb69d7d0c116a3b461d7f192c581227d9822de7596eaf83ec3ec891666a8695a73143124785bb4e34abf96a34e5dcc958c5146a8bf85484f69c2dc91314694891770ae862922609875f4122bfb4a5a8768c90d52d42facd9813146556c55c758b08584c16142dceb0585a122c66ceb55d8b0afb169f86a9bd1a52d42dd6534e1a768416a6a96e4895756d9f0768324bfabaa39aa5145fc608c3ac25a8be8c959438c778ae9ae9f8694c3b3e5fc26c26cd74fc77ab61aa314ab8b19572b65a97f3ecc387511956c56cfb355a715727c498ad8932d5a11630a1224304b515f61418a55a7e18a75816ae28d5574c289fa8a6055b3b42647595b04e9d65a8126ab98a1872ae694b556cc28aeaca60afa13f5144fda705498a2b5650518c69f63b426d5d224574990c1284d5324bf07d9aa185684a3ae61821473055f0d55cca118d61c30a618c738413e5f98a302302a285749328e2c661b0a1f624ca39873551906a8c7614629da1da13f57dc515f0c4abe60860ae64fcc3aba5a83ec6b98215d30457d991c2c28608ab97e17e7598a1990f2628e796a2be58457557304b30d798257cc397f56d7d25583)))
(br 173
(k 9 16 0x346b48d69692feca9850af2c611ec3aba30e5842c2ddafa1bb61438ac2863b5abcad2ba817230cef0ef5e46fcd711e2f267aea0cf5a4c3b3e063af25e8d29792bac185758330ab0afe5185a59d12a19e3ecc128c2e4c70ed2bc3046a96e30c224bd6142f42dc5d3142fa5e4c2b26bd82f4d506ab4ac2851af65e45f4955d464c5e5751755fcb556435a5eda709564412ad3b062fa19f7558317b35aac82b5ad2fc172315591595f42f2d297d362376b4b061b17c5916143bc55cbf2a5bd07917709531cb90cf0fb354911922be30a7797f1851364898a322614bb85b9225fb560c892abd8648b907d31c34e5ecc91c25681e45c98e3849519d0e15f5776b43841426a8c192a2b5690b934260d19322c285dce10c29c2638c29da324a95d5450c305e8c317f304a32c661c8f1de2ba2c6b48cd9bf28c6bd872bc58cb0830ab49616f4c39461465b5a32e2c8a761a76442d2d086295d69c5754717f15d28cc960c645930b50ae8ca2f428cad325750c51a745d5917906a9592cc51b06146146146c195969c5b97e2ea2fc5d46286497ed39930c93061926b86497e518b296e0c561d5926dfb1191892be5f8bf8b717f60d6908bb265fc3245aaf2ac8bc86aa2e17a464ea8b4b0a3795d5d45a4284498811928b85a8d398a64d591ad5e59179434ec18b50a318930676860da72d5690d3ad2bc85e86a9263365a8c1992336768b75d41ae2fd8319b0a360c465a75d55d1a717969464d850d530ace88c99b5d417ad29752d55968d3f)
(k 8 13 0x17e0c95e4b982dcbf192bf8648b9982baaba2e65fc0c71c6aeafe4aa8e1ab30eb98bcb2615d3046046acdeb061d13ed7b6157f16d0c95e53f5645e4b6a6655c0614c1186315692cabfb069d87d8af8c1aae5f87dae63062e6ae8ae93f5fc5fc2cd732542cc5ccfb2055909d0ae96956451ae60fb266b98bf2bc5fd3f0fb5d4b909716906155f31e59a66b99aa1462e6ac8bf8ab97f15d4fd832fcc9514306608609850b560c62afa18312ac197f1466ba7616a758b48ef1d64d83145a9ab35d7317917d3069d832ab495f4ecb538c3542d45a4d50ae9aa6094614661cb1b0a17a0b517a51b5a2faae9855d4fb51c1955a53b0ef0c135d7d2e61669983bc655694ed832b22baba8bf55d61)))
(br 121
(k 8 14 0x6897d1ee5642feae85fcb52baac81af2aad0ade6aa42b9a920b518e33c564d50b515e608909a2b184f830549182354b51553446f09d27d7f17d33d574f45f4aa8bd8bf8cf5cd5718f18a2ae688cf62d451730b75253f0c59550b9afa56427d835242d427d831a131e0b55fc304cf3458b4f499aae31615215d564c11592d42e660860b1690a922e63ac2745ab169e8608eb15562d335bc2c2908304304c31a2bf8608b562d3d0d105858b2febea42aba76173524aca7e6b89082ccc31a22ec60c458679a2c5a8a0baaae5ed554cc9e93b15d4fcef)
(br 106
(br 176
(k 9 14 0x2fcbd95b0c916a2ae325835cc17e5a8c3992ae8ca96abb85a8f757c13a30eae9921925ab0630aacb022bac68166bb8c11772dd952be61d211630ba982d789d3421a15cc60c5d438c59b5ec7ac631eaf96a0869712beba9592d55b0c482cd5b2c6d087db1e12631e5babe5a8ea89331e1f65b982b4a7a15f2cc3665657518515964d5f3042e2182afaea5a8c4aba5a5331192423025a8c90b56341ee1463dcb512a1f62d4bf195484b75a45dc2fdaf192195604c68b79211772de7b96eb4aba9d899828cc93ec30a7daea17518738cab2760d08d117a59aea17a1736b575304fb0d8b0268cd69591ad302644a356cb51a30fb0fb2ccba97a099aea7db0a1a30c13ec3ecf71a32cc4cd751465e828cbaab632a598d19360893dc6557512e58cfb434b55a4182b48d18c1ab62b631e6ecbf9f6b495528c182718dd871b06b497f3dd5d1732fe3bc64419eb18cfad2718b49de57c5a57f4ec16ab9864d7357c778c889b35dab48547)
(br 171
(k 8 15 0xd08aa8cf2be2aabb82d4908bb4f56962c3044f5690ccad2575554ec3049d1822d4c1891116a493d28ab98cc89ead22d22aa31e9e96aba89d1932aa0dec5837866d4968d731a351c9d85ccb54f4c135c19ec581bcc109d68c2aa60b16175182aa96a6b84489d97e18235d3d5a48f1a313b13d2fd8b0ae85aad2448975fc183524bf5cc9b175155242514a30cd93b574d313a7782ec6258b17551c5ccc5a8aaa8b99591822f61a15cd8357432e5fd592d4342514575a5117132ca85f96ab984e8b996a688654b9aeeaaa42a493b09d1822be3423425a57f68c2bed1ae65a85ab2a306216c7a2e9e96637a60c292c185aa7ac083b467d4760c3b42d5a34f56915d5142d451c5557b0609662746fd8368d3d06a57b345451b11976255d19f4cc65d715d55b)
(br 186
(k 9 17 0x65d7107d982c9877b1e182c288585fb361c61f6372bdb2612117cb763d731731f635c5ccb303b4c15cc304b70c168d851936bd5f02fc51b3660868c2ded6ab2cd96a2de67d710b70b564d5f56c35e5fc5bd3355457cac85b8c2ab2193564c7aaa598cf0c7b72b4ae613a09509515a649b96a43259d0cb9bb675690ad2d42be5dc7b13a34d556b42ee69d331f6342c18b704eb06768d36142b28c8b53455b51428dbb61d5b15b56cddad27dada2dad79b50ad8adaf6c38adabed48b68ddad2ce812aadb0e09556d6965c5ecadb221f60fb56d691211f65a5a5322c282f6a29850b530ab48c3abaadafe24216ab48af9af56ce7ae60c3b767d99712119e1562667d9826842dd695cc30e4cd7364c0b326c2d56918ebf8bf9de12e5a4614c118e32ebb9f6136b9af632621a6b44286893a13a5e9461892755d12a05eaee5185a4852ee4a8c73055b555471190c15b40c286492a4b8bf15a8b8d1514166b48d3837966518bf16935cc156c18f5ccc597f0a35a50d3222e6316142518ac8f2718b4828c7d38c5a43c936ad8d095f0a156cac97e31616926d5b35d6d2d53f0608b31693ed6307db0a19b614d08c15cc2d45cce30c13ed630c113631c4845e96a1662d426c608b763cfb5a54705a97b304b48bd8b4b463462f49f863da36bcb538c5fcd706385baf6608598d1b06182b1ad27d8768608ed4844fcb55cd5f0302c1843b1216eb89da2fe67cc895535e34c172c49830e286b423465ec5b97a051a1a9f97b51c60c5b8930a351cd12d4342c28dd9da2d460cd151431c344b88bd97aaa8c28d10c724c5ba321da25411ed08b75c42d4bd5a4c156d3d)
(k 9 15 0x2ee2be7b8c75242143b53f5a40665a53ecc2b06b4a8e0854ed5518111937a4a90aaa99d2da3b56951ca4ab21a1346b485a46f28c22eb498e9e98205eaaa5b456dbb32268426c5dd733dc2f47b98728d551a35b5475a41462fcb6ad25653f0bd93b27e37a3dcc3aaa35aaf8aaac6b48b19871af6055b31a9e84f42fd631ee56581524b51691694fc60d7316927ead826d695542eeaf93f2b60b53b431cc960c192c1860cc92aa4e92a30656c5cd7728c2fc5dcb50fb304bd9eea481cd614c11cd5dd492e65a55957432a5545745fabe6086155f2f65bcac8d7aba2beaa9662e6bb82cc60ac616ab4a7a2d227a2d2cd8c3956b9825d850b51da61c4dad22ba6f4cc966bda8e2be187614bba929da4209d27a2b24f59957c2e64e8bd95e07b2bcb555463c648c716a2bc5984d9eeb48b48fb2ba5cc2f635abe1692aabd99b28c2beac95d1bd5a583076abe5a53b1552be3ecf725c306aea7e1a21da4f4c1b0a5745f8b4ab23022fc1ed592bad586449b3065653f56d45))))
(br 171
(k 9 16 0x13d5557b0b34ec3e45985faeac58a4875a8a4cc30c27d0b09e9751a2bfade2fc99966b989e85aad213aae9450bd9a34f42d42f6598ae91ea3afe2fc999455d55b05a9d62b24f4a2a164cc3ada31a34ec4cc9eb161694f55b0ada7a5144f58b1a32b699aea6b8bd859a8a173514434435af33a5157d19b5a55b266276274a29752fc2fa17f5dcbaae6598be85ccd32faae8a2aeaad8ba8b511217d56c649660b5524f92fc28ead84ecba92a7785a97eb4b062b60c31c2ba9450478ef17eba9453b45d4d12a45a4678d118631c16133c638d31a35a55b23c5f4b493619e5f96a28a3449d4f4ad06bca3aaaba8b497567c5943464a88c9f22f468aea15512a12a2f4b568c3e4ed5a53d13d0d7a9251c2b26bd490eb51d5f0ba9af57d3d5cc17d5bd3d23c5ec2425a85a875aaa6881bd7b30d3d05f57557431d3d56c15f574ca96a1955757d062a42d295552448468a76bf9660bb166be98a2baca8be96ab096d0eb0be98a3ac3586297617d192aeb06c5a920dfafaae85c4b5161575692eaad89d85dd5b18b4ed5d2eaaa82d22d5a322ead83ad7534457c8b8ba9a210a76b169e85bc5bd8b2b6458688b54f42aa16e62a9275862976b985f4c509db16484baaaa17d2e2aaab69997e18a175242aa824d5d242564c527a2424f4bd10c32aa492a121524b50bf05f416acdaea5fa66aa973090aaaa38be8aeab20891a25ab0619f5f4b78b78b55cc6858315d56cbf5245cc2eac595b0a496ab9b2a2e64ecad9869e8de1732faca8b2b02183316c095b0bea4268d3b2d42fa909554cc2d42fa5aa6612a2425a98f655690b5266ba867d6908d5f44ec316be8bf17d5cd832d448427d7d1832765f98a242aa9755756135cc1)
(k 9 14 0x2d4c3b46909d62e6c9abe32a61cc282545e9d612a5aaeab78cfaba5a41929089098a0e34842c67c97e5aa9232a122aeab602555b0afab6344b30bd1467daea5480af0fad6aeaad84787b9f6b48d72d458c16ac3ab6ae8166b9b5618a0c55cc5cc9d35ceb485470b487d9ee5a8629692fc5a4324718bf3dd5d0b53460bd35ebb9f62fa18ab4afe90a762b60c338456cb50fb0adb0e2b6d196a5eaea1553ac5aa421c21a334cb506b95b17e17eb196a5ead215f2d4d14f468cb8817a90b466bd5f3161f6bd82f4cfb26242d795d2d2b982fd5d17d187654af92a5942b6498c588c8deb02ad97e1732ed5931462ce29b51c50d7b2ac18e28629222fec1aba5655b2d46146297b18e1f61eeb99592d56304aabe3163162dd5f3142c67d97b0b6abec596a0c95945fd955cc5ed7d485491590b55d44cd832ba2e62d211eba8bf96ac18614aa97a11e5a9ee30a2aa17a5aaeaac9f60bd4844eae67587db0617f255750a309f3acb535c3ecab04a98a614324beaea12ab485d4955745fc57c57575254ac96aada8e0beab658c9517d18b57d651470b99d6163525af17f51d950955f55b1652f5812be5a96907dad231e5a5631695ed5518f1a156c6ccd098f55416ac7a8e1a11d41d6af97b2c61322f661ab64a830c952b456cb55f4684a395f0fb63c22e4a8b5346bead2baa7a2be35c5f4fb19f0910bf60cc519f04398b6ecd3b5ec282ee5fb1609538daf0c53ec60cd72d55d16d2f617a35d8918b5f4bf8bb8cfb065bc324c1864a42c5b2a10a35eae830d471a733eae92a10a7db0a32a27c60cae99f2fc575213156917b3161c6ae858d5d2fc2fd7f5542fcb28c506496a12a35eaeb2a17ec2ad21eeaf8d786bd5b25460cd70718fb1ae2fcb57142ba60ccf97e629655f5814ecc1)))))))
(br 170
(br 162
(br 106
(br 105
(k 8 13 0x2d62d67d8cbae638c54c65d6b31e778b5ade09b334ed5dcc283b4b715eb985ac1e4ed61490aea38c1426186196b2bcef0b50ef2bc5c8ab97e11e2fce30af0b93bd6b1b55b1170b5a2e2d6ae9c226455c2fce32ea5acb511b2e612ab59f62ae5ac09d5d5472767d9de5985c4e32ae5bc55cce9935dc2ae768f75cc7985dd95332564285712e6a1807938c5fa2e4a8598bf1c65a85a9422642d4ed5d4cf15b15f28e63d7311b5c4a18b8aae17e3dd771732b628e7d8bb98b31e8b88b9320e2274ed5d497)
(br 171
(k 6 11 0x2fc76b2a1da1da46d7768459c5dcef5c43b42427785a9a2d0aea0bf33cb58ed16b16b32593664664b586f18b5bcbb97f684b89730d12e2ba96a18b684665930b55dc973cc654ba86796b664e1)
(br 61
(k 9 15 0x3bc9d1121de2bd970a389f15e2ea4e9deb987783795f2dce30891c67b8645431972e67083c89e9c29087727a26caf1491424eafe46c34265cd69da48575173059da15c53d03c8de5cc9b3cc22c2e65b8b309722d7f04bae21422e6d1a42ba86786bcad99ed095f16e8d9c62ea33c136baaee18f68cbb99b2bebf8bbad67b96a2864cc618b50a18f222ce30679c615f38c2f6718bd92ec7a2e2be254c35d409d51cba986778cd8c30bface5d4bd97725c59cbd8de2d25d4b51955ccf31730b3b322d4ba830cef254e15ad19059d6b16e708baa3e027c893b49d03b9da5797532c016e48912c29775fc3b9967b82667bafe1da5d51f09150c9b06591f59ca19e62e628eae8bf9852ce10e565971695cc5cd775ac24426c5093a1229e9da7780b51bc7911e5b8bb88baea678bf99357c7784cd7f3dce32ac11b614196c2ad64885fc91196bb81ee489862ee47c428912e42e4448910d709f1eebf87bade47c5b10e5b8428bb9ee64828e71afe47c1e4ef2cca305ad9316e3c83cace5d4c70acafe0a35fcb79733264596b1715d41c6bfa362d22eeb59ee5a8b88c9b22326ba8af8ba877b32b5966059ad6b396f2be16b3dc665675fc51cb599916b385756142e2ba85bb222ce778448cb3dd77274fb)
(br 72
(k 8 14 0x2fe718ef1a12d67b88d8f75a41967b8b99475ccb4afe15ebb9c6276778b7857aeea18778f75ada5045c999ee6581a25299630c679de38825cd10cb224a196b38415e0cf2bd9523671846c5dcaf38cb5b4212f33ce119519e7b9692d42ec274b58c8a361961724f8c2b4a7b87b90e17f26c4a93a5b8c75dc33a6b4c297f3dd691d9236674c985dad6146bf8c7664890b99674bc7b85b8f75dc18e3c85b9773dd7f06ad67326979470d0ba2bfa364b828cc519934431cef0ef0c5614c893a11b2dce309508f19625e5d8c3614f711b1913dc68867c876144e86ad851eed2aee529f60b3ad28d97705a96eb985cda55fc5fc5a45a57f1595cc275774bcef09d1771a13324e93eb5822eb3b0a5fc68c1a573cd1b0a1bf34ac2b3252ad61855ad773dcbf)
(br 39
(k 9 15 0x90b22342645751672d616f62cb38bf6845ecb59753ecaf8ba9b15ccb305f8bf9c65cce08da0b3af667cc58b5afe8d98f18f5d425cc79ee4a859d1b0b9b5abfabab48274d10c718a2bc276bf97e1c62fcb71e43141e4c790b1924aad2264071274d110a2fc26ca18e315f2d6276778e319b2ea5aced2fc7906196b1e451cef4642d6779730f70c233569324a50cb1362fc274b70ed07693a1e5852945cc4b8b597e17e5185f8b731c17e3c956b491204cd674bca3877ad65588c8b599263d730e32fc46471abe12f0379deb595f28e4e86112f27657cb590a7d966cc85a58b1a12d2b3868ade16a1a35d4e31694657b11b2fc1da5745aad2b982648519a1562bc2ac7192e3c83ca32cc99e0649ee658bf97e17e1265d4b50f72ad691331332fc7784e9a209d3bc669861932ce638cd0ab2bcf308b971334e317513a38c5785f85cd715a4f72d42d4668638b71e41e4af1422ee5fc5dd3b2fced2942148c81bc951126686b84489338c6596a07924257850cab3341c6a196a50824d1b2fccf06f17728e7787795e15e5d4b50574792ac2ac9d14213a5a9c23421732d4aeb1e32a559e6598718f315d1867b84848b85fa665785c8c917e5cc999ee428b393659c578bf4cc3cc7d13245c6183785fa2e17e61897a667b8778e311226c5f9da3c88d8b39962dc5d4f3076a765ec2ead0a6616eb9afe0b359cbb9734bc5dd431331de266798b39753b5932743cc4ec799212bc32d2f17b2e67b8798af50c3b44cdad1174846c4d15d4b525daf)
(k 9 17 0x2fe2dc5d8529de14a7b87b95e0952ce3c8bb19a1855a4335b15d5190f71493349094212a4bc0c959c7906f254af2422ee7b92e17719e23659b2a242ba83c8d16446442feae99a5d42e6a1a425789797f1215d4f717f04dafe7b8d685fd675751b2eab496a0ec9934bc3b5750895fc9d0bf92f0fb5d49d1e4274448e12143447d8b732a68438d470fb0e4950ed2640e24bce10c23242324a99a0ab2547d8af9564644ead62322754709d5642fe4e98ac28c7897b165fca18c2859c9531e8c8bf5ada11e428c978b59e62fc3841c8519922d64e8f20e34646499a4487987d8d99952d6c28f24c85acab0ab2d6798465a13244ecbf1a1147274649f616e61451da11327190a5986686842ccb73263c9f619a6494a04d8578de3898f19228e46c4ed7f25e13eb588c9c23ccb31e431e4a81c8f318b2d67796617e54c1f44a9c6648629c24282ac7d8388b30c7464558f23349506b85b9c63c87199a6486696b2fe214bf2241927d94ab480de448ab14a668990c31e42fc8533d99))))))
(br 186
(k 9 16 0x1de2fc32c7595205f996254eb30c5b84e825ca91d61524e9562ee6985494a798294e30ab16e33c529913ccb503892a2ee1a25295232c1ec9d0cf2142fd791a24e8908fab9b229785494a3224e8d19424c8b51730ab1669796b484978cf32c2e66597e1165a90a0fb19ea18cb0cf35c5f9461364645ec95043996b98b986b9525a85e49d097214bf2dceb0659ae7b8224a311b0a34bc85132044a86bb95b12e286678cb4846888b8d698f5dc45c45da13326c46657933c7785a8368538aa0aa5aa4216a224c88f20aacc85a85b90a155694bc6b4d899946c950d1294e33241462862e665d2f30a54b620b99a6549e60c2b4254af23441862aca918431c5c8d08778fb6c4c90f334c8503084bc75b3268b5a6e466591032cc966468865b0abc93a3621b15a4a9097b1e17d62c4bd9b32e2d25cd8f6c435c2154325e345a16b4b53840c945c6181d6978d8a36d68558c96649510204094ad88758529c65aae2fc8bb8eb1962dd190b594617e5b897af218677830ceb32c69865832c5aae651cb71de6b9521020c90c928db109790abc92a19e12a7584a85e4955cc40966224b70a3156166699792a42a4699960850e32e697b5a5a9c203a996758d30a3196224e116e6882e6d696a16a708b98ab2a42d4529a219e699e66685c85584b85cc9f21cd30d338410e6999e2fca90991a21523e992089044aae689525283326599231c684d68615a12a419675b327084b8c93221d62ae4bc97664d101c4cb344bf0b990e0f22a55b17e6993a17e2244e82243d8ea548a10ad952698c933436ac785f8c7b623ccb484d83899638c5f862d684d86e5bb2e45f9712a431ed09c90a96d4a12d4ed)
(br 76
(k 7 13 0x12225e0cf2d48b17934c6c51b12f14a042a364a99ecc9920cb30c5cc678679564bc30c97996196ab98a2422fc6ac5ad9916b2eeb9a8618ebf8976ac5f9af15f0855ad991492752f179332ab992758978b39ae0cc9565489d344699e61992f26c4c899211b25c528ab13a30acc8bf1992a4d10b5ab613ac28294915dc244ab142112648bf057b62244448a52d4cb0c91222a4284b51963ccab8cc8b54bc55cbf33c33c2a53d0a92b24b8bf34ced)
(br 66
(k 8 15 0x22c5a52f324ef3345cc6981535e4b999a8d97e0acae65a9e63243ccf733c2e62fccf1563cc224ae8ab92f2fc5583c96a19e5099a0afa425b8ae97e2762f2a99771735ad4316f2d20ef6ad790afafe5ad9904bb325fa5e16e32e2fd2f55cc93ac5e41662fc2fd7946ca199e1992dc26ca487d294664951e45cc5f9162ee7ba5e116658c88fb07d92a655690955e414a57d1715f3ed99169342aea3664812a67a360c93352f14a28646cb72e41731e42e69795e34c5c51b33c2d257d1b11b5fc5ccb4a5e25e7b8679a66496a7185accb0d30cf8ab5ac69996069ab616e758cc99eca8ccaf2a199a0c719d5a5671127982d425d796ac33caf18f32e6f5690d89f6c289d0649d612a3acab11225c2f26499ecca5e19928c3564a89d0ab13acca5e25e658f312f615910cf3dce1)
(k 9 16 0xcb236669860cc9120cd1e48d142758d31c65b87595204d8cb1ecef11b1464bc669c616b6641c626cb74bc659d6648324e31d6688664eb1121461229787599a629c20e1664334d30bf0a9664ed0eb05399a708ed16a2421563bc384b333416e549d61d652ad63dccb0c90e32dc2d434ced4f422cb985ccb734ccd1460b75ccb5b32a185a86798a38c06492e7596e2e632ccf6ac614459c20b5384f70758e3324324e10c93b5994bc1c2166668335732ac79033c6b8f22e6548e12d4314ab22c384f71730a91726789734cf30798778e33241c629cae91a2a4cf334324324ef0bc99a718b929415f38d492d4324798cd0cf35cc50b995233c1526999a1526482d254b5a5a9da8d8284eb0d32a455cb725e1b4950f21f654822ceb1a6b58cc8a9294c90c52e42dc14e64a3617318e75b322d6778719a616e7b99a031e6b8f28c98a34cf3044b3234c173664c530a3c8699222542543324a8750f32348b15719a6995270b3a2e867848859c75b3268425579274e10708ed244548978bc8cb30c2fced0eb2ac2acf3274d109785489d1e6cc8af344a50eb1793b44bce10bf5f459cb9ad25a84bc3423c96e4a83ad2f1ee5a86594a64897817e518a94bceb1ee152484578950a93ccd10eb1792e2156459e65a8978dc96a708648a5068a5e0ea6995213627a6596a0f246c5a9460f22d4bf3b41969081a2548f346c4888d96a1921de5cccf1a21d6768c29c216a799161a257a5e62b6219e0951162d25ac5f8a1ab2cc9d63dcc90bf0bf1ee649ae0bf314799a625e46c658699e61e6759a212f31416e2d2979921854bcc51e4e167471)))))
(br 144
(br 121
(k 8 12 0xb989b03689d29c304a718e4e89550c524a19663bc5cc29d6709d3bc6081fd771823bd43294d109d16733e5fc7794a658344a513d2cc525730cb26c5ecb79732927784d977166a19aa30e31e2944f4cf12e5cccb028452ad26593609b0af5cc4ba8632aa496605b9822ea6794e18219e304a532c5dc30565193564b59661acb98972cc31ca50750ab31cc10c12dc32c61ccd91667a866882256f13ec98b392e13613eab982998b79492eaa98bfae6060b2aab8b4ae69e85d4cf18b5bc5b5870ab9752ded0982a19ae5a8b18cf12e0b096a67a8633e4f463d7309d32c67949304d3)
(br 119
(k 8 12 0x22c66c56c7582ace35dc274295473441166899e30e1662ad4731e33d610eb1a256d6b3249906696b1652ee2cc9902156b664b48bb8cd9b151c2fd6b5d43324c89997e15671b0e7599217750c132a18a19612ad8733d2f05596b19e688c516931e2e6a18ba8b08bf0a132642a66b58cf0458a9294b08b09733142ea7585594a5849d17f2f6574ba843ad642a8e6499625e25e5997709f136274638b995ea3857850ad612a6685d55b274c305286856b59cb9a7a4bc5dc4bc66d7761cb5a862e6b09851935cd6b2ba15e6885789161c5ecb5859ae64ea8e558358cc9661225a4264b34f45a4b9835ad609f5acb34bc3424893d56c678abaee5f82ba2e661ab6a38b983da8e10e2ac4f966b59490598cf2654334cd5)
(br 117
(k 9 13 0xb98d118e173266599921924f4bf09f05cd5f2d65e96e30c2cc33cc10c12f4629562de16e5ccc5abe54c1335ccb75acbf04a9c61ae27d732d617abf98751c1ae4f98254c3225fad630e346ba8c157d333256105d55f2f40bf97ab0abe2be5d4bf2dc1824f8528ae9752f4bf0335332fcb75ac67813e2fe2fca996e30d750875845f93e5fcc795f1732c25bad6999922be266bf97b09f5cc5fd6b51ccb0e31470c74cc2de5acd19974ccc596664812a648bd18a5b9f616918216e4e9920bfabe2fea39533257532c0c916eafa6630c65c19a528c962d532d65fa5e0c796e5e832cb74bc16129ccd08b33c61c9987519a11e334a718e08561ccf30409933d613140cf51c6398223cd12ac156a39771334bc0895d46d5874bc28e25d871875fc64451d871872256f2642ea5bcbea5e2e6bf86ad7f63d332dc1564d8a99ae25e28e6556f2fe63d3304aa5e5ccfb27c13e32c584b751c5d45d8cb1562dd9f1992eab9ad61c632c45835d87264cf32543)
(br 113
(br 151
(k 8 14 0x1662d408931d750ba912156a390a28eb08a38a3aeabb8bb9472ccbd1932ea2eab398b1a158c2d46687d98b5d42ed635dc3965cd75187196a3864cb997f316999872156932462cd50999560ba13c2ac9109e0ba3dae61935cc556acb51762e610a2a8bb818d775ccb49932d40ba2345dae64a9f62861a524426c3d96e24c5dcb48de5a834a3a8852dcab05d4c3ad2cd8c99872ad472f45cc23c1bc49b36579362fc5b96a2ec2dc10a5b8999eeb98931335641363dd9b51c1223e96a5582fc4d86b2d43dcab284d505b55330e30ebbb3e1430a19f64d96e3366385dcfb29c658aa15608ad686849b0d2b5a3e96e18f6b56904d9f6c989984a94e438b697e07d2acf75cc66c65a8e649822ce2c661c23c1f8c38d655a86019ca75dcab08b1af2ad9b51ccf)
(k 9 15 0xb50b532422e9e8224b551c304ab17e33cbd15b2662ce1a2b1b1e17e63d532ee32e04bb2e5a82f4cf61c69ab62a6c7823c67b2ebd97351c16e0cdae699b1e8b94919b30e478f715e5a85a85aab64b824c24c6f08f1ee3d96a3762d225d9b0f75ccab26c32c5cc2d4559a35a57b05796aad96ea38ae97509758d775fc4cc2fe2ad47061d7551cb723c51ccf64cd519f2e62e6bf9632161712fab399e062d632d4cf63cbb8d7aa61952bc64ccb1735fc2accf51d610971171752f234d471aa478a9956034d5b15b54d9f17b17b63daf30e479772dc17b1bcbd0684bd0bd56cb545c18222ead8de6485f425da145cab07b1122cc30472d5b25c3045598751cb7028d9b1f614e558b75d5775fc1aaad97b0fb09b0953ecc112e5b8c386a9a23345e861cbeb5e5fc2f65e9875dc51c5a96e6095657866d8f023c51b3625c69a2eba8215471611610de214b522d870215752da585872ac2ea0b56ecd786694e0becdb0e5588b98756d7705d44cab65a8cb0cd2ad79023cbcb362eec38cb2d45dcd783059b67c77c53a8e5586082a84896d172608d795e5a8c925d7b33d43))
(k 7 13 0x51c54c61865a8e60816aa38b99862c2a99ae06489125c3463d89b285691a32d626c97848b0a1862be99b265299616e16945c5a9672e657d854cc2d499aea528998af936266558b7304bb9492fcd50489963166b92f33c28eb085f9aa5acd3)))))
(br 174
(br 153
(k 9 16 0x1c22fd5b15b16a6b8bfac23dc67ce30c919a17e19a19a2759f6ad610e11920c9724b50c92fc2c2b98ab17e66aea75859cb9aea316c49570ab2e613e5fad619b5fc1da5fad607797eb587696b66ca9aeaad8f7054d5b5d4bf8d7ac24b8b38c499916b2ce7793a3dd85066da32c27b85fd671ee578b085acbf1c6de8b09ee669995a4d50d0b2e6ecaf98535ecc8d795356d751222be2d22bced2d42d6ad8970ef2cca305a4b53b42be5b8baad67597e1661613546b96a7b85cd170bf9975cd6b0ed2fc2d65f95f08909f1865085096aba857cbf1222849d3ac6bca398f16a57cb30ef2fe6bc3dc5797e37a3dd8f5a42ccab334cb05599a0bf9ae5a8d125c1ae4e819aba9ae5a9d67986682ac26cb55d4cb0ba95f276cc8afb1232c376458c71bb26c9d95f55c59d6b2fc2ac5e8478bf96e156578a997f16e5f9aa28e28e5e8c90bf2dc51d7f584e30bd1662fe6485f96e6b85bcaf8afafe6a89dac27d85b827d5732413e6484fae6b08bf9563360d72dd6f11e63caf83ec952be4f85599aba85b867d5757c18b67cb98b0afe5b8ab18e3256b2fceb02d65a9ae3456719a19a659e619f28e325610a3afe5b82fec78ab1927182dc4fafe57cfb15f2fe5f9aa332b589d95f16127c66d7f0bd5ac619ae16b35cf33dcc1)
(br 157
(k 8 16 0x15f38c5dc62cc11d6ab8719576241de6aad60d5182bb8ef0b565c2ee304e367c75ac20678c938c6b982384778ad8ad8649d6608d71deab8b08718ed5dc1a677b126a82ee678578b18ddaee678bbb0e57cb52f6718bd9de8d82fd5b1c235c758ef5ac33c608b596a7999a2ee2ee35cc11772fc19ed186bb162d22dc6a8c917e718ef46c2dc0973846796e5a87d8ef17e33c31e5aad233ec29aa31e2fc31eb59ae163192d799f31e71982b08b59e67b833ebb9aa684614b48fb31e18f2dc5786a99e708608d0ad26b823cbd1aa11e5a8bf1922f4c133c33e6094615e095304bf1632d4b71af0af0cf305c363ce318f2d677ac203797e6b85982cc5a4bf684b51aa16a57cb7169324e30e33b42ccb49de8d86b8be97e17e6647099e1aa584ef55c1a26b8688d75846bcb33cd67)
(k 9 15 0xbe85fcaf9c6608724d88f71c9362d6aee6643dd850f746cd50bbab610b19aad95f0ed5ddad33e05b9aaaf9ee236182ad9770e3216d0acec485a8bface0f730466cbb9a159d893cc0bf304ed1c23543045cccf0c15dc684c4ab60cf66c62d5f2ee5fb3e17d33c2fda119922e31279982b3aae2f217732d610bbac2608bb9aa1a6c497b0c12f62c2304cb03bcc956c30ead8ab38cd55fc32cb48768708d332d5b0cb2cc344c11de19235c57ccb0b0afe5b9d6b5862467b7665c6580a36ed870a70b56b57733cbd95f06b55b2d57f38d1b15b23609d0b53ad6b0c90892d41d64e97a67d5b0bd1c24299616a16a708ef1c66a88d8778e1354758b0866ce346cd096a4a86155b16b65c32c4a84a992758d71f61d656c312bd92a7198233e336bf85b8b593a189304bbaf630a30a608e356cfb06598238cab09b15b34423e75b4258406ab76cdab67196a518b0816a67864af671a360c91a6ad8ad93665cbb9a12d415e5aab67185ece32ccb09aa0ed224344224b556ccb0871862dceb0ed192085324b09d66099aba861431eb49a35fcc49aa58435c3557f061cb50b533cbf9aed1866d7f34671a360254c1354b71a619a2c22c2b49826b8224d532c34cb30cb3bd6b3dd47)))
(br 180
(br 153
(br 121
(k 6 11 0x578c712e2a4112ba8eb2d48316725c2d4a90b5304cb1de1a31751eebf8669871825d47bb2e10b376bf8af59cb535c65cb38b3afe29cab)
(k 9 17 0x3bc5f8b709f5d52f05f8c95d4cb1751ee6b8ed1611ee0851732c2ba99231d2f05eaea28ccb3842d6bf86b8e155c1c61f6a99672e6b99933165b9c6ba8af05b9d6c38b09ee648b085b9c60f71c63d94e31c599c20e326c639da978b08458979613dc5f97a0bd5d45f9d635c08731c4daea769960d2a1a2f4b8aea1c2c3831ced1ae578bf92f0a39ae3c8b896e0a55d4c397e25e579c607184d8d7225ad17f2d65f8da2a651c26d8f1a118f54d751475fc51c50b125ad0d2e2048afe4d8e317e0d6a8ebf8bfb1e1c613665a5e4496b0cbb5a625612f4f7354b51751c22d610a5782f4858c32a6d78548b55cc38c7697e1c23b4ab5d468c30c9b3dccb0b58a7196708312bfb0e5d4eb0ab38c77ac21c62fc29ce10bf3bc17a14e4d9c6384214ef0e358416e5f9d6c382e63d823c2a96a5e8ab38c3247597e12a2f4619de34a324ed1730a31567199719670aea14e14a718cb1da578bf859ae63bc659ee97812a9793668cb08e10ef1921ae2fc3245f9de3c8649713b41c6559c2ba87086f57f31e71864864b7a778295c50c79c65eb0e4584bce30ed2fc5ccc38bf3bc43436992384af09b0d7196448a50c314a1963d94214a2d6bf97e17e5841eccb17f26cab3dcd5334051c9b2e6254b73ec5fcbf35416e6ab461864ec4bca987da8e324d52d6b087d828e7daea4d84d98e27627c438a9aea1126497e05c5572d64397e6684384fb1e2fc26c5f992659da27628e4ec559662fc584871732fe648a391716e3242dc3dc972e6bfb1e31e16616a2945597a18e76b120b772c63dfb0a735e65d9b0b70b72ccab2c2b9814ed7b1e59cc90438d6a98cd85985ab1e2ad89192bf8dd85e8ab14e14e648c766c30e5b83245996ebf82d4bd192539f6a3a5e7183257f17e5646644f8bf5d41c65b84f8cc8a396b27d7f3242fe7198e10e2cc6497e97838d7f13e32c13e979f65cd8f3acc1))
(br 157
(k 9 14 0xc9067a3677833d2f3ac324ed1a62ce4f43ed2f167214e11e62ce1f6324e33dcbf8324b19c2b38699aeb085e9572fe5acbf16119219e30e719c21c67b8bf8e33ac76a5e1612f4d7842833da319b2cec497a718ed46c166b3859d611ee2ce9e9ae7983dda52d66244f45f8c497f38c7b826ced1ee5adf12ae34c38cbd5c41f6c787ba8e5c45b8448e10910e22c2449ee5e838c5faee26ced6b4d52d42b616ab39c21995fceb1da18618930d61186cd8ab17e58d7f32a61c34c2ee5f9875fced0ed2b635c2fcef0e12cd6b3542fc33ebc85a8d561c769c616a65476ace179664649de97861c1bb61cd75fc3126bace5a8ef3cccd08f25e3162c2b59ae1aa5f81bcb09aeb3859cbf2c21aa0c95849518f0af46cbd0b35c4b5055b0e2ee648c398b2e2312b396a978b89875fc63c1aa5fafe0a506f63cbb97a1665ba5e1774bcbf9927d9c60cfb46ab98f0bf5fc2fc324fb4bc254255850e31f635cbd584eb0b584a9712d4d73cc1c66483357f1634f42256774c5dc5dd9f17725cbf13d17159c6b4bf2d459d7b3b4c1)
(br 163
(k 9 17 0x13eba9a617a12a2b61f6b0aea7089e9da5b8648b73dc1927593d05e8d34f4e10679ae7b99619e2d675877855ae61867d85d4bd32ce14bc4bc4bc25d1b33c23e6390d35a7685e4eb33d75236112624af32c1f68d8cb34c2ea659ae16133c4b92f3841f62ea659ad3b45d4bd354192c38678bd1ad0a32f46b4af35435a3c8952dd7506aaea54d610519ad17510a4a8d19872f4cf1af2bc3543463797abfa360538b75ccc9aea1aa5785b8b999e14e64b0e32612a678bd46d2f38c2a604f97a1bcc368cd719e1c6978618dd9a30af5ccc783d94215e5e9c60de2e64d96135cd50649c6059112719aa5b87186b8478d75fc698cf2f4164508c79770c491233da31532d6b097a6a9967b96a0b53ac8f82f56b2ccad8d71730ab0813b5751610ed1c6ba9160ed2d41ecab2bc17a5a8c33dc0ed3bd7317556c2cd6b34ccb06bae61de3dc9b117166558718bf96a1de648b35ec45c6184db0ead87b85a90d2842ccab0bd34ccb05ccd73dc5fcb308b0bd34cef5ac112ba8950ab664659da6a85e4558cbb0e718ef1991c20ed2d47b99932c067b5a32d75332bc87bb2acdae61963bd6b4bccd05a89f2dc2ee5b92a30e5fc32d730d1b0e63cbf9f633e5856b35c2c26b8cb34c26c6585cccb1771967da5e0cb1140b73ecd504531e65b0a325591731f619e34da54f42a4cd0978979965ad730cb136ad8b5a3e439da3121daba8d19bb5ecc38a9b1e11730eba97b19616a5dc3258746ccf0c3b5e2c2c795e19a1922285a9171f6d2856464ae65587d97b63c2f425cb71922acb35fc5cc5a82f46485aae653876d8f2dcfb0fb1565dd950648dd956b9b0e0cdae65ab260b5654c3aa6979c61921923b5b11612b65ecfb0ed0b09f635a9e97a254b50ba95358464b0e1924bd950c993e3345b8c70c935d6b3acc1)
(k 9 17 0x5ac5bb3e5fc9785e92f336dd9670d717326d8f12f1a35ad63354354d31872fe59c102ba99658445c5c4c4a166a835eba9aa19eb08bf8b099eb1b1e30e0a535467ae658d2f38c63c31d6b0bd16331d2f15717a5184b8d716b142599aa7085acb725e758b9862d8f55c355631890b335462cd759c35cb8ad679863d750d358431d2f1750c72d65b862db92c64bcb5ac25a8cb0b50d746cb085aa5e16a3ad6b0978c78a332ce112f3bc2dc979d6ba8852f4a90cf0b5a36698ea85cd8f58c19633d1b1572d66998f34ac48362ea8cb372c796b2e26957502bd8f4bc31d6b2ea18f285711b96b4d52d4ed18f16f26c5a8b197e0cf2d6d1869867b465ac6590e2d625e4db1e136b187d85589f25e65821d6b2fcc73b42fc978d192f33ceb16b18e63c3acb335c0bf21c2fcb39668b8c58b0ac6c7861c29d8f0b567c0a73ed8f585731610ab21c598d7b4a10e2cd6762c5947698f58d2f38c5fc2ac62cb559cbd86a8b50b896a768d71a6b98658d358c34c5c4cb0b8b1e614d75acf33042ae29d8f0384d52d50b0708ef354608cb30c5cc0ab6ed7319958d874bc2f64bc1562d52f0bf32cbfae61aaad9c655c63c34d5725e32ce145c63c31eccaae1a52fc6598b4bc4bd633b40d355cb3b165ec3dcba9991a6b985858f1dab19e62c22fc1aa598b099631ce116135c5d4c38b325e12f5d4cb0ab17e609d60cb30c6a9de0c12c6e09713b470469865ae23bcf35accd))))
(br 186
(br 102
(br 153
(k 8 14 0xc25e87987996a688791520f22324e871b1eb88156684b7196708d09aa28e2ac62d2f38c31e6a96b2322fcef2cc04397a559c62fc196d79da1ad29c7b8ed324799820b5aae5b86498214a2d47099617e5c42d4e13546b8b39533bc17e57ccb0c4a2e6a9c6ad8bf8ed15617e62c3255f68c51d7f35cad868d5f31e2fd732dc0d7136648b996a2acb750c2dca18f60890bd15f2dca92d42f4a10b72d654cbf32c2dc4bc4599217317e5b82d4b75c4791964282a49f1a216e4d8ab19632e509e613e10e2ccab1421da5f98f09509f2f4c9304eb)
(br 161
(k 9 18 0x60828db145ce32d62c234271871ab6bc84a8a93b431c224718cf28ce1033c5b90abc8ed3ac08f28ccf0a74bc4bcaf21419b2151b33c2f45e46488933ca30791b12f4528e123ce316e0f665811e8b8af38cd50cf17a354d709b1c632c06138ccf0a922452baa32e31e678c79c6b89da0af16e4485b9a236a32c32c832e6598ab98b095142224bb07b5eccf3cc152d78549da13e146548f316ec38b99875ac30e54b925e46484f85e88333c224b705499e54c33c6b9e614e5b8cb5cc8b0b89e6214214b71e4eb2d42f267828cc919f355171a22f22eec3861ca716a6785a99216eb59d60a71b1184950956646657916a344e146414e7186897b1c6598bb9da14e0a738c5dced5ec519822e622e1fc5183c96a719870cc9c6bc99e0b52545084294e0b55e4b59667084a8d69995e4b582a4752d46882dd6b0bf96ec397929ceb2ac5dc6a8f309f16e15238c284f333c5996a19e3b4798d13042a411e38cb52544285a8b756c598768679c660b621c251c8b8b88cd9c2678679de19e66cf355cd3)
(k 8 16 0x32cab0ed2d6bd8b50f312f2c6d885fb462e68b82f4e314632c6a86bcd13cc64ce12d436e31c5a98f684ab97b5acb30ab02acbd38c798da1a13b5570f328cc1068ca13622e23c8709525a82e677b626182a4e10b538d170a93325c4559da6781968b9c65ac5c48b8cf1c257cbe96b2d41aab58c33bc5c431c625572c65f97b1423aa5a9daad82e655b621525f84bcbf1566886242e6c4b666844bd7d68c56d712d4c38548d117a1862f571054b463445e9712fc55865af6b5855850ae22d4ed3ac2f6bf8bdb2e5ccad8d508b2b670830cd53bc1365b96b05b9792ccc33ac3bc7187195b254ed0d7067a3619e46d7b093136d68af17a6aab62e646d2f0bd1791a252996718c984daee2aead8cb3b433ce10d708923e6592f3acb50e10b71da8f8b091f3ac2dc6a829cc13acb30c132c19eb98eb0cb2febd9c655871811e2cce346cb505e96a2ccd515b32c5acc10598c16655734d47)))
(br 90
(br 153
(k 8 14 0xd51527089787b07b1566a9c612f28e71817a55863a5e25e5b9c634438cd50cb1c6768688d51ae79b265284a90d0c7b12b681ee4d85595e31ce30f735cbd1532beb08c7ae20c79472f426cc90b32ace31ae312798868bf3b5af1710e2868f72e22f451cfb35468947354355172e63d86f3241bcbd03c8c93ecb704d992558d7aa67184f8b717a6b827cd712f344f3684c10b70af99631c5b8c13b443470971354688d705fa2e0bf3555f38d5b0d10c90c71ae7984a8c92dc57ccb1971c63452f12431257c979a168c32c68b1e5c43446b8cb22ca90ed16e0c332c38c4ea5e5e97e1ad384618d70b709b16638d2f3247905eabe2dc2dc5fce314e17a6b8de16e4784a85c4e331c31cbd1a29784d8254bd1926b93e0d72dcbf304eb)
(br 161
(k 9 16 0x28e2ee23d1715618f22e1e44a91e5b85b8324951590c163cd11592f4b8a2e1a56b45997917a3625e58f51d7f04a97a31e2ccbc8ab1aaa385dcc12c65e4b72bc2bc294b70af2f429463b260fb32618f6b4a711e31cbd07b04db1e7d8ab2dc0de2dc4db5a31cc93042ecb34bc2c63244485184b92a6084a8f23366bb5a5c40c2478df8d6b623e81bdbf2240dedf85ddad6c49534423c69410a5ddb134264b5a3425ed8f61c0c2688d697a3262a6deaf62f637a68b1ebc99e16b2a65e8a9b5a19118412a5b8a36c42b6638d72a497063c68b42548b08d11913424abaa1a20a72dd731ae12a344a36b4cf0b989728cb58d52cce10c706a9c60b7224c71a60b8912438e332d7704d90d34c65d7109b324224c704da1a1565797138c31c23d710892bccb304142698a99362ec5fc579c611e1c6508951365b865caf17f4f4cb56c0836bcb9850af614e559122e206f284b891e21a3425eca92e253a7a32c29c638448955dc61d9310d18f2548f1af5c4bc9c6679da0204bb384c708b3446b83a8d532cb58dc8eab421a20ab10e68b5e1666a8d71af34c4ab5a60827a76ae21165c5870ed25435a2548b344345790952a4cf0890658ab1d412a8f96e688689c2354344cf0d698269aee798684bd1a23121e6d196b16617a6242dcc3b425ad8f0bd5c42f5792a41a36e468da1754c90679a21a23425f4a9325c90990f334423ce10bd32c35c4f9920d69921470de2ac713442f4996c4cf061c8f1e65e4a9ae651cc394e678d719613e33cc92a48b04bcbd32c708249a212a6493a0c76b46b47699e16e0b751c6b8a393e1c667b5a64871a1a5c4790ed071a5e27cfb05b9f63cda31710be99e2dc97b4616e33c5eb62d782f451a8e5586b5b10d13cc679535cc11e678678e3142214a709f1ad33c21cb70cf4bcbd05cdad2f4c91895b5870d71a223d6b304eb)
(k 9 17 0x2a69789533c2b6679462fe5189546c5cd2f0679466599225e2fe51865ab61124a97a196326b997b2b66085b95b3840c995b46c9538cd305dd9b2e664c0cf6eccf97f2e651ab604db5aad9932eebd9c66a87182dc3548f38c68ab67d81aa28d5b38c56d531f66b8718ea8869c6c98ea9975dc1d13226c4d518e26c67a1a2a428ce30d8baa4aab62e61aa32c9b0d51964486e4b9112254e36b4ed0fb1c21aab9830e60ae664c305af38c196b998f32654cd73dc5842f668863ccb8fb5cc5cc5eb0eb085e8d15acc106c4cf28c47c54ccf21ccb0679c665cbfa5e7585e8c7ae2051d1b1325e9c635417355c63daf344f30639527096610d3426a858da12f41472f4b304d97b6bd8f17d2beb1897963684e31b1065b426c4d13125c45c56b3cc26c63850b122d6b89da608254b89630d1a1a6a84a88f14e689c61c6584d70c1362254b89e60b72a4e105fa1a3aa7197119617e549da0a11827198f28e16338da10e335cbd33c16e3b4cb02fca92e232ced17a6785e9a219e3b4b89a61a1372768d117a6a86a97135c28e57ce33ec35c344d53855b1872e22e22e2c5b62182316b88f30f31712f4cb5ac32c79851cc16c4b5af625e3cc34457cbd32c66c9785fad60d16955f305a33ad3d)))
(br 96
(br 153
(k 8 12 0x9f1670bd51caf9361924a8bf3ecf7053a5e6884e8619ee35451cfb1422fc64c659926b807b26cb718e7d8d6897b325c45ac54dbb434bf0c71562bc21c868b99364988716e2ac892fc1125f98f25cd112f09b2fc5088705f93a5598f32c434658a102250d1426a86d2fcc93b41bc7d8c29422ac27cc90d71da3c8584598cb32468a5e1962dc558b99925f8648b721a16e5f92a758a38558c3b0a6bd7317d59c2f4a14bc316978bf54c2f55f21c0f61bc5e8bf98b2ac508bf4bc3265babe59837a8b84496e5ecd503795f2dc2547685394a2da6a82fea38de5ea5e7db1e28e57c32c5b55f2a65f8bd0bd10d17a1b4428720d54345e84d8868f2ccada1736844d9613324a80f64a96e12a664c714e372664bd1552f324e3)
(k 9 15 0x12a2942546397b2dc22ec498f3542b6518c70ab5ecbd06d6246f2fd1756c625a355c332ab9362fa869a6c2ad60875ad8917d664c70c75c455c63b1e0b1b0a64cfb5eced1ae2be35c31eb99461c6bd86bad67b82f56b05ead65b8b59862ae1a2af85f9da678b5a5e758d8868b425f455855b122c6698b798f1a2b5869ae27985aca31855ec23e136639560da1362b668946068946b598e7d8cf04e98e18e55825cd130a518a119265834465ab65ccd33b45acd7030ad89935ccad9462b6638136dd95663c598cc992bd9c61c60ed6c45b45eb0e6486b8cb5ac324a109f1ae56c5b8c2ad6196bd9f675a8e15e19e19e538c90cf1563257b1b40c929c5ecbd61c2f5170c92aca30c90a5344c715b15e18e16e2aca32f6bf8bd88f15ec7863ca30a33252f3ec3ec658ab0cf0ab38c14e559a232d9f0fb14632465b620fb1ec3456d0e33245ac5594e1a2156b89966385585dcab28c64af655ced0c399e15718e9e8478c717327c26cb9aae13a6590e769a61466b81426789f34c6b8294c79a20d3344951daab8688bb8d12ad7b03b5b12acb58659a6639e60538c71bcd108304a94ec399e2dc28e10e6894e558719da0951ad2f58732432c648ab5ac2dc53832c3624a9924f85e8a70bd14ec39995bd470b75ac1125b8cb4bcfb3ad43))
(k 9 16 0x3dc25e658a304ccd72dc518992d60a9a665b9965f9d62e61f65ac3eccb33c9b4bca996b12f32c993ac6b82645b9d31610c32fccb3ad33179067b2e25ea197b254991462dc28ccb3ac6ba8e1ae7b99202549950c659de3ccd30659ae5c81792ac5f99e4a851c50ccf12e4c8cb32425e21cc917e2ac17e65986528518dea5e0bf30c679961921929792a7586f54303a8a550cab0529562242dc97254699e6688678d31570eb18ea18cb0eb1921ec638a716655d2f0648d119675843ab699817434da132c684b74f49d12f0eb0fb2254708712f3ad430eb32c1925dd6128c4bc32c51ab619675a7a5e833cd718e2cc1ecab1a334234c14e75ac223e2ee3ad610c93443ec8950c1f6d8a7a5b81927d96e3ac3ecc30eb33c638998679d631cab4bc50c699e64a9c204aa8655846cc314327aab9a615b30a2c69e89b34cc708733212f6147584b8eb5b4fb09e92e699a218e2dc14a97a665f8cb846cef14729c4dae6067a86d088d8d893229c6d3443acbf324ed))))
(k 8 15 0x2d6385570709aa1c2a186a8979c2ab87086a9e6b1b621b138c7990a1195cc5f8d318e55c46455ace5ad890c90e32ac55cb596616614a1c28c8d305ccef294c9354c30599e60ab32c5ba321c2699a21c676b2604897a325870a717e17323eab93e04d93b2d65faae4482fd5732c489da22e1c626c8f9da14e64af61aa0719aa558bf1a6489ee14613e35cb991f55cf33043846a8a38d55cc6b89d97e17e7795731638cb98ab9de5f8c711717e4282e6539c20b2214e32ad2f08faae608778af96338c32438ca71dab98ab05bcef24457ce30a755cbf46c5cc46429d730855e4e10911730a3215871bd10abd8bd98e71a863cccf0c38cf30450cb9ad62fe5ccb713d3cc978768718ed4bc26cc10609aeb58b58ef30cc90609865e4b58cb16b30e16b2dc6794e345434645bc624ab830d3d5cd5f2a62fe9d96b2fceb))))))
(br 140
(br 121
(br 162
(k 9 14 0x4e85649d0a3152528973f4d718e32c574cf012a428c098f1955cc15eb9af2ba94e62cd32ce5a86b8518539d6cd8b399e17933c2b2458a935dab0cf0a90a319d2a5670792c4d766459c2cebcae6578ac81e559146758ad2741ec3e58305d33cac9a66283bc5494a25429409733c9516a0cb6c4a52a5750a314a052acab99521f22cc5cc9717533c5696a458bc8cc8cd8de665910975cc2f27c8c2ba86a1752ac498921222a49915a4e84e8b50952ee2ee4e8c7ae64b9a66885cc5cca333a628b903892a2345a42545195e2fe7b88f9a6569220953e56763c15eb9af25398a2b429c569a632c850b99f21c41a64a8c5214758b996707135c69ad20f727a59c712cc64c34d6912e5696a10a09747cd309529c47a8659c59dad0c792e688d70d7aae59cb32d45a45a95aba82f22cd8327a0853e5677142ce5995a50da117f66463aee63d672e60b368d9130a2aebc8b39735ac5e4c28568d0af2408bc9852dc5cd6b54d750ad5749d3842ea3458f2ee5ccb58c1a925a419eba9850a55cc5d56b54c5a462c9716619e11e344b315e06f2ccb563c6543bd330d125c930790b32ea8b96930a30a68825c6bb0a998b52942e6c2ad6b38b3857ad6306558971492d42ac4b9a234669933564d5)
(k 9 15 0x32e5bcd78304b697567c2dacbb1e65812e6ab0a5a4ef0c09755acdd877b16b39631a623e608529ae3bc2d46b8e13dc35468cc156416a5ed950c10c1654c39aab38305832ce54b020cb19eac8b2ace1ae59cc515930e15eb18678d70a545c64d8759cd53f42d41a65a8bf9c235c58cc50d72fa60b0605aaae608694b198262ab2095344628c497719e5a8b28951ae314c159d5d524354bb8eb0be967584b299e18a2cc6b8cf0ca96a5acd560433c2cebb83e99e6a8eb12a08b61c3acd71721162ccbb9aa7eab22fa34634abe86a86ab02ceab2302b286a8654d519e5958159cc1095136699771d60de24c5b99e5a84a9871ae17d254254b534cc1053aee2cc254d31ae708d085c4b563cd50678d32f214eb59f23f42e4254d32a45cc254d31ae6083a8569792a42b4c11792ee3ac529525e5990c16a433c75b224a9a2b28bb8eb07592a5e4cf08112a2feb896a1972fee4861c6b0b9b424a98268ab2baa860b50cf3f46096218535c614678b29ae7e8c08d50fd595bd1810d114935d95181594b50a513a3f425cd56642d463cd5634674ab8c11572d56959d3b0c08ab8684b58d1ab255d81354689661655d4ac9d62ce1653455733c354ba9595a4b50d522e0dada836b4aab9670d558cb50d525458d952ca614b58cc8679a2332166618599f217b316378d299e0eac7973344b5aae16f34469ac6ba84a9670d519e32c2d4d755d693053d))
(br 117
(br 161
(k 8 13 0x30464aea334ac8594668e11650a9182cc961181564c927c156b294eb5816ad78659f6ba8bab3213ec38c3a7e2ea334c10fb31e4fc3247caea19ab899916533260ad65b85146b98a19928cc91a20b755cb099a19a2ca9e9829d816a708a518e4386383048729cb106097529cab0b798e64832c588b50992542d4a332416a6499a4f8b282144e9922e6254c119f0955cccd5d464463cb79595e425cbc8bcae6ba96b514b754c3042c2668c10b099a175584b29824a863d6531463c34a62ab206092abaaa6c38ac94a5381716445c559314fd2ea18a5485cd750ab2ea2ea53ab22eab099abc8564c782acc10c154ca55d4d10b88b2956458c130e0fd4fc56468daf30eba869559305771953025d45d41bd9521c564c09755e4584bc95961d531652e22ca2a64b8b2ae6ba8608bcaeaab81f4a72557310610e4bb2a5e575584106d1ab22c216129d7561d8f2d4cf)
(br 101
(k 8 11 0xb52b618255d7709d162304304bf57c30ccd1592b6af9621925f8458bf33466549064a926086bd5b316baa66314574bab0a4eaa60c354cb5854d8f0bf162af82dccd5ac8b1991c556418a619fa4e83446693a2d6ccaae1a20a930ccd10a0c954caf9862dc652746b4324d12d454caf8b59a2295855d545056cc35d45d4b7066854aea3045a986171334b75ac1a25299e9e8648528c533c63ca70b51c20a9aba4f84e8b52dcc9066d5b16d54cb533d750bf1730b132414eb999a15b324bf2dc1824e8a50bf3349f0aeaea334e15ad3f)
(k 9 15 0x334334b4a7603155b2d42fd8b60462d752baa9854cbf09eb02574575452742fc312a49453349eb322b628ab993d5d55718b17556cb98b495d5856b15b276306604655ad30a1756bcc58c51ae1925faa633eae8c18c18655832d462862ab2c08cd5256105b85a992ae86299a173574adaea15b3356915b2feaca7e1ae5d53d060cc3604314bb9590b557cc1aba2fe56d3b0b515d31533029ccf68cb58d14f40c368c6895f0bf2f6b5a7abaaae608a985acc55642d6b79332a65f85f8a4abe10ea993b38c638b584593362c31e28aafafe2e22a5792926b8b59660bf18a23d5d1666255b02cd5d4fc4ccca95d07909f2a5795142cca9a92b999a16a18acd9450cd28a29262abe0b9ab2609452eaab8a4866af2a984888f98219a538ba93214e528668a72a45e4ae8a72c4312ad96d0aeaeab996a2a656cb998a9f85a8b099a9d99e1572a65ccc517951423c23cef0bd94a2aed2a920f616e4a8f20ef1e57b0a927c7514a1991e45991a0ea16423c792c45d4a15142cc778adac25fd3b334c315715760c2fcc18cd57c314b2aee16d2eac58ba9de17e6b8c3a92a98668afaba59462d530aeb06ab96b0548c333412e338faba814627d832eacc8aa0a3564ba8b117e4e8a985f98f5ac5640bf665792e6c18b9aeaab8b58b5b06bf8ac86baea2c42b6bf97eaf916a285a8ccaf22fe1ae5e5755b46446657516d5e4acad63062fea297509b0c19466b96a2fc2dcc55753f1611a31f656ca31612b614656d83322598ad8fb2c53b324fd)))
(br 119
(br 126
(k 9 15 0x28a3c8a313f1870f2618a3294d70b90c35144c8c389d97a52851d5d1592765e92a14730c5e9522ea5699e14a30c33c9f97a58814e2aeaea8a17922ca533cc90ae8cf15d17933d476544fcadb566797b26627e33ca70cf2e645a8a28a192a9aea2ee28a254cf27c17322c17b1bccf57453a8a214b116b14533c33cb594e4cca51a52f415b5cd450d784aa8aadaea2d2332a29492942f64eca5037af65cd452ea67834ea2ab617e13eb99675ac59cb09574ecb330ccd0af0af2ac51ca294613e4eca3916276166ad832c51b0a2eaadaa62e6a3a6617516b4ed5b27e185332b5a8a2d6a3b2a09313613a51aa6524a3b0e0146b389d2ad775142ac588b38972cd3b0ab16131c22d5951cfb16730e2fc4fc6142bd9d51c9989fad6ac8565495c44fd752642ce9996905c84a942ada8a5246f4ac96919aa38668a30711e42643c93a0e24a94a035abaab619ab996960cab8d09952b2b38bd99930a59d6b51459d492cc09531c518f2264cf30cd5)
(k 8 14 0x27a056d3d30c6799aba96505d57934cb585d49d1a62ccc319e0c334c1a6ad8cf5e45acbc95d66456cbc96b5d4cd0cf0cf30cd15141475ac51c9d5745a44299a1861c23256b16b1a25684f9470b9ad6618a533451c3346485a4ad14a61ad65dd7f5140a294a649522a60c3294d115b16b614ae93d3849d15316b30c2fca53342ae6899eba9961752745d4cd58428e2b25845acabaea618aca662ae4f4a382cc8927608b225470cc9712cc4a8f212a509862ae31ea998717f2c2a3a66b499a1563ec13a4ecfb0d12d2a3afe2ce30aa99474cc6bc7956cb48cd27660c1e46992a1af6b49d09d61468ab6ba82544eab6615531832d235e2ad7559cc317b2ea345570c0ab636213ac08c2967684ce8c0b2a302c6b860bf1852ad6734acc8c286590e2bc56cbb99919a4f86155b0ad93a615a331a61864cb3b5665c615832ad730e092a1733164ab3212a698cc98308534d855a56b514d5))
(br 113
(br 126
(k 8 16 0xa298e32c5f859ca513b5943ed5d1771612cea98c2a9251c5853b254276c794915d292b196a608af92a6096a35c3343d94e2b6578539460a723c5790ea3857cbf0ad8fb51cb1ab254cb70871592dd330a99a5565430b2ace2ce518b499a9d97a1650a32d44cca5304574cd2ac4ecd282bcb551c2bc63885614b2856c4fd530fb1a325547304a28c2a765b962099294525651852ea4a84a859c953359516d36a13f5b4a4b462b630e50d59694525650955d4255952d42ca4c84586448b244cd02549f9225e96a03897aa389527e514b15e451c17956d472d45e45aaa634e16762cad96a9f863d732b6ba945574cf05b53f57c4fccf15f4ec35d4709f9435c42e29f851a8eb683296d36a6354961c1850cf2f460547306acb0e4c82d49f9435c44ab2a27616351c9d96e16e0952dcc10b72ed5f058cb75dcaf97e7d8514ab1452c29d8b0863caf5654718f18f57c6ec528b72fd534ccd5)
(br 161
(k 9 15 0x1610c91325844ccc39aaac83e8e29611895949507d355670ad9633541426a97a2cac48b28d52653d15902556163c325591594fd170ad97734463cd7ae21a67c8c793f15e4a96e0fabd8951876b55931e59cb880f2cdace5ecb8aca2ee316c78c7ae2b099e17933c9f8679920f21f2588678d32558f54d750ab14a2b230ea98ac8cf45c2ad7728c58430ebaab2c685c58722e13b61c8bb1a4ccd50215951aab3b32668688c90792944f4c883e58f5d4b508f2763364ed8f0a70b52dc6385b8d52bd770ab1755ec31e594b534426463cd565416a9d99b19abc99eb381a664a2e1a62fe4b9732dc5dc4a8308bb9226899eac85d4bc97767c67d3b13b2dc2bc5d5771752ee8b8cf25d5b06996e2f21a216e5a9f25dcb9b1e0b76bc5585bb2214e16a4b9920d12dd8f2b26045d42accd5e46042dd755cd3f0d319219aca828cc931e5a8ac8c7aea68859cac8358f95d4b51733357933d5351459c58422e61da55645a8ca9595942f6ca8d79955945f55925416a2ca654cf254528d51672c659426d872f53d604594c78584acb1e4793f1ad15e4fd7718706492a8b9770584d32558f04aaca6899e1f22c21ec538d325468aa60bd92a22e63aca4cd995d4c1)
(k 9 16 0x1823166bc16ed78574cf5e432433d8f62d3f0d15143453d2d4162564558af94a8b870aa6668c694504d9a517e8b96315661d690bf13f06bb76cc85f8b756c2dd672b2a28b6992518a295e0a3b4ab495929215b4f4b4a8a1a55a56d2d467451d8527a169615590615691a3695475b428c5a9a5524c1060af617b3045bab6166366346c7abe5a8af8af96ab382dcb558c2b654c56d3d2e25a86898756469c2b6b896ab4856c4aa2e66a7e31e0b717e60ada9982659d0fb2ccbb9832a6324c792e19e359732542ced78a9b0657c3ed59167266c78d36145fc4cd7305da2e33445c5ec97214d188bb2a3ed6766457c3e9a2a2aea6a8c38668c12fc1825f8c96bc2dc2dcc157c1672dc2ce5b8c916d355812d42f66a9850b75742dca999f19e2dabf95f2d4c115d335490952da1aa655690f70bd5a4ca8d888561417a162c2ad26a8d792a6085a99a031ec1843b3e58982c282c4ad98232c6696a0cab5ead92aaea8e16761405b9aa7db0ab49650b19332559519519512a17ec098218259cb48caac65b98d2d4304cd4ed61)))
(br 112
(br 106
(k 8 13 0x11212ac68c698606d2cc22422e5096723c284b32f455cad92ab4830cb59692cd61056cb34fc9e943332ba99a0a49632b69e89e99559cb0b0213b28e5e93f0711429ead215b19e9e8c78d150c9faea5a8cc83ed6757cb59671ec5ac63ad635cc993ac18b99a60855ad996142d69e834cc1ad64a863cb718e332b58b533ab3b020b596218e5ac8561418ebf8da0d3186ad9732fe4aad20cf5dc1f62d48bace63ca98ccad6c0a8619634c12a4e8b5604ccaae0c3254684d107d9262dcb5b0a12a1a2c882dd772d64fd990a995b2dcb59b1615fd06596b4fcb482dda12d6adb762ee30a0cf59cadaeed0856dc557c274568adabe5b8afad659813a56b3214345c9530a30ab58b50b53458f5d545)
(k 9 16 0x2ce2ee56d5d524524cd0cd16a0fb3dc66abaa385aa7606b9161ae6996a2ba4e8629670d32144a856cb98b312eb393aa284e86b96a9e856cb505d96b2745acb51791a2ada8aba8b588f8890f633c9d94e0de20d67062aba514baab615b2542ba2ea8a2c2629666689d8adaea15d33456d450ad969334a2aea11e2ea8f8cf2d4c30a723e2ea514cf2ec2fa5d4cd04fab62766796629c3162ea60d5b5151f34cad55c15d15a5893d244ba89e8b595a574b085dc5ad8509754cad8b59a2a28bc95b1a25acaf95d27a156574a34fd75274166a28bcab60b3514332569894fcbc93d5ac2ee1a29fa8a56c4fd5d5d4524baac209fa8a2f451d732ae28abfb322fe2e69f961574baad26699605b8ab99eba92a5242b617b29cc799e196bbaeab08c50b3b12cc86789e96104a8c39673e56127aca82b4c4aceb2b022b622e54c0ad3e5532ee5bac20c954ccd8d6aee1ad1f2b0b1e6781f2a998f34c638d71660ad3e4cf1531f22cc679a2b2aea5a856c6656b3343324f57527427e116ab9536c4332244c56741d43e49e96a2f23245992aba8ba8cb1172a66393a51851834cd89224a85ad3f09533c12a205753e463c6c4caaa65ad7309527e18f5d4af25cb50f933a5d45a8b98cf2544499a2ce2f225454c972d6ba8ba9792045ad73274b705e4c518eb383e4cfaf26689f96516556d910bb99925429d5331e5acd32dc29cbb18e32cceaea4282745d8af56c594ad84f8a754c2746696e112b59962fa0b722e4a836aa6ba8655532b62b6bc99a0d1274368369225882bd5b27eb59a605592a538ad8baace12ab2a2e095704ccaf22ea244d133cad51543))
(k 8 15 0x1bd6913a07d97aa3ac22d21a527a5ead60b14fca48bf9a32c2a3aba5a96505ead2529751450b4ad65a8bf85a8a913aaf98617a2be54d7533ccb1612ea13aa28529521470a3ac2ae96b3145e462d5d514266328b5a8aba99a13a574266ae947574beaae30234aaba925a4c514a5943164cd575d41733dd690a3abac28a395713b58451d693142ae9e84fa7eba8b4acab59820a30b95d42644e962a28146c0aca6085cd451455d42ea5e54528c2f2a9ac22c26099aa19f23f4d7))))))
(br 125
(br 162
(br 161
(k 8 13 0x324ad6643bcd11a62ea3321925b8af4bce35dc25e6285fcbd9994bc5cd91324eb17f2ee16ab593d3e5650cb2ea648b50af344e31a62fe6a8768d53bc196768644b7344648488c9b326a94a0c90c95fcab0c89735fcb73ac344778688d299275ad6ac89789796e18e1760e15d4cb0b734412e5d9aa0a52dce34bc3245cccb8449733b4cb076b5e688294d138caf1731751aa324d13bd770e11ae344f959c35e1a26fd912bccf869ade1af5d57f05b9591915dd7f0708d7396bfafa18e23c3b432c64afa57b5e8b828cc71cb35c5d47695ecd86055927a2422feb3856870a7a27a77b460d3705975f4cdad60d72d46289e96e5946957909099238c2dcd30699c29eafa1c61a328cd71aa1c635c6a8d12dc2fa5e52134d914ed5b)
(br 173
(k 9 15 0xad274ed0af1de384917c427427430257852afa909da08559ce17141c29e876a422fcd304e8ad3245b815abe8c8abe08957cc9484c28d13b43723449d15270aea1465646158305b98e6446156b116d589e8b59852445acdeb061a172435ae7b02c893a1662d230ac192a09f6144aab212a2ccbf34c2d4648d0ad210a2d2649912541833422dc79183275b90b75a4c8b0a02dcc96b4950af8b76e4b4b0a6985a9a2ba9aa33e60c60dad342302d28c184ab5ac886485f9ae183254519c2be8618b59aa1831226a9da0c360c60591385850ef23e0c919435d835fc18528d7d1936449d0be9865dc60d6b16e5fb7a32657cbe96b0c50b3354294c95642bec997f2b2c887185fc6b96e708ac9aa4a85dcb709d30c2756b1225fb5605b96b3b4528c332c1127699212e35c5e4186c290e2f25a4ad17f2d62dc9559c59ca31ad12a27660d85644e10e138caf0bb9aa1921c2ce95219d15a2a4c91af5a5ad1a115f3e2b48708d560cc8b0aba9fa35e1462ea7093e1752b2e5863aee6fc12abbb5e2fd1704f57d384d78bf30c35c1ae73ce130a378d31a26195e11e0c938cc70c335c3b4af5fc778384bf8bf9aa618d727c324618d52fc2bd7760c30c60c264344a51864798e1da384b703d8c35fcd701a6b4991196cf9da2ea15ac193d3849f51c2dcdf868959306d28638d75fc5a4ae8d2b0a778385671de1de698b3afebe86a97e0bb1a6274bb97f27c2ea34ce11a93bc27cd767c5fae6b5861861b0a2ce5d85a9c632c1672dcb91af0f660cc931c5f8718c2aea2fcd31913440f616a5649117534cb718e2fcd50d110e3062ea43b0a3520c721d853221a921caf59ced57d1b)
(br 143
(k 7 10 0x1da5ec385470b70bf57c324eb1733062ee32c1931ed852e661ace70864865aea2d2325730c960d473f42e65dd5917f17f2dc6ec0f76458509764cc360d670c8aceba81ee5b84eb0a5c4f729459afe16615abbaea1662959357cd5)
(br 158
(k 8 12 0x342dd9733065c5693545a43b46c4d55cc615830ed0599aa5bb26af82145a9960b75d44a8ad2dc5aace5940b395a37986b49c21226442dcb513a6882ce4b8cc87babec8b0a1732be7b9bb5a45a85293a1995ccaf88517503c946ccad22be4e8ba96a599aa9783b585185052a5ecd8c2afab39650e10cdace6aad20e10e130d6760c3063067080b75ed9f27cd55a54746c30a3ac30da1065b46b49c23e45a43ac5d4a532ced0a10bb18e30add84a869b0a214b35a45a4b53556b)
(br 179
(k 9 15 0x322bb9852d2768bb9a20ef5dcaf9c22e617716a614ed29459ad60c9b22614274c296910a658c28b483d89d5dc52996568bb8c89a21a2c2865986ba9da0b32d2e28c18d185bb0a59832599064b32c89815dc2dc42996cc9950a96f42d471579325692b40711665798a0af5dc2bcb312e2dcad0b495a11242992ce8b482ccb495a64864ae62d26185e4cb3425ad851a11922d4d15d4e117515e384326518428a314e1461125a96eb98b495a649c6978bb82eabb94a3364ba5e14aaf8e30bb4bcaf8215692fc28cb718e2d214e2552f2d4e332438c275910b72d4d10c8843996769de1922ec6495632c5dad230c2d215a649125785689d12f2be3d96e12a34410ace98a7c82bd2f18512f5cd6b0af57c38c2e55f2dcb30c99172bcbf88bb3605ccbb2bced0bb2dd2f0af25e6182b4d119d30d8325ce10b71835a4d746c13a5281de558ba97e45c17e52ad616914a43abe7699604395e28c891ae648638ed38c5ac64871b4215a1c11b42b4a96e428da30cb2140de6192ab484e85397615a57857996bb825e4b825ca71bc2cc5fc975f4b58598972dcc31aec29c27e8dd852b3a5d431c6e4970bab364e94209d73c66473d8325c66c25e4b95f18ebd8769a1199745835fcbab2225e13a1de4294a2d457cc764c32abd98b27612ec98c2ae645cb58644332c8b0a77b0618eaf8b52cc0a316697b9e30ace9932ea332a4831d1b17617e12630ac1afe4e85faea0f21833bca5126564b302547938cb70bf3dd910a316e2fc12e8d92217e7b824457c7b2dc244bf1912cc9d18e508ba8604ad4bc5f96a0893225b8bf0bf3dc644639de64aee17f4ec4bcddb060b3095614528ad19297828cb334231c64afe1bf57c37e5baeece8c192f6ed991a33767b8779171bf34216acba5e18b6fc59abe1994bc6fd5f3244bdbb1a335a684c2861b76c1a361a16b4cc82fc77aee17eaf9666ed755a4d5)
(k 7 13 0xb281a55fccc9d6648d10c99aa3443326ab0a0d11c2bbaca3e5734bc0be99b306649d6314768d51a297ade0c1959324eb1c63842dc5b96e4d89d6a460cbf0b3384c919d0eb264d10b717e15e689c697811276aee25e17e4bdab3acc98f732c64c3725b8a10bf93a648bf96a2cd770c2a5e5fcc994a6a82fc689f23541ee6ab0a25e3e4e146d5f))))))
(br 158
(br 96
(k 9 16 0xbe82fce317d60d8731eb08b0ade1c6585630eb1a6b58c28eb1a635d5f06384e9d52f631c2cca328458c9b2dc25ed7ac231c598bf2d4d51a516a658a39ae27651c50c6154763c2869d98f2bc45cb097e3261732d5612b25952f38c2b65a8c286396ab585b8bd5842d459aca25e4a9d6c081c64a8b28aa2957d39a2c614a4bd652bed28d56642241c6b294a12f2be7190a1171211ae3ad6b19f51d5b075b4a31c3b5211855c45ec2f442b4a31c90b52af863ac65082a41f2b295f2b6528ad95f254d71472c256caf9c613a698b88a51a60afa425299676afa25e1361735f4c799338d5f09795f38cd0ac218957cb39212e2768c78c7abe1c62f45f58f5854706aa2e51caf89f18635d5b17b16157cd185b92a13e5bc9797a2beb89d65aaea08527c63c17351c712be4d84dac616b51cb198f17557da305bb4657c5fac26a8979211470755ac09f5acaf92f21457cc732d850d32d46642152131e31ea38c795f34c18e65ac6ba868c4d8b191ec79aa768695470b72fc16a58c8f2cec7851c63c6c56357d7535407b85a96e2fd8b69434ac5966af8c1a8e1aa2f45887ba8eb9a5e16e3422d4bd086a8e2fc978a38b309b16ac7abe6aac27182c456cba96b16b5bcbd1852ea484a517557da51472ea5acafb1e05a97a2ea224d563d6135d69)
(k 9 16 0x2857516934c04fb1e658b75a4d70b295a37251cb18b1a8ecfab63adb91946e55f0c312a34c79056c652b41a6a192abe86ec6515f58c2dc61865ac20de584d32b430c955a5753845a428eb49a62d2639da344a9014a2dc58ad62f57556c112ba8d1013a284b73ac52aea5eabe05a5752f4b75840cb0ed45d750d72ea5eab6a1a421615a42b62b62cd4746c15eada864bce3013e698bf56d750852eab48408b4a422be5a57532c32c2c6ba8618b74845d444b4aad832d755a4c73b42ea5e84e82fcbd15f4bd7532ceb05292f0af24c55aea2b65b8eb31a6880d756d612dc978b0ad22d2568af8689d60d151cb302f49f15e8d8ad0bd1a25bab6ba82beb0aeac69c25a858c21a768af9c6ad84f8b5ade224564ad94a0c756cb096325d8105645cd473dd0d057d613dc8d96b2f42d697897a8e5843aa449872d6afb1e2d617ab0b762c22fcafac62c6434224a38a38894358f0b1abeb8aeab48ad95f0932fc5d4b489f384b32d4d5))
(br 157
(k 9 16 0x32a6b45e8872d56905ead26a810a7187b96a16a698c50bd1ad2d4d71830c28c2b1e36863d9d3465e9ee6aad2608b48708e32c4fd584304758758c50d71c660862b0a0bf0e13dcb530a0af2dcc518516a3246985bc6496a6b87598a60832ab796d35cdd8b763cf70e29ee25d9f0ef1bb3dc5f99f34c376b78614f718527d8f33e609aab4ac22fa16a5947096b0c496e6a8608c4b0a6b9fa18216e708609ae1aa1aa7b86a8c90b738cc15a56159d5d0b716a38c628e108504c8853ad650eb2d4c90b715d3143843027596e5aac21955dcae9aa2ce67c344718b38c596738c75b0216738d654bc1c532a5ab02b085a8c50c567d5d3040b316e448a516519260cd71862d4146b098a758979673541aa44961095614b39c20b68ea2c6528953042c66096a16e304d538cfd5242c42c56917e16a1c6b298548448434d9f5742bc2dc324bf3ac0e32fd7d0b517a324698c55a56116f0b518ab486fd835ac242b08b0ad26957f35cc10698d293ab58695490bf574645612d42c22fd813045acb087198234a614305612d65fad26a8518b30448b2ac2354b708b13a59c589de6485898512a352354c284ab221aa594b12dce11212ce2422ba4a8de18657da3185584584a335c24c5fcaf84a8af1212fa58cd2afe162af9825b85b84a95e28cd738cfd56c59c16eb7a4266469438c7eb0ea48608d30be9c6578b696eb1858d215c434438d636340b70654eb5bcc94846ab22635610648e13f5650d71aa38c1a54855b524354304e359c1aab3ae21de0f9644d70e31921ae708909a65a8d55846640d2aee609c6978b50e159c6645a8d36456560543)
(br 163
(br 174
(k 9 14 0x758c116d0d308f38d5b354182b4862a6630e4ccb516930e3056b071ab62b6b49aab08584eb0e156c16ead9c67e84e8c2875afe186ad9fa0d356d6b0bf9c6608c295b46c6147585a9c62fe1a6458a12fe2d4d708f25ce33541426a86aac22b56b0d70951aa2c25a9c68d8778619c218e719fa588324eb1c661409f31464ac234416d63c8f38cc10bf93e31c614d70930de718718d763d1b0608b32eea48c397f47c12ec389d182b08b499f23e142778e356cd528d831bb2fa0c15f5af18337661c5bdaf2d4d0b4a305a55dc3ad872be0c92c4584b56bd6d1772c21822d57d5fc182d2b0a1d65857906ab0e30e5a8354a306ab0a4e86096e0a31f36156b3ac9d32c354fd0eb2d5a52fa8f84f8bf8bf93e5a8759921a68f87e9de1d631c10e5e4ef3f4608d48d4afe5a86a4ef3259b0eb16a1de7e87eb3e1fa32e778fd66cbb844b2ad49621d611e7198238e1aa8f97f1a93bc324d108f18271946d28bf91f1fa2745844f982beab6ba8cd9872d21833acbf85fd85524fd05a8c15b4285855d457d1b564354bb8b496a1ae0d56bd490d75fc524e317d05fd4928da52d2c298204f86ed6f18367cc7ad20ab2662dd696bcd530406ab76b78c1b3e1aa366c0afeb497707f0d50d30c115671b0647b5e5a84e8598c12d57d584f7)
(br 126
(k 8 13 0xad86a823d8738d610b5ac21c2ad8d5063ab671ad213e31c58428cd761cbdab65a4ef05589f18e13e519927585a4971853ac30d611690a356cd73845845a4d70b49612f4c738d8325e0c192e30a5ec3b56332c5dcd547c2f638cbd0b10c738dad0cf98e1c28f86a96237a19635d9f5e4b1b0a0ef32c2f45a58535423ce31aeb6ab62b60b538c10e5a9d6355ad0d70b517d60c2d5733ac718d69aac785b8d51c6c2ac2ba8ad88b0d28a531c79089324b48c389718e63982c28b70c716eadb4a18e16e6095b3245a85bad22b62e64b8c10469822458505c8c16156914928ccb3b40f261d5b2d222cd70b51822f422c22cc51822d4cb0658b52f5751991735242ac6b83c96e6285ecc521413ea18d298a5a86b4b514aba992089162658659820f25f41e569315853ac1496145e85e96a16e4a98216e304b48ba96d2d423c973542fe2f658d5f2dc08f21d692f4c738d59)
(br 180
(k 9 16 0x2b4f70c532c2f46b8584584eb1125e8b114a658438cb2b57505eac232c2546157534c6143156135d1b0cb0ad1732d665862992b0a5e1aa0479c68d8ad3123555b1ad0d19eeb6afe1a638c38c978b71962be65d5b15a1aa27dbb5b575058a360e335aadaea4bd790346bf8bb9874bc6b575434d512f32d7317547c61c186ca9c212f0c932ceb5d44bc324b738c32cd30549d50da8d85897a1625b9ae1ee5d44bc3aaba8ea889654f74341c6b697a6aac25a85fcf71ad0e36152f17f35c615750719aa063c8f38c13e4d9775d4d53dc2e614a5ccb705294ec19c637660cbd82dce3186b99aa97ada16a0b13e421a648f95d4ca858b0a31e35a388cfafed687bb1e58d75085614bd38c2c4d30648ba8da0f7324588b763cb530a6b85b98a10d0712c65e96e18f6ecd718317a16e28d0d183146d184bdad2eab982c58f166c285bac6719aab080ed2c6c2aea658d32c28f8648b9864ac26b8ba8c93b434ac29aa0bf9aa0972cd752540de5857f28c30abf8638b31852dd5f2c4e356cc1)
(k 9 17 0x718c512a2b26aa8630630a5fd5956c15f46cbfab260c57c4a8d2afe7b8b99854bd491492d65646446955950c1c65dc304eb5652f2d418f35cc50e30524c114938db50eb654c91a60c93ac1b4c135c5f44bd493843ac56ce32f45247187b95b5b4d50479c628c63d2f0b7384f92d4c2ac223e17731e6f5b53521d6d084a85eaf61aa2d42d4bd6b4688bbb320b997a4f84fb3217a3457f04fb3ac79d660a8612a2f4688d48d49a20955e5ad2d55b0ad9420d547da56143b4162658ad992758ad9ae0d70b714a718f22f66a86a8e321a1d638c6a8768eb695850e31aabd94213e434162afab6649821a63045dc7b9aa3e42f4648c13ac6882dceb35c163305a135e3e4bb847ab64bce32d56d0568569f23297d1923043e45e8e13220bd304c92145cc38c6ba1a6a83857d17d3ac3c80b763c653acc91824e8568b71d625e7182cc9f1526486496e2be5e9d63e4688d307cae657ce36b42be60871ab62e62be71b5a6a860857c97b9650c13ee5ae62dceb0e11c67c87187c8da3ac2e67590e1666ab5e10e3557763cb51330ad3058558575))))
(br 164
(k 9 16 0x758b71a625e768ca8979c64a8c912f2ce71831cc957cb1b6a1436d4eb09d1926b94a095735850564e3294af86155f2da09f57ceb4bda515f15f2b207a1c5d50c758ca10da32a2beb693a32a17e3696d2f631cc91170f757c0f76155f4bda5354326b08b0ab62b2a186a9632b6c18b997d0bf8bf354a1b2abb87b9a5062cc12b6e287c8b986d305b5060ada6aac22c265abe0b7196758b09c219230eb38af96732a2ceb69a5304da8952da608f715e0c65f8694c11925b4b75cce3057daf2c26083dd5f1735b5931955dcd54bcb560430438cb50af96e62838d5b0b50eb3142c6bf8be8ed2bc77b2abba8605b98a2d56132c6140ed6148d0ef324d28b53440bf2946ec5faca584c91651962de57cb7314324d13ac0c15ccb70c13b4254c9016eb6b0ebb85949b64cb538d2f48417b71460d8557c58cafaee16ead85a856cb71170e359cc15f4324d50cb0eb1c2314b70c9051b0e5a9aa0e12d459cc55f5775845f4304ad99b2be694d56241c2b797f35e35e2fe38c1aec197e8bab630e5f456c7cb06b38b3b3602d4f7354c10e33e55f46d5d05b4b513eaf85cd932945f457cc556c0c114ab3b6abb83055f61430459d832c65cc5cc5cd670bf58d771812baad858c7916328497b0a09d61414a5a82fcc29124eaee56c61413e3997e60abe6a86282ac4bc9d30ebb8b312f60c274c3354ef0c302952117eaf96e0bf5dc0b9aca5b8bf93e90887060d655fc5f4a52fd5f16516516526d6f17e0c32fd5f4bcc93ac0ada42564b757c6a85845fabec18c335c1674bcc298216aaf859c5dc5aabe5f89795f2acd50c38b3a5e0d296a58ca51122cd5f35415eb38c39674bc1e4244b357c57d63304b738c1852c64a96130c3544b8af0b70e32d4b2ab616521c4a85b9aa59ace1661aaaf859aca3252f384fd)
(k 9 15 0xa515b5d46b83e4b52b671a2e13e1d61d69096e182484e35dc30e1ae3bda91753455b068aea75ad604a8699f2c88c10b559c32c34a609c63852f16725e54b020eb6e412a758254c93857d0e315b0af5dcd10e13e413e7c9a60d15aceb16b35cb50528528d892abe89796a718d11a62fa63c5ada516a6b80a927d6b3ac38d2f324c15d45dcb58709d617656c5d45d4ab0ef4bceb3245acd71c67eaca1266845d4c9064b22b78af1de0e3325750629d63bd215dcab03ad771de55afa0e31a65a9212ee3058f0c10b12d45d4e1029d751aabbb3e16a3ad6f12106092138d770b50b5604909f214e75b1e5b85dcad9910b53e4b10708d52c4fd0c159c2de628ef4842d58d5ac31e5f461cc51752a4c91752f432c6296a1de6886e43acb55d4e105796a1d6649c612e6a86045b4478c7b025a8649730c908f2e65ab1e16abeaea7198297ac22ee1a95dc2da528528529a2979c6ba85ac8baeaad85d52f04d9924f9d634a22e064a5e1a25789738d770658d356c689daba83bd5b3143b46894a1921a25dc27c558c39772dcc95d461cc51970ba97a345a518a61d6b3ad2115b09f196bb8ad804bb524995631cd55dcef09b17532c2acc70ab314eb1ae38cfd12f15616d2349f05e8beafe478c78b19755fd772c4528af34a5d5732dc2e6ba864d73694bd1750b15f4954bce30bb85e85294e3022e6ba92a979c627c5799216e0b75d4b534434a3265ad735d44f8c73542424f9a635c30e2eabf96e23cb58ab17530e0eed286b27c13e5d56b5cceb30559))))))
(br 175
(br 95
(br 118
(k 9 16 0x3465b4b3ad65fc59c33e65ab61852dab3a762b67eaa60b4a5ec58b59825a4c18c696acc98131ac5a5e16ac48624fd2d2658634b519930265ad6b38604c69675ac97ae62d62da658b5aceba834ec299d0b69aac4ad260430ab58d396b5b468c6156b5a5a50c196967432d790d51853f4604cb5b57556d3f0c5a76ab8c598518b159614c09835ac38ac08c0b56bf85699130aba85a89d1922ea60c6459935413a3257f1812d2112cc9967e8be98d3025a40fd324614d514ac884e88532c33c448cb2b5990c59ab645834bc33227e529966156b59c2b6332c2b4e30a6457547d450c0890ada5e44857d31a60d8b0bb19f306c58609993ac33ccb5cc60c2764b95b12116a528ae982182485853557f0cd9730b562cceb025bc48587362664334c1865ae619abc8c910a27454852a42c68cc98131ac28334648b9b6ac68e2957604c28b9864b16cc8c098560d454bc1165a82d5830b55cceb0ea916c58c58c398d33a5fd6d18b55cb1bd22fe714624b556c30a30a5dcc10c522c5b53f62c68c5dac6116199615795cc61c5f54556da708d13a08b1c94fd9f242508c58d3b0236a55d8d2fe2da6d4b1b121aace9121424fcb1b0a0872d46d56d30a609967ea922e62d459d2118521ab185fc5d4b558c322ad85cd7561471435eadaeab4a422d20d356d75624d51850f22a4624cd16a58c33460b4a2ce16a66466b1660c615630608ce9893358b2fed2ad22fe362b98bf97360d754bc28a484b49aa242608d2963242304cb0d30b1ad2484a29aa28a33a18556cbfb4ab497532c850b48c133a4790d31c5d45a8bea8ab3ad616d312c58b697d664332c585a8c1695692ea3162ea7c8609753ad7355d3d)
(br 113
(k 8 16 0x4bc8d949048ace0d5524fd0a49faad93d2c227eba97928a4c85257f1451fa6a8a48d562461461549185514324668e28669922dd672e69fa362cebaaba1c55744bc3550b06094a7584ed772dc6055b0b715d304979f2a484bd792ba5d55329259cb695915b24c2ce85aea478b39590cf5d4cb0d197956c758b38bcab67e96e2ce292d197317917568d6d4bc316ad885862c93574baace19ebc859d870c38b6c596e8da7e2c25a433da530e0930a533da32fa3465baea9e85b8ae91b35460c4593f4bcbaa8a5a8d595b0cb16e3053f0b39969e85a4a295b354a4afe19235e244c1ab63e4355850c196a306608cd4fc16e2c4529820912dcd515b324324cd5251b0b4a7a27e6682d2c5a7a564b69532d433430248982a48648cdaa668c24466b160bb35464b06a2a5e1aa2d42b65aaeab0a2e1815842ea52852a5e1825b85b52f325530d51ab4bc56d7505b9aa3257f51533)
(k 9 19 0x9d2dd3d27655c5144f4c15ac3243256108513a55cc5061ade4cc595613344cd812d2b093f161274b51611332f413ab096ac484f5612764cd7f06493d585751612e630aadad618527e5cc9ead616e5ac6796a14914933c64aaeae8ad864ada5fcb9a66608664ab9855149f814a47a7e5ac2e62d53f2a65b868cc2aea618a98a296e99ab61821866686754518a648c3860d7f5742dcbf986b285b867aae2ae5297f18730cb5524fd18b2f24cc62c9e9612d4332599a330c18a5849909e94a5a99e18662cb09929784e84e93213aae814245ab64f4bd1454cc32447d4514517aba9862ea2b627ebc96e2e628a4589d050a7aba98628a9999a16e17aba8cf13a16e4bc33d752d69f96a08b2d464933304cb3ac16e608678678c30cd294274c932c325610cb5ac242c58c189e8c962d4513d5d460a5e759a215b2dc3056b34c6a84ed6b17713d28aba86096746c574bb93d19d2cea2afe2924842fea4aba1754853d2662e660c5fcb3a365d5456142fe324baa8a2fe9e82dd3b585691670449a35a45a4c14f45a5455ac21a65831ac58b495a9e85a8b899ab9ad60ae93a6442dcb518d3256b59d3f354f7)))
(br 90
(br 113
(k 9 16 0x4fc6490b17a28aa9ace2ce68c99ada08f0fa5896d0b159c86ab618f042da3294bd2dab382dcbd4353d13f28e27eadaf221a27e61c56da315b4cd6d18f16d2169f856a8ab38c79470a12dc5985ccd709368cd8858ab6478c16bcd10d159c13c688b730e86858daf2ce1daadae29e82d2ae95959c5b54714534a5b549068a8a5d55b057a8a5d468cc12b60d19ee5b8d8aea61d694f57f35433c2c4c689d85b858adaa3b8a16617ac7a7ab48326ada2e19345c45d8f067b1ed1a7a27ac38adaf254c16e2b664b8a2f4d79474cd7514914956c62d872f24cc354a4ab20b74cd530c59ee9db02b082d25953f2e22b4cd0c59794fcb113f254b085d4c9a7e13f5e4b759c5a4b68c397f59cb0a762ea1615d42f4acb4aad856cb15b54718b04a98e35d8317f2b64fcb099330eb38634c3ada5e4346c9b4a25559524fd033ead9935d56119316612aadad25742eaad867d5b5a57915b35eb68d697b645af33e60c6445a593704ba8cb1a232659a2e3266fcb72bab3859c59c933457f0b71c51a22dd6762cb9a8a1c52dcc98b69790c5987362588955a4a28d499f30661c61d672f2baab63065e4b3ae69f8312ae8aeaf25b8b30c4aba5a4af2c29d8b38be8beb265c4d8a8a0f73e4b3aba14a2dc59c59cb74fc30e6695933c2dcf90f95b58d5251b062cc39a34fccdada35e3053b09dad22766ac6358b3469f8cd86a8cf1a238833c951a2648d597568c344b3515670c6aa6b08638af1890cf69491166050ae659cc58e22da21a59dc532436a5b4c38cf62cbfb4a2cc714b98f92eebcb021a52dc60868cc3b16678b30cf1a54fd7918e7e85cca117d68c64c6ada359c23659d93346598c08d89b5694344b362d455245846a8c399e34a58c5cd3f1a564c598eb5d45cc66d931a562c345831835d5450d7ac609fb62d2b1661d694f52f)
(br 118
(k 8 15 0x8d83556d1362b2d288da8a1215b44daead48355755cc484ba8b39211aab694909091e46d452b42fe11eba9aa9eab62b62e25d412128eadaeab68a28609814fd676a43165b4ab97f6a54910d0a29693029face52456ca3844a8a182a48cf484302a49452d29795a0b6aeaad96e3052113f4bc66886897a924383029f8574915dcb759c5dc5644394556c21cb38cd4fc2cebb93f18256d492bc25e3054912f28ab38b3aea1494bc51d7518d30c8733d7319309b5146946789b18b56cbfad21a5434c708697f285750912dab3a7a65860d4914915a7e8ac86aa92bf96b28a1695b4bc8a396d15ad49735d51f)
(k 9 16 0xa48618a488da8a66854aea568c0975584688345754f45d4ab82e67e8d52c266833d734bd4906ab26362355af12f16b3544e86a98ebf98b4f435451c9f8689aaba8a49faad9662c231a605491575151f19328a5a41815255b15b5149e89ead24fc8f1752d61735249f9fa2eab08ba9452ba31e9e8aead66a8a494546cb359c292ab82926796eb08ad9694f42ba524b09620d15d4c49614f4b49aa6b8524a288d9612b4b30bd13d1615a4c31732c26783d8d1a7627e4f4b4ad61692ea61936609ae0c593b584c1196698bb99315d62cc4a922d651ca4ada16b5cc56ace2ea2ea4345ad674fc5ad8b2d29e8c58d194733d61169171050936b4a7a5dca4afe658bf8ba9935cc9e89d8cb316b089e9612d24fd6b35c64c28abfaee8f9aa7b846c97a92292b08b496156c58456a3e7c85cd751810acb025a4ba84ea7a6b86b94726d6111f0cfabaa48b691f5d45cc2c56d5ac5a4292c0b061a22cc54d335d56113f181525591a517321656d751669e98211f5cc4fc5654914712a3348935c47c31a61ccd2b26b9651475d43349d966b09fa2ea97828e6791627427447cada8e32655d49147585590b7334182a4a5e2d29e83445e5731b118f5e56151c9786891f5140b768c67a1a9eaea16b05f2ec9e8c4a8e5b89e91e179346ba92f33d3f32ceb)))
(br 105
(k 8 14 0x15d2d647c2645acc309e8b4ac2c589e8baad2ad96b13d0b4a7ab58c0a7a5d4a395b5f445d692d6b09827c8cb35c5843542ea669855ac30cad5148f1753455b0d51a22ae8fb161691aa3455b2cc1aaa386a89eaea1aaa28ab8d5574b35cc27a56d7528a6b8a288b8d12c45249f8baab62b6585693340cd5a517045ad6a2856d6b5d4514d14f4cb3842b2b494519a30a15a9f8d127a18254c9f996515751690c515a6a8429822d22426094532c51c6598eb585786049f46c6593612123c658608668c132d3d62c46c1426689e9455d427cba98265ae62ae32d1f3b4316ae82558b3045a4a2ab62b66689e86388f30456d455d40c15d4a29da14525c5ba2e18b5255d3542ea2446398263435569584e3)
(k 9 19 0x17727e16b59d451615a4cb0aeace3344a8c51332ba5cc68897a9247c3455b514274a28b0952215751612b62a49f83453f1793341fa9faba1faa4aca3142ca5a4452ba66866a922ce47ca48da0aa5495a0cd3f4568568ce8ad3f5672346282929791b16e668569524a8d1514b33842744a81ecd52e616b305610b4986659ee152274fd35c1127e85485ccd1aea5b8a3982182b2ac21471754ccb70908cd112584fd25ea48ba949304b30b12fe48431561060a92978a3aea658b98186b296eb08b58891732dc5942dd75584242b09326b851c4ccb35d4c114928e4d82665e8d15d435e35cb6aea2eaa29494842a69988b1865246896265ab60c53f4173664619faa28b0a922ca60a3e75813a5f545145564524b9a425d45141992bc34421d7325d4519ebb85d4fd18131a19ebaa8a9f89f9455a56718265828aba91b2dc608d2854d215d421c3445f5a959c2b438ac8a42baa8a65ab6157514568c116735419655d4915751487050ae62dc56cd533451c9547ced0850c746c51c97aea15635c5a55d3541755a49995956c266ba92f5b45fc978b692f4cc5a53f59c31caea92608334d506bcbf868b0663a2e3b51b08b8d12ecae85daea64cbf8ae98e176978bf92f23666ace0b997631d2f12f32c45cb38b31a28da92a28354c12d21821aa1af54cc14cd75584e3))))
(br 105
(br 180
(br 158
(k 8 16 0x798d70d519a35d5b15b2ae3cc2ae4848f2b4ef0d7047a3610b16ead867a8e718a3ac216633d5768c7b8b99e65a8c7838d470e356c77a362161ae46d475858709fb4665cb79730b51962fc60cb355c0cb1c2cf8cf2de63d5762d170b097a3166a8b989f9972e6598584a91572c25a9ae0ad16e4fc8f0b715a598668b335465ab670812a594c135cf90c104f9821822d49fae619a2d58b35c4fccb3cc0499722c41ec9122cd517a77ad608561451408560cb5ab6548ad0478a121c56c214a1694c146c0c1284568b756d7506096a0a733c3045b96b2fcc78569debaaae1823bcc59e619b56cc5aea5ac23c4daae17e5cca11dd38a644951e455c910911752e25aca151413e56ca10a1244cd1630a1066ca15d48f56c10a5097e1af56c9b2d40852fc7185f936509826a82b651c852845149117128a62c5c5753342bc142ba98b4fcb50c71e613e429750bf2d4c132ced)
(k 9 18 0x458c334eb582c4b32ea708e316b3b467c12a2c4e142c38477ad62d676a361da1666a96e1de33e7690b32d5b0608cb2366b85d42d58346ce30cd1967785747c95e11e678659af18516e2425699e768c2823cad27c678658304cb61417523cc2a42569da1ad5d4cb870b0a6bb3e2365d45e45842d51b19647b3e15d46c659bf2bce30c5322b598331264c336de98332aab8b5aea19ec39aa2422b41ecd51da659dead8658458c316a2b2768ef56d6d0579961aa7783b4cb19e27c2eaab86aad61da659deadae62ea384614b7196196304ed47d4705d43b5af0e167c8f56c1c2ad9ae19f0cf5d55b38c2b667ae60649aaad9de16e32c5cc659da8f8bc85d4628cd1dab989b19d18f61425c668b75e47695a798b58619de38c5d4ed16a0b1384778ed46c5ac2fced32d5b51553066ccd5e412ac28568cd1dabc8cb9732d42a6bc85bb163b4cb5d4c48a998b05a9960d53dc3dccb0ed2dd6b5cd0d05a8659aa2a462c2d4cb3b5755b43b410a768b72fc588718e116e1c2b58182ba90e2fc2f2b599a769962da4342b4b9ad62ba7782dcbf0b515aba8cd16b254ed3542b254c1c6baa8e2c4b505a947575830b55ac2d6c28b590e2ea68c9509f60ced46d5b4fc17e6a82fcc28e1354b10ae97e1861da4d9aa2dc18b32666c6aa42654705833bc594bc877b3a6559f0cd384ad55c33417a2c4668c32b42c4f33142cc46cc5254315850a396b30cd50182c2b0635411e5a859abacab5e0b516ed798f5e4e30bc830583574cab5e314d71850d705b96a7183cca73bd95079b5e6143bc60c909c36158f2de0c135c5bcbf2d40c93bdf338619a60c7bb1e1eeb7b2a30acf8778b51666aabac582d4bd1c20b5384574e32b435e7187c96a608574ef0ef30c38cb53555b5853b))
(br 190
(br 162
(k 8 13 0xa39daad8121324ef56d6b16b033cb53347c8575af1862ccb50b523c2b4c333ce11af0ad33ced17e17515a769deada361492cc63d3d11f3b447c15a8f93d384cf06197917730676a922422fc6c4e1306aeab614e51d5d2d633c5395a056d8b4849e95a7685e4a495d56cc30b59da659de1492e62d656d3d2dcf955c15abb86793d13d62c33c67cba9835cd1f55cb59e60cf3e4ac8cb8ef19d38c33c67c705b12b26c4dfb32704cd5e5650e11c6654d18ed5d5772de2ee1735e45cce133c7c87c8b999e7987c86792126433d751212b4bb9da0c79c267a2eab8568779da0ed1c65696e19b68c2b5791322ee24256856b367699ead85cccb8ad6643e476ab61a356cef5ad43)
(br 158
(k 8 15 0x869210aba2e5ac5ad873356503a9820c13426642c4f955cc699a19aad87c8598709f2ab8c12740c7242b594756ced5d432aab8ab8ab98250c35ca19e63b5210b28f71e6608e160463ca383167c9c245c76b1e6645999a1f2609a155c2d66098e0a968d5b0b28f70ab93e798e330409f322ad8513b4ad0f32c45ca42ba82dccd1753858d2542ea2b4e1027cb7a8632c26cbf3b4326ab8276a19496bd6f3cc51ca19c6608ab87694e3cc2a42eac796523c585ad047b1e14218e2a4ad58cac9da0e14ec31e7091e15a59b2618b31e479ad3cd4317e2c251c604c384ed8f1af66d631af28e61cc7b262b22658d50ce333c3025d461d4333c3460cf6bd212e2ba8625212365d4484b70bf30465b4a768ba8b59752dce156cb5)
(k 9 16 0xd298346d5d0b5306abab65b4015aab99ed78d70cb3bd5d23e644ceab6ba85d4f917511b0ad56d5d196708304950baa3656cb538c196ba9de0cd3bcc55840f31d5305210cf63430e38cc90ad0e1254a907992a6086799aba8c55842ae0a1304ab99e15a5ad5b48434663c4ab5a15a5499e3e5750af17131e679c61f236a3057517533cf30e11e63358d067b466b462cd187c85d9c2c7863cf93cd750f91e690b02b096a06796a2ea66a2e067aae668abaf2182334778cf9f2b5b32b282d42e64f9827685a82d4b9aea314ed07691e66838cb518a254c133c19e669de0bb33c32c6798279ab2a182d4e33065cc1dec183843bc910bf31d5d326306c3ac22ba61d2156c798bb8608ed56466856c2c271b0e3ccb54842c266b1aa1833c2b4d7a42ad8a713632c33cbf1c509b48456d5d304ed0b3161334589c212a7c96a19a1da3042b46099e3e4564588cd3cd5d31447c38433cef0ad60ccd0c13065f86687698212a708ef67c3042d4f34859555d490c6989574b5957064812a59557334cf3bc6b8908c596a334e3018aababa7787096a5982545756315d604e3305610b50ef032433ce16ec1927786c4ef69d832b55d033d212b4ed55c3b45f8ae8e1584b70334ef242568ed182b5ab603bcc9326b0a420679da9083cd61334b518a0cf665650cd16d0b092acaa42594c150d3b)))
(br 162
(k 9 13 0x6886b8b35acab9472b22a633c64cf313d0cf0b72fd773262cc2dc6b8ed3e55752456442c5985699eab8ab96e2ee16e12a334cf55c5d467b0a1a219b2cac7aea9f9933cd1f05ac9f3842ea5b8314214d2b826156b27ced0d716b51ca98509472a6769de1473bc142116ce9deb58e30c0b822fc6148faea769aa1c63066bc4c8b75745dcd116b16e38c2f25b9f233cb50142b593e778af0a12dc284cf3b51b0cd027cef17eb59775e427c67cad2bac189e9770ed60c18677ad63064f4e10bf3e5810d1ad60769de4f8bf23ec1867b36302caaeaabab60b7043992798c91c658829ce11c65b8ed09f1da192bc8bc8d11da5b99aa9a7e0a7192708ef1e62a6c7879ab23b5770f3175066acabb85d57908b38d5332416aba8538d89751c65aacac781925e5533349e9da32611b5dd79564cf017d9f19f27c6b85d4c08bab327094e9f8bb9deb58d28b52ea1655dcc796e2de31ecf9210dc98f2d57554c54c679da0b706696e4f4a72ea9f82ec9f63d6b3e543)
(k 9 18 0x5d46d490ab255c2b65ac6596a35411f56cb515732d750628b33bd215842c22eecfb020ed095584cf0a13e41daab982182b285b56f3e476867b4219e60aa62a6a38a9838471aa63cce5ac2362362ca87caf2b2b1e5a82d4f9182b5aea07199eba83cda516b5d43142d468aea76982ac819ec8aca1926442dc55ab2c7979584cf0cf2a451c8b9665a8c1165063c67aca7c8b32d5b12aeba82b2cfaea58cabb4a2d62f238c778f31da67b1a668598d08b59572e2342ba9da60863cb5ac27c8599de90a860718f92d4305830ed16e2b63e4b096a5f828e5aac27b8236c28c53055960415733c33d612d41f2b0aca0ed1e6678f92143b4649aa31263455da505699eb28599aa32a594c1664cd0e30ed306304acaae3061de648778679833b5570ef564d516132c2d4384acaae5b8aba3616f2b2ab87799e79aba13e17e33e71ac21aa7787796d0b30bf18a60b2a695570c13cd215242ae1e6b299e2ca7c8ac853aae56c33d612d63cc2d670966c0859833d430cf55ccd2d6c683555b30a2ca7ca422862fc15b28e614cf38c768f319f5ad810bf07696ac0aae1812346046058918165456d712ca5ab622ca2aee6b321815acab8605572d62d6b69592d4b2b4a60860c2dd0b56c56d6515b16aa3879864c5496a6794763c3bcc79475ac5ac5ada116b2fcd78a3ade3bc51cd199eabaea9e832cb295215346c54d431e6302182b2ad61525ad8d03050d31ab591b5746d0f32d606ab1aa48664b723631e5e4f3143694143645995ad6533460c334435835ac79aba488c491b05b8f331ec69531cd5954315b31ab58d8854ce31da3cd6d13d51c54ca396b56c1a279854d950a745c1f2da99163d431435ac2dcc195319f63d79595750678f609f1667088b9c63b51b0bf19646cb715b17e3dc6bad604a8be558c793646c6b96b3cd5d2d53f))))
(br 100
(br 180
(br 157
(k 8 12 0x2ee2cce11ee1573b45fc5b557354654ae9ee5f8ca8ed0abb2a2d4cf0ef2b4cd30c654ef2ba5f9aa35c2d4f7029c2bcb3106a28ab2b45a9c2dd85b8146cca8a9786542d5c51aa32a2d4ad1956754546ce30ad2c668ccf1ae3b433422dbb3bc3b49b3f412e779aa15a58c33455cef0ed5fcd52fc1aa5f98230e71ab61ae3ac57435c35d1b1c62da574c106b8e3574f70e33acb57142bc8d8c791b095304e30b53dc16a28e2d46055d304f711b3bcd70bf12a182de9d6ca8778578e32fc38c778bf18f59cf735561)
(br 159
(k 8 13 0x1bb60c306a29952ea5387196a306564654baaee76838cbfaeeae81da32c28e6596a3557507b9961ee6a8b55ac17e32ced305730ba95d5cc38cc15fd0d051c979c632c5696a1ee1da97982071a1a769870659da18b38cf71ae3acb51532a5751fab682e6759822b460cc58d38ae97ed3b162a6659da35c156758b9a8e35c5bafe0d75cd6b06796211666867ace778e13f51f20ca12fcbf85a9732dc22c22ccf3bc6b85957f384334bf9830c52fcca9da15d306bf87e8bf97e769aa075862b5abc9fa18a354a99dace84a8b502f4eb1debc8d68bd2d4fd16d1fa7682fced30438c2d4b98bf5e42f5170853b4cb5d410a6588b84b8b751cc19c61825f860da305a85a96228d470b560ce335c60cef071ab21c6c188308732ced46c7042dda30bf47c1fa334bf0bf3045b83049f1a32dcc1ae6758b98d73841267e8d50bf32cef5ad5b)
(br 163
(k 9 14 0xd52ae1c6608ce9a518233a0b193697b4a6a8c1b2ab986e573076ada0b55b4d538c1c65a996ba832d952eab586746686684bce32d5755cd790719820ed5cd751772da32c2eab99c66aafe19616b0b546d9535c3bc59973654cead61ee25ccb3540b735c65b2a70833c65b2a718c3838c5bc67ae66087785a8b696e6bb0e32d953ac31e7584cceb1c2bf8759972e615646cb999e099b5a484eb236bf9c609f2d4c382ae5a92a8d8d535c10a758d53bc30c3ac7196a0e35cd171af1de5fd3308516a1932a43dcb52f57932d75584584658ba82d561304eb11b2ea1ae2ba638b738c7684f8ba96e758ba8d695d38c7698218635a6bb0ebf8ae9792c219a2d59f1965ab5eba86095d1af2d51b38c5985a8b0aba2365d4e335c28c669c235e242659da6785d49089b2fe768d72bc32c24265aea0cd0b12a463aea7e810e768434c3334b5aea6a84841ecfd2d6b98b99aa578618fd61cef56c32a1c25699a32c1da67839aa29da1deca99a19a6b8ca9c27e82bd9504a99a70ac2196145162314fd2d6cc9871872c232ab99467580cd575612daca8ed3051f)
(k 8 13 0x60cd51ad3f4254564ed19f38cc182c55330677877871962d786b5172ba3bcbf46c3347786ab062f27695e0d1b5e618ce9ad173384718cb7f430c76baaba82ee65ce112f0ea92a8d9c68b856829c71a36d682b5932fe346e2b32768769d55d41c52551b65418646d95029d972b412f2ec95332334e30d1a3632cf745d9d0664ef674056b76428b9b3acca5e17b6657f1ae3dd730f72b4778428cb3b46742dc9790a16e664ad38c1c6c197e8d8095384778568ed32c8533accaeabcace1532a417e33464d675e41da5b8a9b7664d732fecc8cd97715b60caf47c5dc5482b462ce3664578bd98b5d52f2b63545d46a8c10c785f8ef6bd750ef55d6d0d7ab6bc8ba86a9572fc55cef0ef1c6304514cb18b5d52f59c1d61af34ec59675d4628d54bc1aa654cd3bd6154d33))))
(br 162
(k 9 17 0x2ba67c50ce1153053b3a70ace2f23452f14338c16a4a9a30a95e4384549a2ba86acccace55c2b4daaea46ced1ee0d125e6591f0ab855a864bccf29c4bc59cae8b3a5e55ccf2cc2ce659ee1650bb33246d674bc1765b9531a219e8da865fce30ad1fa354658a985595d59d1b0af097ace4e9a215e59c0cd6d56766459d795acef04d97e286718bb0a70ab3bc25e6592e2925b8bb0ad2fc9d1592ce50c6595e0af4bcab94333c6656b1910cd2b259d4346ced5dc1561c6978cd97b16a5642ea549a267a860daaf21c61a277aca978778e35dd4907196e1da7787e98f33c3bc33c77956978c30d719e858658678cb3b46b828d9938d9b59c32c6b8cf12f3bd570ef0ef32c6bad6c983442ad6b3bc152bc99104a8ad5e5993846646885a96e7185e47b33a1da3856b0d4ad6645b30d49815ac2a4ef1c63b5991a21c2cdaf25582f27eaee6783851b60c302778384a90e1664674d15e45dcc18d138c5d4c68bcb3276a5eb3833433410accaf2718d50e33446b866975045b32bc85e4a75ac2b4d13845e4ed50d5317f2d6ae8c68dcb2a574978664c69814bc7e95d60c33cbb8688e11b138d2f0ef3f5655253f1590aba920c199a2baacaaecc93f3f451c618b75fcba96b19905d8ccab24fad61595acb70ba8d1594ac99e04d9323bc9f1ae21c22c4c99e19e27e7186bade2eac7876b5e5b85dccf09f1dc162679ae51aa6a184e84e8b55d41526789f2925884f8a499e518674a9a86908ab97e659d635e344c8868b3a5e413a2ea669863025d4c19da1775fcce9c66a86b82bc659de4fd9d19d6a42a5795ac33c42ca996b2fc6a4b286b57d674a48aeaf2668bbb223461debc96b1ad3b55910b0605ad73cc360c2b468c68d9d6b4549912f2ba9fa1a35d45f468d832d6d49952ba1a32ea6a49d6043463457517567d7955c1de33a7199e1dea98668e342c3bc71b062ea33a5e4ef5ac33e5b8cf35e314ed46d5b)
(br 164
(k 9 17 0xb50584a71665ab020cf2ba56961334594b085395d2b4574d515d15d4fc2b2bfb02b39592c23345751b33c27e61d8134a9796a2362364bc574cf334851a525e59cc58d28da0cf2d55d0b50b512aca96518169468d5d28c33d7b30426c0bb4bd772b625e6096e17f5dc4bcc129c2ca9797e909c60a358419a4a86094a146334d517f0bf305210adafe2b6b093f13f3068d96a719ae05696a5182d4a7166669fa1c217e6a8b68e31ae6085f99633c1821aabb8b32ac1aabb996bf8708659aa694b2a5e0b5304c986b99e8d9ee1aa2f20c3594ad199354ae8ae90a668b0977059b2aa38618bb9a297a421a5314295b513f2eeb286796d0b388b33cc984599ab2b0e156ae85855b166619fa778668a18cd25412e9098a0ad0b3b02a199e302484cb1c54bcb50538cb33c0fa5f41e4af33cc517d2b64fc59cb5306e29fa2ae59c32d6d2ba2aeca9821823060bf305572feae817e7eadacc82fc658bb16e2ad772a6c6855cc11672d45dd2119aca9aa768c68b6b0e32a16e5ab0257460418a5bb32ab816a60d8135cae86b85aade1ae67aae2ae5f8bb8b71ae5944fafe608585210b0b02bb890aa619932aa999a16a594c150c27c5f4b295d3022ae30ec9b4aac8574ef16e27cda8c9aca908618da96a30eb299a2ca314bf3f4eb)
(br 161
(k 9 15 0x909530a99472d57505d4cb4fc4842dce3304ed1213443042e4768a90ed305751fa6782dcb513f1c6769aa16a484d705acb13f4909de12104fa42caaa62a6608ca8d58ea9ad2d433cd10a33b5535d4eb0eb1536c41b1674d12a43ac5e8758cf32654af231e4fd6b0e31d61536641d6cc99e5dd790ef5ac156678d70a315a7194e66814e669de0bcaa61463356b27ceb0a91a52ea08b3bc75b3229c5eaf2679fa33e09f5ad750b538cc15940ba94e2ead08c3aee979c62ea38cd70384ca96ac084a8851e4c08a925cd683cb427187194764c64cd72d454c42982ba85397517517b29ce33342a4669fa6781932b44a88533d7516b0a733ccd2ee484ef18709f1de2d5a10bd61c61c68b5ea98b786899ee5810a2a4cf54db305497a30e4c8e595335cc39b11c66796a19e68b1eba8ba953032ccf1cb27d75153334a92d6c685bc2d4cf5d4b598215335a5a86b4655cb51d756042de3bc6298f09f5ac3bcd792aca81ded7a8e6cc3458f5d5213ad610429933044842ee5a8908a76952f04a98264d752fe7185d4ed1822ea10a7699a3f4cf0ed35433cd706a85985299e332bbb4a594fd07699a1fa679a15d42ee64ca5484ef03bccc9563324f8cf3f46084cda52d661d210c5121182d296b16ac085e96d0952da768d10ef4cc54cc7af209f63c5b8ef5ad753ad59)
(k 8 15 0x1821da5ad755b47e869466ccf306b285ab022ca1c25b5953360cb3842f4b69d6b588b875ad6c1aeaad832d9f2dad08a9b525a82d4cb6c475855917306bf83ad771535d4c19673f465cb28bab2a59cbb8b38519c6c1a361fa23e19a5f82b5c159c6b9aa6058319a21aba865ace2ce5d9da1960cb31a4e9567783058319a5d4eb5ad5d4fcac95713f0cd594ac9574bc674d28bb8629d67e8c11a53266a82d4cf5d40ed1deed877b0e5e5750fd0c18bd3f4ef6955b0e31da2a4758ac92f0b15d4549fa04f9d6ba8869c6354c10619facc832d751753043acba92f3f46ab02b6833cab0cf1b13bd5b0ef1ee2d4cb05d49796a708ef15b38c6ab0216e1c616a6b8428a316a65aea1ae669d62ea0a917aba9d60d73acb50eb3146a9fa17506d2d4e309f32a19616a2dcb309992a6baea758d530425e71864cb30d50c35d55b3bc2dc12a998bd1a26b8d89660d71664ab2a16f2dcc53ad2158547)))))
(br 158
(k 8 16 0x16a5cd6b355592c2117304f90b186aab6216216216378933542c656cb3a365b8ad90b14a60c5baead19612d417562d6730617d32c32cb70d09aa0b1354c15fc122d097a5c4be96a08f2945b8931716bcc10bb60d1b56c304304304b556cb996725eac8ba8c49aab0a2e7183556b0d50909aa488a917f16755cb592f14632ccd30cef0ab92f0c30a15accb2f455c30c34ac58b35ad2f06953f16e2ea61ad66599a05aab6b596116b55cc13ac030450b8a42ad665845cba96b484d50c5a5e5d4d2a8a1aa2d6d2ab225e5d5631213320c4a426a98258c17d33d213060cb4856b5d466421466aea242316cc973189196d18c7305a555ced)
(k 9 15 0x1d630aba833cc515e185152de9da1daba9fa0ac8ba9da5ad8560cd5045d8335454cef1f28d8bb9830376c1afecc88b95e7e83551716a0a7186668b56543f5791992f276aea2a660cf73545a8c51f23bc30c8b8b735d1b0599aa3345a8ef0cd19ebc86459918b0cd6648b0af32c615753b52f59c54c579990769fabaa3e19a38c2dc76aea56c5d4376768c592f32c3b55759c32d5b03accd4bc38c759961c65b85b982b0aa606ed854bc4bd9d1855d5672d61de304ad8484d7aceba96d0b59deb090b54c59c77aae6aa66058982718ef0b52fe16eae8ed3543546085a95a1aa31a429da1aa7783bcd505495a76a8a9786285a862995334ed03059d3b45a9aa35d570c50af0b716b1bb2ce5baba7b9aa1820c5574f91aa6b8bf8c13ac16a0cf2d55d304668bd0b50b50b53055d2dc2ba5a9aa71ac21da1d658cb096e18a17d33c5b8b53ac2c46786296e4cc2cc678d72d5610cd5ac2ae629da60844893073460aaede97f3b45acaf16b61cb18768bf96a719aaada76085b46654e31835e416e7184ecef33ca7183183276438569831965d5792c6768858679fa1a14ecb710b5fd5d1791da196ba8b18a996a574d52d6868dd832add96a9787685e996bc86a8f75ac1aab58b75745745b8654665794bc5dc66d2f32c5b9dab3ae62a613e558bc9bb3362c616ea9956678c19d615d5cc75ad615318b5d45dd633b457476ad66582dd6b35d1f06691705a97a1228598346c33c5b8528b10b52dd0b2ea6084588588596e32a6796a60cfd38c5956b0cd8ac8a542cb583797a2c4fd09f19e6582d45ac6316d2c4fd1965b9d611b33cef069cc12dcc195d17117a294ac85b97f24cb50bfb06306858ddaa6378ef13b5acd50b70c13343346ed5316b24c714cf1a345c54cc4ada22ec19fa5fc54cbc8c1b0a2a6b6aea30a09f61439195097614651831822d56d354ed56d3f))))))))))))
(vacT 142))))))
(vacT 129))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro c hl hr h0 e129 e131 e154 e122 e142 hne hav
  exact useF (by decide) closedS (by simp [e129, e131, e154, e122, e142]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
