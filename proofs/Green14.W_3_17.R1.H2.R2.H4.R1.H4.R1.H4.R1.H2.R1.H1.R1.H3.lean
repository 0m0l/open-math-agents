import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3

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
theorem closedS : ClosedP 4 [(129, true), (131, false), (154, false), (122, true)] (rootF 4) :=
(pb 1
(pb 2
(up (k 0 0 0x0))
(pb 3
(vacF 131)
(brp 154
(vacF 154)
(brp 122
(up (br 170
(br 156
(br 118
(k 9 15 0x1995acad86a8a30a331c10e4b96e17a2b6d69991460da2d4ab33c69aea0af0af314f317317728c2ac5195b25ccf0bd96b13228c17ab591e6796a2d656cb70b503c99e5595b31c56c5a4ab34d6709f0eb1aa5582d56716b1165199e0a956cb596e5f86345acef2b6cc83bcad9a635410eea851b3209f4cc5184096a5e9962e62a65195b33d7503ccaf3141e6578cf3545d8ba8af0812746b4b532c2d4ba9a619e2ec33c31e54976538cf23c344539de6985d85295e2ea5c8bd0cf1772bcb532c870ef0bd0bd664cf1ad17a664cb065b1a3cc7795e51ace17a0af204b533211a6886585aac6624ba848b326785e8a90b4b1213eba96a698d54f41b45a8b1967504c49532742c63224e8da4c8af0b391e54ca934423cb4859c9955cd304d854b1acc8c6aea51859cd58b98af58cba8da0da092312368249460deab9a20d11b42c9324e9aa0af95309f4cc664a32ae4e8a996adf8688b514113e5e91615f10e156282438b20febb93a18931a5d4811412f4bb96ab39965fa4616e17a6589e8bb8bb96e1ec2a42bc895a56734c3bc699670c71a60a35dccb224ab0639a22ee5a814655aee54c979965280d356d5f0df996af91f37e2bcd33462d5771774ed6727a0779565d57728c21d2f25c2be478b50519de34cd10a32ea628689760b90b90af344a33bc5d9aa0439de10e57ace4f459c59c5eaee54ca317527ccb48d1b)
(br 94
(br 145
(br 95
(k 9 13 0x5d426cb50b554c264a9b1a1ca19669aee153264cd88f16e378cb8cbaa655cbf872b3e45859c39469abe66cb50d31aabbb460b533ca70991462dc6fc5dcd691aaf8c687b8af5dc31a5ddbf274d50cb1466a97b2fe5dd3b2f2cd84ecb38da34a4886996a1a609b5fcaf0c68da518b56fd650b717733e0dab497b06593a1ee518b4916c68b56fd533442bed099b04f9ae47847aa60abb1a5fd5f336116a99aa0bd8bab3ea999b354a31972be08754d6732d331632ce55c62c1eebb8c599b59cb9b0a1776f5792dacf872af6165614bdb5a15332c59d331463acbd82bdad2d5755045fc32d9f23613a3dc729755cc614a30de196bb902c2ab63785ab1633ebb9221de418cbb4619f2447791b156c6b7e11b62cbf85bae61962dc2a4e531a0d62dcd567c8b04c9a631a5a8eb11b35c22c634459225d4d528462cc28bf9771ca6359f0d51eed1a760a91cacc97b1bd5d4665851755b4146688af1962a40d13dc910af9a24e84893219f3dc8b0992bcd51ae1263dc6799734d8d59d6b)
(k 8 13 0x16e266779ca0cb2d4cf1c22d21965a9a604c88f15e688e53bc394cf0c689d3442454116a2d6679a6b382d66a8cb19915668868a3616b2acaf3bc282cc99e077aa659c2d56b33c2ee779c22826aaea518af86657f2f65a40a31b5a50d315e5aaca0d557cbd86ed8f59ccdb1a6882eacfb722eab49b11691a35d463d610ef5eda50359961aeb98d1b3e19f32ec99de3421226a99b59d8d5ad3d0992d616e65d9f2be5fcba8d327ccb0af11e688af827d5f6b45fc478b70b7326bcaca196266c58634815e42dd7354cd716b0c5af26b8c5ab659ccf0d718d0da15e4889d34450899832d33634990af9aed1827c4e88f19e65ad66aa420de28468863c5e565091504a996b141284d723c5b890816b54cd123d8b08f5d4af9a608d33c709460ef1b42d6488fa26c4584ecd71369984d8448b997f31e2ce5cd8d18d57cbb8da4b822497274d1354f7))
(br 103
(k 9 16 0x2ce479165d429c28d1f0b9ac62e6459891732cec68c797331257caf1635dc7bb627882dc910b76fc2b63dcb728c5a84eca996e4597e10223e35a5198d26466cbbb5a4c83d9022843958f44c684578cd91690854d752c622d2f0a315f2ee5cd2f19f11f66cc6977264970b192e4883d8a9ab631e458a719640a423dcf10ba9132d444c2848b23c15b25d2117744c9934c2eac68a31532bee28479571531ee51840996d08bb98d0c5aee4b8395776245d57333e5b97ebc89d825c9917728c5bab60a35d428d2f42c42ca70b394363466c8f12111e28d1f22c16e788634634992dc9784591e4888593b08face45946394bf08f0a998f05b8aaada4239427ac69212449934c47cb08d6aee634336458bb2764784782a68991e5d88b1c447cb0b2610229447a5e12f2422fd7712f6348986f2c25b88596708110b6345523e584459465ab0e34a614788e51ad2d4ba85b82d55344cb38ba8ba95f2dcb19676b5a11530c3aa62c6d69670b99d6ba93b6846f15f1772c659c3acb744c930ba8f16742a6bab7a5286bcb08c9af659d751ee0d36b51363d4118b0da04c8aaba9872c62e64596a11e0a12d423c9944c2d4909663bc08f44cb559cd309e9132ce5a9ca2e631a5a57516767c3328f8c731a2e6b3946196978f7066d4367c61caf850b368f823c53b7a408cb045b3eb38478688cd9168f8b32ce29c33e41996c6a4218e316116cf9d16353d3c43dc1ee688a71b44c86102e8612845cc5ccb38da4c88122c22cd304c88b11f665a52ce19659c47ccb98b2e6458f708b2ce69b1a4882dcb39a65a8e52fd6b)
(k 9 16 0x1852d20ab294cb04bd410c71225295b44c44cb52dc2d4458972b65182d68996e0b55acaf91e4bc519662ee4ec2fda30f163c1bc28c4ecbb92e1325984b86d2249361c56c9793b2a663d331770c293a5d45d56d17413abb926a082255302fd5f1b4930b315b54d3309d37a5d54168407d1846349134444862c6f0c24e96e1a619609d946b391b2ea4997e2ec638af1b4508d356c196558d322415e788c69a611606f59c9d2fc34c5ccbf48435c558bb1de36966b59aa2b61321aa26640966d08bf95b2dc75834cb71ae3549711f05b8c694ac48adb4216e3ad531871a2bb97e37e6840da4c9c6af856cdfb1235ea98c98a557c17ec38d99a2bb85dd5b2a65b90e2a63ad8f0759e237e2dcbf0bf34d6b5d456c2f64cb1258c64d5f0af86997ed196a1a61aec3b1e2be2bc5f85296e1ae5a434ab4ae6c79a20d764c312c7ad21665f8eb15f56d6b4f40a116a7198e1b35fc2d45298d5cc58d8f2d6c282944b9962cc354bf0bf30e5e4e35dc38ceb4bd0b)))
(br 158
(k 9 18 0x58d8f5ccbd8484b921624233c4bcaf8c699e4984e921294d50b199e538519c2c38c7861d892ca63c196d194a8584e8d32be61c5b9233842a46b8b99e6246708d365432656d5f3362f6ca8395876242cab196763ccf2d415e2d45f8f329416764ca54bc1962fc2fcd52941aac9956af85ccaf96717e2ce5a94a6786792f1e62ae58c2957342db30ccab633c16361cb997b42cb48f35942b68596919e3cd891934bcb70cf0cf3542d4468b199eb489b8b319e0ab32a52864ca733d731632ae5cd6942d8f05b8bdb3ead97f0dfafe5ed63077afe16e32c2ac518cb33c798678b511a16a7998d6c414e798bf96e2fda30df93a1220bf68c9d634d56256710b067ace68d89189355730b9ac62b6bdb2a2f656c31eb1ae631264cbdace156354df8b75fd6508f19333c5fccb17b08f624c69c209111a2d5892f6594b70bb0a51bf214af0cb1bf2fc9d3555f48cd10634cf0990cf18b594f334c27c5296e91996b984f8af2e44785585bae65f85c816e4fa4665848c992fc63b3e09919f2fc6b33c32c5f86fcbf264578918cf2e4ef0ef0fa069b1ab3877b264c86e573284b33552109d123294e118f1bf336594ca99e0e116735ca50cf12f32640b2a31259ccaacae096a1ae1233125d448d8d32c638b538424632ce116e699520a535c48c659c2189384d30c996a59ccf394169354bf0af193274ab1e21561e26788311a1c21566a8b199e11a5ba4616e33c216479c25a859c59ca52d26a859d6533cbf2442ac31e4bc5b96a3cc2d4cf156c982947996a33c5b8bf156b48c78cb9de18d625670b7156bfa465384e87296a1aa5faae0b5156312708b748cad857d0b2ccd33456b)
(br 182
(k 9 15 0x2d46585f9a635c35cc517503a93b294bf0bf4bc11a5f8a325e5b9a20b591661c5c845879246294b513b0a522c295673448f0408c7b0e5a8ba8f706b94ac39a2518c8977484a71775e4ca8cc8a721418ebc902c7977312382c38458d32148f97761dad1931ab59c67d21312b58d68428810f2908d3654b519924252869834c8f2d45b9720b31467884297e1162ec5195611628cb51672dcd117463cca8908c38816b4b50cca422d56b0b52942dca096b2e448459c458b5156b58518659161467ba462dcd1234cf1670d32d4638cf04e8ef59cd102d56735c3bcb98468ef19e2d455ace689460bb88d29cd319e2ca10211a4482ead26996a16a16a1b4a50cf16b19edf9ad16b65462d6523411a778cf5dcd148459cb98b98b50b532d8f19e979e62463c45f82fd5b18d12255d230c528ac9b322be156c78c9ad602bc5aca33bd992be625671ee1a52ea122c6ad6654c48ccabe5f85985f89d245ad48d330b314a22459d231233225ca820cf28c31e448b906d0ba528912ac24c33d6b16e5f85286d25c4bcb598f2340b722d672360ef1224689d6645781058d1671670af2958d3466b46d0b381bd67624c8b7e6b46b4c8849aceaf867d675dc9d037afe28cb3846b3235a578248a3274852fc2ce5d82e862ca321428c31651ace6346d01bd9f31a5dc6d1464cc9d2fc3164296e2665a4af3dd23344d5)
(br 78
(k 9 15 0x35c9d94a5f8a30e54bc25eca9330cb29431c598cb5042acd106593359c2046894611e7ba46708174e10d717b3959530e5b825e639c22ce62869996153614ba9ae1560ccb1e91a4224651855a5e14aba9a27985b8b50bf35c294216529e61210ef242b597711f1de63c2cd9959cf3234d10c294a14acc8469520b3946528469ee688344699ee2ee2cc32c6995289b2a7081323dd23624664778bf1232444c85f9a6c283bcf11571165f8da16611a30a2fc5d91a91b32246699320992fc910b3285210992ee3426bc69966c3832c624bf48c48c36b823322ead099b2a663d850bf04c850b32244bf15e17e5da4625c57c142cc95f48cb3485330234bf48c48cb3059d772942bc6546655f199624bb97e9182bcab1661ee91b1e27818e529562765dcbf0ab0a50c49991643091a5fa464880de9197eab9a26ab1a1a234c17e4b8b33542c630ea992f1211752fe99abe5dcd51722d5a1059d850489a234d773558f01bcaf0491a5244bf0c4abe4899f31264c6259959c17ed59995ec2ac3caea9987b85dcb19a29083453b2fd95355230b5087394b70bba4259c59c59d2335c2ce999aa2ee1665dc930c71662424bb1e1de919a279858d8f16e624af8658d312e3442dcb55dc1024ccb36842ce2cd8f09724c25cb76142d45bab608128c1a2d18cfa820d12bc18d2bccb29c28c659ae2cd3359c23c6885d9462e4598b73dd23385ad)
(k 9 16 0x42ce316535c46c61ccf0b39025794a2ea156a98664970a52ac5aaca2a63dc2d56533c2e643a16688908598294f10da578bb0bb15e4b9322ae2dc33c638294992bcf10578ca3c4ab3443dc3dc659991a2558c700d665a46344ab0d12424bc9716b33caf0d12dc9101deb59662dd21284d5123091b325282ea679160a559cd12d4204a10c70d7196918a10cb25c5a9527081912dcd12fc3952f0242428529ca5387293224250b2a09934c72b0e1a6173614d6a820da484992e42fc51828c5b9223125948b10acc85db0e2ae14a5f897956728215233dcd133c4bc678518cc95250408b11e51ace3bcb9a466880f2628a928cd70b3b0e12e18b4856712148cd118a30e4859134cf30f31ee4bc518294cb0a133c69a26099996b383147928cd6a467082dcb587996a698d7053834d672d49099961c14e2652116ab599e23e30e6446651b28c31e4782a4ab1a68f8bb855a4677a4224204c956908a322c2e659cafb320992beccad65f8614a361ccf0cca467b8294b58b596e5fa16688998990a31992fc194cc9ee68833dc92661234cc19e1ee15e99a46c28cc94ae48b26b424645825c529692fd1b05da462d62dc67ace51a7622c5d8b71369197e7b9a24881a28d97e09d926488689162e4678ab3dc59c22d332d624622c2468dace689761232642e56b2bc6d0b59761562665f8249761662fc8b6641a1116cc97e2cd87067ad62dc658b90498cf2445c8b39761225b9a208b2fc679427b8246b995f4cc5a4598918bf166b9ad630e4b95e07787799eb593269a426a8678d10344a96b5230899721ee44dad34c34c518af2d4e16348d))))))
(br 106
(br 144
(br 153
(k 9 14 0x31d8d2ac30e5d58f2be196235470ab16b2fc2456b3dc5c8459562ec244af634a5065b1e156a382e63bd6b6646e42e6cc84f8ab32d6b31ec694a4eb0a055b42af8b78bf95618eba97b51c51c27d731a13bc1ac27cef2fc332778c764d6b2cc29432c558af51c14aa3b36038d7f51c7995618e78b1e15632c31cb317e17eb98509deb58658658c715e2f54708d3cccd92eb48528b98629de31c1993bc6699f2e64f97eb585ed5f24c34267d7554d5b0d0aea15f5fd992c264c1decc832d611e65784f88f2ec2c2b597e3dc132ba957326664196142778cf97e1de67d756e432cf35ac17ea996b5849d67435c2ac57c9704895616b28c8d09711a4e95e658af9611995ac59c332b3855ae6b591a5f8b382fd990cc88b234ef5acb30b593a1560b9b32b591a5f942c68b59a31a3664ba8598b997e3783dc9115e4d81ae388379321ae2fca166415f0a59926c9d19d31664d61038aea5fc2cc5ccbf5ad8d2f42fc684c68c6ac22849d1692e4284af33523)
(br 104
(k 8 13 0xaf05799e5e8b713a28e63450cb72945cc6349eabe14aa38bd13a599e2332a1aea8e94a1f4468bd08d18d2946d0c72cc2441fc3e9664e95607d2bca38b30cf2f42f4658b32741b54327a488488fa126468bd14715f664658bd274ab0c995613aa4865a8e4f4a505d8bd24c2445e89d2ad370b294756c3c4cb2dc9709317512f24ccf0ab8931acb3033d3d6fc4f4ef2e6b585d95b1164b89e96b26e15f4f42456b2ae5256725e528122afa7a09728c8d2d65b97e0659562e6a493a2d25e86bc275995fd8d0b717a2bc15e488bf97a4b8bf84bac255c9d4dc0bb25c518b597e428b595e1565ac5fc9715f1221222ed6b2358d1672c62feb797b16132211a2f58d5ac59cafb3264c9d4f523)
(k 9 14 0x16633c33c3cc979665584bc33d9b22c598274b32ee2864f4cf2ac5dc50ccf5ec9309d1434749e94a0b319e5585c8c51664b8bd0bab3669a8e069a86ba8a99462be342a3b2628ebfab60a52ac2dca124613a16e918245232ac5299619a31c91855c5583c93e779e2598658ef0ab1965284f8ab2e613e69b26c3a8e4e89f34c51c8d14214734cab3bcb30b31932ce5585988f2f459cd30bd284cf0c98cf32c578b30af07b1964e857aea31a274d33bd23068c6b48cd084299e6345d4d0833cef6f43bd5b59c67d452fc9912318b2fc5c8d34f4c6a462653d34cb306699e5f8678bfa7a5592f3bc17e678cf1de6984f97e1de558a509f16e3bc5fa469eb3e1de2bc5b834c9f32c27c5ba8a18d48cbf0ef28a4bcb35cc196cf8cf9a61a6166559de5cd4304f97a2dc528ad95e17a34ccf04e9a61a6509662862e67787796655a8e45ad618e2be56cb304b96e2cc9b16b28e17b2e25ad4323ccf1492860c75fc5fc8b51cd706599e19e718a18a1ad21c65ac6bcc3a861226599e3586396618e2945bccb1ee38d731772f658c32d8b2e659c598489c64b833ccdaea0cf61ca1ad65ec44d850b35cc0bd6acb596616652afe2d630ea187bafe30e66850aea15e63ad2a39560bb97525e3597316ed084e96308b5ccbd92e18d5fc16ead8adace9e95719931a9794a2ce166b9ad65f85fd8f2c25d4ad8bf83dd7f63413a37ed093232250aeaaf85d44e8af32c1ac1ad9f2fc2f4b35ac35c5d55b01e57527457996a38332b182457312ec6afe55d4948d17)))
(br 120
(br 181
(k 9 14 0x5f8c50891773426256717e17e8984c9470fac89662662664bc6c5410a0af6baa3a63585141141326112ad8b217e31c99aceb3ae699b0a5986ba6628cba966c99694741672cd3317550d6d0c719e0c9ace8e9663e819ee4b42274c2b1a0850b328448a86224cd66419e458c70cf2141bd214a12cc2847d09f1a62dc33ca10b728c639122de67c56cc9aae5ec9d13b13b2cc2ccc2a828e8cf8a0b2668433d452b6b6834650ad21690fa508578a29464c8bd93a3425a4d32cc284c74f5710ab15e2cc2bc4ecad97e13b2fcb31964e86595b0d70af2ea6389d97e5285189997e59a3a0369222bccf1672cc2ce67c5fb7a17ebd8479ee644a5067946448ad8bf0379465984ecbf5dc9d5b431a31a4e9669e9a21751ee4f4ef08f13e6580934ec4597ead8c71b41a43bd3309d2ce4f45ecb38cb5d4990871165084c8da13e2bc7d2cc0da286c693d19a48850850b1a4585989108b1ee518af14267c32ebaa8e13e2cc65ae63e8ba96717e4f49933cbd)
(k 9 14 0xbf1b459836b1a31a12651c6d2f42765f8cf5ec0da5f8a193d33c33cbd28c0fa294264bd5d45d49d0b71532ac85822d4328a6786ba765189d9572ea17a9b9452fc28e4993b19e14a5b9ee0c715e33c5f8cb47451c51ccf2f52f14709915f274a396622431a4899e09724444ad29e9a22ea1ae23a6389d9732cc5d58908996617b2cd7551c1995d55f13d51c9792ec988e8312b8a3aba82cc893343347b9755b413225d752f5770ab8cc9712f62ad99295750bf196694689228e8baada33419a0dad28cb2444c82bc71132ba97a6785ec2ac5b97b3622a6518c74745ecbd5d5855042b62925b93603594aba9570b694aa482754914922c972fc5045d55b35c1926698d2ea5046151b044a92c496619212e2ccab9755b45b85f8c78d666a8a09b2f4558a515e2e6112284c72cc56cb70ad946146558b499f31a4592f33c2f4678af3dd431852d256c5ec56cb333c2925c55b35d4745c32c638659562fc1262fe6497ead85b47b97e1676146b93a63435cc917f2ac664c72944ecc498f18f2fe85889a8e22659d5f2cd33))
(br 162
(k 9 19 0x7b8b59662660ba8b941132c28d10b4bd2c88c8868ad2665ad1ad29234405d324d0a66cc86b45f8579a2b48c788d0c792e64b328b81845d2eab59415b422e3224c8cc8b33442cd6b2358d1991990f75dcc91423e8226c2ad650428c25cbf3445a433246c5d1775245f98f23651cc89692ac6d45cb5941046cb597e369a2b687d06789716e8b855816e4b97e469a2332b5b1a4889d8910910b9122b485b97e8b8b88d30d15a448ad69e846c614a32ac16b5a4ab2bc22433cb5a264f4d308d96b2ac2be438afa2669844d6b33d993b445c2cc448b21e62ac5a51712f5043dc57ad62d6cc8a0b421262e6b597e11669b0a1770c95a4c794745cc89c10c90976844686484b8cf63c46a2ecc8ad80a12cdcd08a33d996856b282b68332519752ac33c2e46292e284af0b595e6984b97e0c715e0fa26cbb2445c85794222834c55b0a2ea448b2175192518d59752ec5a44f86289735a56ce0b22578558c2a265d4d31751de5cc55c972fc6d3b42ee8b8c90b697634c578bfb322eeba9daa4857c59cafa2ecca7a3c85088907b3b423c5084f8b714244ad60fa2be5ad17117224b30558c911a8b81a646b62c888bad20c945c890d09752cc5d5694cc322d591b1a6488504b59a62fc5a4ab7046d0b488533c26c5a4c92245d4448309693326794228e0ab46d172e61a1224658d8a7a1996856d2d2b5966b8817e4888945c2b68b99219e224ed524cd18f2362e2332af8b9b1e2e6a3aea19959c5fafe1172aca0a5e07699626cc708f9da504b70a093632c504bf0ed45c9705592e1da5f9a2bb81671e46d266d096b28228245cd08990c2b888b9775240c74bcab06f2fcd10d0a663926356b0bf344a0b0a0d31431bd8f15f24c57cc78379a24b8c7ae61195cc558d317eb58b39333bd992cc5d4344a497e1a12458509317e1deb588b96e3b5990ed6443423425ad85322664ed0ed264d356c9d)
(k 9 15 0x2825cb621f44e80fad28bdb12e49422662e5ad0d6ae217146428eb899213e1b4d36c4890c49bd34250850a4617706d695b116b0c2458a1224bd08c8c91771cd48c2ddad6c469912a486c45c846848ced0f74cc910912e5ad0599336c4489123684484599e1128b82448d1161f4245a14f450ad64dd2306b9ee378612fc1646f6849d244ba8af48c16b3dd23225332f43422dc5dced177324890890c913a8b8ed48c33c1962ac6ba2e2fe2ae2745fc8b06d1671ad1b45cbf48c915258d08fae631c55c18ea19491e431ea196b2242bea4844ae664a2e16f0895acbaaae5cd4105088917e245a114332450c4eca117e18e59ad627676ab6069879504504c90638b5ae6a0942598ed64c2ac28c5b8bd1572fc2ac5fad635c5cc7d2445ac6984f8791a64691217545c5793d08b4ec2ac2f56b34224d410bd97e76942678b998b2f65d41732fd7f1da2be5e86848d1e4684a105d5172f4599129e8b58ef17e1425044597a9d89b634bf13e31a32d8d57d7f2440cf2fc9155cba8790ab93a7685fc2358918955cbaa2e4482ec599122454152523664674579bd13d45c284599173244f47b9bd0fa1922243bca194227648b32b58b71663325d4ab0b72bc6482dc625712ac56d234f4324508b9956a3a2e2c850833ca11723122349db322c864912769330f730e1a6ce8b5b7a112768699872ea15651c2ccc917f1632323254317e5c8a19228b8a38458bb224166448f21ee48a66d685c87785c88950d6b09f0ef6f47ba66e08da1221563e8cfa861422ac698bf4eca382fc559ee1ee50850aea2bd3307d044a322ac5fa66c3823457a662465f85c9561751ee99942091922558bf17531250a7a2fe61c32cf72ea2bd4745cbd5a4cd))))
(br 121
(br 144
(k 9 14 0x13319e2d463827c5d0a509f1752845d0b699e40b3658409e99e4592366c990578f214a448cf0b1aca4744e95326454cb689d23a409961932d263d1d18f54c1ac5992314a4f8a990208b4745d56d1634f4cf62cd70538974dca18a3af208b33c6584ca8611a48cef5ac2d227c7b14713e2bd2314511647c19f23c40b3633650a866796a16a11a919526984dc2dc59937234224d31561a65a8ba027c8d4cd230a92ac69817433c8134cb55841332e4598b716b2bd231562d48533418ebb8639d60ea13a4c88d25c13ab984e92e13d275472cc2ea4e84bc9d264a5025d671165d84b84e94e598da0b3674b099a0cf0cf0b725c8d11d2942aac6146678970e2468678538e22e84294a45828e59ac224c5293a14a1164cd1d1934f42da528b69264eaea5a8ba829cab3ac66c58d652ee4b8778b297725ca54dc18d6c45bd9d17b2fe5ccb1b5a5ac2ed9b23458cc58b78d8ac66653d1670d8afeb1a92b2877aee918c78c7a4651c51cb59de27a1de4c8bba3a176368469772749702ec972351f34cd1)
(br 162
(k 9 17 0x5aa5e08134ca71466288d96a14e44ace0f25c8384678d32346484596708b2048d8d32d57d02feb4b5a236205712d53d0cf18a2ac03c94eb397269834c8d1991024e9c233228cc9674204448e696a32246c19e5a9a6665ad0b8a3635a69845d7f2e6156b5b3246834cb50b515634c8d5f446c26d9915628269b3a668ba14e1920c959d7d059d993259d2342ce3e8b39da5484bce11ae34c628559a24e865829c6987933c46c4e8af25cb4ace13a2bc8d9465a85a45f4cf2d468a7a3881a267ada2da5188d8af16b1a20d325c688b319eceace468698549c23449d08d0579de64866541047c8133cb496a344d30eb2accd02bcc9156708599a233c324cd11b2d52f05a56b34d3d21415e658cf0be9ae33cb50b389735c332b399e51813a76996978166549462742a52f3442d467a7a076a620f24b83c99e5ad6709719e439a64c85a4a496a1a6548d69a21a62d45d18538a0a335c344d3199385ad2741f4325ad6343421a335e62d716c4b54f45b404f8f234c6796a2e868941266408998d12ac1b4408a9325ad3340eb35c7d0d30b5282708eb2742043c99e03d8652a4c928234c19e408a92d4cd5f41a68f8cb02a4d31b432c59cd32745a92e11207b2aca906691269859dad2e22ce5496a16a4bad23ac30a3ac1e57b2d4cf3b575)
(br 102
(br 186
(k 8 16 0x1aede9710cf28422e504a16642d4558a08ab4c4bb84f8a09330c53122a4b535d231410d72d4d30d32d6679021911d65485496a1524097b1b95245ed9914264866433250a62146284cf204664c913117d324349521560692854110245c0cf2845d193362be96a0b55f4c917d2a57112f1d668b8a0d228e4dc8114119e2ec5789995227c7902745d344ab0d12826981469189789b1462bc8950454844a2e1ae9999205a09f35d2316648c8116626c6392633c4f99e2cc81314b68ba16d204610812e4126599a21232045c8d11442046b9923124483d8409a65496ad6826d7709f34c5b8cb05a89b5a4658f61760a12e25d8cb29232eb993e1a677851c998f626c2accb2bd230cb3ac1422d51f33ced)
(k 9 14 0x1a102ccab1a63a9520cf34c8904915e50848cbb16622e3b48908912350448d17124224d10759a245c76952468988ed1961312ad7b17b48c816240836f5952ca04d9125b84087927c45c1dea0a46344b30eb1a25591a1314dc2ac7931409f48cbb08d1125b8cf0345234ec48d412cc3acab08d0b716644a62ce8b88a08eb2f655d8b0a09664186798a508ba19e2bc598ef325411121d62c82cd3b2865056b2921235048122e0bb48c234b71666890a1121230c44e88934450834d950a49333448d1231d6769312a41967688ba460af48d3305ba462acd10b30469520d323c24caf205232d4490b593307b2ae758919922ae59952133312918d319e40855cb308d48cd15843441b4ed1655859d0c91a61171ad4cc811175242cccc9a246859834db152448d990690b3234d16548563422e1dac494214245c850a12d461c3242dc8511a45c284ed08d14255b3209f3b433cb534c5c4429672bc5913322e2d41da5a8578b52da468769422ad8706496a284624ed58c2866789f14761c27c5d8ab15e768b89435acd31b42d45ac1ae4696ab0917055b0e998b19da15e664b09630b534c492a416a468cc823d7f19919c4591a9185c832c8d126548b512311f24cb734c23c458c4ac634cab34569))
(k 9 16 0x14918948c205770bb923205ad0d68ba1d68e9a21421722e8cb1ae07d2942280fe52ada2e8b7344648698758ba6893a4c8ba498871a63682e8fa3b434ca112f3244919317f48c2465dced25e6581f44e85991f1b593344174cf08734c81724294a480cb2244921c518659327684c87d5f450c5dc6b9023451d076835c69b12b8a460ba688b89d60990b3b5ec4ae21026899e9eb621b934428cd70d132cb88294d10d131c13a688b3a5e658769a6bb8bb85285ad93384c70d132465851d4135cb30bb99613d1dad8ae217f35c69a920ed32c708d76b5231712923443b54114651c3452f33c610224cb2e6a3833d9f59c998cfa6e1ae33c384368d327416632c6993a40859c9993748c32c22d4333c59d773b45dc758cf1a635d4704ea46beb5a0bb99633ced1a635d491e46b44cd7d0d33b44cd3129218a3844ccd11921a29b83ea625185a91d07d143474e109ba4631c759da06d13a558a516a34cd11530fa1de3d9924381da709921d631c324b316a688344ab0eb2d4cb4bca90468ed3244dc99975064aea369a20da2623448d0a39435d4ed34c04ed9d234a7266b38b39da3c8998584d71c226e4ccd12348e8ed28c2fe6b93326e0d123aba828e6594326eba9da438c491d08f23a0a9474d74ec3446253b5b4768698ba9da9bace35a14716b174768da698578448af32c68cb58679890cf15e3b4c591259db10ed5d4d308935d710b9885afe18f5cccf58c14e28eb091a8d8b28b2ade698ab8d3624625753453d2d569))))
(br 141
(br 118
(k 9 14 0x28e89989071b1231d3d09714322466ca3ad22d69e8558a33444f52311328648cc914719271aea5482ce3c9a62e26148d09f19659c6b53d03d8ba33e4398ec48a3852a5e28e225435dc29c63aa617a9e8c2a5e658c502f4cb51cc90cb33609f61422432d5b21d4716b4f413e9ea4669aea1532eeba8d3634b51b124619d3bc65a62153027c9154cd34c423c634ef13d32d236640b54f4a38f62ee1432b65a98e2ee658a98bba8e699121de05796aa399691aea6682be31c51cb59772be6996a1992344bc5196a648989773340d3614518f20ab34c8116930a5a98a05dc97b0a5c4b532c27c315671852ce548bb96a1529e9a638b621a606d38c658439a6bb8659852d412e2d654c7b3241ec25c6593e16a5b9a6ad85a8c91962d654cbb9a6b48614b5192334688648c296a6382bd770cd2dc2a45dccd27c644ccaa669912ba832c4789f12e05925cb72d45c86997609711e27cd33144bc2d4d338c2ee14e38ca925c1e53132434cd126545)
(br 100
(k 8 13 0x27651c28e8e8bd35c2fc8511d0e32f57508997529cd31753442f48e8a4aeacc82765e86b9ad584f72ce44cc68be8a38599a68e84bce317750cbd1a21472d654cf711d28cd75d4b51b108ba922ae28d3b0a733a28d2314333aadb321ae1475ac7b0b70579360ba4f9ae38cb50a1152224a35d4276c685958d48d610c725e2625f81769dad6778ba9a64299a5fcb895f0a95dc152be9ae15222669ad61322ce6b96a4684bca90d703cace4bca90d72d57d1f40b36b4b56342eec88b88be9ad2d4ce85dcad9468b8ba0b56b46b45d03e8b58f654afaba8b88b5b32428c697d5e4cd067485234d15141ae4ecf72ce44c978e30368e21669d9a2ce8718712d41c58d0ef1962fc991770f71c63bd43262ba8899a65e86985396a37a5d45d46b96a3e82646997ac6afa0d73dc35d471462d25f975071aee9785197750d1d027c7196a3d88901748935ca316b22e2d485334f1)
(k 9 16 0x2e235cb50b534c6884f45f9a216a6b8d33c434c2fcd75a4189146634f1046b5e67c3356f2d41022e9230b53353d05d55b52456d3d1bf2b60fe59ace514bf35c2d214a9785f9ae31caf96a718a295b25e11a2bead93d2fc3d89e94a0914f432ca908d33454c6b93d2d462a6231a1752fcb289f2de9e94748ce545c0da698584d709ea8e2fa51c6ba462ce2ce728e34ec97b465a85f8578cc94e77898aea01bd674ec5d4c69694f4b0a46346a39ae2ea628c7027d3d39478862cc695b2fc2fd690af59c59c5faea44c59cb32d4d35ac2cc978b507892e5189d97e48c51ccd0bf5a4d10378811312fd8d0a91891674bcbb95f19b51cb55d42fd690ba8b298913e2e96a15217556cb3a7a5f80a11ec2a49f5d4b508f2fccd35c2dc23c4d8a738c5f9e23365ac2fa4fab6594c48ce8b28658cc97ec4a7a17e6685faea98811e5f8b74c41562953112e659774bca1848c4f99635d47395172f435c18d2d2688b52cc35c2d2214f1344a52fc59d4906249d6346256d0d1869ab65aafaba8af8b72ee27ccd06b97a16b664c699a19a5a84eaea988634e50b517a71a5e1690bf35c6985b975344a90ba97a48c4f82f58d34c5599a05997ac48b58b71892945785f86b94ad785e8d75fd690b72b64bda32942942f468ca52a57d05face6b96b0bd1aeb88d10bf35e59cd35d4b50ab98d34c66817e559661665a4b7344f1032ca529c2d4d717f2ac5b86b93e72a7a04499a6b8e30d72fc5e4ab0cd2d62d4d35150b)))
(br 151
(br 114
(k 9 15 0x2442fca916a09117429c6591a668c54c462ca192e15638c5f45b82e6c6b0a10a30ac6956528528a2956bb85b82dd4531ac288b8c697d2d57725ccb42c2ac5d4bf0ab2ea0bf634635890b52d6baa622624b84b89131a316abaee65814a5a9770b9b0a4b9963ad0b18a5e8274cb17a03f8ba51499b1e539470a729459d6b32c779562d45b9c208d0854f4a50a70a75f40babe8850a71229e94a11a27a5293211a0b1ac29e9226883c885085244cd0810852d61228b94a2658d2ac23c5d42dcbe947264cb2f417a08f1965e9325b820ccd2ac1326595e2ee2dc2f48f10a08f2f58d29429416c3697a539e22d63120fe244a50912142948d1453142dc244cb2f517085173244d12fc0bad882dd7507111a2ead89876bcab8babe8ab86c5754f5891640715cdb11b10e246aee3121732357d2641575cd7d5845d4dc97d2e20cb0b23885bda32e20b2c28598a3996bb9321472245f468c590cb1062cd77265756c46c4ba878aee1644489e9ad245890b1b5a19f2ae4cafa132baac25e819652912384684e48bd06594a0bd1026594317e5b97d6c4710910550b22d6988478cb244bd1c91b4468244bd22432c50c5ad1323c7162424c204cb1432dc2f56b5845f4294b59ad2fa9e88d2658d2d4cf)
(br 144
(k 7 13 0x97344658eb0639d61d6719772f41568e83bc5f916b687894e14e0b31745395611a2445088922ccd0711325285ac8522e29c2bc5f9325c855877850ca53c428cbf4742ad6d34408b50c65a3a2c230e5b458cab1742c62dca3a3a55c99051ac22248d38c28cb08468789024299a5a8c3822d9b18e634bb906a18e30b5b1a51ccb3c41163ac65a864b8bf2f4cf)
(br 120
(k 9 15 0x9b31c5fa3a17e5e816e65aee0cd5dcc722417a17a8594a16e8eb0a1562ee31c65985474973441962dc5d4ab94730e2e6518b70b532c4c97a9881753105ea62ba86353123a428988ba97a4c99213228c42cc70c72f442cb70c92fca538c32c1de38c658b58a92dc5fa3a0fac684d8bf334c906497e09926cb70b51a22a64593314727427c5bad66597a18e2be61c4c56b2de5f84ccbf5fd0b3ac11e1462d4de9025e88e9421122d45085b99d0a558cbd2fa17a668668488810a15acbd14ac6822cbd11217e528a10fe6346397a23a31c2f58d2d42f4cd23c2aca35d43508eaea1923e8488b19025e99617e32c4785a9922945081f468c8b28c31c8f3342d411ea1a2e3464598a13d2dc22c9e94668822cbf2ea32c23d170cb5dcbd1742fc22c5385face5e82d5af50c0bd59d6b3161165d42f4628b516417ac59735dcbf0cbaeea18ef28c17a8b858cb796b50c25c409892fa5f82d48b59da318e4785e88e86c51d164b518a658e216a18759c8b9892f25e85f4c90eb1461b432c912f422e5acbd63423a458af2d45916b31a1162e6c48c4ac65c4af8baad651cbd2fa14a2d416a6596e3246f57d17351d1d68c32c6885e8a71de2fc2f4cb25c3c861cbd28c32c5e95e0a11962fcbd2d57726406518a2d45097e17e0a138c664bf08f625171743bc40b2a2e25399a0d15ccc39752e22ea5aa7a2945c4648388c90a36648b122332528a10bf16a3bc6593229d1d214cf)
(br 162
(k 8 14 0x79234b5172264cc99e758504458baa9219ab88b58be87d5d4a91752e22a5ab1cb08d25d993acc905cccd16e8582e9752fa2147913210a5cc8b15e5a84c85aaea28e429726783ac5186796a4584c5ab2a41f46688d6644c4f70214cd0da0fa2d4a96b417428c3aca91b56d0a95f575324e303249719e638cb1e4b508b2fc54b62d58af089152335990c596a5acbb82d48905dd492d4cf32c2dc5a8bf3ac0872d4cb07933d855d43ac62812e2dd852d4bb9960b532c7597e15e1025d4458af2d44899e4c9da09d32cd10a90429923459d27a11a5a81ecb512e7686885d4c72d432cab274e1)
(k 9 18 0x5e9c63447681963ead6196998779a23ac45c709c6558718bb8cb25c1c28e8718da5985f84d8bf27c6f4b703e96e17e7685f93ee98a3b2213e2dccb3ac9899217a0f25384baee1851771e4cb2d60c29962c91635a35ea4b1a678316bb8cf32caf14712e634bb8cf1525b83c8a483cb0a316bb9965f8614cb31c14e5e8d891d31a1e4cf0a18a72ac478bf9431ec5acb331ce10d119630e2a66599e2cc1265b8c70bd17d1e4cf44c1967690b16e5fc9897e75807b31c539ab316bb8b32626485b93118e5e85b9d623a634079164a31126342e665cb394668cc68c690a45b362a62ae418b3b0e10ab985f4311122fa3c87d2ad8b05086230a3c9d667810208566d7322ccf2fc1e44c88917a634528a32043e84090a2e46c4890612643c8184ed0f2c299e31a1060b67695f156448b194308362ccf5dc324224cf3ac2e69e8bd4c4cb08114a326a486b56331e55caf97a6345b45eae60c92f57d0cd9892fa63cbd0bf0bd2e6639525c53d42ce32d41c5214c90851570518bac390210ab98ef1a1112c482e9da6782ac5099ec98b98c4ac62162f451b0e3bc58ced4c41c62fd0b1da30e67c428ef324c49d62ee4c416a408648eb1ded683bdb11d6102524cf3324690a16e16a2ee2497a2ca17a214b508d10a5599e35616e3ad872c62fced62433c7785b8ab16a30e649d6b0b1a17704095611223cb51429897a17e2ac21422c858ba2165e96a6785585598b28c2149b08142c3d9923bc2d42d4bd10b2ac5b85a8d69992142dca9324eb02dc8932419e4f97e16e2242243087933cb50eb32ced5d4cd)))))
(br 101
(br 161
(k 9 18 0x579bf5a4778a28e52d24846693e15613e6481f4ab3842aced5dc4844f8528872267085149f3242aced54c32417a778af21c324ab0c927c3267296927a70821c4f8ab5d4ed51c1eebb83dcaf6bc13ea9b3e192b78bbb1e1135dced19f03c4d108f2d4871412f2cf8ed5d4668768971a6898f751c2d2a397717709f5a4ad9211eecf98f0f75bd6b2dc0c26896d1023b45e9461e49e8f731a28e1cacd8448e52ac3b472b1a8996a5a42d466ced5140d12645e8ab5d42f4628d128c2153d00ba51a3a10e5e93d5d4244f72d4f119b153264558789472a6688a38d1b3634622c578c7ac68e88d0852c2a996a9087885596a1562a65aa425cd6b33c0f75dc5dd7315625caf1af56c324558970c956c9f0b50bb92e8993d05a9224f45585aa26c685aaae08f08f20c184992d4394ab0b517a28c9710a1463caea15616ad185ab1a25c4287baeea285ec429612d52133c15235c768cd1564f82d59b15625c146648ed1564fafe1753b4af08b1ee17a2e652aea35e578970b52accf5a517)
(br 171
(k 9 15 0xc94cc325411413845141e22a57547417a2a57516944ce10a52fd6b1450bf334ed0cd28a1a23b53d05dcb544c66a821730e5294baa9238c9728abb9312fc0cd6254112e4c49eb1e189166698a29210599a69e93e242b78b7abe1da2b67596f2fc98ad65b8b485ea4221c2d2899c216b44cb497512147444cb727c34c2ea438b72d25a9da05e9522d269a2664a8e1c21c2cc8bf13a19b2be5e85b97e232708af85e93e2ee5f992ba811e57cb50f225d75052aea5f8a28ba98d2d49d3b42fc17e2d4b713e98827a5fa62634a51670ba91e5a95b066c9b16b635312fcbd17528abb9ca8b83c8850910c9214a30852fc345211751a20a35d4bd18a788908504590594741ed8d10a282b09770ed1e5752d427a5a85a89e92e78ac627a2f4b38684c6a7a5a8234d10811225e96b0b5a7a5dc4298d294bf394cf013e9997d394a498d2fc2fc266d8afa674b48852c2266c6ace07b2ee0d32fc67a821a3504a48d89711b1525892ee7696a2fa08f27c2f4cf17317a5b8a4b1a4385b97e7285e952ba85f8538ba95f2fc871991755245d57727c1b162549634234b71691614cc4ccbbaea3325c4ba97d175674b0a825e99a17a34d2148c2b610a67833c873945bc67a8a2665158d2d2b38b59410a499e504919462fa28d330beade1ca514cf0395af5047897a35eaf90eba8395332ea0d3246a096e668c782d24b91e57cb50ba8851ca5a99e31e16e2d45acbd33cf11932d257cd34f50b)
(br 181
(k 9 17 0x2f67882feb98ab3dc67cd35a433ce50d897a15eb485e96a4843acf144c5a4cd05e9ca19328d91072a2e42c664ed18b312c699a19a17e78ace988679532b65a9970af96ab983ad1d3c42d42f5b9324242dc9a61c233c6490a0bd2d43c4832be2ac484899a65ccc71975dd475d41753acbd0b797548ced10b0bd2dc648639ae0af48ced0b794738eb89d62e26786f5b16143acd12d46f4be8f70eb17b2f5752ce216669ca0c90b30c93ad754745bcb397542c2ea5e99e78a821ca09f16d214f107d634345753242e61526493e23c7787b92119a59d5f0e514a13e7597e2d21672fce50e517517e2199a0e52fc9082499ac6890ac29197a011a9197e2ea4f9ca5846397a558579751672ac2ad130a315644ca9175226b49c215e05fb0a31cb533230a4eaea16ab49da9988b869a161da39216e33c76b625a8224810d89123ac0cf6247b216c696a5e8699a215634c4748596a17d17ac6a4617a75952ba85a8d30b524434c224cd0b9215710bf16a2ac2d4d334434c2dd0b08d2465d4e10e12ac13e3bd752c62fc18e584b534cbd2a5690d3027d7548c48cc696934cbd0ef33d210d18ab48c2f4d30cf2fc5bc55863cd18ab48d8d0bd10b13ec69a618d2f459ccf2fc2ac264d317e0ab17ec694a595a524433c1165e97e7589886795664d7b0cf2ca19e0b099e5eb1218f2950b634b539433c1d627c67aea5a46398d2f410a634cf0d097d2d26558d5cd0b3c53d0bf02a51317e4682eada6485a8428b55d40864684690ace8cda7a11ac68629411412d57d07291abb99e1564f4b39c22fa17533c870e128c17d33cb54f4262b799a2fd0b02459915e34db119a19aba89d0a09b161433d712d42fc2d469b46634689323625d5773b545)
(br 186
(br 153
(k 8 14 0x11d2ace11da087474b509f3242ac1565a97a0bd2d4ed0ab13e64abe12e2d22d24c4598972f43b461541294b511d17327caf9922ce27cbf0bd09d3b466827d31394ab45c21c20c76821cbd57cb50873243249f1af1af294b39560ab13e528c92fd5303d8a927454c2d44b854ce52fc274ef21c458a320c7284199a17e106668652a462c9727c274908cd16a3d97a1c22d44e8cd2ac17e5e992047b122bc5f96a1d50bf15ed690210215e44a92669da9185182a4e11e417a728a91461ca4e9560919564f99a15f3849708113210e23c6b94a5a8519922fd0b)
(br 160
(k 9 18 0x1d610b2cc28d232045c8699120e20cf5ec810c717730a2049197a2ee13a75840a6217a4496e0815dced13115e648924c50b30a17e5e9a69197719e05948cbb9da1772045dccf29218f48c5f8b7aee2ee3dccf2f5631730cbae6c78beade2e6bda8e27a2ee769710cf6b42f58557db12d41164c4bd112112768d166417e5e8449da0bb902224698d72dc35c918d30d32fcbd1230bd5dcc9052aee15e919da1c63b4cf0ed13ac296a308768a48cf1b11476b4ed033cab17721ced614b51e431c23a5a8eb2dc528cf11d324688e12142043e8858e12742d45c9da34442c7699aa281c4b50b707b2fa0fe439c24e82ac0c233c992d4872f6092758249230e25f97a0cf216bd8c9826d233424c47f2f442c5e96a3ad3d10b17a669ca17a2be7586485e8b990ea3859859d77324ab08517a4f8274eb1a217e3acb52dd1d0d78b3b1e5bd310c911e5bcaf966858408518e217a6485e864a3a4c822438899474b502be58cb3b32649474748533cf1)
(k 9 17 0x2da0e145d7d05f9171a28593a33422433c2b6578cf15b45c7b2d4ed16d1a21b33449d04e9528b8b78438992bc5b84397e15e1e4cf3b448c8b89f15666aee1a222e5e4b506794a2f29185296a3247d070a2e4e8478cf17e634c49da05b9127699aa9a9235a112a982e85b88145d0b03c96a16d2fa5a9022e4cf1172645dce10d0b462161c68b8fa648d106798f5b42dccd5e431459ca98c699e57c2044c8b39121ed772d41ec4499a0d222e3d89f0eb112a993a76a8a07696a918b08ed33c3b485ae21da21616a91acec482f4768728d32dc2f47699e5ab1e17a156294678d1891b62216d09612f4b557c15b474678ab57cc78c4834c55acec7868da157c1525595f16a52a166882d416e5a8bd4c42d46257b0584bd2d57333c17a9896925d6705286397aaf8cf0cf16e1ca5e85a9da5fab6033d896fc2a58f59cbf8c7ae65bc6255f48c33e6258b2fe5ec33d731da5bcab45d3d0438a497731289833d491e4b50b511234c5599a05a912295710c718a2958517ab48769851da89891a421da4eb3630a3b5533121af326a9b7a16a2a47685a99e17a2a4b497b325ad0b48cf66c66cbd24656cbdada0f72f44e8c29e214a1726784c8872f5210f72a51d19abc81125cced2d42d57d05a9121a43c8813343b42049096a2a51d06b4cda263369186f5215ecadaf20893b4cd2f5b10558871e219e90a3a334d10c797a5a4668b987299e2d276825c7291e31c4f97a558c90bd19f1855bd530bd9235fc56c264ed2bc62448cad97aaf8ad89eae6678f619e54cad887474b545d47)))
(k 6 11 0xd142c6155f10b2cc75a826346f459d7d1634f422e5eb1a679ca24621672a6619e57c8b8a9a669080d32c6c79a245d3d2ee54d690de97a1922d42e68e8cf48434cbd1eeb482ac9997a728de96933547)))))
(br 91
(br 161
(k 9 18 0xd111217a474e11a65488e8c916b33cf10cf06899e23ce11d634cb50e10d356c7593a524cf204708ed1493ac5e8678af38c33c4b9a25a87185a9ae0a5474d118a1d65e88c99e19e4b9e21c635ca906b9c24e94639416a2aced02f56b22445d5b14706f45cb335c232449a60811728f8890911121465a9ae2f62344887897514134c89117594b30811651ca4888911a1165a8559a64799e1122ea4f8b53accd0789693443c44899e33417a788789a222e5ac2bccf31c66861d5b35c33ceb1ad097624b2ad25a8344f134c2ca4895b3953d0b502257533ccd05a8cf30e6689714718733cc93ac2a46796938433c4b85ad5b51c2b68f86699ebb9a6898bb85a9a60bd3c42f4d35a4668688e307b5dc4ecbb8b525c5ac4f87b2ccc905d93b1ca344830972765ac67c4b9764785bcc391e458b5966679ee0a11663144c9e219e668679c622e6b825d1d11a2ac5dc5588d33cd104183d8bbafa5088f33c628c719a28e54cc398f2ee718528a9ab618756ccf35cb50b30b533cbb89734d21)
(br 176
(k 8 18 0x688504d71a2408758bba4654c1023ac496b46b4992f43accd50419275a8e1d651d1d11d4f4b513d0eb1a26690a16a3842ae919ae3ac9d10b28e48c1ae2fcc93ac4753d2a44f42469b96a2161669d8c486ba76918b58bfa7675891a6e0d3246859a266b1a04ed8d058c914edad2d423e2466b99aa381ec4896a9e97a21631207d33d532d412e9d94706996a9e91a6885a8cfad62d6c4834c7bad619a75a8e1a612e34cbf0d717eb18f74ec32a5a8d130e9b952b4859863cd34f42faa0829d8b2d62ac5acc397b42d3d33c21c2cc678972f5750b33dc091312a08c4a7651cb311926e7599a18d04897aa0862d654f4cf1d65f9ca17613d2d4e316b2462d6a39a60e32ac5f9d64dd21)
(br 186
(k 8 13 0x2b662d772be4e8cd17a344bb82fca93b46918948c2927681ae5a88f9daad8eb0cf5ed891ec16a9e95f23e19e5f9775ac5243e8b597d33448cbd05aa2628ce10e545c192758d312e2d6b485faee7693e0e345c33cbb18b5dc6bcaf98f0bf5dd7b064af63945e8d9ae675898868d1f2ce392b98668852fccf1d61a32fd775ac5f45f4e50bd2fa66a46a08bd96b2e6316316668cc86657d31266866b42b9a822ee5f5490cd4dc2f662d4131e3125f4c796a1a66896b4f50b0ada425ec5cc5cca35043ac5a97e19e19e5a8d317e17a2a4d70f10cf2d4d14f51d)
(k 9 18 0x1da48ca4b1a102334d70cd51456d211c21ae08d215450be96918d6c47110a264b50d727410a4c4a3ad2669216f435c5f86797ec48465892246248d0eb2924f57312317e98851902668548325733342a49716b2fd450cd19e4f45f8e32143ac19eb38cd42c4f55b1414ec11266ad678809b10264875a322e9233343ac6690a1ae334a912e1ae2461222e8813344289d89d93ea297e458b58e348442c2f5411412466b8ed18e3849d6644ec8589d9e22d442d45025d9f1992ce67a7628ab597e2161da5fb220be98d2f4f10a91a2b48bf4f428ead97744c1127685399e0ed224408599221a253833d992d2c48ba31a19e5dd4114e344224ed67459c6490a11f6744298917359d0b334226b59731230a3ad667ab6909a627a274525210e31e25a889921067ad69e90a1e20bd3c4548bf4f43c51305a96b4f5216c43429897308d173654853345a489863c9d8caa46b3854b2266b12b185ac7593b1364689d8be98b312a097a17e3122fcca9bd34233e33e5f97323e276c4b62be84688589daca4385fb12c68634c4a765159d59c23419ebe8bf31a43b2208b9956348511767c4ecbeace11a05057d5cc98898b125945d17d3125e92217a5488109b91a102de90ad8851429cbd2fa51d6b1b16548bb3a668688971895ac8b82e86b8de09910e85b1a26cb515b16533cbf4f4e5))))
(k 9 19 0xb535c5d4d30af0bd394c68488b89e219b6c5750e51e4c696a2ea5c455a8a6782d4f108e96a3b42cc778cf3240f12d4cf2f419e789a219e7185e84f8cf2d4d35d4870c90b30af0c927d471772acd30be9a616aa282faa2a923c9991221772cc478ab0b50b51564693d17c2cc314d315611a3625e96a0f211a2f5b10c597a48855b3247afa7299e8982b68b9ae3ac27cd30369a6174448be95618f2ac63cb515b3261d156d87156a38c78c98e32ad7b19316a2fa5585e8b528411a5c8a138d7725c0f617a458ab3c416b2f49f0bd2f2508af16b08922cb934c34cbb14735a5dcb197b2d65242ee47c6b9a311ad8afa17a68c35e68db15f4bbb4211621ce5ae235a33e5dd1d2fabc96acd99e9082bc8b9a233411d5fc4faea31c7b8ba8c3aa62d28b9ae0d745c11222cd727ccd0ba8ada2e6b8ab2bcc90cd1c60ab5d4c73b40a954c55aea1122cc4b8ab51438c22eba98d2c26b96a708514f730e0af48466c4bb0e1ae7b96a242344234c917acc84859917ac685b47904594a688e10b52845b4c50d111a648ed1212f569076992314315210a99da1b361ca98d0ae68e98747463d7363cbb9cb5f4b58ed5043266858f1ec5cd570b5b0e18d6d1410a08fa7196d2ac204204ed142344156448811212842ac8f38c68cd766c3ac23c3e9c65e8be8c79ae102484a11c64b96aba82048b0fa5ec0de7b922045902ba85590a17427622c8f1c4b507b82e9165e82e90a22e0de4585ecbd0975c4b5156ba80ba5eaeac494212e16a2bd3d04851d17a5aaea4c81531f5870478decd91608f22cab2766885dd750459a28e8bd97a64822d751170378ba4597a0bd2ee3eafa0ba4298a7882f4a117332416a504a11693326489d902485870830811de0dec4b0e2ea30e5d56b5cc06f6645d0815d4ab2c2338448418b5a3e11e1425a8911bc1bc8f9562e8508691022346490a192b0916142224429612bccd33ca3))))))))
(br 162
(br 140
(br 181
(k 9 16 0x3e4e115a1a6b487c8ad2d2e282ce798bb9c22ebba0d7614c1b0a3dce118533c548628cf1962fce50f930a0cf615676642fd692341b93ae568bf66439459c34cad665931d63e42b454ad2b28698bf30611b6149f8ad02cc85615990ef3024e96559c173614392a09f22ced093aba9aa2e635c1f2bcaae2be274d50b717e578d70b33bc5f8f1354234c90d534c714254d50d5234cf0e299e09d254d52b5671750991aac0835c7d1aacc867876599199705772b56563439a2e8eeb3a0598bf0916c4f91743e46490ae284fcadb8a5685b846c6b85b8ad34c75b326485b99e2367caea1a6196c59430dcab67c82fd7b59c33accae66a8588cf17533a7c8bf8bfb3a33a17ead9736645ccd31995d4d55a4cd0b39ae302684ba8758ee8eb5d4bc85d4eb5959932435cf308112a17532462ca19792c4254cd2cecc8ad9750ba9c52b567394cf0f30ef0b95d4cf614112cc8b3b0225468c57ccd9125cd7502fdc12547942fecf983734b999d664675755a42e6ba8d70559deb382651b2fd85354fd069ab61967082e6648f33bcb78ab0549926983bcc92fc2c55f2cc32cba9cb17f2beb99d615a3f43cc245431433342ced59753f49508d07b9221226995a16259cfd0fd08d254cd664234628fd11326450467cb99432b659d772b4e533c0cf59cf319619e7eb0a17e35cb385ccb39ae2ce679e62e6668b38f334c5cc35c394b767c668d350c19a5f8b38cd34d1b3e57d1750b73342147e96219a568798d305aaea67b0a16239a56cbb869a7e448e6b4230639a7246baea236b3b0a01acb99422c4cd0cd2ec56b32228724c0b161deb38da6a83ccd70b3b323345686d0fd19a5d5a1324a905c844975334d305984591b2fc9d05991223c11ecf97e669aa0cc8598f2668a106b2fcd51522c4d73e56d)
(br 139
(k 9 17 0x5a8d70b715b3849d0ad9ca568c7aca0e12757d0b7334146cf8cd2844e983336b68d7ab62ce33e558718d7196afb1e3065ecc595b25c27e6699217e63cad0cb15362c568c998b59c62c970bf2da12a56ab65b8af87196d1962da5f92e31e4e864b3e192568b295f0bf0c1ada428b393a4b96e30a19ab4a8ebf9aa15b39465856ccb384316394cb0ad59c2dcbe87295aad99e08b63417e7cada0bf0cd2dcf92b6525750ba90a0d0aeacf99a25c6844288d19f31e66ada16d524ad05985d9f25f95b27599355571571490599962dc5246592ec589f855caf97e4bafe6a8588638bb15e3245b89719616e5f9473555b15b14e15b25c5d45195733cbf192b38a98bf2ca2fe62d5f067b3eb39ae14e35c6582ae4899e5f9ca7e8d08c9067af6b38c08cc8d6b42baab65a41ae334f92ee051b36ba84b8ad156b38b3aee6781065689719a67865afead86b8e15a57d0ad09fb1664cd78cd83259b156c599eba835eba99ebd8d7aee1af1266799f16e19e354ad5a42747eb02a986799b0d705d8de25c604bc99b2accf59c33d7763c3f45e4cf3321aac687e9260de19e19eccb1e31c6a95a0f10bb95a728b933c122569c2be8c686a8e52b433cb497f2345fcb39565bacaa18448588b362c1aaab9651755a5430b309705992e579aab38a996735cf3)
(k 9 17 0x1752da1322b429c598d73cc8dace2ce334b683ae6855b1e65a5ad1ad0f96856d5d57701a679b1aab819aadaea6344fd672d25b51b60c336b39692da15aaba762ae5a5470b72da19e55d7557c1227e81f4c8afa51c953f4b119619a2865686ba3632c664fd3243ac60cb119e04a99e498ad1d6a98548ad594b70ce93a1a632ca995a5d4e111b0708b1174b705b8b1174ba99a7c83e8b10b11ae33c629fa0f93845893a2d2569e602e9f2324cd05d5b43942e95a03c9ca2a5bd1925d5652d40cd59cb70cd4ec5dc9d99251c5d4ceaa632c46cad05ecad2766782765699e588204b999e5b8598bd99e64842846db10b7674be8ba5d4f955c28e5dccf2ca7e8ba8b39fa02e9f27093a12e33cad3cca70c9037aa1aca55ce5192568568759922c45b9fa1522b6678ab9a12b62c43257759cc2afa15735c6786baa659c33cd309d614f3038c91152be9f24caf20b733459c2dce11921ca334cf0e52657d1790cf5f4384678b9afacc8678678deacebe9ca568b386697d5cc2ca2e6be99e568b68c29c22fa67996ba80790afb624499a1b915f6856d0f0b3ab393a7c874d6708902dd733e49d15aceb3216e3726856d6157535405ccb1664c5afaab86a8ad1852e66b5532faba8bcaca19e274ba85c86145c93a698cf09335464b3a2ee5f4664c997533cad59c0b75d4588d6992a98ba8d519e15ac9aceb69e60af86baa6cc965059b5ab69793241ae598f359c2cc5f8b39462e617516e7299359cad09112a2ae4699a16707d5d48117d254b133c12aba82dd751931d71a168d75665672da6a9faa085f4e11562b615a64aa61672be49864aee2be1672ad6963c334b698130aa385fc0f666992af835d5f2b6498658614cb2ad8f15b1de35c4f8ab17ea9aea6a854d750638de324558970af1ae6aace798778668a335c1732fe4b8b9966af9aa192b386493b15e2fd5b0d73ccfd17d079ace56d7750d33)))
(br 160
(br 143
(k 9 14 0x8d33c5f433d753345f49d0c90c90cd42cd31c23459d17b3b42f25f4b8992394768699c216759459d7d1992faba99e568b396503cb0a2ce56818ec29da6449d0a38b76143265dcc7ace2a657d852759d0b392a668789d1322b6aea6a8b28cd99e2dcd30d3384688699aab38678a309534d5317316734c5e4b6aa60d32b5653340791a6c296a07934c3b5531aa4e85eced0810e1254d31aa56862c67acebe85c8b15b459c3226655313159cb496d34c54cab335750c90698c95ccb6aa65a412a5c8234af15a2d20da0dab492a6999234212a649aa11a3426a85957307966cc92f667828c9113a68ace13f5a45cd672ca2d2578b981b4ad15eb38ba856ad227d5334c59cab3359d1670ce91a33419a64afa2b59906a92e5f49d0ad16a3543b4d119aba8ba85684a99eb385e5311995d4bb99a69aae798568ed1692eaa39652da0f75b45b57557c2b42b4b709d04b93a699e62da6a8798b73b430a316569c213a688b69aa2d22ea5a4d13b4ab0d10b55b45ec31e5bb1666cad0b6b160b562c55b360b55d57b3b4cf59d39)
(br 137
(k 8 14 0x34c3e4d516b2fa678354cf0cf3ac354f91752fa6799633a6a867a5e55daf1f40d33e42b466b321aa76aea6443b5710f95f4a11530a9aea7c833d753ac33ab5aca2a6332b5ad25f58b035ea996919eba9960ccaea76ad64e40ccad6699f217d3241e4215993b4eb55d79076aa61f233c33c6a8b5abec58a9af2b9b0a027cc95d5530ceaea2ea59abe15a15aba99e2ea674b48c58508af93aba84e85fad6ce9f215f5acb306457519eafb266a80b533d75175334648cb1932bd5f059abe33cd54bc31e678c1a8e9cada0b732c1852b4d50d534cb30648ab16e0b757ced32c3666859d3262dcd55a40ab2da6a8b731c3542ec5cd5f2dcd33e415a2d40f62b59b214ed1560b50c916a102344af214ed32c1a631ed695a9c8c585592615a5b84bca10ad2aced069ada5d45d59d0ab0c28de6995a2ca615735acd533d67)
(k 9 16 0xcd62c15aab8fd5e45ec2fdab5cc5957716505f8e355ccd1fa6b4b997d5d466cb29973165cd710cb2aeb78c58f30c9ae27eaa619f2cac58cc9755cd6b08914217e588b99e62b45ac5c4cd32c32c7eaeab48c796d0b767c66c4e92e384558bf2745a85899a12e2fc2fccd2dc6499619abe832cd50cf1aa718648b72fcad0359aa0bf66ce30e50cd38c6a95606b17ebd85f85f57762cab0c92facd99e2f625c5ecc90d52ac1564b8d099e5dd8b0811924c45184091225d9b32d2f0cf17632c2b4bf05eda15d4cd2faab85f4c905993a6885999a0c92bcd519b35cf304b8e532c2e2659aa19264cd706a92e5f8204be8c95ec2fc324cb66c394162559e21566485682acc929c9706b9925fb16679fa1a657c3245a99e16d33c2b4b74fc34cbf18533a16abe840867ae2394c295a35a274569855b42dc4fc8116266aea031d652b4cf1b12ea35e569a15f42ea678f906699e69b3aab85b8b59c232466827e5694e14e658648a30569926697e1922b4b738c5b45d4ad1313346749d31c2c4334639922dc708ba99d0c95f4589e217d2c4669ca67a5e2d22d25a93f0b75bc0b32d56f35c2debe847b3a2b4e117d19d2da15abe9a66785d4d7334f30b31462fc5c446962112668bd92a01e58f31c5f4cf2c417e5583799e6684a96e71813a598c9156638274c729c31cbb05cc9763cbe8599926786499670819e2ccc91764b8a10a1334324bf35c0e32c4cf0b12ac25ccb394fd42d67)))
(br 120
(br 139
(k 9 14 0x668ad2fa16e2ce679ca2ea2cc2ae5f8971752cc1165fafe19eb5ace2ae2dd490bf856abeba85b9362bc6bccf1472d66b8bf96d2ae5acbf56cd511313f38c3344bace05d45face648b738c1927199a988b28e30e352462ccd85f4558beb363e825c8b156468cd29c1ca5d4cd2fd6733d2f0d50ceb1654cad96e5ac2ee54daf2da64856cd719225d7d1692ac1566696d02e9751672ae4c96a11a6482ca41a5e6285188f3357d33c5d4ad8ab051992192639c62bc2ce5b4ab0ab5ac5185f41564299ab396d22c12e458b29672da559c616d197234a311e11a4c906678518c916233e6a9aecda8612e524ad866c578c985897e2fccd94ec59160ba94ec586b2ac62c558c59625ec8f16b1c362cb359c2fad78bf0bf2c55b0af16218aba862840962478b38b495659a8667825c4d8cf17ead8af0af16917d33667aeaa198e14322c33d670cd2ce2fcafad626c1025940de4099e668c90c92a42542554714615f51cb73555b35cfd)
(k 9 16 0x2d62dcd31750b31a2b58bc96d5a4cb0d310e16954cb596e2a65593b50c1f45e47917d22d2f0bf1d62a4fd0579562dc27e2cc8d2ea5a59d0b715f11a59a7a11ab68578d30ce9963bd75302908d156c2d25b8ad9a64481de2fd9d56cb6967614bb93f0af2ce5798e35d7557c558af97e15ee18b9b722e6d29690b991617eaf9a659ad60bf5a4ada666a82b659cb75d459c9f85dccb3952f11f1755cc3355b17e31d2f12f3345b89793f32c9c9571c52caba9c60334b759ccb3943342655715b4e4d35e4324728638bf1caad8d313d19a394cb0bf59c2beb98cb17317356cbf3556b05ccb48cb355674cd0b1750ba9329e89e92225e2865b91a13d5d5572da19b19b59c57c12e5dcc7996b68264cb5f57513d1ad2ea5f45f49117d715674bc072b365cddd5d55768c9c96a2ea2ce21662c6597b4bc39469aaed194e1a62e666c1757d50c0cb66d6d2ca16e66aea0cdb1ab396505d0fabea5e19b0b517468ada9c82c4648d11f49902c46495322c850c91f44882e92a0ba2c4990d592abe9fabc85c498ae615f2d45f9312e6c582c4cb14657c244b696634c1025c469b36254c297e14e1165f87299634d7d0658e296529d930a75dc29d855cd671851caad8af8c2865afaad9430bb96a0d567d5f59c56c0d52fd9f59c11ecfa8616767c4f420445b3e5a8b698a6594766d215accf))
(br 175
(br 95
(k 9 15 0x5d49f99e3952f0cf32c9c8b996d2ce19656cb3a161a623cf90b715b6147905995e508adb4a2e2649aa22656cb399e30a59cd715b3ac995ac19e4084c8cf5ac5589316e0d611a8d87b93d19f12f2fe4bb4649846c932d2b5825c8d2dcd50428d5234c93444f44b8ab8af065a92cc89c9a6c582b58b5b416e7cae616e16eba85dc935fc978c28559f2b5867996b3869d6b1a716e9c8b39965fd5b0b997f15a6a8558ad16f32d6b07c93632c32ccf0670ccada614790509024e9d69785d4eb06649d3ad8b55d130ba84d92e6a856c972d21a66784c9d69ca3e7680c93ad2f44c2f632cb5ace6a95b4cc1362f64b93f4bc5683e56715a27e5b9ca09b08d24c4f8ad1623f4e556c0cdace2aec59da27c858b725c25d5b32c27e2ad2f2ea0c190b56cc91628d821c9732c1964b8b32dce3059ab65a456d3f0abb163b4b595b1ac4fcabb3e16e5ac9f8b3966048b420dac18de1766496b56d1b0bfb0632432c5b90b59c5fc5bab62fe3366592f17b55ced25cd50d535d17)
(k 9 17 0x31a4296d113044cd508532d8d34412e688d759c7d16b1fa1a2549320b335416d3547e96632c5d56959cada660cd46c3167b99615e8984b8c198b2cc12f684bba92bf9c605dcf735454996196578599760bb2364b8cb0a92dce359c3f46596b35c152162638cd46c306638b715e17f31c9b0972ec5ad6d35415eb38579626587e86a96b334659aeada2e2ea17631c1564b8224b695e3c996b387199a12e2bc4bc4f9d604296d5d4cb33c1d65b952898ab91b47ced05b9ca1da33ccb11f27a1f2b985f4812eed18b133c22e408a993222e58856dad68cb708115b5f44c8b399e8585f456ace648bb8a9ace76996ba82ce7688999e2ac2da6793d42c56c9f8cf2c4cb5ac34635a3b55b5d40659daad99e9082bced59c15e5d4cf4f53913d0ba98e2ac578ed16e32423ccf38c38c858ab17d2e65accf19218b524ed32c0ed33c33c9732c4cc6795e2dc638638be99e2dc579c6b382eab58cb33c33ce31853ac32c9d0be98d2d6679ca89a5e1963162cc16e64ace1926685bab619ab69c618e56d6b08f98e05b9c6638ab176b38b39710d8ace25d8518556ccb3b416ec696d19668a365a8325671a90599aab8a7a1673e57d0c196e31ac5830a59c5ba268dad631a346b68d1a7a9c8859965a85b4c90c95ac4e4ab04c8478b32dd1b3e4d115b090996c581122b4af0ab32d1b59c46c659360c1a36196c99752d6b3871b1647815b17cc50f92b65093e13e26c50889354658b589f21c0bb27c27d1b3e48f04f8c1ae635aad9671568d95725c0b99f28d94218b55c8d91e1f2b58d7ab612e2362d42d5753e5672dc2ac23c55ad667a262722724784989f136c98b70af12e1123323326149719b5a49f1692ad1305bab666a3655d1f3b4d3))
(br 180
(br 105
(k 8 16 0x4696e325672ee1b159d7d28e1c23e53905ba365685b99608dace5696d19a4f4f306b4b89e6b388daee5f57528608d96a7c8c90ab1b417e548594a70b396abe92a568cc99d0c91e62d47ca861e6ba99abc829c56c89afa468c585a99b0a942c7cb4632e34ac599d63c254d50d55c53d0a1b3a5f42d55b2b4354898cb3356b08d88527210ab58f30c59e69e91a5b41e65b99a688156cd85598b334f315350c63c66d4735451c224508c915210a5a85a8f35d429c1965a8c56c457866cbb9e638aa9aea1e6568778cb3547959c27c6bc31e47d7508f31479caf51c3556760d130f3276142a3a7a8d8c78df98f0bb8568c51eca93bd670799528f8bf4e444c30a89ab61aa9e8bf5aced)
(k 9 15 0x5d4345391755ac5f45a86ba3632c2b635c8b2dc0de2dce329c16a6b8cc85a9735d4cf5ac99a1606688d35cb716233d1716b3e42d49c8baad676822e10a8d82da8da2e48b4237854c911266885ccc58d14f42fe4f51b30a37a4fc6f5a322e3458309119accab6b5825d171a22445accd2dc0ad1e442ada31459d7f2725aced35444c44c850ed2ce54cbb9da428ad5d45d46896a1622b44695217151cb5afe28e22e2ea668ba9da3455b068b5a0d115aa9b325fd6d11716d6b42ee4bada33456a2eba817e63d7515e8bb3ab38ce8675733356b3540a999e8baea0a92faba8ca13e33c8f8f60d6aa6baada19e16d5d46a8ad45caf0d7a2e1176b4ce97933454d6d2d69f8688ad2662feb58335b50851772a6718b89aa568468cd0a92b59f1772da4b84fafa8bb32a184686a8674674af45c45db1235671995f42fe6f49face768368a9162254ad1430ccaf23b51f1990ef0d52bc8b27eb399a28631666c5f50b59d753cc2625c4b505a92a2a42fe8b9c63e979035ca717e46859c428bf234a92f2226b5b3a12a38c2ee718658e32a4254d545c59ca394e0f76b42dce32d4b595a35a13c539a219629c8f8c890e146c183cc5485698e2ecef0c738c38c638af28c2b4a704b8a75dc2ad9b2a665ace196899da8d821666d8356cb99532ce13e2ce858c1aca17e3ad5328e5485982fd836640cf93eccaa6a1828c6bab654857832caf19ecc8d71753325f835cb312e54ace8b82fc4b8cf59d7105e5831750ef2fcb985fb3eccab65c56b059ce11ae548bab5a5c4a73f4c9))
(br 105
(br 190
(k 9 15 0x3345699e2cebb814eceace798594b50cd85395b42cbb95a2eeceace8d8ce95b04aa3612e79859d4333cad26415a4f8668ad95a8585a9f213a1f23798d15a2168f82e8c59f25387c96a5b87c9e628e3cc649320668ba5b8f313b16742cad33d57016e8fa3633cb505a99b33d4305b8708f913103b9f2858478f65b85baee5aa3650c0a723cf90ef5dcf30b50cd96aa199eb3b4605ca267c96f17e33c33eb38ad857ace16e5fa362cea196a16a6585a9e62160ab2cc2862fd5b1653368999e17e9896a5686856705ca7a798c597308d27a5ccf333c664d18ab16e2fcf959cc99852ee8d8648629e60bf19eb396e988599960b717721667ace5694e08dab6236b38f32867c85aa621132ce468a19672d4cf0898b299b30a5dd6733c9895a2ce234c92656b08f8a393e5dc314b593b50c2425091f17e5b85dc33d9b4848d95a2ee65ab6029cf32d69895b057932bb89885a9131ecad46c4c54315b5d42b414226462b7a040b364796aa199e04793215e8d96a7cace1de05f96a17eb58cd2dca39f228e4ec7c92e09f2642d479b3619b10227ca48f25685a9f26785f82b5b14857755ced)
(k 9 14 0x8d0f33e4325652ee2b6a3859d771773cca3827e5c51b59c63d751674e415b51c9f1e63366797755cb568c54c6498f0538ad32413e9f9e615e27cf90459e6678324950244b56c45d05abba428ad2dccd0e11f23cc6783a96e2ae32c79a8e19a648b38508b399aeeb1e2161163444caa62a6cd879a8e2a6c78669f2e28858cf1e631e2dcad09915266468992b2b3abc8355132865395319659531674659791ae68d5b0bc94ebb856cbb9664c42641422649f3546c45a96e7c97e2bc59c19ad282d5652bcf9044da5332634f972c2bd9330ac7859d13089a723cc314634ad16e4e56729c6a829d3d2ce1aa5f8cea264c99e1773246a95b3bc5d4c18bf27a0f929d6706bb3e0b567c9f56d3f5ac13e32c23eba88fb226a87194717e306306baa3e5b86a99e1392dd7704e4ef196bc9315ad5b027d212b4b88cb0538cb17e5c49f1deb58bb9e63065bc354bba3e15b60c7c97e17556d472e22f24c56b2dc67aae1770b53e46a93960cc782bc4e51f5dcab07c96e5dd6b1b135631ac586158335429cbbb5a23ecd87791f5c46346e58563c3bd6b3cc1e6cd96b2ee67ace2ea09f196ba8cf1aa2dccd08fab6908bf54ced))
(k 9 16 0x5dc5dc6bd5b2e28d816e4c9c697859ca4a162b6d6871a5eba96d0c6a36ab86442ce7195b5f412abe9c2568b88979671524297554dc52ee29225e5484bc996c57d054afa568fa1526642ce56c29ce12a4cc8ccaca56b3a54cbba364bc54d431dd5d4774bea920a96742a4ad04fa92ba8cca863cd650859662a6988a99d6236bb97555c2168d86b96ead99a1830eb27e5dd655240da54ace1522ced8ae21535255b17d0857745f42a4cd15a2ee3e8e290a4bdd9664fd5e42ce5dc3ccbb9572341f5650eb54d8d2da6883ccc7ace09f27e8d8989e6c194711b02ac658a70a92dd1b6c5675dc4fc989774bc5f41aac194756d752da067b36cc8d525e2f219ab8833c75a3ecc8bf5dc33d7555c3acad8ba9161d6548549ad1e455c97b324fc196988c71d95dc31d5b46d533b425eb386aaee9985dcc9ace13f6c4bcab61675f47a59d4c433a64c674daaeeb38cf19d1ae2fc674cd07698abcab6cc8335651995e466468d315f44c5810ef1d65492a1c564c9f8e2a62b882fcb88a932c6647599e56c6aa262da2345d4ed3456b)))))))
(br 158
(br 160
(br 126
(k 9 18 0xaf2c631e1e42d42fca55d4294af2c42dcb9859d632d40c763d631631bc5b8ab96316122c558b558c2055763cb138c57c55c3796a2beb596617116e5897e14e15f25c524524592d4e3294cf0b70b18788b5171234b12045c56b33c4e85894a658193295672beba9872d22da5ac5b5930cf5d4989711ad5a56335c0a52c42dd6714e1752ca2eab194a5599e1020815d4a51322ea2640b2ba94a2ea5899e5a8ab95f1752ac5a99672825c594b563c57cb184aad2524a50a496b2d214a594b4b1e5a9ae2ec19357d7b2d218f5d557055b1e285631692eab3852ae65acc70728a48ab64cb494a659c23324c41022ad5f2cc2dc2c6ba9612ca35c2aebd9664085d48108166573081175254ccace5accf07509523458ad2069142468538eb0af0af57ce32c5713345b46657514305598e59870862cb3a922ca72971294cb15f1432de51caf9612d4d764c12e17e326af94a2dc5085095f5c42bcc392a6a84496a0a13544a99a12a61ce15a40a751c6b8bf5cc25c5f8a70bf1cab985f966ab85a8ba97b584b896d1752f6b28528b530eb48b09652ad431731736846847290209762c394bf0bf5ec354ab2dc29c658b49752e25a865af62ea394bf0d52aca559ccf45c19e778b9823d7519a5f8e11710b3193294ca88f5d40bb6ecd38f32cc62cd790b0b72ad935cc5d4355a72fccf58c162173355990cc9752ce529cab18b9811a214f133d635c4cb02344a8b13bccd0811221873bcb398b2c4708c59672d461c2ccb51624a99e0c7b3ab49d532a5d4d558523)
(br 120
(k 8 15 0xbf0204b55d4589965acab80d162cb391d2d435cb15d433a4c4cb1ae59d6b16350c64c199292588cd5d4eb2625942d42ccd15a5572dc17d2d2594ce996b592f17d1990b734d6955c1a12cc255692dc3ac2c56932c32c69a622c691aea1430b132cb32464c97a1a62f6be8beb3217b59c42d73346216c596b5d459d6517b0e0b2e2e25f58b58cb1947162204bd1a21624c8524b10b159c850b131610ab396aba8ba8b155ccb17b1650ba99558cabae62f661d672dc59cbdad65c418e55cbd1a30718c7205752d46bcb15f52f063cb72faab84285aaea17b5c45d45aafa4cac6a199e1475c4b285b8bdabe342a3aea2762ae5b8698cead6af870459ad6a39430b10bf255755a42f6af82556958c2dd5733c162cd867ac65ac2f6089524bd9622644a8bd5d56504aaea51d6948cd5)
(br 114
(k 8 15 0x5f8b38ab0b117d1752c4e32c25a8ab97e1622ea5290a67829c719562c619e5396a2fc3445d4308910a514a2c8b133c4db625a8478b399e2ccd317eab85e8589c62fc6c4f90b535c12e489572cc2aceb5842aeb397317eb596e0478b334d570595572f4cf034db159d6b059ca7156678584be97538cb54bc9916716b57c64d570af89164c64d5715f2d4a5017ac597316abaaae988eb0b09221222fc55825c55aea4294a12e2445d499099584bd0811325a99e05aace2ceb996f2d6ba80bd26d7510ad8ac6919960b72d42eab2859cab92ec999610605bac2bd9872ce162ab91e0bd55ccb17d1751765b8cb0bdac217d2e6625b155cba9325a99e0cb5942d4bd8d117b32d612ad43)
(br 186
(k 9 18 0x34c2c22499e2c450cf30b096e3cc6c4b135c4c41e6858c2708679da0678ed5f5c916d654246658c21ae2ce698cb1ee57c1a6be8e219e59ced6c4810ed0ed50c6c46bda13cd690b71312d21e67599618b2dc3624c88113e798da8b4b62589ae0bf2be858f334c2fc38d2f1672ca79864d9716362cd199610a3cd6919333668c0de719c96bcb4a8667850ccb15f246b39dab88448d89232c4b38c75ecc7855d3168cb683626793155d8b1b159cb70cb28c0d3262d89a132c990385231d6264d096eb086bd8b30e66ccf14a2ccc99c6346758529c2978b384596219659cd1aae58451ad20e31d62ae59d316c4c98d78eb69435d690eb2d2dc88b98f09958cb09672d2d0a865e8594f30724b76bce599e11d1612f5c92ca1637259564c0d0aae51b9232c51cf30c432c384b71e62865ead2688c59670a535c3265285f5932dca38ed33c1e6688cf1da19e6b8678e118b35cb76bc1e6b28c58cf55ceb1470cb0cb35d630ed33e33c5b8b09aeb386bcd71a615e594cf3cd23524b50eb09b8d323c5faae2ae5982d4eb1f41232045aac26b85a96905396aabace15735cb10b10811628589f16f2be2c61025aa4634c5f97a2d2558919673b4cb067ac221617e4dcb755ca30a30e319633d170cf22e31e6996ea18216718519566782ae408a138d311f219e284ed1132865946bca19a32d42043c97e284eb4bc5a433cd30eb0d733c7696a35e67c5c4b39995bc6785856f2ce5ac59d7b17277a461025c4cc942798664a11720cf1a1664a107b2f4284b15a434213eb49425985f9f21421672fc50af628c0c2664a112ab4a462f62546ec2cc4ab423e41ae2aa46cc9491e42f419f52433d7b48c35cf91e4684d30a15a489354cd)
(k 8 15 0x2dea48758cf1a15f5570b2abe1b71023e57d55d9d0a1ae255c850a19235945955f1232e2b1869aae2aec49aa1892f448d611622ac0699225e89508d342694d1584344b090a0bd585892dc2fc65827c4496e69aae28e45d430950f91a25c5bd18910acc8d30cf2c2b19e61222c417b5959d050b82e282b8ce95eea8abb32624950b71562fc918bf11a5984a8bf11e5d8a19563c82359d0b6ac6d097228e579f20c2224b69652f4284c5ae233a62c30ecead61f2b0abe6a8588c590a17a17ac5ac20bd585890d106b9620d72f6d69c262c688688b20af6bc5f58b0e31ae2c82c9b559cbd584b707096e17a10a584b758c3b47089f19e3445e9a6ab8a3862cb75ac62c32cf70cb2bd1750c65c585673161472c2cf96f34c6c4d7ac628651c5bd612bcf32d569)))))
(br 120
(br 104
(k 9 14 0x1694e48d2ca0adb3a5b8ab95b0bd50db12da0b517ad8ae21d61664a92ab58bd56cb70b728e4385b9262b616e5eabebaa3a2e22462e2ad891b1a5e82d69f97a56c1b465a46b29322be04696e59a3a55816b1668d97e11e4bd5f2f463848d5f2d656ccb15b0b223c1652ea4091b56c5a56b2e65996e16e31c75859cbf96e59aae858b495f2e60862d6c68635752d25955710b1692dab584c99b5d48532c51caf8b6ad61664298d16b08f57d0b1cf0deb62ad85b8b58d7166c38cfb165bab6dc8c75942d657d655d539065abe5242be2c8c75952f1732e217566d6530e1752f446ada16e2d6cd9475a54333c25c2147f07f274518c717b18ede8b995f63405cd5f48cc1afe55d8d5240cc966d090a27e56c9181658d18d48da12742dc89042ab6deada3320b323463b7a37a44aca16e10b1264e8658bf264b30bf0b32f45ba7e0b315417a578a31563e8578e20e20714848b1464a85985995e4299e09d2cc895d463456c2455f091214a395e2ea2bcc70ab2fc55ca30950a348c154c692211a31a4a99e11a4b89f84799e25c8505115625c469125b8778c69962fc6345799e19eba97a09718d35c28ccf234b35a4d5)
(br 181
(k 9 14 0xcb0cb0d319677ab60b32645ccaf99633ab4857c699962fcb705e9966384c89f8992ea5a8afae2634d747415eaf8af95b08f50d2105f8a72869099a162264a105d2fa23c58a861625f58b2ce909950c097d484b89572da46855d21594b51ca1322b650cb725e2ea2ea6958b2ce316b28639b95b4c6a720c09652443993229c2ce5896a28e459965e99e05a97e67859aae3265a418b18b2bcb517559ccf57c33c31a67aae729960bd1c92625ccb333c1a32f49934c6382ce5b9ca65ab6858a189183bdb934259a420b32545e8b1065a42488598ba97a51890877b72634af0bd1215d4c75a42462cc51caf0b331d210ba98e634bd60416931d470c71aeaf86b8ef18e60d5b07796631cbd19eb889f82cc1dec0ab690b7a04faaec0b3a2e2ca833d5f63432c678d315f0ef15ead8ada4615728c5799e90821459a425f85f8b325467459da11465eaea059ab6908bd5949902dda3173196588a3a862f5690b4a86286678d758c1261bcc996617a4f85e8b1090966c999e196578b396e35c27e33d8b1710eace9672fd5b22cd5)
(k 9 14 0x1472c43f41faa39622ea3341625ba16ab99e056d0b28e57c9193132cb716311d2dcc70af853a466585b8cb38c57ccd2f42142159b17131e65ac656c2c55f5d459c58c5f458d7566d4326458c63d7555c2aea395f071abeb8850db1047aeaaf8b1932be8b88baabeb3a5e0ba51c408468aa1472e25ccc6ac62c650d6922c166af9575d45b4baa7e7e99e17d32c11e4c4cb19a28e6b96e1ae2da594c9ab655c2ce658b8ab655d7516709551caba5e2b69c99eca96a016eb297d2eaad95f2f4a18d70af8af97aba8ba92317551d5b06993f57d710ad966b29aa4c823cb125e4e45f435abe97551c484bd8a39fa634beac6326b28598b2a720bd38d2f57c316af8b1a8e2eaad862d5f594d5264cf07eabe2f44ecd70b291e63418b3f48f69c594af96716510b4e55b2dc32a42cfd16e2d25c485162c980b75953956c59d5f5d4336a38b10be97158cb6a3a2fa17d6b54756d430b8ac65f4a385f4e357c2c5654bccf2d587)))
(br 155
(k 9 16 0x10b1e62c227e79827d5b08f57d0b34c2945b98e2c24e427256d0b31c524f338416a7089c8fd0eb0eb2cebf96327e79a920eb3cd610fd272ad96a6b89c816eada7255c4fcf32d4d304fd612dc2ae5d4f3081162b095b2d4cd1aaca81a617a3545ba462165a85f8d716ac1a721aa48c1ae5a8bf2dcfd56c1f26b86ba160d315b35d2302d4d748ce131e1328596e3556161c2d2634a4855aea56d210b717542cb487d16909f9764ecad96e2d2859ae08596eb4aceb085d95b27616e6645d47296a34d0b55c25c3e4af96e0b762c75859d692ec30662d6915f644ca85f8d72cec4ab62ca1ae7c82ecd7354b3ac29187c84e9aa5586b8c48d72aeb4834d8b2eaaf8ab86bab62ae17ec3b16b286b8d1abe1aec7ac285a722c218b2ce46a424e46457518d2ea584b296a1f23ad570ab8b535c4783429d90b55d675a4f33442dc31c6997557c2fa57c33469b1209f60d752dc9daae17e18957cba8d3057ab65b8ad848ad25d8b48b715663a422be0b75a55715f2e2ba99a6a82dc5d98b55c355633cced)
(br 145
(br 173
(br 101
(k 8 14 0xbf0d51a613e3bc5b8fa5a49f09f3bc678bf68c2424cae219e394548d197a19eb89162da17ac0851aea2eabeace19e5aad60e12a45ab2a1392fc234679663165a8b7b3a19a1f42bcbf9661aa2fc5b8cf62d691690bf8af5a58916ab39a21911c27e85fafe1fa7287e8e517a1fa5484c857cd72c45ea42ba8af8b099e5a846cba8579621ae4fb7e0d527c5e8b75fc5f8428b533267ad21ca3543845e91a11ab38b55bd1704895e176d185286a97528c175355212bc8505c8bd27c5f84695e668b4975040b12c596a2721aa668b526ced)
(k 9 16 0x1692fc1722f5212d2334b3061cbf8a4b12c096a1a22d43445a89b61d210b9b6e6b56935c0f2176af8bab0e344d71171a25fafe2fe2eac493a16e698c8869b0e11a35c5f89d45d6102e4ef34c59caf0deb025f859aeab5a422d61bd5ac5ac77b0e17e795995a4b0833eafad2ba99a6a85fcd717e0ef332c38316c19875fc34565059b0e5bcc085797eb585785797e17e50b12908285211213025f93a14235d75354a30b30af34433a59ced2fc2c2678b51c26b8778b28778f61a32cc2d5675acd30cf394302cc8a12ce2d42d56b35c5ec7c867aca689321de19e28cb58b59de5982ce5789d2d628c9935c274ba8519673b4bf0d70d72ec28cbf191274312644d6ad2579a26a813227c5f966698394b59662845a99e069ad215e0f49115228c28c8d344ca8ca8cfaca62410626dad16559d872d42d4cfad66b96e9c86882d2579da2cc1a25a4bd2fc17a4f85796610e264bf16e5a9a60b49a25f85f93a334d51690ed34c3b4cd05e9a65a4d108d1322ce6a97e132599de2e230e16e2f4e52642fc354cd2ea28d17028d6d4e4d116d0b10b62fe27ca90bd13ecfaea2ea0e1655b158c5fd872d41ad6fccf96a5ac16e5a9a21171a25b85b96a54ad26ba360c097548435ac08951cd66457d692ea8b9aa13220c1ca4c8f22fc2cc68ce52ce5c56b0b11665a99e16b3225a4b30b3162678bf1872e2354cd3bcfd))
(br 163
(k 8 11 0x6a88d9ae0d13ac35435467ae61e63846796a5985386a939344ef0488d69752d51b0f33acd7584cab2abaae663c485175fcceb2668c3b4ba8d6ae20cd94e6bae6b1835d730b558d6d0ce9892eab997f5bccb17f08b85eb3ab99a332c3549c85d57332cd757c16a3dcd102dccf1c2538599a23557306a8d15cc5cc989da68c68c67d9d262bf99619a19619a799da196688688ce8d12bcd53bc2d446cb713911b1a6798579aa2dcd10b98af32c2ea65afe0b516632d7f46d1735d69)
(br 164
(k 8 16 0xe11211ab3163163164eb2a5a9ae1892422a56734c35cb385896a668d102d4668b15d56518117d05899e8b82c26b96a335950c496a76aeab395f1751612d4bfac66582fe5ccb530eb293b0e51c23363d8b135c5b8bb1963942dcd32d4688cd59c1a26b8ba9c2b1a3603125d4d359cbf8e129c598605630b39733069f8b2ac6ba9ae0af2c66797f1752ca9f9965a8bf8b98bf96ab19a20b358cba8d19955841625a8ba98d6243c86c4635e1332c491a312beace669e60af8b38b38b33448d5fd8d2ca372b08af96718b08d59d8d1da2fe3c99a604162b38cd5d4d5)
(k 9 15 0x334c7899062ccb1aac78d745c26432ce16541731ae5fc6958b63c595874e463ccd0b2a72ca9a23a2594594d131e2dcd71652ccb398b16532cd39a12f4345950d319535dad2d46343f4b50ca9522d5755c40cf19a27268b16354bf07e86a99a2e6b4b16658ef0b4afe19a5a4ef1695ccb30489690f90f92345b9a23543e4a94e418d3e5a527431635569334d70b32e60b10d29325e93e2feb29ae5a8c987e8b561cc6aceb586986897e2d22d25a875b0e1732ce66ad66b862c8bad20d15a5a311734659d751a31670b168d752d45f49085e8a95f4489ca48435cb096ac6842cdf84f8d733acfa7e58d692ea2ea1ca6e4624baafac68baa42b3ad66582d26b8cb2ea1225a430eb4afe1ae2fc65aea1360a15d4bf0b4aea65b328b86645fd692fced3342fc1263dc2ccbb1ae32d695fc2ce35d170bb3b459ccb1a35ad751912d21963dc32d7513a8b86bb0e38ab5ac2909aa16e1aabf967042ccb2d4708d568c5fc196708d310b34c658e52d4bf0cb3558b161054ad2c58b093209f31ec596a5fcd717516a624b6aceb58c58d2afe09b2dc6596a1661f259cbf91e19e3e426c5d96e6b8cb08d3556d0b732616e7c8cb0b72cad28758d319161c4e8c38b70d734c4eb4a468326d8aca5aac20f918b2dc6a9ae18d10a6a84d96e5f84fcdfb1658c6999616e3dcbfb46067b1665857af6b3ad268813e2bd8b3120af5a5671672d46645eaea658d288516a35423c65ad22d2b385ed675d4bf3b539059d6b07297e5a99e33406b1672ed172fcd519d1690c491eb78b4962c58c59c25fc6745c472b16b58c685d96945d671672d4cb3f55f))))
(br 105
(br 180
(k 9 15 0x2c2272584ab8234f350c1ec166a39c22ac68d0b1e68d82fcbd32c06591e59d5f1ec4fd0b30e346988478478b223a2ca42c9116550c9511d17a5099e1e62b6859125b96a0951f25b8908f31f25c85b8b0a165485b93938450d212e20f68e96e1968586795616e16e5f846d8b346479431611126597a11d2dc56cd1a36708a18cb1ae7996a3541de65c67d1351c2e67988996e0b723c6785b8cf2fc77b461a319e5f8ef3555705f94217e62c6b96ead85b863463581336cf99737e90a8613e3846a8f332c8b5ac16a70870aca0bb14e79829cf351c46c930ef2ac5b8bd23457cf9157046cb596e5f8af0b332d5b1572cec7865abe859a22361425f8b386a96b2845f96e15e2fc5b99e1aa9d8cb06793b50cb5ac63164c4316c184bb1e4789898327c5fb4631cb709b4ec27c5385d9de7985a85b91e2fc2d4a70b7284cf55c46c35eb6a2623644c778cb68c32d970bd0cb11e488e10ab16e6885b8579aa3cccd0b708f46ca967416e33c6392a2de3126796a0cf2d46684497a4f83d89f19e5584f8624cdb3e5bc8f1de548db9af30e64c6bd9b2bd4326217a16a5b858cb7214214d51e650a8e0895ac0de898cb025da32dd8b55c12a24426ca127c448cb35423d3957ced)
(k 9 17 0x15b60c56d4721610b19e668859aaca82cd47056c98b065b9c214363ccf17527255d0b08596729c594b3a7e7996a1960f960cb715b0b32fd0b15627e799a214905f942adb0666cc787999e28632c988ba8a156d473b4284a193102ea5baae7c9312fc578193116909aa599432ce7785a9a32e267867b1e2725d451cb0879aca5a85ab026353f5ac19e19e27c9d97a908e509915b2864ed212dc29cc6a361222844e89910b1c2264a965455c668abb1a0bd0b39325b8d0972678b99672b63cca19f290856c7c92219eab9cab581f2ab99a15b27c2b64f96e32d213b42f48587b13232c1af23c59d8b17eab8a11932e6b19572ca59c9928e1892c29098d4ec584b3ad615651c31290a7628e2ceabb362ceb596523d4310b2e65d422cc58cd9472d659da1106a19e6678286578f61422fc193265a31935c4b389d99b6b54333c2ce578bf2de8d8cb56c2b68da625aafa10b156688ed0345215847682fccf16156cb52dc16a31659d3f063aeaad99616616665a42b58ba87c9a22d45aced19eab80a12ceba9da0b3634baad6909aa10b19e0bf62c6b9672656b15b16562cb3859d5b2d5870e11562dc7c9a22ce62ced4e55f))
(br 175
(k 9 15 0x2ea242285871212ea1874849d052b165acfd644d50c3aea30e30e6aa7230e7e9ae2721394bd9119132c1f24e8ada426a82896e1a13543426ab1a13a1675ad6d2ca9c91a196342122214a50bb18d244624af5acd516eb49a225e2ea55c2d242850aea10a24caf3552109f8bd89f5a4285753543ac3ad754bc4fcba96932ccd06ab162dab38b3aea9c9da2ea4bc6684b8f925e72859aae1ca2ceba9960ed1675d4cb5a42145ad6913f334334685576643347b8b9a7ec6857865ab63dc294bb05994266aea31a31a90975274d502845a5672940f2d08b72d65993f35456ce53f5170718688e30e323d616bc31a15e47569584c4b1628427e71ace18b61c56d3f064d752d2ad8f63acab8b4ad66b868d751a314a85859cb49472c4b3ab62cd750c5a7e1aeb48b3585170e5038da359c6baea55ccf0cf0cf216728b0ace1222d22e259d752c459cc72c26bad62ae5d4ed32c18e38c5f8529961935acd742c61cb716916e33c5f8c73b5390cf0beb466348f2ce34a4c8899af16e59c44c216beb4659c8f6c4cf18932c32c62cbe99eb09ca075a26216bf9732cc3ac1d62ccc738c634c98d0b361a168d7b1a35cccf0c719e76b5e32c342598859c634265aceba817e32ca568cb5a72978384c78598b896d2d2d08b3aea61ccf0cf17eb58b599617130e634cf35c31c6b867a9232c5b4baace1652ea678cb394a542c2ce5b8599c20b7174408448a523456cc196b1672947b19316e4c85b93e11e1ec1ed932d62dce135d173f4b5)
(k 8 11 0x68832da3306768c18b762c3358322c66c3b5832ca6ab16ba85a94a718d116e8da2e0ed6648da76ab8344ba8989960f95d4cf236ab816e33d7516646d573545ccd75ac0b74ec5f4cf55cb5ac638d1b14632c42cb70b71966793b0eb0a1075674d50d516a6b85d48b27e67ad61462d6858679aa4ec19a2d4548b135cb396e688ab866ad64ec354334548b55acb72722d6659da18935c2f416a2c4b735d1b0d155c29417a52a622ea7696b32c189284cd1831e4624669832142bcbaad619a489aa16a33c3065c4a51715ac25cb7354fd45d5b)))))))
(br 178
(br 160
(br 126
(k 9 20 0x1772f4678b19925f8778e32c462d6b0a51ca58d752bebc85eccb2765ac57c9d8afb06718335230cf9832f56b3bc6f42fce52e21e157dad0e512e2fd750bf4e58b58419357d9909f15f2ea5bdb10bf0bd1d6baa7e17e9cac2b9819eba8bf39458c25e2fccf5cc31ce30528cf2faba8b732c2fcba9ae5a838c5ba5e316519c216e25e1c62dcbf294d50cb1663bc14a759732fc6b9922fa66a92077a466682c4c91aa16e38c77836881674cd1f4354bf0b709197e6a8e51c23358b05249f97e6a8e118e47862c0bf5d50b5cceb2d26ba6e19608b32c4184591e67864864946292664d50cb8b998f33cbb9468b8658116cda2e362d7b6a332ec8b8b7a64cb097963c6497d33c5f4f317d5dcb5962ba8294cf1ca2f46aa5e08f08f2ac6b99e66a8613b55c27675d9919978472af661c9c86559b5d4386c593b0b116e3257b08bb162c28588599d32a6657b17b3329dbae3ae5ec9db0e37231c23cb11573259b055a86132ab98b1615d458587085ac26c4cc8c71e6bdafade82ea6ad43216d785d5bd66cc5b1e5ac2165bdb91621e62dcb31c618b45c2d50b1e66b863c9795f2d62dcb331c1965b82f46696e16e5aa1637acd82c59b19b32c66457db942c2ccbd99b31ca515f0b0ade2c4deb1e18e529561162accd98b0ab2cc19a8599b35c28ccb324b599ec98dd8dd956332c596b0a48bd6f4728af8bf16e33d995ec9caee16e12e2dc6496b33c5fa7e1661872ea5e9de17a196cc85e97e6a83bcd68deae2b099a0b32c4e548d67)
(br 156
(k 8 15 0x185154368e10678e10bb3cc6d16e3c41e62e8aa688368ccaea1f204b8da2d4cf16739427e64cb52d2698c763c27e11f33ca192a3e447ce12d419e8f8bf394b716148dad0294b592333c6d1a92ea16770459d9919f614793546981c130a3c9aa3698e3c433c8105fb3e2ceab9cade95a04faeea1b4ac79732f26143acc29691e548c18f7349111350da50b9a4636b3a17e4bcc29ca2d430663c3e57b0f931c3e59f15f5a59d332ba850c615612261cab384a1a23542fc699ca2e859d9f1d65a4c7aea2c678b7a0e560c5a463cc9ac24dc17e8fb16af9630cf50c19ec7862cb52f64ecb759c5845d56748dad2f40ad30a679720aa688c29aa33a6f4bd0518f3344568778eb2f434423ceb2fc718b198e18503cb3ec7b7a6a8da1a21a23cc2345c99e3683446d294172e087caf6344d505bb5a35a286cfb1e5eb4a19f2fc5ac3e56344c979672d56d)
(br 120
(k 8 14 0x35cb398b524bd91266856b3a2d25e85eccf0bd99e6a8c796e0c92ac5d4cf0d31ee1aa89856aea5baee16e35c2bcc705ecc738c6bb1e08b146cd823c418f6bd8be8478b3334ab33d1750c1922f418eb3a16216be88599a2c659d235d4cb30e5bcde9751bd5ecc9ace292c58baaf219a1755ccc5ac6988688c91755dc758529aa898c98638cf58cb78638558832fa67af619633d771d6a1a5e2da2de33ab48cf05e99eba867969355435ac362d49793160cca8659cd51cd0ad50db11311972f2e6aea6688982b57947ccb98b099058b6291ace2cebaafa16904baea59c672f41548d171071ad2cc95a0892b45b8cf1aa1122044aaea6682625eaea2fc2d65ba262625dc42d1f334334d897559cd367557)
(br 114
(k 8 12 0x33d990b12349913728609955d676c46942e62fcb38b133c8d099162deac20584b9b62678c8b325b8b08a494a65aea19e19e7b9672ea18b59c33c34d755847b8ba98b1b11ad2f6d2ac25f96e16116e5accf4bc0cf50c992d6286d297d37ab09994bc2beb098b2fc132ab86f499585671610bbace5845857b16a309995d4cb2f44c42ce5e996069af2644811722c42e62aeb3949286d88ba5b81e113723ecf892d2833c124f9205b12dd6133433c33cbf19a1561845f89199635a1962fc612d42c2254668bf1857b06797d185577842f6bca862865a86f57955cb099e2d6167654b0aae6986e4b099e294cb1e4122a18678cb2eabd8658cf4bc3e416b6f56733c33cdea3e1a950cc88e09a959c23e418995e57d55d990678b7524988678b30d69bd59c2d4698bf47cb758432e988c18919623062c57d0b599e8face30664d6155c2fa67865865956b3855962058956678f9335436c4ad)
(k 9 18 0x6b5751751f2235b10cba861c233c33c688b994338ca30a1ad22c2d885a5431b1585ad2dd751691696c462c30ac26582cebcb7a061585ad0d289fb5a6f5616c4992f42f2ab8bead66b4a189f87c8c935a3c969091ac21e6a189f9230918f216e5fb7aa485bae2192b49a6069b5a30852461324e102863c9c67c9495f5752b4b68204204f9292d283e425433eb7902d2ac2d687cb3a22448c5f8a48a31bd7e4c90c931c524196408c97e4b517955cbd8c235a292978b0891a92798255610b9967225b915a7c83cd4932c322b08bdb7218b12313ebdb7273431da5524d51e4246a48a18d99233cc48c919126bd950890cda46b3b0e0c92b5971232c6112b9962a48568cb205dd0b735a4a873498ae633e262cb8bdb3a63d4313159c6b5612f426ecb82c691b5ea4844b3a2ee6bd4319733ab3ae2112102224eb0890812dcd30b90f26a9f2091b2ea48cb9bb584c88b8840a86ce8d68ab9433e531695b10418ab17a0cf192a1957255d90abb2244855cb7167156658978cb5d415e518254ab5d4124b750d9d09509532425449162798a48c8859db7674c5aae2f25cd6b1670b75252f17729216616e2aceb1f2cea860f32ac648ce94924634c8904f8d3674bd0793e5751742ae698de8b11432ae3c88f99267833cd32242453f1f25682dc7cace2f6246173224b75d54918b6f455c89b3a19212269a8609f166bb93f19e5ac7c85d5432ad1f355990f32ae15762d371751e615aabaf211f0798b762d3755d9d0d30e0b16568d2999354ba8698ad0ad325790f30cf15e558ccad633264833eccaee69b3aa185b8ce96315a7996b1aa5d5735a4cd)))))
(br 161
(br 139
(k 8 13 0x1491122e2588995d429463caf59c59d6b35419e35d810af5a415a679ee0a518d2dc6058f2d66788e8e331c658b598f1662e65a4d699e6baea5a8588c517a31c35ccb2a414a6585a8b095a2c22f65f4584b55d406f1065e932c09e13325688d0ad2442b4bd6351302458d2b49533c0cb08f634bd03daea2d6488bbb325699e7b823ccf18d254b739416b23c4fc9b35417f26cb734416b65c5fd5b354c70c71752dc2f656cc71565e9c63123542c5750b1126668c78831931c6b996e6b8ad97b156156b983585b8b3b364583359914a55bae1cb5cc1ec41af61fa19a59c64ca55ccb495608f22d9b7142ea16d635672e64584186b11ebd8ba8c68fd59c2cc4799a19ab6956c78598a30fd20c1ae51b360be35cb705b96619a20c5198a55835e41af666c334c595647823c7b96a1672cc4784188f66cbd2657d12f065c8f2f5750d718f1564799a59c2cecd9733dd6b33cf1)
(k 9 17 0x5b9ae3844746685a49f3e23d85d5696bc5a4569751fa9b9572da64832667ae63e4798b996907b9715a4ad1732d2ba9920b495aba89ba263dc2ea8f96926e6696e6987c8408f91c234dbd18f2e2604d2a3a08d302678f091d152ba86795ac68384ad5a432c0f2588d7ace244cf1af324fd46419954cc902a69f9fa5d4c933c334f319f25e63cab0d30cf3957d0cd15a17a1ee334ad0cf3f4c95a415a728cd9530ba99b33cb11e67e82c4fd5a5190bd02e9623f49116623c528951025e8cd8ab3346299e12f06517a67bae34c9d99213f54c67ad27881d62a5753240a35d4cf0cf3f45dc9788e88f97a67ae6788788789fabe834a604cf3c4ba83366797731e2dd810cd99eba9ca8c9320b39fa4e4c49750b7475b12723f4529755cccf0cd5a45a42d2d6aea19e2ea758548bd5a4fd09f91f75c9788e8cd17a5d4cf2767896d32464c5e96719a4e4b48668b48f35d4c09922ea5a45a4ad056ad26696e69837a679e22b415ab087c9ad336e285dc992f466d8f6041e6de98f067ab6d6aea2eab48678798c098f33c64ace7ea321975a478866d692c6e096731ebe96abc879825c89ad25b8658b712f2a46345aad26483268e99e0cf64d790cb156334c6aee1922ac6582ac7b93232ccf06348b33ca31aacd82dcbd5a4f10ab16e1461e25b8d50b53cd8d0ba9692dc5185b95666a6e68859d7d19a0ba98d59d132d42d416e7b854a260833f456913156669750a934d693240f75a433433cfd664c90669eec683acc95d431a649752ac4fcba8d31ee5a4b55cc5cc5e8b99a234c20c4c59b0ef2ac27ecc98d5cc4fcd332418ead93f35427e19a44d991ee5d469992b482559f0a31faba8ba9320ab0b166d9f19a4799e7882dcf10cf3f41d65a59904f9d635427c679ae7e8b50b53e472aea0b527c27cd315e1812ea5f4cc98d394cf44c17a35c33cd35a4f71810af18133267aee56d674656b))
(br 164
(br 195
(k 9 13 0x1e21175fc35ebf9894858d05fc5d9ae9199a06b96a15a15a5aaea2fa1d6de921334335a50ad394b71212b4908611221d648ca91ca195764de99a5bb1ab08708c68d32d459d7d15f3125d4b71926b8d30b7354f102dd8d384e509d992192af85a8d32c216a54caf9f25b8324a70d72dd230baa461e25ba2e0bb27c5b4b316e2fcd53351b0bf1ca16e668c685a8a7334c9029cc916e5682b53116e3accd18918914e6699e17e33cd53c4314484b38539e267878992bea5e068a46324cd035ec491a8b8648cd0c94643357d2a58d0b315a27e19ad9859c174cd35d230e119e5689bafaba96a0b74dc34d7d0ef09d96613e3bccd0c4a766b8d55fc678345bd2da19e6697d0d72d56748d213cc35459c59c2fc8c9322ecd529470859cb505196a788ba8b546459c8c94e12e1228c831a4594a7885f89788f2ce31a529225a8bb91929dd733c17e306ad96a14619e5f8c51aa8c93704088b2d42442fc5999e19e26c8d84dab66ba2e29cf12dc3066b8e32b619946411a669e215f62c6b55b2d4cf0d73cc70afa0bbb324c8a70bf1733ac2fd5b60c6643cd930ccb266798d0d76c56708916629ccd0bf19e3ac22c539de9782b6c19ae264bc89f8cf29d75324fd)
(k 9 19 0x2942b4b704641f5730658fa91992ba952175051992c68cb48c2c26496e4dccd0cd48414a27e5d46288da626492f2b4f106696e3242dc33c2a4568fa6482a4c93357526e2e69082a42a4ad5d519056a364bcf10584cd63435c19266a3631a6587c8b719e56aea19a35c11e2b4cd634909e69196a0f35b42463e857da55846bcc596748c8d34a16748d731a67985b9ca3258d0f32d431a469e20d8a46246c49e666866a5e1e63342d4c91e2ba9a223657c46caf99205ecb1b62679a51b134a264b71c25a8b38993241c685866ca533cf13f42dc38c2d4d31753c4729212b40b76c4b50b569433cf10bf05f96eba89f9774bc14e97b2633e5dd67324fd0f304faea34cc9335730698cb19e568f348cbeaf216a1aa668484b39ae1aa2dcbf3f417346d8d1fa15a0c72b40b322573334b70b394a2cc17e18d294a75ccad99e0b746ccd85bb1616ead8b999e6b9faeb835c5cccf0b717e31c2ce6357333ca53f414a6a95ae29e216e2e66785e5732b635cfd078b26afafa0b51e2c68ba85f96a17e0b533d6735c1e4c98b7354fd46423619ac496119f0b71e61e65a8cb3357505b8f3132ba8908f12c466b1a6b82fe79b1a6886348d34a1672fc2dc46cbf05b8bb634892343c99a0d899a3caea16d19f2fe1622dd75334d73c4d548d17))
(br 159
(br 173
(k 9 16 0x6591b0ba96732c6a8cea725f86455f3f49b85891b15a19e9c845cfd354f10b51fa1ae548cd1a21962c4254d761c548b518767cbf0bf59c2d4cd06b9fac1abe1221395e468ad26982167e9612d53717508b91d46c568d52fc1aa5685f9872f5390c8a365888d99a32a60c5886b8cf45c615871ad09b5c4cd3f4f107885e4355873c4b49fa4dcb11461372be5a89cb4a16a16a9cad208d97a2f29cb4a2d4f10b516145ce50b52a657cc18c39690d760cafa2e7e97ef496e1fa19e19a5b96a19a6887e8d545c4e4688fd0fd1ca8b89c9610e31c28d8588bc9872fcfd2d446c45cb496e66abe1a22d42a47284a98723a5b459cad2d45a4cd2dcd309c8b510b3f5874ddc51752c233435c6790b16954cfd10b0f62b45b8679967888d8659610eb3c575085a3e1ae5cc47ccf0eb57d793f49910b10b5a41aebaaa61c6af8c885989d9aeca85985b9aebc9fa2ce2c4cb15f584b506a9e22d4d13245d4196548b10b13f5691991995a4cd0bd16a33c35cfd0bd3342dccb0b734435c629aa0b72e67e8cc99a6497e3325d467c5e4ceb72b49a6336322604645993525f8cd99a322d28734c2b626657301a68d8d52f4bf0599aa2d4cd0cd32c67cb491716a56b7219a1fa2dcc90bf35417a7e8d519a67a3e11735c6a8bf0bf2dc3bc5f8d519e7e8ad09f32cb13c56b)
(k 8 14 0x2eac8846d79196788ba9921c661cfd085b0e0bf61d1b1b164c61d7508db0e66c5d8cb4e4b51b12ea31a9c9a20fd06ed6b1a2c2ad21fa18f5d4cd34c2fcfd0bf46d695e51f13932261c3f42fd1b272b492365c19a69834d1b1e6b48324f30ba9e65d817e7eaf232a5a8caaea8d8cf8668cf9e2cc97531a33e634b517eb5a3eb985ac7eae6b6aa61aa4e47987e975175272c38315873ccb518d29c4e41ae57cb3a72c68cd3453711719359c6345e8ba96b33429c29d870cf2a6bc96b3f406bb1a3f4b745d5f0cd11b5d446d8d07b05f96e2a6649b346c6596a2ce31a669e619ab59a6b98d29ad1b959c15275829cc9635750c097e35a2d6c0ace1d632c30e654d8b1a6baea5a861d730d71950cb2a4a71953446456b634cd0ca96b16b33ca717916b30e668c396b64429c2a45eaf2ba9d61915acd53f5230334bb3cc16e759ab0eb356caa4619233431ac796a3223223257516ac3866987345534dd61))
(br 169
(k 9 14 0xb38678b53f5190abace78867ab616a30eadad2061c68b72918d6867b2a5ac48d872d5611230ad1e2898919fab9877852834d212dd5f15f0b72d4b586e56b0de97a688e68b735a5aad25f85f98a35c528c73542fcb70bcad631ccf3c42f4654b52d65e43546986997e30e6ba4230e1a633d7906a4d717e5e96abaa46ad86146f42f27eb0e634cf3c461d5f0bd3327e8cf0fd2f43558d0a314e32cbd33cf1034d8d2fcb55ac2f579062cd329c34428ccf18d34cef18d0b52f4d761d2359d39027635a5e5bd30a6799359d870678eb2fc658bc9c644d5f2e69782d466a363cc61cc90ad1913122d632cad3942ceab95223632cb548c31a55cb50d32b5810c908db0e5e83245e93219222e5e85e93261d9d0e30b594e61cd32b433c5e89197345cc3b12c68ca99b25e5e419eb3865b36b582645aa3628c4bcb70e32b5876f4f1066ac63162dcd30de8d35ac45ccd32c17e2d4bd1c231a2fcd346c2b42dc6499a79ad2988918789aa0f748c7c862d5f0c2a465f87b9de5ea723cc23438426254992568b08f12b58d18d4e455cb09ca33a58455d893343ad752dc2b4c69e608d4e46358918d584325753447e86685bb1a19aba8c683e58d2b42dd755841f2c6a721923ac718e503c9ae5d4e13f41ae6f42b4b722cb18668eb5d42dcd31927996aca8246b096e19f35d391fa1612dc648e11aa34e6993e19a63c35c688d30b72d42d4cd23cf30c686bab62ea75ac216e16a7ca721912945a8c89927e97e0fd2466a89c9a23ccef61d37)
(br 171
(k 8 17 0x719833326a491aeecead6352668f12d2ce9a21e233e678ad48466b32bcab606999a2fa15a66b323327eab6c8811956d995ad8b03452156d7f0bca4229c5e4b519134419accb76b68bc85e4d3484caac219b3c4162634f16441a639478af20d33bc678dd9af5e55b5f434c5ac654b514e14ebc8334d31e24799e19e6b86686996a5f815a6796618a5f9ca91ace19956cb38624bd99e1a6b08adb0619d068b4a5e5992f6ad97e5fc1a26342f4d33c4bc8b559d230678bd31ebc8694d30cf0bd345bd56d6916111f31667d7957d3910b0e11a6798569f248c1a67c85ba4666848ca91233347e9921c21213f47910b06696e758c91c64585f9ca16e5d456c9195a19a62c56b1a6996a05f9673329197a306644c59672ea798cc878ace5ec1f56917a3e460d5b2dc3e41f25b9e623c3cca317f1a616e798bf11e9199a68a6e45c2c2af97d4bc48c5ec48cb52dd31)
(k 9 17 0x42c34cb70d30a30bd2dc629e2678728d348d3905e823e529231231226997a78a72324191464fd05899e354f1047ccf2f43f433cf139aaf85785b8a333c28cd748d391390568245a51e25ea72909a62ce64b0e4c86998509099e116614bf1aec3830a7e8569a6b48af17e306c29aa3944845e9a635d2305eb9a5e42266a8bd1bd60d853c5391971ae1b948c62c578cf2f278a720d52ea9c9de0c533c6aa3e2423343729184c82f59b5e4f14e4bf66467c624cf0cf0bd0cf2dac385eb367885e9b934d3959d6b22e1a50cf0519212ce67a462dc8d1a604a8a32dc5999e04696e67ada78828d230bf16eb489191a11a242b49a619e19e23ed29750bf2945a4af9752ccb7020d7933d6b05996e32c51a467897a9c82ec8d18725c28cb59e22da19e2dcb69e217e6156906ba423525b56706d0af2f4bf48d391926a9a216319316e0de57cd761cfd0d31872dc24c9d82dcd72f291985033ccb48c2f2af98702049533e6b8bf48cb76b44856b2f424651814abc96b24667a4211a3062a50b0af19e48cbd2fcfd0b71213c433ebc98757c34c658bf067dad2dc61d850bd59cd748d6d4e4b5034c5f8d76b428c16ad485fb0a5b9a21aa34c6b86a857a465b82dcd70bd16e5fa16c3a729b931)))))))
(br 186
(br 160
(br 126
(br 164
(k 9 17 0x448b994a2ce332519c21662ce35a4097333c66cc18a54fcd71371962fceb032c895dc9f8b99666a833c7596a0ba668e11633165ec2ce67b365c437ab393f1532c2c9b5a5dc7599211225c4fc66465aee649aa18b45c6657731260c45ccdace17eb185f8c716ea985f9570bf2ae64da73120b517e3c5891936e5670bf54d0b295d709909f9ae17e75992192334ab0cd0e3064aa675b5a5b85a8d699270825c5b8bf5dc9f9aa2ce05faceb3ace5f8ef1c664cab35459cc95dc978b38eb08f64d531172dc38c65863ace3245f82d4bf35d0b295b31430ab19a6782959b35d470e5066d173123364c49f99342ca5098b1218ec996e16e7996a0972945a9c20b53ac14acb98b31216a7285b8b538469cc49992b4cf55c2949f8cdb266a86bc8b1d619b6f49face332c9992189316d784a9aa332648c598919275869c6f59b1b967ccf312664a50d51c61926b8eb0518ad66c5599ec9aa6e282ce264cf394102de9312ee0d78f26797755cb50cf3341ae14ab3b32648668c95842eee48c91676642542624a97759ccf3857d)
(br 176
(k 8 15 0x58848c4916a6789d0e32b41b4cd0eb09738c3adaf38d8b28659ccf2d462c679ae0ab38cad0eb0af0ef2c4678b748c5a99a40819abd8ab1025682ccb53ac1e4d73240792d42d52333c5b8bd98e1b44fc9193a2d25886799270866828c66902254b50114cd2044a86687192a24962275d50189c613f38cad1ae27450c2c4e31ae5a833e51db12c4324ad0e31ae0b319277a464099a3626aae216a0cd3bd2312e0ef0b32ac5f8b56c4311a502c42464a902d6bc23c2da8cb9932ee5f42ccbe98f69462c63d3f0a9b16c98b36b5c9764334648bf1b44909518f2be1b163cb1192685fd05f8b51ae388610e11ae348c96b5692f417a408b10ab0871ad254b50c78b76b4b117a15612a5a8bd162be99e1432d46b8b31960cb1e497384e5)
(br 161
(k 8 14 0x5ec6558b08b06f18ebe8be9992c59b11732466cbdb42678654bd86f23c23c8b16632daf19537a3166eccdb5e162bd9066789f63c1962cccf5dc20438466afa2de649e612a394684bd0cb5a435cbdb5a5acb8a8e0d52bc2ac708c7af65acc70c738c0e335e458de166b982d48f08f25438c890811175ccb32ac22c5597b0ab38472906678c796b11e1c25785599e5d8678ab19a65845d8f0b533cd758c176778cb17a08f2de27d9329428c668c716218e2ec1bc559622b5190b1116334831ad1c9079295b52e2326bc9a12d42c422ca515635a5a9e22de27c6b99267818e4d8cb1ae3bcc90d718e5e8478588cd5cc2c4ab30e679d618e35c3c4684b509f324cf5a553)
(br 155
(k 7 12 0x1c63ac5a4d742c16e758648e52fd231b51ad324eb0d53bd8b064b6ab38664c91aac8864cbbace6385282fcc931c1426497a0a12f45b84f902668649c217a6ab3a0b517eb485aa7e14a2dceb35d5310b1c22f46ab3a23c64d6731c354bf016a52b26858499d66b85d96eaf848c5e9aa35d63)
(br 152
(k 7 12 0x19933d670b399672863d6732e62cbd066aae66466aae6b42fce50d0aae5e99eb98b3ae22ce1d632cb399e42d6f0ccae6196b3ad628e2aeb9867aceb4859c5f8cb2f4529ad0c70f117e5e84499a17e5882c44c8c7b16684bd2e25a9c61622ccb38cb3942ac32cb38589562d4cf0539566386397a7082645e96a102668a535d63)
(k 9 17 0x1af0799d648c38ed78b5b1667b3239463cde872b4248d79058af21923346a82c5992e667b161ca284b98bc99a7786a8528394a55e45899e7185ccc919a1925f9aea9831c658e31cab98d758c1ae685a30758c99aa5986a8d78b333ce31aeb9abe0c9162d69635b42ac23c12a66447879354bf05e94677a460518bb3546597e176778e31ae2ee6394a0bb35c23c2ecef32c216478cb31c1aa38ca51965fad205d9325f8cd14a458649761e22fcb10951625582ac95335e505fb2a2aca319506b394394813122f4b50c91b52d4588b78b7962cc81964594a2ac589ca3c85a8ab1927087285d9561ca5f8cd0ab1991e4a30e52d4ad0ab2e66399e1aa1aa2f66396b2cc1565985b4b35ac2cd7b33c5d816a2f5a10714c764d6d42c2ad9b176326bd8bd8bb2dce310b2d60a516685b266b8294da96d64c23c6bca517b25cd099e2d69f86d5930bd5ed691d70ce92e6d5b3342bb996af8c48d70d52fc668e31ca09fbba3666e4890dcbaa52b3210b4fc32e74c8f48cbbb6236207933ce56f4d0b220d0b3248ddd052b2a685d5372079395bd1231230fc99ed79691dd68573312d6af234216a08133c5b8b138c33cbd1ae325ad1897556d048cf110b6bc2d4bf0af16a2c4ab33c17e38caf35442c5f9ae19e0ab33c3c96a0529629195e2fccb0b4a160b51568599e6382b45299e0cf2945596a2f4658bf39448c5785297e1922fccf2edb558c2dc8b90b16b31c798c88cb1c92d4bd8970be9955cc216b999618f54dbb065b8e654ce99166c21632db558c5f471591199624d0af6d799e0588cd8de728bf12e392b88bc9c92f4cf6f4192da97116a21662c971c93426f412e2c4cf6d4bd0bb1965fad2097097354cb09711e2f4bf0bf39466c2b425c5a94a2c4cb0970b12fcbb14e1bb68cb585a8bb5ecb333d2355d67))))))
(br 156
(k 9 17 0xd115332a294e10e11a2b0852abe1a61f268859cd709328e58cb39a279854d7b0cfaa6b396316126e59d5f385ad1aa19634c294e10a9967614614a51ca678654e13e434c2c2919c20bdb26b08b4a86156b385eccf8a359d2333c1432c267b3e0b099e72af65a433c659c25bb5a16918e3c85d9850cf48c246b392e31c2ce585852fc6d354ad1132d261444c35c639136155306e52354d67169342af825d0b0d330657db30c9aa657cc1b4209233c42c9715633e0924b83896a3bce11a6c7860ceb51c34c2d4d71c232d2358447c2d26bcc49672f2c28b3867af28994354cb18b721613a558d36cc42cbb9836841964e8d351c13a999691d69183549712333c4e8d315435435c6993a3086999f17e72ac2de81b434d235dc0dac79a15cc63c4dda116168c8f85ed1f5e431ee88b7366b9abe19ea187595f51c4dc385610c751d690cf0bf24634d612f21a613a63a6e1c233d4354c5dc67c67aa619635c69a4657d6767412a8f86786b869b3a31eb9875b162e662cb74dca197954c4dd5f16958dcd2f418e0bd44ccf19618e698d763c918678d791f61434cf90cf34444cbd51c51cc7834cf908133cb50f91a635c9d0850d52bcd10b706d33c688c29aa5c89184096a0d72745a84e9a22058f2f5610d517a19e48d8f59c33c7c9671aaafada069b065ec17ecd85f9795ec75abe0eb57c3acbf5ad1f1ad50c2fd532c606a8b52fc28c5e9962d26986984a99e2f65f8b4996b1a461565ad5f59ced)
(br 120
(k 9 17 0x5a56d57cc58598bd5e418e5a4bdac69882d4bd99e2d22d25f8cf0cf5ed0b16948c42cc703f8ef48c3bc3bd235a45b42d44597a678c754c10e2ac58a3a2f425d0b0b696a67abeb38b68b69923344e840851992568b119ea48b48bd86397b57cb5828c63aa618e33c64c5babebd8d895351c0bf57d7b5ad8547c6745195f18e62cb4818ea9b3abd8bdac69b84489d0dcaf65a5850af9a2ea84e97ab68458678b732cd8832c32cab16d23d9b1536ec614b6b16b48b68a52462da6794614616e6598e0c767d6b0ce8b30b32ac674cf196af96d5ed6706b8b319662c892ce0c759c6e4c5891891b72b3b3eb689196d5ed493540eb5e55f1ad2fa30a3aaceabe06ab3aafaf6b385f4638cd4c4189316678c72f466ace0b399e196c5a62bdac69789781c65ea625ed630bdac6bb8be85a91d07b23a16abe8cd2dabdac6678eb0cf0af31633d175a42f65a5635ac23a638698c71966a871823ebdb26638cf9ae529690a30b51463d8d796922c5e4b68cd2ac6599e19233c528b10a32ac33cb796e75aa6a182dd1f26e1d6a18b4af248c2dc758e3196988354d748d490d5226d78a4b2e19e5a51f1234dc3ac65a862d23ac734cf62cb3823c6597a325310ad34a624192d0864a6213a75bbabc99a3320b734c6a95a1232b5710b33441543ac6796e6fc5cc9b94638c38c988eb11f17b50ccf31c33cbb84aad24c4d32ce14634d230b71aa344b393a5e832c2f4a315a6544f891977262684b720412a204bd3242f4d5081344cd6742d216e35d2359c5cd1f31650c48d49048c2c4cb6d4bdace50c5cca1866af662d4933d7d0ad1731795ecb598b2dc33c35e6799619e42d6959c3ac675770528b75ec6582d4cb6d45ed7933d4347557)
(br 114
(k 9 15 0x3622d4bd85a8204b51c25e97b0438b133c5f95ad68bd99a36242c6c58b0cf2d417eb3af6be8669d609199e5e89d0d319e4a8b104087589b1c4bd2fc17e2c2be9020b36c4b917a2c4cd0709a616723c858ccaf6d78b9a3e62d7d1671c62ce35eb98dab16be96b16748c7933c1a62f61024f8f248ccf1992dc5899a0d32fcbd2b5570f90d32b41e41e42ec558fe147254be96a12a4644b8b0906bd8a98970f631e54cbb0a528e5f4ab2d6b985d8b9af6ab95a0f7264bd33c274568cd0cd1a6ab811f2c24a99e35c58afa5a8bd1d65ba86051cbeaf656855cad2942ce2e63eafa5a82b5616b42ce4c4b096a2864b97a678d105ed31292584ab3352f0b09022ce528b39c22642942d459d7d2dc16ebd9332465f4e12742fcb080fe4f90217d1e4a50ab2464bc2d487264cf12f3842fab085384b97d33c30a9796e10a25ca559d0b2b455c5850b3346f4d08c58a994735ed69a10710c2deac210e918d083857d342b0ae6061585852f215725d4316308155d312f4cb)
(br 102
(br 180
(k 8 15 0x11f54c8b835c585a51a21a4bd1a66496a34c490c21a4324ed25459cb907c8ba3247690a0d334450cbd2245896e22e584255991432ceb88f92b465c192a1859d7134a89b3a33a2e2b3b16316675370285cd254cc8f95cc2c4449230793e56d0568953e45eac26a85899d17d08fb32768a18ed6b447c510b0b5a348d525411f2844a971069625cd0b89420ed15495674b68c496d6b445066cd31da325ad2e23546d16117247cf905b96a2c4559a27982ce50cb15c42ac5a97a16e2acd10f21232f427cd3224cb)
(br 60
(k 8 15 0x2cca98ab26e0452c4e2a622aea18ceb5a26250d630b506b962cc8af1572cc55ace16a67c639332f616a1722c45590275ac20eb1da428f34bc1562c49182054333c2d448cef3cdad2b44c448c35a98962408ab1993b4cb0cf0649d6428718d319e192559232fa2c4ad19631635e62c6b9671675ecb1867aae918ab3cc1b465813e428f348dbd0f3196449daa481661195dc1aeab8b308f59d236c448cd8891aae19ebd8ed6641765b44f8b69622da59a46dc912a48224b38b3b220bb225492c2ee827d49112e699d254d50b096a2fc5685989504998e4e8b58bb27c27d230952bc2d63783798e48cad09508f2b42b4871572465ac9f19f24cbf09f2ae2cc55cbf34c08f2d6c892367c6393304a9dabd9566a82cd670af47c2bcd73ccf9)
(br 48
(k 8 13 0x34c15735c34d3142c810ca91242cb534cb725e1c62d642cd32b4811426784f8cf0cf34cad1a61ae5a8698b55b52302d4cf34cb90b52da4481a571284f305b850d192248317e2863cc32a5f4b70f327d5734cf90524af18e2ec5a9e619e978b389f32c2e4b73b45cc464cc8c89991665092a1b42e4448d305b96b225195c40b313e13e698b996e8c9122fcf935434c5185b9723544486a942112658448a15b4bd0584bd1f4518810a1146428de95a31642cb597b0c72c23cccf0a199e3546d64c2ceb58bb09b3162ecb5966bb8428a10a713635c35cb51462859f19f1b53f05baae1422ce598d73cc6aa4633229226e525572be1776c4cc848db1332a4aceee85dc56a862dc16ecc9aa8c96d224c9)
(br 204
(k 8 15 0x232ce865820465a2675af21128f93757ca18be93108148c688c912317b0bb5dccd9ad32448ced2240896446ad9d354224cb57d6704e88c962284eb0798eb5e5a10bcb429f923081292246508c96742551912319233d490d51da1aa91b22cf8b98cea865257b0a1aee10a6498e0c933aa19d634c89034d6722439a448d350c50cd13e553081131624448224d5464354c90b98ad19e648d10f9262408a10a11924498e1233226a8a48c8b1659c509793b57b58c11219e409ae0d72fa5b8d78f90d748cd09aa8c85ec978ad33c2c427ceb08133cf31a12ee6a8ed0d711e919421da35433c918b71f219e769020b73e4d12fc2c4408851e62b42cc112d799b50d770b708128c11227c5b214eb0b317e35d231431dd5e5a13242b41166a8ed09b13e5e91203796e246409311249d0f92ee688316a1aee29259d233244c4a134d57)
(br 216
(k 9 15 0x354d687692a2f42ac28c3b4ab2542acb08b18b755c6597e9897a1962f42f4b748c32c5b9a6498950fe1ae2e83286b8ba5b8b39611d61748f14632cb50558b096a7585a9a63b48515a4083e81f4b715a1aa1b5a107d0411b5772624a885091ac221448d49204c900c4cf9470c5bd584a18585bd59c50dcd0d6a46354a3a923e8795672921d61deb094977448dad21448cbd1bd05a9d635a5f5231236f467ac2524812c43242e8678758d32dc33c655570a7146b3992a4829c69a920da5a9da12316e32469a926a83e8168648cad68b50ba3b48119d35a3b4684bb9aa4c49511323e59c58cab85ab129897a03ccc97754933a3b41da5a9f2163324b3b5a1962d4bd16315f6b51902ccf90ab96748d49464d50c489048ddd52434c2e834cf92dc2d4ed1492c426c699aa448225432ce584bd0ab1a434c758b11232ac55c5a8ab0b534c7657d3cc4c45f8b535a568af16e6989795635a48d951ad6747657d33c1969191f3ca5e89199d3b42d45686b943694f92041265e88112a07d5c44086d48c0dab083bd7150cb38950b72f5770853ac58d3132449)
(k 9 16 0x13f54cb1b2a3b45e87cb8a19658ca4b4abc81e6918d51da2f489059d23225af091912c981daa48bd2247b1630d557cb308118b292754bd9126787995f3ad8902d4f97741e6ee8f90799d628e7c9a22c4649196b4be87c8cf8b52662c4204cbaf6d6816a7c8eb1625edad3440cb0cb48dad7647c97a09510a205ad325a50429f2ceac20ab1f41943e97a0eb1f5490b117e1da2c4ab04c4293ac9d16a408f9032cab2742ac7d3444a82fc3acb7204588584eb2ac4a8d2123354b894214216e5e895324102658f934e09d54c588a10b10558bf2046893a0fa64ac27583ac7c8bf31c759021a49d0519024a84c4953244c42ac7593a588518eb285d502c4eb0409622f464a46b093117759ca982ac813e5330f3192081585231231e636879850a46bb8508c9162678689f23229885f5613acb50f307d32442c6a8c999272c42daf2cc1426a8eb0eb3245eaee15a1e65c4a10812f4284b105b8f320495161163286d18ed324cf0bf2ce3bc3bcb39e6918b1a621023cc6a9f2bd85e8204c9162284eb0bf48c20464a6206d2624a84a9022c416c1e6b8a625099e2462c42c49199e2465e91e0bf204344b50d117e4e8ad3e557125c9))))))
(br 90
(br 180
(k 8 15 0x14758459cbe86f51f62c3e8952ec5cd7b1d662c30ac25e81c434238b5ab0a3a23a2f56d0a136a768988c5b122c438ace5e4b0898afa5e81c5614741620e2325612f4bcb5a35a614162c285897a34d670bd3456d0bd057d67316448a38f2c2842af2769960ed2e265876aae56833ca99c23e428c6597a23e0cf3e447ca3064d1f54ca3b5a35a5b8cb6d4ed1ad0c73e43843845e99e17a6ba2e47d7d0d30ad1c67c8a397a3456d50c344192688da26e11207954c4a84aa8e678e147ced09518533c7c8c71c23246595a3b25b425561474f3)
(br 60
(k 8 15 0xcb0cb372588cf15a06497d17d38cad14a13f2b45d6f40eb724d71f45f49d08599614a678294ca99664adaa48a9823ccf4bc1e6698479432fa67a920cf59c2ad5302fd5362c33c9193f17764d6708719e478de854dbd5b5791675f54932c2a657d85254ed09302c2abafa51cb695a08f2bebd96b16362c28cc98a994923d432ae7699e384699f20cf5e42463acb10ab3b427476902102679960eb2c43e89d01b4a399e8e89d265610648cf1daa481a133c758f963d6150c32c48cd70cb3ac192204d088f9daa199ea99462ce1f2718a19a62c218b1a6b09531daa199e568919a64fc638cb17d33c62c4a9ae2464fc7c9c2b08b0b0a09f95ab38ed524584678c90cf30a768768c93ad530ad0cf6d433d611675e5633cc1c6b082da639c63b5674bdad)
(br 48
(k 8 15 0x13f12330a5782554316b28611e5ac7b17615e65a2628655d1f33c246408cf2ae5f8a18cb31c1e65987c92f31c5d82ecb598e2b4b70ed09555c474be8d695aa199e2f4e10d6abe14667af61924d98b0cf42c5f96e0c96acc5856837a98ac655cbd2da85a5e12f31c146bd99ea1833cad0b896e33d1d1850a52056d0891614fc528b1a62112b697a6589785788927e659da7182a8f704a96e50cbd0b71c21e6d686597a4e832d3f1612e2644bcb268e8678f31922f56d35c0b0afa7c9772464c55719303593ab389fa6e26c6b89fa3e79835a474bb2165b93218f33662cb597733cc9823cbb2d67c93150c0b74fc91b5a5c4c28ab97e56816e9f8c917a2ce918b30bd4c47690e44c2f4bf32cd3)
(k 9 17 0xd1474afaf23b42f27691d6d4be84089d2da3e59535a32a36a8e8798344f31623245e9d631615a2899e0ad33c2f43cc9d3add918b15a9f8698d717a325236b41d648cd712334c67afa0bb34c2ac698bd15ad69f2b08bc86b4b71c21027684095aa48408d15b43b43cc6bccf1d648dad17a44b121c22f468835d6d07d5f43ac2c47d14a16450a3a162142294409ae17a688e12741928e8bd1b435065902324ed0811572da162d684097a6b8ed0cb16e2c432cbf0c74bce31ad17a7087c8b716222e2c9a21022a62dd4316d3cc204cb1314bcc917432c47c9897d2c25e89d0b09d6d68528649d6b685f54935a768e20815845851d15a2f433c35ec589d3adad1da0759936b4811422f56d1610e119eb094913a75afa0cf5851d2ee3b433cbb8eb067b5a76ada288584d696d1da28a462c65843e8b19532c28e86955752424638433c70afab08b0a3a1733164e8c599ea9b5a2e233c6b5492b40a999e3169192f6b561019e65ac24bdad5cc6d5572f4292a18b9949316ab9daec8648d31a21d68e85b4f333c56838497b2619e7985b4cf3244bc33cf33ac34d236b42dab397a2864bca49da3685e9ad0e30ba1e64e86b4f334cbe8519da2b4811c214334c993e498892e486f567286324b087187098b31eb3838c70b161b538c6bace34d571570b70b758db50e11a635d6750cc296106797704096e97ac61a1246b385ba86ab8408e158414ab3897a625847112f0eb584995f42c69881022c8b10e2225b559ca198517d584cb2f4196af83ac810ec8c598f4fc7c985071384492f5616b40cb4fc59d856b46b4e12b4346b19372be5cc32c2dcaba86a485b871a5e14e798248bd1635c448cbb8679236254932d670658f959d9116761424655d49091a926456362c19e31669aae8f9da1a165cc58d302c5b550d630ec86d33c0c5bd0eb6845c432cbd5dc204188992cd610b716132d5f475b1))))
(k 0 0 0x0)))))))
(br 164
(br 145
(k 9 15 0x60c312b694a0d8b1a11e4e96a16ab68538c9335950e145c274b6af213e15b34cbf19a16a16a5d8e519a31a2c442d7316756d7d33cad0d30568d72a44e97d0679c22ce6986556d07d6b454c9d0b15f4d72d4324ca85f8409a65f42c4d72d4cd2dd6107f1de59c579925f46283ac7d35ca90a30b314e6482aebe9362fa75858ada6b86b9a65a855cb50c496ab399e26e09f1625a95735c55d332ce3b42cebd9de669e618a3bc31a538ad84e8b391e2dcbf2d4d30ef1a67084e8b695229cc697d07b1e622e5b828d172c4cd0e526467c584b89ad1b1654beb1a0f60951ec1ecb12dc68c58a1631a162248613849d0890ab93e7981ec9f3241e4be9626688582fd53312588589e633e4fada5a9ae8d82a472aa63c455c33d532d43242a4b565459ccaaee0cf2d45fca90e51c233c4ccb159cad8548cd91e1e24faaebe852815e5a85a823cb51ed1735cb1023c9fb462fcb50b145cb703bcb15f4519c24e845c9d0529620b135d0b0c91533126785b867aa6624d7174b55b42a41e464af22f24c85f8cf2d48b8bea665685f4b391714e1ae1128b96a588205172dccd0ad8c4acebe8c504e8891e45599a2a60f22e62658907917ea9af20cf54cc50cf1a62a653833d535b4adb160bf18d33d530be8d7b12578f6b382bcd7ace2fc62aee5a821c7b2a6649da65864c9d2a62c4c685d8649662bc2ee60c44b625882ccef0b11766b8af1e41e4bf33460c2fc9d0951620b3324465b12246c4cf8cf9b159c6556d1e42fe47aae66817e428950d72ce4499a2758d0c58abab66784484847b27456cbf96728c28d6d04daa65b42bd63634d73c5171320c556c334b3aee12a224c93b4d5)
(br 140
(k 8 15 0xad2dc325530c933454ccf0eb3cc27e56c7c9676b427cb79e616d66c2cebb99b2b6d699e1c233c6cc5b8f31f2384ad06795a16715256869b02bb95332433c1a65baee0a9325530893667c99a5b5951770fd3ccca94a5a8bb834cb51aa33cad1775b43065b8c1a36354cd15318335c6a9fa1533242a65a9a631ac1854d6729dd707e8bd8d33cd671dd5dc33c568fd33c2ecef1ae16a5fb5e236538d354cc1b661ca29c5b9831673cd7d61c19a6a80f26a8ad196528f954c54c2a65f9fa1aa54ccd19360cc90d71fa16a1fab394a0873f4c90589ae549e61c21fa79afa99860d3f1f20933f46685a84499a5b8ad33c17ea980c554cbb9fa788ad33ca50cd1aebe8458cd32454c5299619238ab697d38c13a2b5ad3842b6664cd0b31ae2fc6e4d389f2942ee3c844992659fa2ae19231256c893f42756d15a2141872b626c6f2e632c89334b735517)
(br 155
(k 6 9 0x1aa324354b75dc2ee6a8c954c34cab82f654d771e4d53b4c297d2d46a8c71a217d3bcd31d6798528604a55f42ae568b3847aae5ab2a16a5a992799ae15a2ae5a98e35435c6a97e9986a8b73450b)
(k 9 15 0x18328e54c55c9795363415b60dad19566c4bd4719554c0d745d5b354cd0a71d64fcc9ada27e64c758a90a956ced055d0b25e8b8cd19b25e42d331dabe86689f15b038d1b1aeadb0615b27d476b460ca38ab93ecd8b3a5e0ab9ae2557d2ce2b4b692f42c35c0ed1e5af33c0f2679d6a996a13f60c2b65f4bf42c979470e2ab63ad533f4242694b70cf35a1f24c47985696d42cb70f919ea996a2ae16ead866aa66485a9da0629da9086596aa3818e19eab921654a717721610b3245bab619542d3115b10b59c51d430b7132ab8f33e40b3aee5699b50cab8f333cb51211435dc66c1772b44a99e2dd2156c33cf3067b9a3e5573b57d34c1312dcc6ace32cb514a2da688d505a9fa6785bcab8d798d59cad96e8bb120d556d830d51572dc9790b3246541fa64ab61aa0d745cb761435eb686bd6d294314648b53f46bccd33d53064af22daca8334d51891aa558fd45d471af09f2ae18a2b6ab99e8b814a67b7a2ee45c314cf6556712f13142c35e9790b33c5cc2ee1eccf0cb42daf0c9216c1ab619245c67aae5aafa1921ae52855d472ee54c55c294648569a6b3a16538294fd28632c5399e2ce5e4ca8d70d19fa6797d0294fd0a75f4cf07e94a5f4638c938c33c2c57d0a3324cb42cb51aa0d519e5dc4eb1a147354678c95b4669a217e14a2fcd50b138c162a38b68b1294d70a52da089354cd04488133435c538bf294102d98a195b51cb53f4cf0e313628ccd4bc8d8669aa1773556d0ad93138c38cc72b414e679670a513e6b9fa648324529c625e1ae2fc4789514e7e95733d7d45d9b17d2b65dc7e83067eab62da71a2e33619a978529fa5f42d428d4316ead99e15b3067e87e9465ecc696d3542dc2d43e87e8a3334cf1d61a21fa6794a31a0cf294fd1d6648c68fd3555361cf1))))
(br 156
(br 173
(k 9 16 0x48cd71a64c89b8998b548ce10bf1373849f0919c252835c6997e18e35c6596a8581e52317e34c344f1354142708d50952426996e1a61ad34ce10bf2947c828eaf96a0d32d5232d667848c6986996b26499a426b4d52b435c734a387352357c9706b89d26435533049abe6897e16b48c1c6549332fc2fcd15a45ac39a4c979484688c734c1aa34c51a4618973433c6d2664c85e5230d7051a46678c77342fd5f1a6b59422f223632c47cb70b75e55f035cb742d3705b87b1966b8cf1c29185187c8b995f54c3129ba1630ebb96e3462fc57cd35ac48416e909a616eb48cb51c61d5f13e152d68c2ad668cd71c215e2365f95f34c5e4b599e91b9a5a86a8b508b132bc825457a16689470e6a420cb735691d631d6b06b5471ad57d79045aa657c4857712116ea3b0e39a2844a8bf18e116314a35accf1870cf5e43bd6b48cf12f40d12950b16e16a35c688714b52d6678274b396b344d557c3440899422fca19f25b85dca115a2be4099e2be51c2dc7b2d632cbd2d4d305e8628bd14a9083447597e8585e8c73556b3c416e6987c8d705b9ae5e8cb0a310b32ccf2d46a82fcd695f3553348d6d0b719e5ac1aa38c9313e1762d416a5fad66784a85a89d2fcb70b72a633c5f996af82755f0d115a12616e3d8870871e45f9522f5690af95e143254b713e1471ecbba3e5a8314548af95a3c8132af9aa2a45b8ad099315910c996b57c3d8b391f2dc6596a0a925419e568f21ad2b45a912b4a426985b89f08f96e16e5f89f5dc33a5bb060d12dc6a8909a716e69abe9b81e4315830f9146b697e15a27c27ca303547918a9084b8af8f26b5332bc13e5197e18a295690909ad2bcb517a6585a4cb3842f415a2bcc50d518a2f4cb4844f8264cb18a35a4d89f2d417a18b3e462b4e0f26aa4215ab48cb2fcd3169044a42578568cb2ec15a2546290a518164cb2d4cf48ced)
(k 9 15 0xd117334617e372c68f116ab599b59c62c9b879ae62e6af8346d696a2ce32c70aee13a1f25a4ad6545a45ab0e91ac22be17a5b476ad2b181a217ab08ed5dd370b71e61a11dabb9a6b485e4cf3c40bd33c2f5693c56b50c6342f4caad216e19e778b497a266658bc8708bd29d7348c3e4568bd0ad5a42f42f57948cbf017ab9a466558d2d40b73b4cb1ae1da5dc2f25e8c49a13b5692fc3dcdfad231cef1692fc5a55f076ad22b4cf34c3365ac6599e19e529e21560d3384a70ef2d61de99996bc97a8d98b1960ef6356b35c2f42f4d30611326a97e14e1965e96b0e1056ad66a8b597a06b2f4b5634cf0b5055b1a31a5a99e3bc3542d4cf19134cbf0ef0cb2fc634cf5a4ed48d670bf44c1773369f8df9deb483b4b517a678b58cf0c399e5acbc8b71de31cbd3c5430c71ca2426287095a18f6b4b502b58d13a6a84e9e62462b4e14cc31c332528d5634d10639aa16a6b85a97e342372c29421bf63c5b8a5344bd0bd0bf31a9f816e5a9a617642cd70d314e708c68bd3552305e92a38ca561c1d65f86882dca918eb489d2ac0f65488931621424690969644639a617e14a6382fd21121314639a63c848c9f16e38c34cbf1c231cb53b53754c5b43e5211da2a66396b0d516a2f2344bd0d52b450d6b11b2c664c64c64c66d876741ec67b2ea19910caa3eb996d3b5690d105eccf30ea19791432f2b49732f428647d6b2b433d6d3c40d32d6b9a3e05eaf65cccf1dabc85a8ed5fc47d6d57c18a1aa65a661aaca82f465b5abc833dad0bd35cb548d47))
(br 152
(k 8 15 0x1e61c234c648cd17a9185ec1fab9aae67855ccd17b55d7333c55cd748c19a7999234c17f2e62b42c4bd1bb2e666ad29199618547cb98d35ad470c4a4663d670cb91f0614d699e7eae632d4711f5ad63034c33cc955cad05893719aab96b2dc42c2549199e7e82c5231232d4648d332d5b16b19605a96eb985ead222e6594706b8d35a4658659e2b582dd8328e5ac5ac336b59e2679faad866d6b59c2f27e96b58d3f1632ae5ac45c669472d615a3345aaeeb48438a316a334bd0548ad11716a5e8cd5a57d05f423c16e3daf64bc56ca32f40f64799a678638b712f3242f45185199a679c619a6ba2e7893717d34d43)
(br 176
(br 159
(br 90
(k 9 15 0xaf86ba46b687c8613342ecd189d3ac0cf1e5852e27e87eb621921e6668b68b68c2ea86856d634d88d88e12b43cc204a999e2ee648c29627e88a16963c76ccf33c953ccd363c31ea99924bd7306bae615a316b998f54d23065ae6a3876ceb17346cadabe0eb2d24dd7717333c33c5dccb0bb38423632d7734c46cd748c97865865a461af31ab99d656d5f68c2e60b36bce304aae66b99219354cd0977173316c7a321661625b44e9ae918658d706bb26adabe8bb5a3c64bc4e81c6c68678e361cbcaa62be9795a16210267835cb72ce2a64bce3324708d792318f57cbc83e58b6c438c70ad2069a3662d8f68cad117275ad035d8f5cc67d530e362c1f2c7b0e1c661c5babe35a4bc78c32ef09696b497b1ed1ada1f22e233c978698811527cb0e12a6b4b89691532b65e4759526482dcf334432c34433c76c8d9e6d6b1e4bc7cb4666b8a15b30e5e461da154cc78a9a8e117324979475cc51c46d6915361cd308bae60cb64d5b30e5e4b38adb46af93708d9a633c28e8d88d98b54cd718b2f22a66b9d60b98a754d791ad68cbb9969197a5695aa98cd18b3f4b6833d5328e35a54cf334c978a99f216e698d73246786b93e0cb6e4b9aa6167334f918b38523066a462467eb4a2da34d911530d748c6996d61c20435a2daa9902264cf0951b16b42dc3d8bba4627c335532a4c91c20eb3f4669620eb334f94640a99d66498f15348cb704f97635cf34dc3241ad1ec4f8bb99a196a9992548a98cd34454cb6838ca93f4669620d31e6669230ad5b4f95a595)
(k 8 15 0x53992192e2b1a067cc91f28bb8ab6835d19065a3234d790e15a425cb98ad0ad38c5cd8f1c634cad0ad57d791695b4c96b4688688d318b2160a73841ec32ca75a4254d32b4759921a64e864adaca85f8b9854d1725e42d8d097b0e22eb9b3e1c651816e91af2759920a738428ce31ae32c29c32d172fc32cd35a4bd2a426ed69190bf0e107b07b67ccf4646995a3ac15f6b51932ac689b97a72842c5f8c95a433d190c931a16e3f833d1926e32a9194616e75854d791961521627cb2a2f25ead253816e858f334cd13343248c832d5348c4643852363c63c33c70a462ee63c1d667a4613e5dcc9075a4685b0e16933c9186b9920c948ce1654a70cb23235c5f8709921962fc32c5fa46324d545cfd))
(br 161
(k 9 15 0x2acd095312f0bd2dac796622e31e75b9625e3ac8bb5e22e3ad930bc99528e17aa996a12a6c4659a231e54c6bcab0b532d1719a67845d9f1de19e2a46692a28e5dc0fd33c6ab5e8b82a5175b5ad15334413e8b97ab485a8cb1e608e96ac799e1f2a98c78adaee1951af68d771e635664cbb8bbb2a68c2ec6558b33d8f2d57d0d10d154c6547c88f8cf5dc19ec399554cb55a4d31871335f430e4c834c8e8c73e4758d70d89a36b4334f9069ae66bc3acbd8d361d1d33cb563c39475cd1838cab1c24759519a5b835aedb2a67b5e13e33c33c568dca3aca9a6192334698cf61cb50ab4cd7719531664cc78678669b31af1af6cccf1920f22a5a11a6ca86b8d0ae65e58f2d406696a5b9f23ac3346f4264568952e28e8729713f4b533d8754c1fa61cb88a9995394cf03e4cf3957d2ee0bb3165a8cb1c55ec25d5763c0b30d6b1e4796a708474cf38c15a678ab16e32ce56bd1746430ee9856cd18f63ac4cc5e8698eb2d4ab0bd34476cf35dc3243bd8754d37)
(k 9 14 0x7786485aab61d65f96757c57c67cd707198e29c57cd7196d78af9922b6324759de1d65fa3218b2b66a8e11de2ce35e778d78d79dec599631657c32cef35d230c18d12f64cd0b085ab63cc4cd23123216b4962306344d50c91d6384ad8d7a460bd3ac2dd2361c2463ac42cad654a70eb3443242ec5fa4618e35c5f89197a1ae64ab617e2f4eb4cd534dc18e8d863ab61661ad5e459ab671856cb735c23a7e9d619e2c421d1d32c6b438d1d0eb0e31d68eae6568bd18a6b4b8afa23a1665e8598bc8b338c62b5ab4855c255694742dd6d0952f4b89ae0b32b6708979c619612a2c4b335c2be8e9871335f416e8e86593eb99d65482f458ad2152b99fa0c19732d22f5792d453933334c91730598cf5ccb496a065ae68e8669f26886445b8f34845a82ccb546c2d56961c16a32d5b09096e23ea98ad996b982d51d1961966682428eab654cad5a456c5a82551d5a51b5e4d30588b70b726c1ad2c57f46cd708bafe0b113e6b9856ed7f17a998d6af26583ad872665e42acd5035addafe17aa9a66659de1361aa778d70e11ad09d2da5f4b119a54cd709d2666a9961532dc6b4cb1ad2a635a67b2a0c93f419e7e8c909d3cc5bb5abc9d6b985b8cf0cf35413e2bc67a2e6586684c825458b5a07b5fc9f2a65a96e0bd45ccb1aa6b83f5793bd5b48d47)))
(br 180
(br 161
(br 120
(k 8 13 0x35a64a8e1793365c4bb97d33c1712f27e96d33d472d41792d4fd1c5334648664cf2dd6b0c93442ee146cd95307b162bc8a987eb36458c499b0a32c56b1966797a2d654c344cf077aa633d870d151cd50b10c72bca531c588ad17ade8a3af66a8ad8a3af61475c42249535c5e99a1891aa5b9a20d12a65b9ee16e16e9f8d715b2f66385e89f992669c632661c2546a8a391e2b651b363265f46b1af14766c7b08f2ac2a6459770a55c45597d62c4fc6758719965cbb99f5ac17a2c45190623d7b33d17)
(k 9 17 0xc718b2ee798314548b519a768d154c32c2dd5307b13e22e7195a2a627c2a6708f67685dd175f451ca9ada09f45c4397a35a6545e8bb867aa6bd84fc77912332b69aa2a6355d30d53dc0a335c55a2e31a332e699d35a332b69aa4f99a31a1da35a5ea8e5ac2fed685e99e35a4fafa19e19ed797f5c41736b4b899ea985c5171ad0f62fa58a8e162b58b88bf8cf58c5c5575dc17a655730cf63437ecfb1619ec9867b5ea9b9a28e54d7917b35a19b6b5531ad5dd6d2d41aa5ec658a38a39ae4f84f9c21ae67a2e051ae26b8bd2d4fd3242d4b58d50cf0d75ac2a65accf2d46a8638d71961aa678b145cfd0d69c25687eafa02e96a678a9823ccf3556b0b10b8ad66aa2e1aa35cf906a8de09533c6ba2e2ac2c42e96a5b99a8c86a8a916b2f40f213e6795a2f415a1843c95ade8e11ec7c84f9531e63695205b8f67083c93e4a836ac495a2845dc798b72a616e4f9524486389f0e12265b8b893f21cb390a04f95a3c9967681da7995210a5b8bd3445ac5e55328e0cf3545b8891967685b9a26686589f0bd16d17a7c84f99216e13e62c8fb6a59c659daa98558a982b5533b47c93ecd8a98ad99b2bc67c2f2cf87cadacd93e3363845e8b747c23ccb51c54c2b457b7e4fd6b07b14723c4f93f09f09f1ed1f3cc3b4b88224ab5dc5c4bb9e62b6a382846696e1762dced195044a427695aa98b8ad60d19ad071484b895adaafa2f4cf2d4d3))
(br 159
(k 9 15 0x1fa3cc23a2a4cb0cf2b42c4cd0cf1790cf2d4b122e7e88b8c59372e6669aa8c85ac5a9ae384654cf0b534c3cc678bf0f31622f4d705696a3f4e105a9e62f45b99abc85b9a21a611b34cb519e336668bf3b51f0b722e12332cb5b464dd5f2ce0b730642dad162549c63442a4d705acd72d4648d12fc2c4528c50b59ae648bd0bd344f1012a7696e548b385b8d754c4f9830bd42cb52d66982d4d10b12a4b716b2d42be5aca93242a4a54742a43251716a56866d5f1a22be8b96b2f41a68596b3341eca98cd3b4cb0af99a34c5f85b85f8c196635cf105e95f3356b0cd35a332b69928b8d11da6a83c4cd0cd3243846b4a99921ae1aa5fad617e85812a7891917e38abcad6679161921925b8e10d1ad657ca99ae16b6145e97133cb505b8cb33c33c32cb311b1bd284b997e6a85b85a8a319ad18cd9a32fcd745cfd56c33c6982dcd35e40d746c1c65a96e3f4669921c619e2c4649fa0d72c4d50d68d5254bd0599aa669e20852d42be3d8bd192588cd32c11f3b51b1962d4669a6ad835c2d4fd1aa1fa64857cb532c354d356d6d016ad69623355b246bf823e588b733c6488e858b5a66ccb0789626a8f35cd47)
(k 9 17 0x19a2fc71848ccb0cb3165f95f59c46448c8c9527786b8d506a99a7789f0ad2d65fab60bf09f31ced050b3a1dad697133433a668c72f4688648d105da422d4668eb3b4f318f05f97a334689aa51834c639da2946483c9aa0cd35a6aa660cd355952b4334c38d11aa2422426a9da5b8735ad0a961c9098517a7e82b62c5830c19da62d8918335460d8f2dc354354d305aab66b8eb48c3546fc6a97617d1da63d8b19ac48b99d679875863d912e614ac58eb33aca8759830cd62d3306ab7617ec58eb09b17314a62cbb0c919a7596e76aa619a16a31e664fd04f952668d165463d3342d574dc31c648d30b51732f2698b88b69526499604496a1da66cf934c34c35a698cb3b478af28d82d66999a3c4d50c716218e8d88e87b14a21c5899616a1a235a718a98a935d1b0b51a221ccb1aa17a1aa2c46bae27e8cd863860d172da599aa1aa7e99a6482a4768b532c196579aa0a932c19a2c4a99962fe8d96a1ad334d535c196bc9de918688dc9ae0b32546b8cd3243f45b98e18518e7e99e0b735c2f4b696618eb58d13545e46899605a9ae314b70d72bc638b31de0c53f4cf033d172cc334b69ae6a822d7932cb13c43542845684f8b70ef16e56952768668ef07919a7699615e32cd10cb95e66c6596a69ab60ed46c1dab899b027ca90b52dc33ec284fab64a9da8d9a60cf35c709fa05acbc985254b514e5882c58529422cc53f41735acbc9fa5e99e34c668d13c4614f347d47)))
(k 9 16 0x3ac16b33c6aa3e33e3acbdb222d6b99e261c67cd302d4f934c6a8cb16b3ac614d09faaf9230d31173f435c8d857caf19e658659a65a832c32cd72d4354fd2f6918778e30b73342f51b0b1058af24599619e8b82cd17354689e2ad81fa2b61ae529965a86a854996648322768b50af9626b996196648508b39462ec669aa9183ac659921fa6b8f302fd851852ec2fc5db3235cfd0c0b0a196cc93a6aa32a9a661d617a36e32a3257b5cc6983248b8d53c59151c3542fccb28e918cd94757c97aae2d619e5a85a9a611716a22ec596b0eb5e4cb0c5a2e6a816a67ad60c92fcd7af20cf62c5bccb45cfd46445cb985a82d4cb35c6ab4616a5cd6b03f442ccb1765ab463b41521f2cf96a3f56b59d5f0bf0fd1aa8c85aabeb19470e306997e5a82f4b535c16e35c4f8bd2d47699a28c67c789aa08b8c8b465e4d08ed57c57c438d317e5cd530bd5acb5064ae65199616b2fcb99d60c89735ac5e5a13c45ac162b599e8c8788b997e465170bf57c35c294d686a5ad204cf0811d635cc915f3425ccbd2d4fd56d3f1470a3992d098931e342342768c907b9ab67c19a67b5e8baa6192b58c798928e27e35e156d096b1a267aa67882d42d5a108b334cf0ab06596a22da318f28e14722c684cb1a128ead8429a267af20ab67cb3957684c787ba8e67977057b4219ea3ab68b8578ef18f1a167cb38cfab6679775acf11792e669b360c4ad60b56b4bda8e2d62f6a396ead8d361d43)))))))
(br 142
(br 180
(k 9 15 0x6b45e86b4952c47880856759932c326255950957046b4caac22c6b6854dbf05f9760e133ca361c664638f20bd66ccc86497e19ec39160955ecc999b2bd9d3f5671571ad58c35ab08f30d0ac6abace6940b76b5612e2ca8c485eac23cd6d2d40cc97ea98f732c59ca09e615b1e2a99aa9985e835d1b0a932d6117f2c25ac458cb0c298722d5b063ab613e584d746c584f72c416eb08ad856cd55ac5a85aa3658b220d36541926382c24a96a6b85a9a68d823c708ab31c61cc91ae7e8578599e215e46cc71a66a846cd73dd830ca96a5ac758ab05e8c519e5685983bd6b34cd50d72dc1de15a769a66583f45b9ae196d28568b734cb556d2151c60cbc82dd7916a5f87b91b12134c0f7236c787b91b57cb516333ce30699523dc5ad213bc46c3166996e35c6a97eb0825ce31ae46c6a88db3a0cf50587674dd82f54158446cb53f4504f3017a5b96ab08f362416a25c5999e33c971462a4458b50bc96a8d9ae1c216622cd704bb32678708c92ecef0b50f116a6797eabace1ae1c211b60cd70ef17e18d2d4d759d575fc152484d31630cf16e69aae0f22fe788bfb0e58c3b4d33542be6b88b2d658cfd56d3b0e307196a6599d2e61a61626b8a39aab5817e6b82d55333cfd47c3f4658b11711f2ca8654fd60c3e59107e8d360d850ef1963225b4ca8c885b97ed68b89ad60c45c5fb0a7eb4e0d50cfad645cfd2fd9d0648b565432ac194616a5b41c6648d7654b10a996a57cc18355910a560c6482958335d170c599d3542d4d75acbf46d5b0b7032c6b995714b546c79ace0b13545accb1ee1ae1e26584a8a93242c46596a1a12e28b88b8658d51ae58ad61965a8ed2fd5b5fd3f)
(br 144
(k 8 15 0xb51da033cb555c5c85aac6be8adb0e0cf3b417955d7d2d4c395aa18a38ca96a28e5ac3e458cbb16362d4333c35ea3ab60cf63ca3aae1572f267a765aafa0b751d910c58ab50cb58a1ab654d875842ae0cf3f4b5ab69d82b66b96e2f4658d30498cb1462ac5085a94a116294b166c1c41c56311a16a5085a94abe99e19e30e5b9a2a19e22b60b519e7e8d34ec54c56cb515730e634d35855f0c386a9da1aa688eb2fc0beab664cb53f4ab8d535c33c5a8bf95716a769961aa1da659562c255c2ae2dd7d56c55d5f0d52cc5f41e634661cad1792b6ab8bb98b16161caf9572657d2d4cf34d49)
(br 126
(k 9 18 0x2c5430c91473546b86546798714761430ea1b1a58b3e1534cd910718d72cc5e4ca9872a667ace8c8bf0638cb0cb35450ccf2c411766c5e4cf50c9d8adb0e4fd67058aa64ed9113f16b2a619ea19472c497ae62e64cc54c2d69fae6ad9572fc30a332c994a332758cf0325534cd5b0cc8bf54c56d6b2ce58d3f0b3b32ab847cbcb3ea3a32b689993b1920b151cb517e19d2d65f8c88c897e5a9672764bc3546b8e34cc16a71a8eb6abe0d72d42c4b383c5a556d3f05fa7e1c94fcf125ea9830e5acf12fab3a86b88628c90990bf1e42fd9f14617e6ba2e29c33ca99832d42fc355170891920cf35cb563419ec68c961c3257d59c3146b86aace17d08b93f35c53b0651835d172fa1795f4c693229cbf18d1de3545fa5e64ae60b31ae4bcc91870b745c5f48b9925f82ce33ce12cc02458d62c3c8af4bccf38c6586784882453f33c3c9c65f89f87916725442c64b066b96aafa92192524b68718b31ae19275ac22be524525572c65acbe8a495765c524332a4aae58d8b0c91872d6ce8b18c95f5610a9a7e5bcb1ada2c25f4ccae65f8af81e44096a0f26a840992b085fadac885247933217b28c30ea48f22c67883245eb7a1bd3257d0e0afa2f25f5bd2959903ca925286d11a214b09922d45eb426785f5990beb32bdaee052af2cc82bcb796633c64b2ac98b582fd9d326b896d4fc354648d58d5af635ecc8d085e97d5858701648d0792b57d6f4cf16f0c933c57b262fa292674c897133cc98c385798764d6d29415e33d7b5dc9fb92b385f8ef15f38cb9833d7d50c25455d711770b192a332deaaebeace1661d6d69710ea99e362b884e9d6beac20e3204d28b39a52f56d2c541)
(k 8 14 0xf725e12f2a45e996a38b58ad25e55cb0865858ac24bd470679eec4ada3125dcc796b0648d7b5acaae661c59d7d2da34d432e22ce19e7b9830bbacea197f1c52a65852f2ae30e18b32c709b14fc4fc8f2fe2cc62d7918b59ce34bc1d64e8d755d5f1950bb8c5ac2b387597e5b8a195a1ee6586baae2ce79a320f360c2dc32cadaae5f9a6a486647b9713545f5430cf1bd2e2ce833d575f4c486b83bcab214deb0ab38b38b385a8afa66a994128e658cd8332cfad62d668a7e4ec30258a8e504266b3aae6a8a385acb38b167d3f46c2b46a85dcadb3622e2d46899e50433d8759d435b4f1))))
(br 182
(br 120
(br 106
(k 8 17 0x9f8d2b3e1624e5931874ed5b1c151ca198d09c99e2bc2fe7ba922925fc9c95713f27622c48ad65f9430918519c55fd4911b4fc4ed6b0a317e336a4aae12308533ca316e19957cbba7e55d39286b382cccb0ab31c5aca497e899a23862ce6399f14734a4e57b0c72c6272cf85f9632cebd8cf889ac6d2ad62c67e851d13286b4a821ae44c2bee28c2a8e16735d2352419a6bab608b11b28cd71362fd5314719eab85b8bf09b16b2fd9f1665a42365f85fad62d26bab69f835d671632fd41059cc6b366796922cb591e26c33ca30a399a558b495e16b1565cccd2cc5a4cf828d9b59cd715b08f33c8986695e67cc750d1713b139292918b5a8e2be54cad9570615673445986749f56d6b14109356da12fc57c28d532ac2acf709f16951caf85ac8b0bd2926696748c4b8bf07b3dccb0ad99213ed096b126162a38588b38b1274524cd03f86f2beb38b1157334b348cd70cd34a6f46655b31d33)
(br 103
(k 9 16 0x59d3f2ae0c5a922ceb18d355d890cd0408893359d034dc55a4c3a422a6674f71492c459c22c8b96b1172d62d587046b0e68a4205d22c35e478b345c23c4496a6683d8479167bb120ce2ce688624b48ba20c59c66cb48ba5588bae6458b58ad9161e5870c399b56caf1533dca317d0c48852d42bcd166ccb50c2fc27c19356d6b234bba4259c22c5ac4585bab62bd210af28c5acbf2d428c28ca505ad5b18750d2115b28c7b91a15b4845f82cc8d11eb38ad9462e9a214617755cb58cd923196ada4215b2ceb59572c65f8f72f539055ccd51c4fc5f54915350c27d470be99b524a70cda8635aa3962bc8b38bd0cda724fca19473144fcbf14729c22ca393b2866682e69f8bf0bf54c8b19f14ea39432c56b19b50c5c4b1312b18bf2d6326162a1ace1622cd5b14354c166a1aae2e650c3355b1a715b5acbf4fc35cad8558b150d4745c33456c24d634842c64ec8f2c418f50d632d6312b395f040afa5ad5b1214e4215472bc62466c6b463cb158c5f56750c162a19674ec5e49daa617354cc3963524204b48c396917158cb110ea39160850bd2446b481334286588ad9265259f17115f2059114959d3f2d408f50ccd33e0912f46f461dc917a4085e99a0812d4448853245245e94ab384786d46f4205236256359cb1504fd)
(k 8 16 0x998eb0a9b3a688d328217e286718ad87e97e56ccd18ea382351b1891fa6ba9218e54c234b99aea187ea822867196e8b80d2204cd4fc8d95b07e91b2ae6697a4f828228c909ae31cb71410a18e25e9a2528504a197a55828e56ac613f334166a49532b66ba3615b35c56823c9f95a2d2c499a31d431173f429ccb2c413b59d530c716b32d410b58d14fc344cb56c4ed571570b732c698ab9a2a4a1616954c59c668f714134cad0ad28c2dc2b65ba2616e7b9670af28d9d13f33a50c5699614e27634cceb3258d570b51490bf56c8b14135c276ad94627e0ef22c9d93315335d5b0d750c2254933435d673f4c90a30469a250567017e688cb5ad5b42d39)))
(br 126
(br 106
(k 8 14 0xb18488a11a159cbd1a5524b882e659d3f2a633aa3a322ac28c56d3b2a64fd2311913f48cbf04897aa095f5ac57c2c56112e8c9731535a4af9632fc12e324cb1ae236236c885b92e5fab608933432c64abe0c93345f8f4ace8ca920b357d2f0669961925a4d751c28e5cccd25e59c2ed8750c1e424460d492bed2967048ac2524b3b921620af59dc1306b4a828b8598a51532825f8a1149149664c395b2be648a99471672ae598778971ae2bd930b58b359c2fce319f32d770b597e2cc4b8af56d1904786693e658ad95e14233a142c48f087962d5304e8f09896655359cb08a9abe33e2d6b3aae2c2a097e2a60cb136a997e35ab08b0a8251cef48d33)
(k 9 16 0x16b51ca48b5a7e8c99e029d3f335612b654d2309714925ebc96b09d93f29c27c66c5889f4648b13328e16b584a748c29d69334c902445e8b1584b3a460b378459c59b926496909f8852c4654b78a4af65a4cd13f29459cbd066ac262ca4b0e67a820b74fc2dc9983469da4259c334b3a160a524454889121204b72d427e27ed689fb0659c4e5212d4bd57c26619e9f859cf319ea494614a5f845d3f2d65e89f844848a921225a99e19b19ea384f8b54fc16b4fd17266a997a66a32058cb3102509690bd33ccd14a1022be5ad0b13f08133cb499a5a816e0f2679025a9460b52dc244bd09116a6797ea08e49692be29250c9d95b05cd3f3328c89fad2a98a983cac25a54115359ca308b0a517aa093309b216a497e1022cc858408a15044ed690b51423d8504b991605d22c9f05126c3da7e1532e65e8a9b5a276b495f169504205952245a48587b56ccd324d705296a0792d45ea162425b8908b51412425e99621657c3cc5ea8213f1412f56113354cab94748ccd12309f9625245ca32091a7e5ad6127651ca494e28e50c46549057d8767cc892f15457c48caf9620913345b97e102c892f4fcb996b4fca993b28e50c978ad97e5248b2d428c32c429432c42c4a517e33450c244bf2f54133c4bc51c99943292c3899851dad61c1ae5a952524cc8f217d17ae495f0f217ab4a821422cc6b86b86b94614624ccf0c52dc438659624bcb50cf9692d57905495f2d4ccad69f85b89f1665fc77877ab62c251d1f28616b2b654d3f161504a494328c162d696b5853f2821aea989d99955ca186b96951c2cd493341de5cd3f1735042a5492fc97916649d60a097a0a0b26625672d42c256cab9532d42945ea8251cb10891721225e84496a08b2f43c8892c4cd4642d44fca09222e44fcb12fc29c4fc14a9f9630a55e45e89f9622b6c3abe5a831d670ab2e22045099a1632be4096a17e59c2fcb3ac65e8c993f5254142ce3))
(br 144
(k 9 15 0xa484eaae4bc9d82dc33ccb56c27cd74e40b4a765bac21da292688b199e9780ed5a4cf0ed2dd3b0cb5255713b2be0c491667869d5f0c52dcb99daada725f81bcb5afa15766c8315e2aebb88d5f54315752419e9d856cb195733c2aebeaee0b52766359b11f0cf63463aa613e2bd775a5433b41563e433eb595b2eebe815a5d8c4ab6a9ad2a182d272d532b65d96b55c2d2bb8bbaae57cb58a1ac29d96e09f2b6a995f32c1de5f55708faee05cb7a2c25a8abaee679a10b096a7cafa11a19e2e97902eca9624ed0c396a5c8c38bbaf211220c33d8b15e7695a1de68ad2a183bd770538ad33d7d524f306242bd9b3b4bbad219e08fb065dced2dcb5ab61890f366ced0f319ec7876aee1e6b983e4bf5ad5702fccf0b52dc2fc2fcb713618a659daadabe9c9a60d716703796635d7f19e7987695aab8314679da2ce698d705f8df9890872fc5ac9f32ced0af0b573cb099e0ad2fc4d9773b4af17a18b2b49f0b533c5b9a63126bab60578c50cb2fced0c38cb2d4cf0b73442f4689aeadabe9c81a6568d755c1daab9671970cf59cc58b3afe5cd890cf58c3b55f32c336b386995a17f6b4589832eeb08599670bf91658c6986b95e33cb50b573433433c6bb0e2feabafac49e6a48a48b08e682fced19e5aa925accb54d23)
(br 156
(k 9 17 0xb718a768d719eb38bb831a6a9a23b55f04ccd557c33e294af9aa32c6656b42c16aaf99e27657cb70d53b55b15f55cbf032c439da2dd5f2d627657c2166885b8f92d469ced56c57c322afab6b58644cf55cbf1ee16e56ca382ee63cb52dd690b58b4a8e5a99e899a607ca260d344ccf25ec78bf01966aa26678bf1132dd690d396e5acc7af60d30c78b734ccf44cb50688c19771a25c8c29773065e8c192f2d4b701bcd51a233cab063a265a4d30c599e35cb51432bd8f0c58b515a67862cb534c2f4d70d32e4694306c5b0a2e4d50725a562c6b9a2b5ac20b515a08f34cf90b18c2ad2558a135467c3e5632f51351c1aa34d6735a644cf8b3b063dc4fce28ed16e5fabea08a08a098718d5ad3f3061a23541666899e3066bab62821a762d6b2ee32a505ad3063325e45498513334ec5b1266c2d2c4b2e266bbb5a2c65a5830c19aabd82f4d118b19e314ed0b598a236274b5b166a833ca316e6bb3ead8c8832d9f0d56641ae2ccd12f24cc2d4ed6b55b57c3b46a818acc9aacf97b55cbf0d183e5915acbf0d71a63558f18f33c314658bf66c2bc0b5625412fc16aa0b1e31632d9b58c16a658688ed2d65fabe15f2d65dccb02bd995ac1aa579da34c28cd11772f4ef16e15a314598519962d65786596a678518b517a2dc28ccf35c4cc2f4d11f22be10a6442bd69344133284c8b32b5899b466a8999b9085152b48dc9771b9664a33b43e4b52fd5b59c1aaaf86898b18b34c344549ae3163442fc344bd09d1e4d7355613dd23)
(br 102
(k 9 15 0x274b0996355231ee3243761896bc4cd91342b387c8c49612f44ccd54655712f57d3b02a5896546547cac20f33c21f2b087990a91868d896848d044a4608d07b8ca99a4648848b426a8b09920a9624ed5241aa9186aaa619548c376918e2b22b58c78c919148d870a916232a7c8e49aa8cac216a32c5851b0b52c23252f0c92d6568ed1173555f4fc3b463c45d532ee2a4c907b992b5a860d51235f42466a98915a15a53a32ab8ababe0ed2fa17d59cf36241e42ccc91da19559c224ed0c6a2eaf8b3aae919aaa48af8919196245683b459cc58ed48d492d66aaa63160ed5255f4bc34c8c8ad9236741a2ce856d9f15a59d6b25eaf8648b5a321775252309157cd54fc0e313e33cc92d6b9a86cc81968b8bdb0ea385ea662669d8d1835d4142c3e4cab2a54a7e32aa396a32a16aa3b0e1732f48f98b504b72661410bf1a661c912f42b45c9f26a862d2317f2164ec35d472825b9a2b086a8ad96e08b2f4cb19b18956cd30bd4cccc8da947312354355670f92b53b55c4cc48c35cca96a16ac39535843e41667cac234541019e918d359d3b55c1526b9872662fe689411422ac1ae5491f32432cd351cf30b08ad1475042b59b19b2ac66cd36b43dc3cc664851462b4c91560c92b466cf315669b3e1da1a6bb8648cd8cb34c6aa8e54d1309f14621413e2bd990da6a86a8cf2b43166799f35ea08578cf2ad1750d69)
(k 9 16 0x1132ceab85888c93f54c44d475ac3cc1962c5471a6ab8468cf8ba1ae58a92c486482ce919da33ccb05fa924fcd31e656819ee2867b1215a9fabe9782cc57d8b38c51c48da311f5accf1530b352463caf96b4fcc90588b751c54cd692311716eafa7e1e63063065f96e1ad48d7d524d7089a8e0f75ad3f34d6115325e5847b81f28996b5f4d350c2ce10b1f22c5c556c1a635dc554c44c7186995aa3a362be19656afe1477142b53b55c2a61a656a2619234c679ee0c92b56706d1a22c48550c4cc46c34d131eea394111326634c32268a76ab83b47ca262c54362409f93b35a589ae1232c4d13cc13f1d658b0a0be688588a19a20eb2c459234b72a66249d8a3afa6545d1850d167cc891a1a2d68a185191a3699e19e19e588bf18e11a6882fc7934cf91ad08d2c4345130d13dcc908f88f1ae21c910bf1c435c5fa361ae588a30a19ee15f3dd3f0f75049989197e6597ab08584b70e31a23b51b1671627981ee658f354d3311b0c90af17a17a8d9aeb087591b07693e11b3b4b734c14255cd319256a2633e15a899961927ba8e1c51622fc2fd9d46cbf82c45f9ae07c9a61232c45b9ae5ab4618b45cc90b12ee645870b71f22c415a5b992ca8469a2b0a7e0af1772a669ace1927b816aa39a60c48b715ea39a676a26a195235569))))))
(br 190
(br 160
(br 126
(k 9 15 0x16a33472b4233231650dbd1c537abd99e2f6bbace5a467c0b5684de9a513ad58918f31c633c6f4e12bc2fc6f5671672c4e55ec17b28e50dd52925c4cd1832fc33c5f8d70c93ad9f05adbd33c162334ef48d6761c038b7a5785887092ac3bd217b2ce57b5ab4ac21d62e20c2584bd0d098b59cb8ad21ae4e86487093a33549064ace33432466a923cb7a0ef18333cc19a1335730c1ae6cb867a868c86486799aa485b8c71c619a6b8bf4dc794cdb225ccb59a11a132c6842c44c84799adeaf66789d99b5a42cc66a46b3831d6704b92aa48b396270b320b72ce658e10b3ad650c25c9192f19b2e65fb9e1492fd7707917e255611672862cecc962679caab8b09370e306ba866799a0cd1ae15e708d397e19a67a6239e31660c5fb5e2d2c7ac211e35d436b42c2599230589c635c5fa622c2262d899933d910bf2d20f25a4684b9b326783c8569b55a5611770cf6f4b4a860ab1a1584cf2ee2cc989236c419e5e8cd84a9bd2ee0b1395236d448c66dd56fc3aa6d5f1685b11bb3420cd2046fcb1142265c16646d4382f2b7eb4b12b380f12e6638638b52fd3138c322d7853ae61e22fc17e29db12d4bd8b30f12ad670b317e2ac17ad8a626958b08f50ccf4bd63)
(br 120
(k 7 13 0x2b427433d8912f2b5671130cf624324679320a531c648bd8d1a62d8b165e4b985a85a9bd132d897b59ccf4bc31cad098a5e0b519e97b1265ac62ce50d6b0bc8eb1a689842cd317b33c394ad47c62419ec486494a21656b32a485b8b985ab5e5ec6599e14a2646582d5b56c5a109d98b2dc658ad0cf58d6959d57)
(k 9 19 0x22618b33d630af59c65858c578d32cea195a1476145886b433c8d06791a6b92a614b71f21a612a59c34d1f0699225f96e5e81ee4a8cfb5a59cb70cb2f5431671ae47c67d4319651838c62c579c24a8709f256ac20cb19e46833d6161c47ca18ed2bc59cd3067aceb18585672b4f30b11f25c422618b63c9517e5b8cb34c34cad0b3b1eb1aae08f96e2e62e6c8b6e19e2e65b9065ec34d231961af67ce59932465ccbbb3ae687c8b996edb8ba684a4aae2463e498ac625e346a185ecf325e32c146918cb2f6a4879962285672d6286162a49730a4922b3833d4932e2ee48d9d20428c5ccf32855762465cc597919f1deb085ed6147c33c67c48c95584e29b10d71663bd57123675670f92c237a342cc98728d43030ea3b3aa197915762c6246255759c34c5e87596b51c34cf903dc9125589584b714315759c48d612e265ad20c901e4c933cd31f24a9710489a62f6a48648b38649065984189f33c34c5eccf525571f2cc95a66829250d8955c50d630678ab97ecf833c913dc33ccb02447b97b33c7c96e66862ca199e2fc33c5e99697ac217b58c032cf7244bd33d610b125eab9320bb86799a3dd430cd18919ab38cb18b5cd2f58c2c60e2bd8f72f417e6b8b10bf33c8d02f4cf3dcb3a8608d33cbd9a10b93e4cd08d17b2f466a5e1a15ec4bd8b19a59cb199619f2ce58ccf2f619ac98bd91f6140921c4cf17e7c95ab0863cbdb5e2c233ed7ae63065ec60d6147c306b0b161622b43165b99a9b862d9f50c17e216b085b9a647cf90bd9323c6c58584cb684cf0cb3422642fc5895a91aceabb621ee4bc292568cb9490ad5e42dd1f0b150d9f17926e47c4cb222e62b58325eab89d8a4a165ec1c26795a2f631291b420abaf667a5e2c6246ab99615733cbba86b3817e8f8918f2b42b38b391f132bcaae50d6b664e5)))
(br 164
(k 9 17 0x196c48729812b42745ccc1af216660ce53f44bd871791790cd3e58d46c39416a9799e324990fd11b6240cd3f58d242bf87e99619a97a2e0b533c6482d52132c669da19e22e0b533d2f0b53b466c990979bd2d49892332c4bcf3714394e2a360f91e2485c55fc16a19666471abe16a728559773c52f0678bb9a6d788c9776f4988f950c25e648cd1c234c918e516a3e51b2b448c33cd309199615e3dccf1ae3026996a50c8b92363434c634b53cc16a489f21e6485bd3323322a4659da668548d092266468d8139416a85832c9796a679e2c481ec469922be858979bd1ca0f14bcc4b0e1a150cc48e10f10f162dbd45cbc99e1c233c385170c95e5770bf96a19e78a627eace19e0c099e5a9a60ad1873125a99e908c904a8b519616a518a51626788b95a7884687b0458bb95f312c396a050d8132661cb505dc9361ccd3c51733c33c6b87b3065dcc91171172fcbca1606396ac19c27e8728858c4b0e7887083d99242cfd19530ebd88bb028dab606996a768e50b725e42c7c93a1c233d1706596a25e5e49d0f919e66867a2e0cb13a2f259cc69a65a848ca9334ed6242c419e908624bb92324217e679da6991b0ed1951963ad811ae4e8768ca9a6c696a0d318a33cf90cf5e4e526445c6988d8d32d41f233ca70679770d3635952d432d33394069aee648b12cc798cf0b148c7c99a0a56646785e5236f42eebc9a69095a1e65e42fc978cc99a648bc9c216a2fc7899e0648cd664cf17e8b9faab85dd432ce1ae33d170eb4cc31669b4617733c7995f25ec38ad95f16733c57cd717e19e2fccb48c33c4bd8d0a92ae25e32667897a16c087c8cf25e5ab2a2be60cc08af977384978c582b4994646999ec3865a6672833c0cf1625ab464cc59d8748c648f9634cd064864a163853305f99216757ce119e8b8bbb0e7e86f42bccd30e0c3a46bf96a798c38cd33c1a333c3cd872d4d348561)
(br 180
(br 163
(k 9 14 0x6b8b09a632c6f4584c911b35c584f717a58858845cbd6240c950c659ee569e223635c6586b8e119e34d431432c20c938c6ba3632cb12d40c92c434cf95847886b8f30589e68f95b2d40b11f2b09521af5843851f11f2c223e589ae5aa360cda3e56cd3069a367195ac18718d316304a992a18718eb15ab085acad95a6984a9da6142c2469f26985b9c231463a365a8789968981232f4d72dc1a3625430b7584cf0cf2b456c584b1a4619e78996065ac25a99d0cb06595b23e5b96a5e85381ec4f88d33cb52b450c798cb0418de8b51ed4323e03d95ea199d56cad3b4d34841a61ec2cd5732416aa195b0909a6b585aac2678f90d32c61a31d68982ccd356c6b458c69b465acd7584584c3afe1173c42acc396a0832d4d30479a64f84a8d33dcbda865b8b09170d33b4cb0b08c93bc2462d56135cbc9431432d60f66593134c3acb597b47cf333435c3242d4e108f96b22ccf2c433c64861c9194e2d4bd1bf5c48b8bf88f9612d456d171bd2c6bcb5a6681432f42c6bc9627899e1851770c392a58a8658438c8fab66787199a2866596a0cf3c4d7484fd)
(k 9 14 0x35cb50972d65b861c35cb53f58907e99e5683f55b0e15fd190caa4215aad890835e6796aadac618368cc2899b5a2b65a833d5b31690b7a46c7bac20cf17916a4cc4b85b9e28585697e19a2d4d30b116a3cc2b4ed66c6658955d670fd0f933a18b2b69096719ac48152859211f2de8918c596e3cd63332ca879879b3299aae9b8909710ed22e3cd6713327645d9919b1171924599e2762422b4b39da2e219eb396a69834cb51a3066c4fb7634ccd66416a67a42b58648648af3345a85b8af187336679e28b8116788b50ad34ccf4ed5b0cd0cd3c45fc6b8898e2069a263dcb396e32ccf2d40cf61cb58b58cb6fc7996a0cf2f466a2e1bf23e698cb3b5890cf0a9384718cd0f323e0e611abc9a32ce62c952e25a99e6988b9e25686b8cf1170588b56d4cf48419e5a867a2eb39fab1862d2109f0d333da30d30f70f733c77b46b58698d3a3e3bc2eed1b3e19e67d675e43242d4f30da9a32d57761c6bd3306bd773251758543))
(k 9 16 0x9097e3f5630b72663cc0eb394a742c59c1ae91a4263434ccd0d31fa19e728bca425384bd950d30bc9a667a425a89185ea4299a7645d57066aee1d6798302d697725e5a85dccd2ce7e99219e5ac0ad624b597703c95a3156733c4a82f465a2e5acbba262d6669ca19e6b48b9773f519067a2619e62c61c5dcc397a1f20f933cbb97ab59329086349099e6684ecb31771815acf905697744c396898f72ee5ad8119a1220d6624b312a4c8b593b23cbd0990f362c33ec0906468106ab8f627cad4846b58d33cb534d435846041c26585a99e2ac44c19e8996a362ab9a60cf5dc699af61c8b869b4648cb5033c91a2e5a85ea66d683acb52464e834cb59232d4f90f716656c759231f24bca960416e698f93345dc5a829ccf16a58833cd696264829ccd196919fa15b33c3bc67858c15e79a6661cb105fc9d15e3124c9e633cb50cb2f4d748c48cab02d58948cbb809958d794ec5e4c3ab62b63bc5dd435accf0b50b50b52655b08f0b70694bd33d4326453ad67c9a690ac23c547))))
(k 9 17 0x2d55300993c4cf123091b125cccf2d55b4e48c8ada7e08fac656ccf246465472bebc8c19372ce0cf17a3549d8c1a7eb589d96b0af90b4fc9b859ccf1ae9db8a2764fd8318327659c5897a5a8d685bb068bab61aa35c32c19ead8e11c65a96b22e29cb102dcc999eb18678d50cf58d5b0cf2b6355874854715b23e19ebc835d790952d62e45e99e5f84fc639c617e6b859cd73cc35e3c85f8f22c5c50d3b0ed791658c2fc1c6d39629f99e16259ce10bf18759cbd0ca8f335c654e160cb513f0bf1aead96745d535a44cc59c5a86aa661aa77a462721c23552356c48c48d331230d72d55b14e9b82d233d952d435d6b2669d853923047c5b96b33c45cd54649b88ba462465aca72c416aa990b2be19e918af8d745c48cd50b75acbf12313716abb891885b0eb595f59d3f1190cf1693545aa422461aa3146ba32c1a8eb081a7355a561c2f2708cb1ae33c306528b72fc61d212d414a6584844a96e5a8e145c19635c8d0cf0cf2fc484d72943264bccf16e628183294146c196e6b8244af96e5f8b345cd53c42be484b51aa9b879856c61d530993145299e5f8b081e4b31ae8b899079187264585332fcd546549))))))))))
(vacT 122)))))
(vacT 129))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro c hl hr h0 e129 e131 e154 e122 hne hav
  exact useF (by decide) closedS (by simp [e129, e131, e154, e122]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
