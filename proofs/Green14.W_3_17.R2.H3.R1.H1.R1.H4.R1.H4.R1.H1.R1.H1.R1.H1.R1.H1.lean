import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1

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
theorem cubeAll :
    ClosedP 4 [(129, true), (130, false), (131, false), (154, false), (122, true), (170, true), (156, false)] (rootF 4) ∧
    ClosedP 4 [(129, true), (130, false), (131, false), (154, false), (122, true), (170, false), (162, true)] (rootF 4) ∧
    ClosedP 4 [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false)] (rootF 4) :=
  ⟨(pb 1
(pb 2
(vacF 130)
(pb 3
(vacF 131)
(brp 154
(vacF 154)
(brp 122
(brp 170
(brp 156
(vacF 156)
(up (br 106
(br 144
(br 153
(br 145
(k 8 13 0x342ba857d7f664b0993077b320cb5847995e13e23cbb0b0ad65f8f704caea55cc99990658509de33e5f87799f5d5b90cb3cd6b05faa65ad612759d0d70ab15f25c1225585aca323425c4693a579962be5846656b1670ccace156b9ad64697e2ce0bf66433222c8d3bd6b2cc2d64e85582e6ccad64697e50b1a2d668c68d992ea1662e65f8de0f72445793606b8e20de4c86b8bf28599057c296649b274674c59935840e2ba97f0b31732fd6b634bd0bf1a131a31ab08a12745a4b90a12bccd)
(k 7 14 0xc7634ab0c397563caf86588d51c2ac5acbf02456b3dc5c8459562ec244af634a5065b1e156a382e63bd6b6646e42e6cc84f8ab32d6b31ec694a4eb0a055b42af8b78bf95618eba97b51c51c27d731a13bc1ac27cef2fc332778c764d6b2cc29432c558af51c14aa3b36038d7f51c7995618e78b1e15632c31cb317e17eb98509deb58658658c715e2f54708d3cccd92eb48528b98629de31c1993bc6699f2e64f97eb585ed5f24c34267d7554d5b))
(br 104
(k 8 14 0x2bc15e6797a2dc4e8a398d1432dca517318d27aaf852a8e2f44e966788332286baa3a5287d11a2f4234634a51b431cb309107f0fa5993a5581f4af28e2cc33cbd0bd1962cc9d06d14327a488488fa126468bd14715f664658bd274ab0c995613aa4865a8e4f4a505d8bd24c2445e89d2ad370b294756c3c4cb2dc9709317512f24ccf0ab8931acb3033d3d6fc4f4ef2e6b585d95b1164b89e96b26e15f4f42456b2ae5256725e528122afa7a09728c8d2d65b97e0659562e6a493a2d25e86bc275995fd8d0b717a2bc15e488bf97a4b8bf84bac255c9d4dc0bb25c518b597e428b595e1565ac5fc9715f1221222ed6b2358d1672c62feb797b16132211a2f58d5ac59cafb3264c9d4f523)
(br 139
(k 8 13 0x638af95b2cc12e5b8b326c5aca385ecb896b50c8f33c524a1831d7f17f22d4735c196678679c6286286b487196b1af30ea1848996678d618e598638a516f32c7b8e35cc5dcbd9630cb62cb99671661227192e0cf336ba833d87286b597b1136142cd7302f5ab2d65985994abf8b58c3a861eebf8c399a142ba85798eb4a8e5582ee5d4978d65cc5bb4213a58c22d732f64b86357f05bab62b6b3a7a55c664c6a5e528b3859ae6b597e17f63cb09752b62fe0f75fd8d04e8dfb424c8c8942baabe17513a2bccb06b06b67cbf0bd2cd6b0d717556c0795d49d15e65a8e0ccac60915cc4bb1abf95752523)
(k 8 14 0x2cc6786787992f2ccab097867b36458b304e9665dc50c9e99e558bb8a199ebd92613a2868e93d29416633cab0b918a2cc9717a17566cd351c0d350d7515328c57c6854764c51d7f56c14a5585b94248c2742dd23048a46558a532c334639230ab8ab07927cef3c4b30cb1de15632ca509f1565cc27cd319318751c2744f9a628e468a10a39a6559de598598c99672ac2cc4797a2ce6985e94267864c679962bc5985783d8cb2742bd7518d13a699de91834635a46684214cf31a2ea68419e77b7a1deadace33ea297e4c8918c597e0b91a69e86352304ca7a699660cd33cbf0cf17f4f4ab25e7782fccf0678ef34c27cbf0ef2ac5284f8b71de2fd234f59f0ef15e2dc1a64f99613e2dd450c6a465f87794525e59ae60cb67c67cd30d30b32acef2e6a1827cbd16e29456caf0bd1a6678274d30d3284b31431733bc3bcb32ad4722d6b))))
(br 120
(br 181
(br 94
(k 7 11 0x5d47b93d3bc23c4f996024d3b1165fab631c6d0690ef4cc274b393d17b2ce32d7526421c459421323684f8af1f4b30368a1b1a4f466922142142c691616624422c7b9462bc5099f0cbaeaa384f8b3196b98fa2ea59c5f93d264cf)
(k 8 14 0x2fc628448bb9a1312b38bf0bf44c264a387d644b313313325e362a085057b5d51d31ac28a08a099308956c590bf18e13359c59c5cd33614b30d71331465d4b364cb4a3a0b3966998baa86b68638cf064d67474b31f40cf725a113a6158d0428599422454311266b320cf22c6386790a0de90a509661423e84f8d316e19e5085b94631c8916f33e2b664d572f64e89d89d9661666154147467c5059334219ea295b5b41a3285690b487d2842bc514a32645ec9d1a12d26996614263a7ab88558af16615e27656cbf09d97e598cb27432cad86b85797531c4ecbf29428c4ccbf2cd1d01b49115e678b396616733e2fdbd0bf5ec23cf732252833ca322456c5f81bca32cc2765faee4eada18d18d274b34f4d1))
(br 153
(k 6 10 0xcb18e196558bf0498bf9925fab616d1ee5f859d851ae4e98d0d73245fcab19931ca513b31263c63cbfa16226a388996757cb3)
(k 8 14 0xbf1b459836b1a31a12651c6d2f42765f8cf5ec0da5f8a193d33c33cbd28c0fa294264bd5d45d49d0b71532ac85822d4328a6786ba765189d9572ea17a9b9452fc28e4993b19e14a5b9ee0c715e33c5f8cb47451c51ccf2f52f14709915f274a396622431a4899e09724444ad29e9a22ea1ae23a6389d9732cc5d58908996617b2cd7551c1995d55f13d51c9792ec988e8312b8a3aba82cc893343347b9755b413225d752f5770ab8cc9710bd8ab664a55d42fc659a51a248a3a2eab68cd066836b4a32c911320af1c44caea5e99e17b0ab16e5ecd88a994631d1d17b2f575615410ad8a496e4d80d652aea55c2da52a9209d5245248b25cbf14117556cd706499a634ba94118546c112a4b125986484b8b32ae5d56d16e17e31e3599aa2826cbd156294578b98448a131cb315b2dc2b6518519562d267cc69164bccf0bd19e2bcf750c614b495b17b15b2cccf0a497156cd751d17)))
(br 162
(br 78
(k 7 14 0x63c8d8b88ccabe2e6c78b9a8eba86656717ebf845cab2829781da6589b31c23e769412dc2824d8cb1412fc3b51725c1564b87697e68aee059c791b499b425aca08a091734226430ae222e5dd49031d2f2ac1bcbf344342998e498d5ac2fcd1282c2834c50c6f63c57c9315f31e0de6892e31eb984657315634c5fad62ce4ccef664b31750d12925f86849161424c5f877ad622e5b8ed6643b5910d08d096b614c89993b43b49934d5b)
(br 102
(k 7 13 0x1422241eced08f14213e2dc50912b583e8af96b45c45c892cc15632446a2e06991ad8b2222eb48325172243425d4b31755a5330c8b5646c699221412d6698bf1692adc11b42d2214cf09b169324891751120c25a4cc99e508a382ad1b45cb98684891963629e8665a15b4b4ad659ae205f922225170ada2e648678893b549)
(br 60
(k 8 14 0x22e166224590f31562d28b897a821ee2bd6b16b664505a10931735acbf08b34d850bb864ad263ca3a2e644e086484bb4223432425c67b1e2351766456c050966e684519eccb42b59415b419928cba95619e172314971425785acaf34c25cbf0638af07d1365d9222e42bca11141a62ad85175224590ba8c928c6acba9762d227c3144b9ad2b6705912bc2ac615132ea698ba8ef2e62ae4b97e369da17745c6485b4bb1a62bc5fd991775d4ed5242be2ce57d176653d)
(k 8 17 0x7b8b59662660ba8b941132c28d10b4bd2c88c8868ad2665ad1ad29234405d324d0a66cc86b45f8579a2b48c788d0c792e64b328b81845d2eab59415b422e3224c8cc8b33442cd6b2358d1991990f75dcc91423e8226c2ad650428c25cbf3445a433246c5d1775245f863c8d9473225a4ab1b5172d650411b2d65f8da68ada1f419e25c5ba2e15605b92e5f91a688ccad6c69222762442442e448ad216e5fa2e2e234c34569122b5a7a11b18528cab05ad692acaf0890cf2d68993d34c2365acab0af90e2be899a61135accf664ed))))
(br 102
(br 180
(k 8 14 0x19d15e6f44f5170a116645cc913d1ee6f43e8648890ef2865089d922cc8b58b71663325d4ab0b72bc6482dc625712ac56d234f4324508b9956a3a2e2c850833ca11723122349db322c864912769330f730e1a6ce8b5b7a112768699872ea15651c2ccc917f1632323254317e5c8a19228b8a38458bb224166448f21ee48a66d685c87785c88950d6b09f0ef6f47ba66e08da1221563e8cfa861422ac698bf4eca382fc559ee1ee50850aea2bd3307d044a322ac5fa66c3823457a662465f85c9561751ee99942091922558bf17531250a7a2fe61c32cf72ea2bd4745cbd)
(br 204
(k 8 13 0x23eb98c7157063a86524790c7a865ac890afa92112b99928b85bc2256b2eaab9735041422245f89168450cc914313b2845f863966b589d9daad81a61e54114132418e2d6b9a82509663b5930ab0a316e2f455cbf0ab17eb58d71731f49116b1a613e1e46991a4485d51715e4f422d3b0ab0bd5acd08935042f65f9da5099e2e662cbd97505ccbf5fc768af97a1a1234791a128417545cbd16644a7a2d63bc5f8509411165ea7609b18d2fc4f8c6832d8d57d7f2440cf2fc9155cba8790ab93a7685fc2358918955cbaa2e4482ec599122454152523)
(k 8 13 0x2825cb621f44e80fad28bdb12e49422662e5ad0d6ae217146428eb899213e1b4d36c4890c49bd34250850a4617706d695b116b0c2458a1224bd08c8c91771cd48c2ddad6c469912a486c45c846848ced0f74cc910912e5ad0599336c4489123684484599e1128b82442344587d0916853d142b593748c06b9ee0de184bf01646f6849d244ba8af48c16b3dd23225332f43422dc5dced177324890890c913a8b8ed48c33c1962ac6ba2e2fe2ae2745fc8b06d1671ad1b45cbf48c915258d)))
(k 1 0 0x0)))))
(br 121
(br 144
(br 104
(k 8 14 0x18ebb8639d60ea13a4c88d25c13ab984e92e13d275472cc2ea4e84bc9d264a5025d671165d84b84e94e598da0b3674b099a0cf0cf0b725c8d11d2942aac605199e25c3891a19e14e388ba10a529160a3966b089314a4e85284593347464d3d0b694a2da4993aba96a2ea0a72aceb19b163594bb92e1de2ca5dc97295370635b116f6745ecbf9732c6d696b0bb66c8d1633162de362b19994f459c362bfac6a4aca1debba4631e31e919471472d67789e8779322ee8e85d8da11a5dc9d25c0bb25c8d47cd3)
(k 8 12 0x4cc678b518e09f17429427c5d4a11742da67902cd961027a6791648d9b26415e3c85291233c2c6b291d13a54c991532da2748e90265864cb498f47463d5306b16648c5293e2a640822d1d1755b458d3d33d8b35c14e25d3728628ebc822ccf196132a18469233bd6b0b489f1ec51c4f8af48c5144591f067c8f102cd8cd942a199e5a85a846a46549a61370b71664dc8d08934c5586996a2e809f2353348c2a4ab1a605d0cf204d32d56104ccb91662dc5acaf48c558b5214cd))
(br 162
(br 186
(k 7 13 0x1692925a86995235a688698b5174614e2828cd70d134c664e16b49d07d0c96b58d0d0868cd798b5c5b12d53d16d013e3c8d319e5a8ba1a250499902266344ab06d1022a4c96b4cd03acd71f434c2d4a09c23ac9d0810f26780f6194a9324a08d30679022a4b53357d069a3e32c0a934c6d0cb16734c9d16a4b84481ecab2a419a449a61676b4b88b39525a85a92eb48eb0c28eb0795ecb533ced)
(k 8 17 0x2d52f01026994e28cc511b2d429c8959c1e4b90708cf1a6468c908b2ce1164091b1a65aafa05fd696b446c40ae25aa7a19e31455807929d672e4d306991a3322049d38466451992ce8408891cd2d46448d833cb534cccb5a17146c6b4d308bafe5cc2ad6b6648d06996a16a2ac6991abe88d84db322ac504d3674cd17429c324192b3afa0b3b3264b3a46859c7d1673b4a90979c235c698c50ab3449d0cb0538d30f26788d89d15e4b96959c2745791b28cb50b48be99e5a8d14f4710344cf5b45b4a311b15e2d63441a64b8d116633d9d59c8d0d30a93846893a11a0af3bcc90cca8208f902679692d4689a61d65599a0579922ace10b33446786499a2365aa5e0b4ad669a7a4282bccb19e17d35c6796a16712e6b86656733ca30274ed32d2f02cca928c4e854a5e6885a8cf4f40ed4c41e49707933cb5ace12e33c8734c99))
(br 102
(br 186
(k 8 17 0x6bb7a5c433ca108b941285990b51562822ad312ee13e2824cc314c48a92d4d748c50435cb534c34cb599e408644759521525a8549025ec6e54917b664509921990cc942988518a133c811993244c45f4c90d25485581a4a150440917033ca117464cd8afa5a82d57d3245f4a95c44bc759a2e28348a3937204504678bb15e2665489f1e409d174d12ac344a09a6051a4625e26c518af225411521128b86ba6664816827cd748c59848c8116626c18e498cf04f99e2cc81314b68ba16d204610812e4126599a21232045c8d11442046b9923124483d8409a65496ad6826d7709f34c5b8cb05a89b5a4658f61760a12e25d8cb29232eb993e1a677851c998f626c2accb2bd230cb3ac1422d51f33ced)
(br 180
(k 7 13 0x8b876b1250850917214284b51870c90b7214469170a13b423450956cc827ced0cf2d4d317110a59caf1644cc8b8b507696a15e2d4b691a1da508ab61c1925a8a11893b5630a199e27c51d8709f1762ac579da2e250d6b34c6d0b516b06b91a5aac245c156c3a662c6768579992c258c2d4d3124a905a91a33208f5fc6646711646a461720cb234499522d448c47c932dcd308f116312b18d32acd1)
(k 8 14 0x1a102ccab1a63a9520cf34c8904915e50848cbb16622e3b48908912350448d17124224d10759a245c76952468988ed1961312ad7b17b48c816240836f5952ca04d9125b84087927c45c1dea0a46344b30eb1a25591a1314dc2ac7931409f48cbb08d1125b8cf0345234ec48d412cc3acab08d0b716644a62ce8b88a08eb2f655d8b0a09664186798a508ba19e0af1663bcc9504448758b20b34eca19415aca4848d412048b82ed2308d2dc599a242844848c3113a224d11420d36542924ccd123448c759da4c4a90659da22e9182bd234cc16e918ab3442cc11a54834c8f0932bc8148cb51242d64cc1ecab9d6246648ab9665484ccc4a4634c679021572cc23523345610d106d3b45956167432469845c6b53320445d490b33326891a1660d36c5491236641a42cc8d345952158d)))
(br 180
(k 7 14 0x11a3b4c91372665d4192ba8da688368988d123428e50d753b4d3013b6748d29c99ace2ce768f226616135c7089b9333448d23a3b4a30bf9ae4cc9b83448eaea0a399650c9baea7690e31247423c8e82a51d35d3b0d11894ed6d1da1a62ea76a6eb38d6851c5ac5d1da369a615e1122bccb1a32d619e62433c578ed316449676c43b57534c224d75c42e6216bf863d7333d630538a3ac246a362ca2cab79a62ae34d891895d4d14f4b5)
(br 84
(k 6 10 0x1ad1335f434ced1334c4a48628e113334464868a6e0fa9894616a4741f450d1d38426e918c71d67681b44e9562945a8d334454c3e8778f66490e0769c2648758c70c92cc5a9a20d12ac3acb532d2f)
(k 8 15 0x14918948c205770bb923205ad0d68ba1d68e9a21421722e8cb1ae07d2942280fe52ada2e8b73446486981d62e9a24e84c82e92621c698da0ba3e8ed0d32844bcc912464c5fd230919773b49799607d13a16647c6d64cd105d33c21cd3205c90a5292032c89124871461964c9da1321f57d1431771ae408d14741da0d71a6c4ae29182e9a22e27582642ced7b12b88409a267a7ad886e4d10a335c344cb2e20a5344344c704e9a22ce979961da69aee2ee14a16b64ce131c344c9196147504d72cc2ee6584f476b62b885fcd71a6a483b4cb1c235dad48c5c4a48d10ed504519470d14bccf18408932cb9a8e0cf67d6726633e9b86b8cf0e10da34c9d0598cb1a64e9021672664dd230cb08b50ccf1675dced1771d633c698d751c13a91afad682ee658cf3b4698d752479))))))
(br 141
(br 118
(br 162
(k 8 13 0xaf8c71472d65dcaf9a65a86648d12f1465a9922625dccd034d851463c82acd32045a4c296a62817725ec29712d4cb09f0c559c614b39522ee5a854a7a698e2d886981b4e319610e69aee196614b504b8b59531ecc907b0971964f85a96e69ab616a324658b59532ee69ad21852d4648cd1a219230a5a98e0af5dc334b70a91773349f191332a99a644aea0cb11e27c4b8164972dcb51721a65d825c4789f34cc512f0b534ce30bb8538e32a4970794c4c90d334499)
(k 8 14 0x14744cc4838d8918e9e84b8a191233651d6916b4f42ac519a227a91889943246648a38c938d752a41671e4d317130a4684f8cb2ce35a9e81ec5d19f21cc762451c2952f147044a86bb8538c754c2f53d1854bccb18a05e996a399219666c13ec2844865ab643a8e2d69e827d3d48cd35d42a65dd751a6c696a36248c33a778cb4c42a604f922a99a6988478c69de27a65a46cc816a9e9471ec5dc28656cb531c5dccb15317751cd32243bc0af2d54732d235d4cd))
(br 100
(k 8 14 0x27651c28e8e8bd35c2fc8511d0e32f57508997529cd31753442f48e8a4aeacc82765e86b9ad584f72ce44cc68be8a38599a68e84bce317750cbd1a21472d654cf711d28cd75d4b51b108ba922ae28d3b0a733a28d2314333aadb321ae1475ac7b0b70579360ba4f9ae38cb50a1152224a35d4276c685958d48d610c725e2625f81769dad6778ba9a64299a17f2e257c2a577054afa6b8548899a6b584c8b39ae5a91a12f2a435c0f2b392f2a435cb55f47d02cdad2d58d0bbb222e22fa6b4b533a1772b651a2e2e82d5ad1ad1740fa2d63d952beaea2e22d6cc90a31a5f57933419d2148d3454506b93b3dcb391325e38c0da3881669d9a2ce8718712d41c58d0ef1962fc991770f71c63bd43262ba8899a65e86985396a37a5d45d46b96a3e82646997ac6afa0d73dc35d471462d25f975071aee9785197750d1d027c7196a3d88901748935ca316b22e2d485334f1)
(br 133
(k 8 16 0x35c18d2d2688b52cc35c2d2214f1344a52fc59d4906249d6346256d0d1869ab65aafaba8af8b72ee27ccd06b97a16b664c699a19a5a84eaea988634e50b517a71a5e1690bf35c6985b975344a90ba97a48c4f82f58d34c5599a05997ac48b58b71892945785f86b94ad785e8d75fd690b70ad92f68ca50a50bd1a3294a95f417eb39ae5ac2f46bae23442fcd796734d752d42ae634d319a05f956598599692dcd13c40cb294a70b535c5fcab16e1ae4f9ca9e8112669ae38c35cbf1792ac334b58b534d45)
(k 8 15 0xb88d72d42d4d31a213d17e6885a9ae34cf10d30bf35d6906245198d3c411ad799f0cd5bcb50408ba48c2d4cd4f417556d4915b4f46fcad83f966b39452fcd70b4852a5e17e6b8c72be5a9c628a56c978468afab64f4bf0f627a5282453d0cb2a4234cd1531ae4f4b518a988c685d4bf2ca27cb7a7a51d23395170369a616135c27aa38be9471ae918b38b39ca38d3b25ed196a17e15e332539de262ba806f59d3b17531a5a53d2c2918d1a8e6b8ba98a31c09f4f4e51e218b31a56cbf0bf5a42bd6716717eba9131672ccb534d6b0b325e2d41e24b9462765f9231473342fd693440de2044c4bf6342a462459d2f2ee57c66d472d5750bf5a42ea2ca6244f8ba5a85485d55b2ce9e97e02847b0a927d752d423cbf334d70b708f13629ce317e788cd96b0be93ead96531233a2ca1963325fb129e85f99a17ebaa6204797e2dd310558a54c44b9965dd2f28612313e658d751ce545cbd))))
(br 151
(br 114
(br 103
(k 8 15 0x8d0854f4a50a70a75f40babe8850a71229e94a11a27a5293211a0b1ac29e9226883c885085244cd0810852d61228b94a2658d2ac23c5d42dcbe947264cb2f417a08f1965e9325b820ccd2ac1326595e2ee2dc2f48f10a08f2f58d29429416c3697a539e22d63120fe244a50912142948d1453142dc244cb2f517085173244d12fc0bad882dd7507111a0bab6261daf2ae2eafa2ae1b15d53d6245901c5736c46c43891abb8c485cc8d5f499055d735f5611753725f4b8832c2c8e216f68cb882cb0a16628e65aee4c851c8917d1a316432c418b35dc995d5b11b12ea1e2bb85911227a6b4916242c6d6867cab932be84caeab097a06594a448e11a13922f41965282f44099650c5f96e5f5b11c42441542c8b5a6211e32c912f47246d11a0912f4890cb14316b44c8f1c58909308132c50cb70bd5ad6117d0a52d66b4bea7a23499634b5)
(k 7 15 0x4885f9522d41222e8538cb234cd18a988c594325c2ac718be8b705cd8d6142146158d2aca50a51452ad770b705ba8a6358511718d2fa5aaee4b996858558ba97e1565d417ec68c6b1216a5ad754c44c49709712263462d575dccb0294b52ee1736149732c75a16314bd04e9962f401fc5d28a4cd8f29ca385394a2ceb59963bcab16a2dce1))
(br 144
(k 7 14 0x25cd11963ac18e758759c65dcbd055a3a0ef17e45ada1e25385382cc5d14e558468911422248b3341c44c94a16b2148b8a70af17e4c9721561de143294f10a32fd1d0ab5b4d1022d431968e8b08c396d1632ac5d0b18b728e8e957264146b0889234e30a32c211a1e24090a6696a30e022d9b18e634bb906a18e30b5b1a51ccb3c41163ac65a864b8bf2f4cf)
(br 120
(br 103
(br 66
(k 6 12 0x6518a2d45097e17e0a138c664bf08f625171743bc40b2a2e25399a0d15ccc39752e22ea5aa7a2945c4648388c90a36648b122332528a10bf16a3bc6593229d1d)
(k 8 14 0x11e1462d4de9025e88e9421122d45085b99d0a558cbd2fa17a668668488810a15acbd14ac6822cbd11217e528a103f98d18e5e88e8c70bd634b50bd3348f0ab28d750d423aba8648fa1222c64097a6585f8cb11e16a648a514207d1a322ca30c723ccd0b5047a868b8d19166284f4b708b27a519a208b2fcba8cb08f45c32d772f45d0bf08b14e17eb397a0b56bd4302f5675acc58459750bd18a2d45905eb165cd772fc32ebba863bca305ea2e1632de5ad43097102624be97e0b522d6768c6391e17a23a1b1474592d4629963885a861d6722e624bc97a17d3243ac5186d0cb244bd08b96b2f58d08e9162bcb51645acc68458b9b12312b19712be2eab59472f4be8528b505a9965b8c91bd5f45cd47475a30cb1a217a29c778bf0bd32c970f21872f4a30cb17a578284658bf2f4b55dc99))
(k 7 14 0x26cc717e8e85f97a05b996bb83357731c8905e85ea165285ba3ac28558bb8c71966151d25cd10658b71752ae51cc38b99462dc2d4cb1325ea6205d4c417a98aea18d4c48e90a2622ea5e9326484c8a310b31c31cbd10b2dc324bf294e30cb0778e31962d62a4b717e8e83eb1a1362fccd3241925f82649b2dc2d4688a99164cc51c9d09f16eb59965e8638af9871315acb797e1332fd7f42ceb))
(br 162
(k 8 15 0x1e48d2d45c899332679d61411162eaa4866ae22d62fa1f5752a45d4b88a96ac72c23497664eb3241733345ba160ba1752fa2147913210a5cc8b15e5a84c85aaea28e429726783ac5186796a4584c5ab2a41f46688d6644c4f70214cd0da0fa2d4a96b417428c3aca91b56d0a95f575324e3032425c678638cb1e4b508b2fc54b62d58af089152335990c596a5acbb82d48905dd492d4cf32c2dc5a8bf3ac0872d4cb07933d855d43ac62812e2dd852d4bb9960b532c7597e15e1025d4458af2d44899e4c9da09d32cd10a90429923459d27a11a5a81ecb512e7686885d4c72d432cab274e1)
(br 102
(k 8 14 0x7148532421455c1462eb0e40842ae63bc68444b120ba7699e0ab14267b262e6312b18858bd146c38ef1633b5310718bf42c768c399f10a3bcc9312758bb93105a9021923ac77b5a0ef6c47584094933ccc91a4285b85a8bb8925e8b285e8852d423442956678d585b8eb61cb18bf3b5890cf1de16e2ac5a8c399275ac2c685dc1025584488f2d450a625e85f8ab08508b2162e88597a5a99e15615662ca308526c2050b0f6648ef0b50b52f442cab16e16a35a664850b72a4c93ac0b7224c906793e5f85b8890890c21e4cf2d43accb3b575)
(br 90
(k 8 17 0x5e83c94e12ebb86145dc7932cb5830a658b2458d68d7a92c699e0c5aee33ccb2bc51c4b98d2ee33c5496e0f22920f2c28c5aee6597e18532cc705397a362474c687933c28629cab11e2fe50c7b16b2ccc7384344658c38a9996678b304996e31c2f45f47933d130659da42c5b97f2625f9d601ecc714e6acc5aee2cc9899216e4c46397a16e7588e98d01e45928c4498d0b99972ce519a331a31a42916cd8a98ab9062cec3842ae617d0c4448be8f21f4ab62c142188c28f27599e04082159b5cc8b33cbf0791322245e98d0528a32043e84090a2e46c4890612643c8184ed0f2c299e31a1060b67695f156448b194308362ccf5dc324224cf3ac2e69e8bd4c4cb08114a326a486b56331e55caf97a6345b45eae60c92f57d0cd9892fa63cbd0bf0bd2e6639525c53d42ce3)
(k 6 10 0x2f4e31a23b40cb1f56b0cb4cc3bcd11d622e384e32ac38c5dc6592e0e147438c6d2cc2fc26c5f93e37a5b81f4b70bf3b42fc9f74c51d9109f16e659d64c4c9)))))))
(br 101
(br 161
(br 139
(k 7 13 0x3dd771775cc558972bc6bd5b0c915625c3255b27c2d42ee4ba264f416a4893d15616a89b1a16aab823c23c83061264b50e52ac2d45e8a325c428518f2ba85585ab4616ac689710a1eebba8a17b10a584b5484cf0548d71da3345593e0b566c558970519923b45593ebf85d4ed2bc22c7b85e8b994aba8d795e25c2d4ab33d69)
(k 8 18 0x579bf5a4778a28e52d24846693e15613e6481f4ab3842aced5dc4844f8528872267085149f3242aced54c32417a778af21c324ab0c927c3267296927a70821c4f8ab5d4ed51c1eebb83dcaf6bc13ea9b3e192b78bbb1e1135dced19f03c4d108f2d4871412f2cf8ed5d4668768971a6898f751c2d2a397717709f5a4ad9211eecf98f0f75bd6b2dc0c21a25b4408ed17a5187927a3dcc68a3872b36112394ab0ed1cac6a265a9690b519b3b54503449917a2ad750bd18a344a30854f402e9468e84397a4f5750913dcb53c466c54c991561e251ca99a228e346cd8d188b15e31eb1a3a234214b0aa65aa421e21565a8558a996a909735accf))
(br 171
(br 133
(k 7 10 0xad84299e0cf21ce516f19ea2899945634b4ace2d650429267941246518be8a34cc2fab787294533c0e56bd411e25e8d7abe43aea0e54ccba834c91a825b99a31e0b492e4795f2d42ea2147296a678c785b8b516b2f4cf3c464cb495f34d3d)
(br 145
(k 7 12 0x13e9997d394a498d2fc2fc266d8afa674b48852c2266c6ace07b2ee0d32fc67a821a3504a48d89711b1525892ee7696a2fa08f27c2f4cf17317a5b8a4b1a4385b97e7285e952ba85f8538ba95f2fc871991755245d57727c1b162549634234b71691614cc4ccbbaea3325c4ba97d175674b0a825e99a17a34d21)
(k 8 14 0x325330c9504504e11450788a95d51d05e8a95d45a513384294bf5ac5142fccd3b4334a28688ed4f41772d51319aa085cc394a50baa9238c9728abb9312fc0cd6254112e4c49eb1e189166698a29210599a69e93e242b78b7abe1da2b67596f2fc98ad65b8b485ea4221c2d2899c216b44cb497512147444cb727c34c2ea438b72d25a9da05e9522d269a2664a8e1c21c2cc8bf13a19b2be5e85b97e232708af85e93e2ee5f992ba811e57cb50f225d75052aea5f8a28ba98d2d49d3b42fc17e2d4b713e98827a5fa62634a51670ba91e5a95b066c9b16b635312fcbd17528abb9ca8b83c8850910c9214a30852fc345211751a20a35d4bd18a788908504590594741ed8d10a282b09770ed1e5752d427a5a85a89e92e78ac627a2f4b38684c6a7a5a8234d10811225e96b0b5a7a5dc4298d294bf394cf)))
(br 181
(br 162
(k 7 12 0x2fc0a944c5f91a0bab699216a10a2d57502191a11a42b3a3369e846b1a18a504504b55f41ca46aee6785593d2ce708be85d4cf21c384a305f4cf2d53d098ade668bf42c091664578d36c466866aea2742826c5850cf5c4b50bf0b51a6d198d1a24c8d89755dced)
(br 158
(k 8 14 0x22e1a6858768e485b8cf1dad896a089204362448eb033d891ec85b1a5a97a1a6688558d311d2165a85f45eb1a9185e9d654aea16a34c2d4910d30893342e4855c42fc5a8ab0b534cd10d30b742c23491975384384ab04f8ef5d4b18bf0639612d4d32f4a95a434c09f5d52312331a5a4d32f43bccf4843462ad230bd34c33cbf16f15618f3462ad236342f442c4fb1a698634bd16733cbf0ab09934c5f82ac5fb1a52965694910cf04597a5f9d626219e559935ec33cb286782c26797ac4863ca542d8d2d4e50cf07589f19eba96918e634bd04298d33c3425f4b49956357342cf1)
(k 8 16 0x17b3c417f5cc559ee33e69ad219e7286c4bd0af5a42f4b52421d678a262d26682f4e50c9946c8839517216332768c5989634cd0cd0bf3c5674c40cf2a656cb532e15f2d573075a3a7885a85eb72648485b934c384678c921417a5a87890657c5589091334cb998e32ebba8eba82ea7597a16f2ea919da21617a5b8c90c735c15e919da16f28e71d713ac5c4cf0deb62c28759a25a8de97d1ee1d62f65eaea59c42ccd39419216619275aea8e8b79672ea8585d4bd33cf150439413e2da429e20fac6868aea6485cc2a4c927c478ef0f7242334b3abe1ca29427ceb2fc5a42ce5f9ca1ca2ea2fc433341ca5f9210493358d121585232f40235232fc5d49f394b08c72f4ab0af2ea2ce55855a261462ac899522ea44d693842bc0bf6146396a6646149d5d42d5693b533)))
(br 186
(br 153
(k 8 15 0x474ab38476821d1d2d427cc90ab05596a5e82f4b53b42ac4f992af84b8b48b493116625cbd0ed185504a52d44745cc9f2be648b389f2fc2f4274ed19a09f4c4e52ad170870831da0872f55f2d421cc90c927c6bc6bca52ce5582ac4f94a324bf54c0f62a49d1530b512e153394bf09d3bc870458a320c7284199a17e106668652a462c9727c274908cd16a3d97a1c22d44e8cd2ac17e5e992047b122bc5f96a1d50bf15ed690210215e44a92669da9185182a4e11e417a728a91461ca4e9560919564f99a15f3849708113210e23c6b94a5a8519922fd0b)
(br 160
(br 120
(k 6 9 0x5e8af9d619217a2e643a8e1661675dcc92ac2145e93e09d3ac6885f8eb2d4b747435e2cec796f4c43244796f2be59a161021463885e99217a1928e9320890e22651d2d40af9632cecc99251d1d214cf)
(k 8 18 0xeb085966146919022e434c89071067af6408638bb98510248cbd17709d3ac205310bd224b7040aee768988af32449098a166140bf2f4d348cbb8cf02ca465dced0bb9022ee679490c7a462fc5bd771771ee6797ab18b9865d7363c5f56f1735ed4713d1773b4b8867b5a17ac2abed896a08b2625e8890893b468b320bf2f4224ed05dc8111234c6b96e1ae48c6986997e5e89185eaee648295770af48ced0e31da6787689d614b51843b4524678d88a3b5a76819e558bb90e76b0a5a8f218e11d2d47596e2946788e9923447090a1021f442c7093a16a2e4ed1a22163b4cd5140e25a85b83d97d07f21ce127415606119e4c96a4397b0493ac124918712fcbd06790b5ec64c136919a12623f97a2162f4b51d69e8858bd334e5))
(br 163
(k 8 17 0x438a497731289833d491e4b50b511234c5599a05a912295710c718a2958517ab4876861476a262469087693acd8c28ed54cc486bcc9aa6de85a8a91da16a6785e8a92d25ecc96b42d233d9b19b2f49195b2f6b683dcbd13a30a7885285c99e13221cbd4843dca947466af20449733b4b50b55f416a448690f2204cd0ed0812425a8a94741ad336898cda461bd4857b2b6bc8224ed334bd6c415621c78867a428e8cd34431e5e96919a2e61ca678b49da0971ca478c713e5e9563242f467c6156f54c2f648d7f15b0993b4af1891232b65eabe2b627ab999e3d8679532b621d1d2d517)
(k 8 14 0x2da0e145d7d05f9171a28593a33422433c2b6578cf15b45c7b2d4ed16d1a21b33449d04e9528b8b78438992bc5b84397e15e1e4cf3b448c8b89f15666aee1a222e5e4b506794a2f29185296a3247d070a2e4e8478cf17e634c49da05b9127699aa9a9235a112a982e85b88145d0b03c96a16d2fa5a9022e4cf1172645dce10d0b462161c68b8fa648d106798f5b42dccd5e431459ca98c699e57c2044c8b39121ed772d41ec4499a0d222e3d89f0eb112a993a76a8a07696a918b08ed33c3b485ae21da21616a91acec482f4768728d32dc2f47699e5ab1e17a156294678d1891b62216d09612f4b557c15b474678ab57cc78c4834c55acec7868da157c1525595f16a52a166882d416e5a8bd4c42d46257b0584bd2d57333c17a9896925d6705286397aaf8cf0cf16e1ca5e85a9da5fab6033d896fc2a58f59cbf8c7ae65bc6255f48c33e6258b2fe5ec33d731da5bcab45d3d))))
(k 6 12 0x3450b06155f10b2cc75a826346f459d7d1634f422e5eb1a679ca24621672a6619e57c8b8a9a669080d32c6c79a245d3d2ee54d690de97a1922d42e68e8cf48434cbd1eeb482ac9997a728de96933547)))))
(br 91
(br 161
(br 144
(k 6 12 0x284598c51327886799a19e7188b9ae097474468ab177156234cf3441060f62eebe94223ccf18a31c668a395330e63cbb9c614a2a6ad861d5b33cd72d42cc2d4cf2ee25cd3)
(k 8 18 0x688890bd23a708d32a4474648b599e788678344cf11e708eb1a65a870869ab63ac9d0a4867902384768a49d62f433c579c619e25cd12d438c2d4d7052a3a688c50eb2f4464cf0cf25cf10e31ae54835ce1274a31ca0b515676817ab591222ead8a3837a2e599ae119224d30408b947c448488890a32d4d717b11a2443c4ba8a09a64488baca598408b28e52444488d08b2d42acd323ccf08917527c5a9d66683c4b49a21e2244cf19a0bd3c43c4d11172d615e6798e33430ead9ae19e758d684bb12595692d41a2789a6165244ad9ca9e85a8112ba99e6682d4679873344b8a38c399e649d615233cb49c219e25c2d6ada8e15b47c334cf5dcd344c5dc2d4d305e9e217a69ad23343447183daee2765dc5a92e2d627c3d9666482ec9d8e51a24184b93b2d633e25cbb23c2de61c8f22c5acb333cf7))
(br 176
(k 8 19 0x1a214135c689021d62ee9195301023ac496b46b4992f43accd50419275a8e1d651d1d11d4f4b513d0eb1a26690a16a3842ae919ae3ac9d10b28e48c1ae2fcc93ac4753d2a44f42469b96a2161669d8c486ba76918b58bfa7675891a6e0d3246859a266b1a04ed8d058c914edad2d423e2466b99aa381ec4896a9e97a21631207d33d532d412e9d94706996a9e91a6885a8cfad62d6c4834c7bad619a75a8e1a612e34cbf0d717eb18f74ec32a5a8d130e9b952b4859863cd34f42faa0829d8b2d62ac5acc397b42d3d33c21c2cc678972f5750b33dc091312a08c4a7651cb311926e7599a18d04897aa0862d654f4cf1d65f9ca17613d2d4e316b2462d6a39a60e32ac5f9d64dd21)
(br 186
(k 8 14 0xad98b5dcaf84e8cd17a344bb82fca93b46918948c2927681ae5a88f9daad8eb0cf5ed891ec16a9e95f23e19e5f9775ac5243e8b597d33448cbd05aa2628ce10e545c192758d312e2d6b485faee7693e0e345c33cbb18b5dc6bcaf98f0bf5dd7b064af63945e8d9ae675898868d1f2ce392b98668852fccf1d61a32fd775ac5f45f4e50bd2fa66a46a08bd96b2e6316316668cc86657d31266866b42b9a822ee5f5490cd4dc2f662d4131e3125f4c796a1a66896b4f50b0ada425ec5cc5cca35043ac5a97e19e19e5a8d317e17a2a4d70f10cf2d4d14f51d)
(br 114
(k 7 16 0x16b1d64ec4d91a2762fa62cc4a825e85f8c48bf32a6f4d08cf8cf97e5cc8f89db12d8afa11a216276b290e17ec4b1a18d3129d9456756708d067afa2fcc690ec8822e6558d21445d9f13b2fab384681415f573262262c49651745f4c497a4885e95220426e46840b7a42b621450a72f4be9475ac6c59522ece99a1a225c6256b22e0ba1ae37826443a16c689b2d456c594cf2fd3d)
(k 8 18 0xed2465258d08119a6b866a8a2b6908e10d704690aa285f4b48c6b62388851325a86b93a08526251d6933490b7a1ae2fc0cf2fd8908cb12448c491a1d65249eae62462fd310a3204cd0a9064ae66685492e2d65fa8a19a33c9e8bf1c642875833d6719a8589eab62829d8224cd5acf10136204c90eb4645d246668758cd21435c6695225c35c48c2445d1026688513b13b27d452fc8b16b1c69088585ea8228248cd71da31c7093acc89d90b13b3c45a885a8a04bb3e33259ccf4ec5156b2fc42c3b4bf64417d31a5e9e21523456917e9e851d5b2ee898224ed0a733c1da448810b3244344a7067b325a58917463433cbba8229c688449dace8b38c921423ece8853122e6b3a1666844d6b2e62461475accf56d2134c4f44e8a4a421c63c4b51132420cf5ad3d2143c417a788a917e9e878a260b52d69ea42d88685312e611a2e6ca90a668b49130c793b19548d670a9644cd62563)))))
(br 81
(br 103
(k 8 18 0x514f730e0af48466c4bb0e1ae7b96a242344234c917acc84859917ac685b47904594a688e10b52845b4c50d111a648ed1212f569076992314315210a99da1b361ca98d0ae68e861d1d18f5cc63cbb9cb5f4b58ed5043266858f1ec5cd570b5b0e18d6d1410a08fa7196d2ac204204ed142344156448811212842ac8f38c68cd766c3ac23c3e9c65e8be8c79ae102484a11c64b96aba82048b0fa5ec0de7b922045902ba85590a17427622c8f1c4b507b82e9165e82e90a22e0de4585ecbd0975c4b5156ba80ba5eaeac494212e16a2bd3d04851d17a5aaea4c81531f5870478decd91608f22cab2766885dd750459a28e8bd97a64822d751170378ba4597a0bd2ee3eafa0ba4298a7882f4a117332416a504a11693326489d902485870830811de0dec4b0e2ea30e5d56b5cc06f6645d0815d4ab2c2338448418b5a3e11e1425a8911bc1bc8f9562e8508691022346490a192b0916142224429612bccd)
(k 6 12 0x5791734466823abf89f5d4638f717518754c5a51735c1ae8b8224459ae4f99a17515b45cd71565799219a38c156ba98e768152a98ab5d422459897156a2871845d7531a584d72d4e1))
(k 8 15 0x16a6b8ba9a615e17a7298d0911713c4336d8aea1ca3c98d2d45d4b88ab514cf05a9e211d2d4768598ef19e6481e25a99e5e833cf134433ce30bd09f19e5a9a6ba90e19216615e1924fa8e2ee559a617d34c2d54505f545524793322442ee5988f15616a16a2ac8d27a2f8598629a62ac2346c4bd2d41e42345eb6218b2f4910ab6648f5f4e533d13056d1735c7584f9a606d34c2e88917d2ac31e558c796a2b664c3a2adb0e2ad4718f1931c655af63262d45f4ab0bd16a508234b914271aee4b81ec2f48b1567882d65e93e17a5e4a115e2d6112459726986997628e6b4bb9632f65aca485dc8f8d7346235b15f42f4d186bcd1b62be97768422c439cb5c46b467cbba3a5f5792d59b33d21))))))))))
(vacT 170))
(vacT 122)))))
(vacT 129)),
(pb 1
(pb 2
(vacF 130)
(pb 3
(vacF 131)
(brp 154
(vacF 154)
(brp 122
(brp 170
(vacF 170)
(brp 162
(up (br 140
(br 181
(br 182
(k 7 13 0x5d42dccd0851fa5886695a1e634c16aba99ec28588e695b2ee1a69f91239ad08c18e69c91aeba88dacec2806b2e6508b1334334bb15acc88a1c9302c5877ace369aa0f335c2cecc8cd15a1b43f466975684c92a41721125d4cd34c16611646cbf2741664488f047b3e5f99a6a83321663c99a2841acbf354548b135cf9)
(br 190
(k 7 14 0x1a6ad8659c20b99923ccef2de2ac152649a60ef324bf0b157cb30cb2ea72c5fcafae6758568fd0f309150c50ccd0b3b565d4fd2542341ee488489a6568589673f43f4234953359908d18a3f444c9914119f2e650cad9675dcad394cf033d673cc658679fac285f8d72ce1732ce6b8b399e798b999a2ce3ccd31730d70e52dd9f19a34d4306697e2ce334d346cf9)
(br 126
(k 7 11 0x2ce6b8c09a12ea1d63ba3ad752f21753ad65664c90d73cc2044a85d4c918b2865e4b1095334b3b322b65d42ea714ad59ce533c3cc3bc2e57533d85044b322cec08951a315f336449735d40bf704951e50bfb3e60dcd2e66759919d5d5690b9aea35c15677ace09946cbf614d5)
(k 8 14 0x3e4e115a1a6b487c8ad2d2e282ce798bb9c22ebba0d7614306c28f7384614cf15218a33c658bf3943e4c2833d8559d990bf5a48d06e4eb95a2fd990e51670d32b59964c758f90ad152b4aca1a62fcc1846d8527e2b40b3215856643bcc093a5956705cd850e4a827c8b3b424eaea6a8b98d707caf2ab8af89d3542dc5f8578d70b33bc5f8f1354234c90d534c714254d50d5234cf0e299e09d254d52b5671750991aac0835c7d1aacc867876599199705772b56563439a2e8eeb3a0598bf0916c4f91743e46490ae284fcadb8a5685b846c6b85b8ad34c75b326485b99e2367caea1a6196c59430dcab67c82fd7b59c33accae66a8588cf17533a7c8bf8bfb3a33a17ead9736645ccd31995d4d55a4cd))))
(br 139
(br 121
(k 5 7 0x1121622cd8b06aaae5945d56950c2cc25c1664b95e6aace2a659cd7)
(br 161
(k 7 13 0x68464833d7b59c6046646b5a15d55b2d20d719a7c977028d9b5d425c568ab59c59d7733c0832b44b8cd33c32d7f56c35c70ad2be85684fd8b3266bc66c192cd8ab62ccf5d41af5d4cf5ec6bd770d789333ccf8b70cf1aa56ad213a3f58154c33ccd86b82ec6f12e3025e4cd95667ace19ebbb1e1fa2f2679990d56343f49306f0cf0cf6658f18e354ad07885dcad3945c99e0912b4e15f46343547295a19e5a4bf91a2fe59cab2dd65)
(k 8 16 0x2d46b85b8ad9c24e856ce52b463d6507093abe85b99a0a367c19a5089d30666d6d1af56c59c67cab0e31ae32d5f63c60cbd98b2b64b84fccd3242fcc795a1962a6c58ad193316b38c592e17e5b4254ad56cb715f0e32da32c5b4bf25c63c9d0c967c324ad1652be17e1835b485167274972dc6143356951d7f3542b6728cb0ad99670862c7299615ab385b97d0e52b55b33c116c682fcf95b417e19a5b9f256ca4aea1752141a15d59f3344b8d088511a33e63ccd5b42daa495a0b30bb3e4bf2b64eb326aaae2ae2920b332c5b8a48cb25d8b13f0ab95f2fc975fcd50b10c71762bc648b712e32c2dcbf28e6aab62b629c2b64b8ba8a32ae6797e3256715317e5945fcc5abe0cf67d6735c29c6b8cb055c9133cbf394fd)))
(br 153
(k 7 12 0x17d384558ad856992a9859caf926192bb8af859cab5a58f0cd2da604c2a8e17f03d99a64abe0d757cad92619618532cab63c56c778d713e2ac5faa6ba9aa1535d418e378c915625c2bc6b9aab39e61de19a28cd705ccbf92e2e659abe6a864ace1924ec578bf56c35cf33f45f41e6b395b5dd43)
(br 160
(k 8 13 0x5b99a2ce16e708c90e519a67872932be8bc867afa1c233c5cd7d66433c33c6f5675f4e52b459c334beae61651735f4cf2b45b4614e117d33ccb5d403c857db1224cd0dc8afb42b687859d59c9d3e43a6b3844816eb99f24e8ad675990b71b9342b6b0aba9aa02e658b3262d7d55c354568c297335aa997d5d45e5650cf13a5d42e430a2e49d34c678499aa3259d1772fa33264cba99e56ace05baea2c46b4c954c5d46a8cf0ad64d675b4f3057c35d53664b282cdad5b4bc9920d72cc79ace1662fc59ca31730ba8b7394c9ace56848895157234cd0b383eaea408be92a5899e0955d416eba8c98eb8d0b46bab32b396d354fd)
(k 8 16 0x2ea5b4264568538b31ae7991b59c59c6696d075cd0ab63ccb4b5a35a1f2d0adabaaee034cf36355703355b5d4c689face5a4b6a36c1866d672d25b42b5574ec55cb4a8e16e5b433cabaeaaf8244fd03e86457d28e4a9fa588cb0cd1432b435d1b1963327e9921d6306588cf0254cf24c568eb54c2a456aca5b86749d0d319654cad2ea7088d8384588ba5b82dc588ba5d4cd3e41f4588588d719e314fd07c9c22c49d1692b4f30174f91926682eada1ca174ad01e4e5152de8c92eab296a066ace5b866a762ee4ecc928e2ea675531962365682f65693b33c13b2b4cf2c41025cccf2dc2cc5eccf324214236d885bb3a5f45d2ea7caae1472ee679653f45d459cfd0174f93849d09719e569e65386481bd50d652ae728c92b42b43acc91622dcfd0a915b33c55cd095b162192bbace6157d0ab9ae33c35d532ce19e6984eb0a7981c6488a95f4f926579)))))
(br 160
(br 143
(br 156
(k 6 9 0x15a3b45a4baa8e594b683dd6d16d5d55f0ad0ad2dc27412e4e9a6798b69aa1e62dced0c28c595a7084e9a22da6a8b48ba969344ed2ac3442d56d17b0c796ec599b2b42dac582d58b156cd82d5755eced33d67)
(k 8 14 0x4699e2fa19eba99a2fa4e864864866a16698e11a2ce8bd9da1792fa5c4c91ca3b434ce10b3aca2cebe8cc97d5d4cf2b459cb281e5851672b40c7614ed3224e851c5bb0a1932ee63d671532bec293ace859c953343c4e89915b57535459419b33c5b9a61a6708d10d3355670cf14612a69aa62e62ce698bc96d54c1a656aca6680f234d852d40f269876aa63549d0bd9da1021c24a9a6354ad0c58cf59d7d0b9162b68b38644ccaa6262b39692da698a995666aea1920d3192b996d54cb48254b904695e2b45a41b41b569254d3324684254c9354234684d50b2ae60f2cd9925eccf051922274d159c27eb48b9ace5945a4af17303695a2bd671750ad5a44faa6698b395666b3a2ce19d234668334c95f456b320d525cbe93a15a2d46a8769a2335751750ad09533d670bca62332ba977334d355cf3))
(br 137
(k 8 15 0xd30f93545acbe99e0d533c33ceb0d53e41752fa6799633a6a867a5e55daf1f40d33e42b466b321aa76aea6443b5710f95f4a11530a9aea7c833d753ac33ab5aca2a6332b5ad25f58b035ea996919eba9960ccaea76ad64e40ccad6699f217d3241e4215993b4eb55d79076aa61f233c33c6a8b5abec58a9af2b9b0a027cc95d5530ceaea2ea59abe15a15aba99e2ea674b48c58508af93aba84e85fad6ce9f215f5acb306457519eafb266a80b533d75175334648cb1932bd5f059abe33cd54bc31e678c1a8e9cada0b732c1852b4d50d534cb30648ab16e0b757ced32c3666859d3262dcd55a40ab2da6a8b731c3542ec5cd5f2dcd33e415a2d40f62b59b214ed1560b50c916a102344af214ed32c1a631ed695a9c8c585592615a5b84bca10ad2aced069ada5d45d59d0ab0c28de6995a2ca615735acd533d67)
(br 179
(br 133
(k 8 13 0x1a657c3245a99e16d33c2b4b74fc34cbf18533a16abe840867ae2394c295a35a274569855b42dc4fc8116266aea031d652b4cf1b12ea35e569a15f42ea678f906699e69b3aab85b8b59c232466827e5694e14e658648a30569926697e1922b4b738c5b45d4ad1313346749d31c2c4334639922dc708ba99d0c95f4589e217d2c4669ca67a5e2d22d25a93f0b75bc0b32d56f35c2debe847b3a2b4e117d19d2da15abe9a66785d4d7334f30b31462fc5c446962112668bd92a01e58f31c5f4cf2c417e5583799e6684a96e71813a598c9156638274c729c31cbb05cc9763cbe8599926786499670819e2ccc91764b8a10a1334324bf35c0e32c4cf0b12ac25ccb394fd)
(k 8 15 0x18f2da16ecf8cd89d25c1c22ac5f93a2d42c4cd09717e17e6696e324cb0cd5f41966a8678d538c3245b97e5681acd505fb36718728669c6354ab0358bf5ec2fc2fabbb165586497d66ccf17b12e2f66486a9560ab25c684cf2eec58408c926228c2048912ecd996978678bb19615a5f82f6d0aea6697d55c2fa6482cc9d3442cccd06495e6a8cd9ae79825c7299617132cd50c93266b8354972fc1025f464af617e19265b361ca0b12acf10ab3242b41566494e4b835cc92fd8b33cfd))
(k 6 14 0x19ac582b5571fabc8bd85fb56b98b2aee2ca0bf1c6ab99a3f4d69732faba8cd96532e62cb9ae219655d6f18b1e61935c4fd54c33e5958b1992eab9ad61122842fcb11733cc568b58b899a658658fd5d569))))
(br 120
(br 139
(br 126
(k 7 14 0x12e524ad866c578c985897e0bf33653b164582ea53b161acab18b1563165897b23c5ac70d8b2cd670beb5e2fc2fcb156c2bc58862aea18a1025891e2ce2d255966a199e09713633c5fab62bc2bc5a45f4cd99ebaa8663850c8b0cf59c334b38bf2beb589b0409650379026799a324324a909509551c51857d472dcd556cd7)
(k 8 12 0x3345697d0b716733ce51751661572fc4b8ba96608b2fd7f0cf5ad6715716ea485fc2b55f5d42dc9b15e35e678a396b35c5fcb69572d65fab66a88989f9c619a25d6702ea2fd673245b9c60c938ccd4c459471871a9231666c2fa2ac5f59b1f412e458ab2346694e0e52ea6697eb399e9786a86758b2a656cb72d61772a6d796d3242b66b8c912ebe8b49560ab334b68174ba8b3957264b508d32416520d2f31428c4799abe99e2ea56c55828cc90c931ce315e1672da55855ad628c2fa0ab214cd59cb691609722c594b396d2ace30b68cb91a5188f08d2648333c28c648b119f354d766d43))
(br 103
(k 8 15 0x5d42ea4ca7a27a488978a196e4684f57555cb6866c66d6715f04b97731e65ada09932d7d5d44f46b4ba97d17d2445f5c559d2f01cacd9737757555da32725a8ba8b388598b1965ed2f0e51a6abb46538698b999b05d5f543032d9b5b4b285b99aba8336c6ace5941743eafa97866c2d45d1a2b6a720b11923447d2640b119254c8b2143247d1220ba4a82e8b12643564aafa7eaf2171262b9857cb517e4c4b9b160b132c5195f0912da598d30409711a6cd89530a5f85384597e1ca658d35f419638a594a764c29d770a76157359c61472ab62be30a196beab650c2ee5a83559f57d6715b0354bf67d67047b3ea1859d9f13d081116cf96a2da6299651d9b4856b)
(k 8 16 0x2d62dcd31750b31a2b58bc96d5a4cb0d310e16954cb596e2a65593b50c1f45e47917d22d2f0bf1d62a4fd0579562dc27e2cc8d2ea5a59d0b715f11a59a7a11ab68578d30ce8658ef5d4c0a423455b0b496e2b6699120778bf6755b2da59d852ee4fc2bc2ce578638d75d55f1562be5f857b862e6dc8b9b4a5a42e64585fabe69966b582fd692b6999aa0ad9672dd7516727e17732ce54bc47c5d5730cd56c17e31d2f12f3345b89793f32c9c9571c52caba9c60334b759ccb3943342655715b4e4d35e4324728638bf1caad8d313d19a394cb0bf59c2beb98cb17317356cbf3556b05ccb48cb355674cd0b)))
(br 175
(br 95
(br 139
(k 7 13 0x4d8bd92e4fd2f15a0f959c5689f96e72826c2349313e2b4588fd3955b0336b38abb167689f2162dc9709756ccb09f8ab4bcba830642d5b32458a3608725ccb06592e2ccb738c166ad96915b4fc2aec58ed2d656c6b13f2aecf85b96b27e2ce598122d0836b063785d9925ad5b46c2fec18c90cb16e42d6717f16ead8bf8cd9964bc5ed573b497354354d7)
(k 8 15 0x5d49f99e3952f0cf32c9c8b996d2ce19656cb3a161a623cf90b7056d851e4166579422b6d28b89926a88995b2ce678c296735c56ceb2656b06790213233d6b15624c5b835846a361ee4f467c4bcbf92ed192611b24cb4ad6097234b735410a3548d324d113d12e2ae2bc196a4b3227269b160ad62d6d05b9f2b985b85baea17724d7f25e30a1567cad619e65ace1a75ac69c5ba722ce6597f56c2e65fc569aa1562b45bccb5ac1f24d8cb0cb33c19c332b69851e41424093a75a5e1753ac199274eb62d5744c2ea1364b9aa15b25cb486999e13275a728f9da0324eb4bd130bd8cb2d6b39aa56d33))
(br 105
(k 8 15 0xc959c6a41666aae29e859cf95f43065b8c6b160c296716e89a36b58c68d1ada3469ea722166596a16d3243256b1392ac13211e2ccb746cf934456c24265b160448ad2bc2accb46d6711b1964d83068d865b265d4b5ace1c6c591e056c5f3143e4ad9424f84f89b142224d51962d627c8702ec9f09f46cf923c13e306b98d6ab659c55a3655c9702e67ca3650862d572364787cad635ead84b88d8b50b55d4f959cb70ab08f156b599e8989c89c91e12627c4db262dc2bc4b8448cc8cc98525c66d6927c5a4ab44c16ead99a8d95747ced)
(br 90
(k 8 16 0xb73943b46799623e4f43e57302fa4097768c5899e11720454c991172c42b6d6b465b8408adafa26459ccf42c2fa2b5673245dc54d673b4cb5d41673b444ccf15616d33c9ea162b64fc6796265ad61a31ad1daadaea032ced56ccf48415e76ace0af2ea67a7a9c89e85d4c71562bc768b719211e679c61c642c558be9732d6678c90c5a927699607699e19e4b99626633caf16e31c31c5f4cf16e2bce359c1755ac6599e19e718c29d61964e85f4c696b33ce544d2f0cb18b1660b7325670c93342dd5b0cd5b4e30c72b6b5847cc702dce331c558bb59c59cb886c56712ec28c2ab6659da0b7634b68cb3451b)
(k 8 13 0x31a4296d113044cd508532d8d34412e688d759c7d16b1fa1a2549320b335416d3547e96632c5d56959cada660cd46c3167b99615e8984b8c198b2cc12f684bba92bf9c605dcf735454996196578599760bb2364b8cb0a92dce359c3f46596b35c152162638cd46c306638b715e17f31c9b0972ec5ad6d35415eb38579626587e86a96b334659aeada2e2ea17631c1564b8224b695e3c996b387199a12e2bc4bc4f9d604296d5d4cb33c1d65b952898ab91b47ced))))
(br 180
(br 105
(k 8 17 0x4696e325672ee1b159d7d28e1c23e53905ba365685b99608dace5696d19a4f4f306b4b89e6b388daee5f57528608d96a7c8c90ab1b417e548594a70b396abe92a568cc99d0c91e62d47ca861e6ba99abc829c56c89afa468c585a99b0a942c7cb4632e34ac599d63c254d50d55c53d0a1b3a5f42d55b2b4354898cb3356b08d88527210ab58f30c59e69e91a5b41e65b99a688156cd85598b334f315350c63c66d4735451c224508c915210a5a85a8f35d429c1965a8c56c457866cbb9e638aa9aea1e6568778cb3547959c27c6bc31e47d7508f31479caf51c3556760d130f3276142a3a7a8d8c78df98f0bb8568c51eca93bd670799528f8bf4e444c30a89ab61aa9e8bf5aced)
(br 100
(br 126
(k 7 12 0x21666d8356cb99532ce13e2ce858c1aca17e3ad5328e5485982fd836640cf93eccaa6a1828c6bab654857832caf19ecc8d71753325f835cb312e54ace8b82fc4b8cf59d7105e5831750ef2fcb985fb3eccab65c56b059ce11ae548bab5a5c4a7)
(k 8 14 0x8988990a1da1672a65dced21456aea2ea344b50b115a234a90b8a8e5ad7f1471171753345d4ed1a2ad8345ad0688ad54d992feb688b8b6b5a05dc975b4668ad45d7502fcc7aea2bd176756719d0ceae666ad66a815333d175d41525f57519427c6791f1ec1ad54d755b433c2daba8d515a8b95e1af45c22ed699d2f2668a9ada5ad3f0d115a4cc5fd6b066b6a10a2ee54ce3171354ad08d19a15256b3e2ee5b49709f5f5176654308d0d50ce8ce95e8b88bb6246ace332be85fcde93f59ced06d1522c44a95a2861995e476a3e3321de1aa579164fd6733450c62ccd8bea16b3aea7984c4b896a0b52545485fd1738c7d2f206b94e2fc8d0b388517e469525e444d6b6742547185dce30cb1c65484a9aa8b8b394729c1eed685b9c65a96b2b46b4278a734432c5391f19121c28d830798a90ad31c5d9de18e718718c715e5185694e09714ebb855b3654ccb59c32d133b51b))
(k 7 13 0x1750d14e45d56b17d16a1ae8d8cb0ad8d722cb70378b738ca705a9ae33216a5cd7533d6b26685819a234d72dc588cf45c5acf90b52722eab59da08b842a360b6a368b922d08de153244499a21733163453d0bf93d46cc28de93f1bd68c8b8d160c24466b32adad609745c6889116b334b702b47910ab68c51675fc9c96b3b4d5)))
(br 105
(br 190
(br 118
(k 7 14 0x23e28e4f9770c52d64ed4309094247c5f96e1770cf66d21236568bb996ad80a73ccb5a6256c15e4caee26216a44c7b2b51b13150c56d750ad05089918ade8102cd91e5aa8667811e4c857a365a9f2b3877817e5a85fad6334b728e7c8a393b1f24b827c990b51e6cd866c4089f2923c95a16a7c99e17e0ad6c5215dd57)
(k 8 15 0xcd15a678b3aee053b3ab39e61652d433614e56d0b2ee568bbb3ab3a3633a56c12a8d84b9e616750ccf2b49905693e19a2b656a1616a7c84e87c8de63456885a3e0ba3167c94e1f25a96e1f2798a38f31924c819a2e96e3cc4ec59d0b2b4cf55c05ba3e8d8cf2d416a66ccf50c16e1c23e44c40ee7ca1611e3d96e16ebb96a8d943029c8f3e43bd773cc2d43365aa8667aced18172899f25bc5f8cf0cface2b615eb385b97e8d8b3a865a85a99616a7988582acb30a18bf56c594cda266785fa625a95a1a159c1729e9e63165cc2349e9733cccf1993460ab16e2fcf959cc99852ee8d8648629e60bf19eb396e988599960b717721667ace5694e08dab6236b38f32867c85aa621132ce468a19672d4cf0898b299b30a5dd6733c9895a2ce234c92656b))
(br 118
(k 7 13 0x4f8cb08faea23ec89aa1c651c5f8c18c1aea8f96e1aa6784e4b75dc1393bc65af24c56b56c09f484ad2e232c14e32c5f97127c77ad62ee798c196f0d52ee8f856d831f25f85d55b51cb88bc9315acb719eab85dc2d4f91aa4e58331e0af13947d772ac1f25b9775ac6c4d58c6b1618560cd50a72eed688fb361de47d7118d1b96158f0ef5acf3079b365acbb99eb38ba827c65aea33c6a8b733423eada422fd53)
(k 8 14 0x2343ccf90c9594bb8ada8e1675dc5dcf328e09f97146d6718f5d459d39056d4727c798cd99e5dd572d5a315319263c14e2b4c904fa7e7985789f3e41167999e0c92540912d5b117416aee90a2b4b73343847c8f319e0ea5b8ab8cb1e6a38669922ce1422ce66bbac78858458d1132a98a9b361e6a38a9b1e19a7cb8a21633c798c78b72b4264549991a264acaceaf20d544ca18539531965953119d1965e46b9a356c2f253aee15b2ee5993109905089927cd51b116a5b9f25f8af167066b4a0b5594af3e4113694cc98d3e5cb0af64cc2b1e16744c2269c8f30c518d2b45b93959ca71aa0a74f4b386a97e33a899326785dcc91aa56cef1753062fc9e83e4a759c1aecf82d59f27d5b4fd6b)))
(br 181
(k 7 11 0x177326b384fdb12f2ad859d7d1e9675310ce99319d36abbace33c6746b8bf19d3341da62af2adb320cd594665791991a34c57d1316043bc759524a87159327e38a98ae20bf2e22a4cb1991d66795b1aa898b688d1753b4d1)
(k 8 16 0xbb8bb8d7ab65c51b02dc9938d2f0b394942c56dad0e34bd752da18d46d570c8859ce32b6be82557d384ad17112f2ce0a9214baaa6e297714912f2a425e4cb62be82a57d2b47d0a93321672b614e70952664665652b59d0a997746c978a9a863baba8ee97d524152ce85495a09f5257519950c79aca10b2cc54d311533ac46d772eaab842d1b0d72dd5b3343061d64fcbbacaa481b4a959c2a459db15c42a6a4ab62fa10aee8be85499a2b45dc7d1c521497bb2cc9fabc859cbb8799772ae4683eaca1d6a9b1a5b4d107998f59c13e4fd1b1313cd8328e2360558cb14e1525ba36d8acebb89f9312ee978be83558328eadaea5b40cf66d991aa4bc5e4335710678eb47d9917ebb867aeaab87595b17522c3aca90a935a3c8ab92f6649f832d3118e3b2bb863ab68daa67684bd670d55dd33)))))))))
(vacT 162)))
(vacT 122)))))
(vacT 129)),
(pb 1
(pb 2
(vacF 130)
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
(k 8 14 0x7285e97518d23ec38ca91f5cccf2fe065b56b39bb1bb04e996cbaa6186d1861b360a9b56176c3b3a68461da55cc5f4c8865af6b185a8a519e382368951870376dcb56b3b1a34ac897534472ad6bb83685392a1631b41b4a70d2ac65d4c13443456d05c94612e0c2529e20cd8da5ac8f146578b52f412a678891822f4d35a468cb98b9aa61751c472af62ea394394c1664eb0e702dd6b654a9ae63426b466cb5a3e33a6948fb32276d18af95326d871992a6bd86ec61ccbaead6865d7b694d0843d8734ace8cf84eaf658cd2b22bb82f49d5fd5b)
(br 182
(br 187
(k 8 13 0xa361c528c51523c8e8845cd11c6528d68f2ba8549a61523545e8bc98a294af05e881314f10d69525e43458912f11a2b6d6b4a0e2344d2854b5aba84487595718e438710d6b1220caf8af34a4697918aae9822ea6b469421db935a196ae95e089574d30a51465486997a13e6096a1120ea1125c85e96a65832cb531c32c5186592e688136449a2112ae9aa15f2ce65828c6aaba5ed8b0cb1aa28c28d7b2bc57459dad5d5230d693b344bd9673823165fd5d30420c2f4ba9023a46a84bdc918d392b3857b2221e5fc1fd175d4d12949d)
(br 145
(k 8 13 0xa518a2ea2ea5295217932c6aaba0ea31c664a515d3541d2204a5315a508d08d09f68c34c9b09f31c628639aaae8a50871ce27c469526086646715ec68449b515f694c6995057baa408c6860b3ee08cf9672be5fc40b5a0cb22c6997a11e5d4699525a82f48890f0b91d423447857a82529a20a5344a30738a5344c104d97a74860827d0f23cc68c70bd2d4d303490e5f467d410afafa6185c8c72ae2949f19719733ead97f1331862d463abe18eb19576fc21c1648d17533ea0843986186af85d54131c30d8d59ccb06542e6dcb32294591e4608d68618b390f295992244cc528638a557c57cc30592bcd13549d)
(k 7 13 0xd29ab15f664ba8b9845d8b37666c5d45aac6c48b397f4ed690e72c61d658cc5abe2e633d170b999e316316549822be759634bc5ecc6837982336b48eb4edaf0b505b8c367cba95d06093e30c224d50ba93e52b320a9664cf05a99e30d675ac738dd84db5a13ac8a762ea274d28b557d5b)))
(br 92
(br 187
(k 8 16 0x7485189da5ec382745a8d28d1304650e329ca084c97a2baab84e8c115b2d6639d20e31862aca92ddcf06719e1a2608a30a512a5b8c71d209da5ed78879d255c5b9aa2ae2dce325c3044bdd513b28c694d50cf156156609c65f59b028d5b2d6146dd8ab176ba8688d52bc1b4ba846aba2a4c112f2fe2dd6309317630c6393ab38ae8df96716e4e8574795d42f463ac61565785789d2d4344ab98265850459cc315627ccb25e18955c5d0cb15630c6706905f2cec88498876bca09572766a83f9572dce5)
(k 8 17 0xc48d897954c0b533d89336d782d4cf68462cba8ae8e0b3e58cba8b3ae6c4865ce0acec897d48c2f24dd753ac0d51af2d4254a922ccf18b37666cba96b5a45789d6340e555cba8e916e2f56b2be1af624be9822b662c9d85755b5acb1b4216345c9dad20c127c618b73ac22c574504bc8abb12688e913b39c9d1672fa2be5ac21d672e65e4be996728c4937354196c495f2fa354c118b1522f57548da30918c48ea16a2742ac5f54c2ac3aabe2ae0caad96318b2e658d5f2a64587296e65827472a46246528739d614a608368c15a4d11632e65d457cb1891aea5edbf1230da3a8b72d22d29d9aa186be9360cb48c56c32d235d411e918e919656d630b58cb2c62eace8aeaae5cd2312e1a25293a0da2ba2644380d6318da4f8ea1a25284389f2a4c131c58cbe8ab95d0b706096e5f55d67c27c2dd695ec3a24395b59d6b16b16e58c3047595b5ecb397357d1f))
(br 82
(br 116
(k 4 7 0x6a84e8d548d990cb2d4368c1)
(br 202
(k 6 10 0x13a2a44ec609a22c6123274d1152c882e6cfb4634a67c3c57b17d19b38db755c2dc5dd7b29ce508b93a14e72aa62ee5cc5a5530a758cab85cce52c6635a34bc2e613b56c9d2fadc92f1b963599)
(br 232
(k 8 14 0x48d6766c59cb18664abb4297832d670b3b3667b5e56c5ccba82a59919e32d6710f27d2362466c4bc38da15e45ec63b2225e684b9b321ca58c2ea87b32332638950c738d891750cb2745d4b989d6858d54c1b454856c9d34a688b99ca5d416eba8e52f45d599013a1ad2334467a1e2dcd0b1a09193ac886858939456d75091aeacc8186688a909d2f45786789d66523635675ac065b9e6893a167152e795e17ad5858c32dbb39e2bd9119162c182cf963356c4865b1aea8376b397f32e5eaea0d1275a515710f2ce2eaea9a270438c6a87196714e6595716e728c69751962dcbd77439461c729536449782758d3561cabdace19f59c619cb18b196344718e554d7567577)
(br 252
(k 8 12 0x1892f22ae5482dd8927466c38d890cb16ebb8bcb427289185e8e357c7756b0e2b6a17f66db90e50bd38d895ec6845e4c59b538d535d426eba95f1776244dc5d5bb54d9d05adc173cbb838cbd06d13a68aea2bd8d1750a9b0e5ad692ee58c5d4c48bbaf258da34bc6e4ba8282dc98d5d59b1b118d6e5770e79755dd9d12f2a630cb19410a9635a11871771774dd7517558d690c10c175467c32c6088f6ec62d571bb61ce50e526eba8674e51a24e85597719748d6362567)
(k 8 15 0x19f2fe19f5ed5f17f66cc5848ccc8c12ee16b2dc719cacf85a8665232745eccc99f394394bd9996bc3aacfaeeb3856cbbaceb1b1216b09d0713956762459d7f6840b768c13acface2ceb1b122c6bf82a5d516a0d559c5acb7394186688d52b64eaf616a2c632c5b9ca0b7395a5065af65789d5dd910619536fc67d9b15b33ec48cfb423461b158cdbb22bb84e96333297af20c327419e54baa0e20e22d647a8208f48cc325e72afa1ab5dc6ac2be619530b3b56bb9893449d0a92d62bc32c9d6658d0eeaee16a305d50999530eb29c29d7b77430d7d0979536bd89123504e50be8b7504a90c4a1e1d52fa72a460a348ca931acc83a84d1a20d1274728e21892d44e9120713942465dccb1a24e8b20cf664dc8c219e38ca92f575)))))
(k 7 13 0x33e609ad1021aa4a8608b98a30873049d344182684bb95b2343549509d9aa4e9ca18a2ae7299e18e0ba728ae9aa0f24a855ce5274890ab8b7394c695215b2dc678af11209726c578f20b72246986fc8955c748abab61c12545dc9d9123a5232741641e49526448c28ccf2ba628bb93314632e758bf97d31cb98e093b6ec748468eb394c1016ebdaae2ae608d339434d8d2a469)))))
(br 113
(br 151
(k 8 14 0x488a915e2e56905296e14a57820c478af2942f4b733c1465e99617a639e205b93629c2dda32946384c8a55dc1365d4a51f4ca85cca30bb26431ca939cc116905bb265a4d10c99691695e5732ce609f60af3ec758b39532ec31c3ecc11672bc6844d860ad25d85daee33d7305197a14a578bb97606f189694a706f2bc5ccbb9535e414a3322a9762a44589b06f2be26c6321cc10a71462a4608b395e67b1687832ca711b31c304af16733c5cd5315f1a35dcb4840ada0c126d7304dae6e08304911c2d6b4a11b5a432c46cc7294758af9530a52a6b98c5ace678b617733c5e8c15e43540d6bb824452a3632d6911263829cbd15e336639821676e4639770916bccf58cb5)
(br 116
(k 6 11 0x2e4cc8e719954c2b25a8a52f457d5d3042ba14a5e96a0c131c3049714a2dd5f17b176878354b390f1a625c931ce2dcaf5dc54c26ce70baaa6638cd95e2dc9d854d0f06092e738b75dd5b)
(br 172
(k 8 12 0x19e3264ec5a9aa2f65ccc3aa63762d2bf84c8bd64ce709714a2ec5a833cb51ce5e859ccf2bc1ca4c8c12ad770cf0e72eed28d294a0b639c56c5dda543c558d296a5e9461531aaba9a50d51827285ec528eb395771530be99ebb9ad2d4791ad0af39cbb8b90c6975664d50449222ee33cf121e2ee5585185598223ce72f405524577173066c55b82d2aee0ef5dd753040ca5d4c1354d119f19e3ace521c33c18e8b87b08d9e21465a99e34c16a678d32dc28cab5dc4ec5585199e0b533c7b66c43c43cc71de33d530912ee394ba98d35495)
(k 8 15 0x61cad93b05aa7616ab485aab68d99917954c62433cadaee0ab3bc56c56cbbaa6878a999e2d8a9af2077aa616eaf8b990f1561aa2dd4133cb91892be54c54c33c51a82688c494110f54cc70cf1462ac3d8b75dc6a94a17231c33ca908b91e2dcb5384950e71432c6d98ab1771ab2baad99e1e2cd8b98ccab62b68dabe2be8b90eba82e4a08d54ec2fe3bc2d4af19e9db361aaaf82d4e110f0de528b918ea9869833c578972e4b69aa2366387295d2da608559962c64dcb75dc5a42645b85592ebb8578b196e5282e497156156579aa09716ebb9a62a663854d632760b72d46f18e11ec681ed6316ebb99e4a85d4c3aa617530e67a2e4ec46c87aee518879690d522ebb846d772dccd8658d511b16ebb823cc716e5dd5b13321e31c5756d3055f0ab14e1aa5b8c69772bd3b15f0914eccf21d67))))
(br 185
(br 151
(k 7 14 0x344618af13629c7988d98e0e51a2538665b93267d831cc7843cd1665931aa4d8ac8e532c336538b705e96a658bb6bcc118d1af2d466c665b92ce54c384cab423cc59cd798e21e3c45ab1a2d616b43d9964ca71de67831c2f49b19e16d2f42f5670817045f45f595394cb2d430c679671967890f5dc16b336678459a253854c6894e8d8344a72ec1e2688e726c3041362ed8f344635673ec2042e4b68bd2d43ecd132d69)
(br 116
(k 7 15 0x629c21a1244b90b702d6539c2918ad93e2eaa9843da509b2d57731c31cc31aa12e56cd325417691830c4f827c9b2ed233141ce578e88694915649f3040d2976919222242bc9d35448c176af996196578ad96e13e6086098652b322da3845dd9510f2ce21e16a60b2a385a110f10f5dccd86550f5ad5b57413a5b4ac8cc84dab24498e13e2464b8af96a6585649b0b532c27ca5304bd)
(br 172
(k 8 14 0x2ea67857c9b1a53155b1d61ce2f6cdb2609d2e477856cbb8559124e86797d2d4cb065aee57ccd9531ce4d86589b28cbd0891220b2528628a70871126586998f0ef32c9b1465ebaa0a717a678d51b46e439c19ebeb36c9864d9f16a68da109b3ac6accb8ed9a31d6326d2987674d0aee7286a8c32b639c61c54ccdab6336d286755363c4e9461ce63c18651a1e758af98f64c35457d5b1ce18639d93336438c98b390f326e49693aa16e43da55dcd11992be3cc744744cf27c57c61867468ad23acf30c79957b4cf1a12b6e697d66c31eb4834cef56c63ccf54c1c15a5a50a52b624433cb49a6ca85acb72be66c528e6b4233d9935419327464c87b4a754186cf9cace8705a53aad097d5dc95)
(br 179
(k 8 13 0xc70679c15ac3cd891756cc871bb1bb674c4857b1abb8c6867da10d9baac4aeac78c79993120b594ed098d19667853831a68ad61a28d9de15729c29ca333c2f42d45e90e0c7316ae8f265a462d6674658ceb1619ec4846cd119e12a6988d996c6aee3362d6345230438cc8f2678664cf312d79960c733c6598d68429c39e53b1abb8579a13ec31a688b597733d1f2946c468c6387799647c62d776842bd8d0e50cb1753bcc7a465dd89022cf318e5dc2d58d29c2d62ada147c33a3c99667972e88698439563ec1ec5a4ab04e98607b3bcab1a65385a8ab33c33cb74442ec5583c8c70bd8f625cef29c5a85dd6947cf317514a10f29c664ef48cbb8c38a733ca305398e0fe2ee7792e31eb48a50bb89d1fc48d5f177294870ef28c0b4aba628a513a3c8ceaee28caf0910a51e4cf32ce1)
(k 8 16 0xd514e35e156c7996282688d286a831c9998d68487ba2123755892d2c79a32e46e46e55f0d7abe65cea9b76242ac28632c798b76e43cd996bc3aaccb2616e32d6963d6d189186186888539e615f1dc504b917a658a09a27080c7a3e3bc8799e3d8679322dcb90b9282688a08ad8e574414e2dc8f8b5a1ee899e528d3052ba21cac49aa0af48c47cab16a13e50419e53aa65b856cb496ec486395315316a53989444e12543aa3443d891a8229c344bd2e46645e8b598f10f54cd12941cb6e4b4b1e0c7b32dc8c99a27256b055b1ec4ada19e14e13a4ab3218a2d46849d5742e4539522f4504d1384a3)))))
(br 104
(br 151
(k 5 10 0x3c4236c98cb0cb33c32d69078996bbace21e32d7f1de0c30b73055f0b759c2ce5d5b95a45a56b0bb3acfb)
(br 172
(k 8 14 0xe704da1e4cd8716d63430c609535d42eaa19672d667867d4319f2be7d8ccace332cbaf631e196af8e712a28d7f0634c3326b596d08fb32bd8879935d4eb0558b7326a18c9ace65c37e8d90f14367c64d5314361d9d17b33e1b963dd509bb5a694dcb2623e5b8d31372d687aea09d5d4dd96716773c25d1b1370ef15e3768dace12e5b8b396b43dd10b73263563766751b59c9b90f6e410f7448932e69b1a37e2864dc65b263aa64cb188db1ab388d96e2d687847c8921e69b22bb8528ab14611221cc108f06128c608578c139cbd0d2b82b6887887982087304ab11a538754538bd2944a9e2182698c3995046d777546b5ed64434c8db1a187236ce9b936af89a52456909310f33c5b85b8c399e31d5319706992a2dd872f65fcc31ce21e1862dcce85b9a64aaee2ee0af30c5d8d316ec38b597566487067aee30c33c5dd5343c5d4d293b3ec19743d772fe664e728d5b)
(br 179
(br 67
(k 8 13 0x6093b0c58fb57c1f652860ada18d43ccf5accdb2618908f8cf6257558c32c678468d533679b164ed690b716b33c5acc32761f6cdab618f0ccb1ed6862d9966d6d31a19629c678659631ca5c8378cf1de1de799820cb4cc56d0f2d2578ad8fb0579126598e18e2bca30638bb73c2959915ec6b120bd744b6832db726633c878af624af98691847cab0ab29c29c6b2762ecad843d6b16b34c5acab0c6956798ba946778778c712e5d4b18d3069b1a274af1ca1222ea51969304244f132d77)
(k 8 17 0x744678ad887aeeba85b4634a548d991771773bd1b0a99233122466082ab1a488e115b294304c48c4ab65d4cf0cf31a5d45bb260e15d45d4a518d23e8daee388122bb8b917717743d6d30454cbb94a0fb30d5b0af06f5fc29d0f1bf1b9322bb95311b15e665893bd2327425c32ca51692da6085ad931c2678dc83e863922384644a56652319d191372baaeec785e87d8a92dc17547cc699e5186795e16e798635930a91ca918ceab633abb9862c66341b454aea46cc7031eccaba332d685186f6252305bb12362664c356c30eae98933c23616e69aba11b7459d5dc31c2a89d2eec89690890cf7442dc6194ac69220a5794bb9691f467430c638ef5dc2dc3ecc356c3aad699d0af18ec4a4631e2acb199e3828345ead25c8e0825c918ab152478b709d28d9915b624c68ba9892942a56938495))
(k 8 14 0x5284ed7b27421e18e18b1f65fdb963523326b585b56b336adb322762eea98778cf23eb585dd9f56c4ed7f46c56cb48e8aee2eecab0e0bba3e3ed6b05b5995ad931692ee64c5dcb71cea18a1aa623e5dc5dccf1862da738b6b36332a9ab615325c43c7545e99d64c5acc4ab652854c43cc3294eb0e15a43a22f42b6e8b3a52aee14133a2f4a51f457cbb823e2ac418da678ceaeea08bd2e4950b1833d635a589047d6958cc9b1e0fb68c1aac78d35a443ceb19eb586bd1f57c30c7386656d57d5b15b025dbf47c658b72ac738744a51965b4f116934c56c47d6b43d7721d75))))
(br 203
(br 77
(k 7 13 0x1b4cc8c718a32c2fabd8394b914a3a2394ea9ad50d7712311f5dc19612a63baa5ec32d6963d630e728c21e12ac48a348d5b5d42a67582bc5f59f50c635532c643d770619171cedf86191654c87ad21635dc7393b17b54d931771ceadab216a2ba54cbb846b32608970a31993045a8ba9632e5230609de0b548ccb2f432ca51d51862bc31d0f276063a1ebb9ce564a9ab674816aa997732d2f)
(br 59
(k 8 14 0x61c31c57999254d50af3326585a8e51aa1866287098e34c112664c6ad64cc6b465a860cb27c57ab64385756b16b32c738778d6996bb848ccd98e34a7557756ca35d4186578c50af3542d6709532ee6386289510e6986fcaf09d5dc2b65790e65ace0a3574304618698c7186579122ee4b862828cc529c1965d4a32e41a631c952d4664c148c15e6594a748a98e7095354254c53321d26084a8a723e39ccc98632c5a44495b182698bb8d3332196304a7395590af046d8d5a43368daee658799822ce61c738fb30d2f)
(br 68
(k 8 16 0x13728618ead81226994e05b08f2ac2e47b29c5ad1f33c15e53816c3d94e47ccf21d670bd0d52e418634ca7395590654b533c39cd528c2d64eccf4bc23632a286ac94e20ccf1aa34c9506a9862ce638c115934cfb0c715e2f423c31cfb30c43c578a718669813acc86197a5748d98e609d20b219e7284e8e517229457ace2da3425caba31a5dc0ae9a3282c796ab195b0d308f956b1855ad656dbf5d448cb58acaeec9817a5756907f48d8f0c31e65ad1f05a922678c787f0a733daf05b4b514a408999ca57ace4385a95d11f1676451b0b696a575750b6982cc94617a31e22e5291e12e48d7f0c127c5dcaf3a4342106b496a5dc11b2d4c6ace5ddaf1f62a65dc974bccb)
(k 8 18 0x5a99630c6285a8c50971565c87798212e3bc5398623e30c384728bd18253829cc10658c3394624c12d2634b90ab2f4ef21c10e60843ad2698708c50634ef2e4d507b34c2ee528c12b61823c86b4ae90eb4996578778c697723e2bccb28d670eb2b6164694c68c51b428c2ac5f45dd8d21ccb2f45dc3ad7d3955902e4af0b4972559aa15e5a4e11a62f4950618cb5dc09746ccb5a4758538f33052f04a96a2f4244af0cb2742b2628da0cc95e6594a15d32c57577304e9))))
(br 221
(br 68
(br 101
(k 7 13 0xbbad60eead9af0ab35eb18c797f2d264c54d7b16958c34d5b0e55dd590c79af2b6478c793e246bf8bb95e7485dd7523e5fc2ea5a902518b58fb2d25fcbb8c59692c65dc834bc1f65385a89d04396a538fe2fe1222343cb1e12322e5a8b63c429cab09134c8f0b59772ac79a3e1823165a46b5892da6342e5752d45199e1722ba608d68d6867ada5585c8cdadaae96a18e102574b514a2e52309990e564e516d2b221cd32bd67)
(k 8 19 0x14a6a8b384792f0b6ace43959033c8759cac89534c5281ec8f99e578ac9ca2867596a21e0ab2f6c98eb0a55dce516734cc302d56733cbd15910e07d15eb38ba89dace4399e047cbbaba48ace326ac9a616a51867a5e6082541ec304ab33d67095564978a331ca70a30bbab21826a92f1ce61829421ead97f31eb6aea1ce2a6c990f5649798e10f23e23ec7ab2699362863ec5d55b1464bc0bd565432ce35e2ac879590b51162ad6747c0ba8f2b396a47c59cab29ccf0ab1c128c4a88f99e2ceae9aa09f25e618e7394b90871aa3046186a9951953046644dd7717a236b3ab22ceb68bd97715e5fd5b31ce9))
(k 7 12 0x187354618cb14331e28cb19530e71892fe1a687a4621ea9ab6ba82ea639aa3ac394c31a64a8638e70ad9aa17756cd319623e43cc31ec0c31e4639773546594a3322ee728bf99631e2f4d330439ceb56431e609af0c15fc58c2c6bf99691865aee2fe2ee3325fd2327c54c73a1e2bd5b3a432d2f))
(k 8 15 0x729aa31c5e8d6ba234c6e4ea869857ccb1a65e865972c784ccb939447caf9d10b95dc0bd63d631bf5dcafadad682dac4abe1d16b57718966d5b06acd799f37ead99b31eb696366487095024462afe5d8b506392a5ca460fb664c1027523182b697a748372bbab650ca98a9877aee7494618f2c6276bfad216934c739750e75fd5b1bf19b346c78df8a1b1ece858dbf5fc66ca9b1a2b6878a18d1ac6beaee19675ab20cb1823ad8b06b4b532c75afe3bd2f)))))))
(br 174
(br 102
(br 141
(k 7 13 0x65dbb5dcc386751f32ec6847ccbb4231c679b15cc312dd8638579123455b0af2b6cb8579c62b6053b1244b761772d4c397b2be2f6ba9c66784e9790a71c664982a384e815ebba8e136bfb7619eb9a4623e38c30c4f8b732c112dd8a10e31bb2e616a449426a889811eab8bdac6cd95f38c2dad0ae6ba99e08f8b793edd8ba32e748e30d7b3a3a5734c45d4dd865b1691a820609c648caf18b0a75ec919de177182354e333d3b)
(br 116
(k 7 14 0x5c417e34c578cb17357c61b62a0871a8e17e9d84cd7f08d0b762461aae5ecbb89f0369a62a85f98a6087845ada5292bb93b68422423c0f6879366389b89b34c6588b97f10f1462d4c715e718698af1de1de4f8cb1860b62d651d0f26e63b2e1775257304e8c4aea8b844ad630c186bba924dc224b5a7618a13699977304bf56c684cb861ae619754cbb97e3cc13ecd8c32ee2d669aae2e23ccb584ddb12e2bb8c35fd31)
(br 121
(k 6 11 0x2a65ac3057b16b33c27ceb47c5acef133060a66b48eb32c3acba851d2326e1d68fb761de27c0b754d1f6ec47c9d3049b17509f13614277a463ac31432d9d18298848d75525730b70ef48cd1)
(br 106
(br 181
(k 7 13 0x11e678d318e34631d97027cc322465c5599e8f8bd9de05dd4122427d336eccb0b918d284224bb8c7a46a08a08c69411de31d2332d731232d217762d5b064a462e45086791218d34a27c890896746486194213e1b4cf5dd4118234a6c46381e47858d274324c748cb48c14ccbf)
(k 8 14 0x15b19b18b524ad8a48cb58d770bf09f1963bc5b4b19ab2b62da60851b325fa929180c3196ddb125cd23189246af86384ea46ada661de3764d84d84f8b5224cb0c31962bc63ab615671a8e07196d5ec34ccb224744b88c1694694d88c11ad089695bb32ec484dd7b09b4cc1492fc2fcb7225776bc6c460b42112147174a112a07b22438c8f12abd99e0c1624b89a10bf1922925ab6216a54ca39a6312b6887b32ad82848f09f2b62b6639360f22242249f32c224a49a1332266c48325532de58c6ed6750411edd97f4dcbf065b1e5057348d751332e662c9d97b1491c66ec6085b86097ec5973276bb8504bf1c65cc9d99e3324ed690e332a2e28b99b031ca497e8bb12362362362cea92bb93b56c13e9b86ec9f07931c9b1731121495fc8f18e6582758932a1c92754917b5049d8c495f4dcbf48d57))
(br 171
(k 8 16 0xaf84e844a928b8af88930cbf16a1a259c362c69771335fdbb1491ca275730728cc95f2664e97ec4a46246524a39a60b593e5f85a8bf0f6bb85fab635e31e14e2fc4fafedd8bb9362fab9a46ba85dc7597e2241e4504bb8bf09f282cc8d36ec316d886c5bb34c891773445057317432c3626d465aee684890893ac2fcb999eba83ac225772d233cbf624b70c908f0cb0dd99630c9b9364f8cf48c5dc918cb09b2243764d93e2eeb99a610e0ca4cd1717357c5ed3b0b727627caf84faf2bb97e0dd91a3764f82352313e4cc9d95f2744ec4f8935dcbf0dda465381941048d2fc619361366884d9235cc6f177149624b594747cc1)
(k 8 16 0x77a7651d771472f68f8a08c5ace12373d3319d1a123ea08a0b162bc62c4182bd236253318b14114162d9d19d4cc48c67d33624bf28edd86ed8f2ce266cf84c4c5b3e3bc68498b1e2ce63d336c44cd5f5cc47cc118b123684bb8638eb6742fc638af4cca38c13442fc34d47282cb8d78619630b55042d469a8ebb82d5772e63d8448a10c313e5f9d6044ade47cb5044a2e5fab61ad282c78638a0aee5ccbf0c7055b7e5f8638bf17762daf09f07f2fd9f2e62ce13eb9b1edd813ead8a998f5cc5d26d235d40b993e2d255b1e0c6b129185f9d63049d4cc9885dc4d99948caf8274c12ad475fccb))))))
(br 72
(br 137
(k 8 15 0xe507b354608d30ab2ee34ccb0c316b33c55c33d1b1773554117f4dc2ee65b121062d257a8e1693546087d996999122ee4cc26e16e2bd473542664dcd530c4cccb5fc1866a84499e0af2acaf9331f665855a620af2be6586599ea085dd4734d6b1a11b115e57d47444196bb86586198a2bc5b8e89a6a384486aa82678a98cb15333d3146d8508d99e2d66286c56b63c32c57d1b19e2ee6aa822be55c634758c35ad330cf0b5996998e93857305b9a615e17951cd33a44ccab85dd5757c5799619651caf8c795e888a384d9773049bafe2828d82e44dcb7224ad851c8f304579aa3365dcd18c397728257d1b33ce3)
(k 8 15 0x778c748caf8678ef4ec9b891850ad6177246b5b3a5b541063a661460af28d33344718a09124dd8907793748c31d5b18b5dcb4afe6a8342689730dfa46c284195f15e448518449aa67ad60b56343bc5785ad73376c68b598e18621cd148d3332c11e639172be0d11c6aba6e5ac33c68a766083bd971970d35dca71b11de0d329d7761417a698d0982718719871a6b4a221a60b52bce31851a277a3626646c29c6186ab623121b163c972f2a39375dc16a718cb04fb2e0da7d8ef0af91a71a8e1c69d937304362c289d08f13e39c1825a873b62578c4a1edd85a8b911230470a761a626c3bd851c6d082dc61a8e31460b320af18e5fd8933654c43d6b4cc28e738a399f38c51cc4b0a5cd790e34dd5b06511a2a65a8b196b23608f54ccb0cfaa66985a986d083298236213eb998a0d35ad994c4e9))
(br 114
(k 8 17 0xe10e10449c26593a16e38c4445b9c25e8354b92d4174c105b9860f26a85ba8229226e3bd57384950918d513a2d4888f2344448c111b1963541de9d9376c45ec3c8cb2dc355413125c865860986445311232222dc9895e09932c448448d531218932d232e422432cb92d416eb591b222988524b52624ccc121c29c4cc3c99655c4448f16e70ace2661a11325aaae18a8d85aa2215e0af38cc119e6a86a8c30c155c354e32361c61829989732cb90698a3b0a5cccb38415660873aae1b12d51b0c117a13654cb54453144c30409f104c1196ab84b9230b59573048d13a12a182274411e410410557224d50790893441126aa762d4224c144422430c4f848d8950426cc132c22427d5712a2ae5c537276504d503549525c3ac9d1825b9721672f4ce88f9822ee30c60860ace2e25ac8f55c0c159d6b2dc32ca98b717a305114c4bf)
(br 96
(br 152
(k 6 11 0x654beace54d112362ee336b3aae0f3236b39572a651863d571b10bf0d327c65a22bb97f0cf46d130cc9b11975c57f0c546c4cc62871aee63d573a43a42fcbba2659d6b)
(br 182
(k 7 13 0x3165ec5dcf311339ccd963177336b386256748c2ae89abe056d2332c33c65a262267db762ee56d9704d8b52ee8997b38c26c2bce31af65ce951c2d422448ca30e32d4bdace9d8342ab9795dc58caba460bb9872f2dda222ae59cbdb3a9d82e64faae1d69189198e4ec4ecbf96aaf9532d65f8344c70cb13659c63cd0ae6ba8af867d892feab8a98355bb625752d65f85a4af8c326cb585b9ce0d526cbf44d33)
(k 8 16 0x1e6c48c4aaea48ca2922e8a485f8656249d0651e417e2e9121371944ec9baae2ae157194a352426c362a48ca9991a2d655c9984dd6918e4cc21ca3068a462ee4495eb3838d7714947d131d426c58c9b933234c50439372c6a48ab96b4cc2ee88a7611b4ecab8cb0af5ec524c70bf4cd6714708b97eab84da662ae9ba2626603d9aa392aba920ca9993a4ec344658a121ca30cb04f98a1366591a2664489d3a4691570af16a9d8a498608755d3726609b274196518b515e4685788f224e904496b2462d4524cb21c74b3e0cb0a496a698cf6ec71a262a8c489b0cb18f31244aea2b6cb8ad84d97744d851a20af26c63889aee7185a8cd95b246ba90e0e328ce92760af444b589b2fc2d41b5a12ae28cb4ace2ea19631e0f6baa262fc9b2d613613a2fa112c490e5faae0c326c4e9d21d279859d7531d3306a8af97744d7f0d5112ba82a8e31b133a2ea38d891752ced0912ab8e94dcb9)))
(br 90
(br 152
(k 7 12 0x1a63889905fad60d359c578bf09b55db10d09b15ac992fe6585f432d630d8aeecda261bb0bf15e6597f5dd67026cc699689aa68882a611238ccf44db12222651b04491b2d6d08b58b591b04f8c296ea98bf445a11e434c2fcc2ad61672d6698cb1532fd110b9aa68d832aa4aee5ad7f7245dc23463432d8554cc7a222bcbf85f8d35ac54d1b6c4e9)
(k 8 17 0xd0861aee748684894443a448c32dc91128897f5243a4e4b122ceb485f838d8f032ccf1e46b4d29a17254119751c1e4cbaf235aa4aea14226628250b92c48d0817e5789b48c679422922ea18b2fd23684149684a133c79354784e48bab42079684bc989276ad9d202fca15aca48f2336266d08a0b4a2ee282136c7b426aaea14968431ed0aeaab8704d09aa8d84ec4cc285771e5a13a43a41d2d6bc2c49122664ed695b42fca394112307b2822248715617e618a099eba84cc44aea5fcc483c95e1a117548c684cf1e430a30b120af2c6c4afe5a4a13540e3196d086ab9207928e65b62baaae0af1945d5730cb26cf314719e0af51ce306aa8238c0e35048933d752ce4ed1b1470b5a664eda11a17846b571312276d88188a39376c4973a414e6782ea658cf56c33d1351c2e26a97e889723423cc29d8511314e8884ed85061b0a4b9d21d24446c5851dc5d456c25da1097614e938c34c3cd675a4e1))
(br 204
(k 7 13 0x1490b71961aa5ac112b59d228ec48345475d451c45d752d665ab60ab9a2b38d504f8c34ccc48998afaae5ac3a299aea4ecd52fc624ba8508c31366a9462ce79a46b688995b123050aea345853cc33a5cca0a4661456cc28a36246141415cc770b398e44a463ad750ba9d68999612e2b626e63912749c20f36741965faae2a65ac54cbd3a531)
(br 228
(k 7 12 0x2ae3a4688ba86a9d21d24ecbf1a2b6865d472e46243a4b96142926a855cd55b44dc2fd490a49aab68889371111863554914918b504c48d55b4d159c59c659722fe614b9862ca49895b4bf5d5230d105d4c91a2b69962ea5c9d617215732c17e2e4cb44d9d15317219d54cc93a531)
(k 8 15 0x354196d09731421a1284d5133044a466a97eba83548944c354ad9d265405598e659122e6519130893a4e106aada112146708709376857534432c74a621aa344614d69c21c2615c51721121c231d5b09b1123457515b2463ac3a4b92fde1074bc2ca855d49123292196ceaea3765d4655492fc3548d949614a0ba22d646cc48d57046753104cccbada2e49897e5d571184674748225a113327612e13616e659121412924497ebb8e09a11a15d42bd6748d6d048d754cc246e88abb42a48d26a85083a2ba913684a0b3a444684659d2324b90990e92225ca621731d1615791122ee266b59c51871d244d9d13b4441d2449335d5a138479))))))))
(br 180
(br 96
(br 102
(br 104
(k 6 15 0x17e266069a8eab96b2249d834a8613b2252f21c50d790f32f2bd847cab11a34c5f99615e4ec97ac618654c79a6e28e27651c871574dc5fd631775ad23)
(br 54
(k 8 14 0x18931ee39870d6b0e63d5919b5dc17e43854cbf3249b854cbf1e6c58578a716f33c4dce312f2ae5f9122f247c2f4324652243cd3761dff09b8a1b5a5c45f93327d75050c8726c4ec97b722868f8b389f336bb84d9e60d69362fc9f09f2f426d715d41e662c8b17526c9d9121bb50cba84da5e3cd8774c7f4224c4b821124edad1372765fac62ea197112678e350c382b1ad62c679af61e64dc56ccb9362b62fe9bb762661365c5375d429c5d4ef5cc55cba8abaee5f85f93758d23)
(k 7 14 0x17309baea15ea18d526c50cab8c9aea2fe2e6a1b5abb831e658af1decb9733cc11621d730d31560a121c771924dc9f09f2fc2fc9b9630bf6ec3cd735ec2664dcbf1e6918e30268f22463e82ad7b15748ca50bf1749b08d0c5a865acd317e4495208f88b11e32e4f94217b13eb992329c650652462664f9430ef4bc9b1231a6133194ab32c1925386186188f99e34ca10c59bb55c979362bc34ccb19489087aae192978cb38cbd)))
(br 186
(k 8 16 0x19616a3ec879365184d8c79969982d54738c38c9997a2fc21c5f9a213e30a5aa5e0a31c6b886897aa18658c2b5e55c719bb0b9b1e69465cc7ae25e454867c9b1e631d8510ea38999a21c62a468a865c837e918f30c49bf734225d50e32a425e32d736b42acd163c63c64aa6998dd9971b963c37e4bc76cdd8e366db91bb625991bb19d372c79520bc8fa224bd1c96946485eb760ea324718c52a5ad0a32f22e656c87345475b45c4718d10d508734463c79b0a4485e97b1861aa38d5313e3cc9194a9b8c999737635a3442e632cbd1f93458f0cd9bf694695b96145ccef99731e2e663c456645dcdf98f21c17accb76a38bf99758c5c47785e97151cc91850cb2f4689994bc30a3d82e6e9b1e31edf9a3079b1ecb8876641de32d8f2f4664136cca1e2f5bb4cc2e2bb8c2aa62a6c79994dd59)
(br 90
(k 8 15 0x4da5e13b18e978f32e40872c6cd953312655c92945fc438d32764bc99888a6eac888888ab217eb592f4c42d68988f831593444798e6afe5ad590b5a625f810e6389b4c52f0ac8f22341e49b072528978f311b31cb91142944dd3117311b2e4336ab91b4c421c9b94ab3865c23d9f31ec991f0e32d65385ac658bf21c4d9a623e65d431b526ebfab2b888984d8f318e23e26d132e42e5670b92765f8978aa1ce1125cca70c3053912438cd9366986a8c996b34d855640bf2ce698e361467cb3ae2988da2da4c438c6b511053912222658e3057a224db762f661c4457750c39c65afe18eb5ab21421bc44829ccb18e4d85649b1225dce34bcbd)
(br 210
(k 7 13 0x1f6bdb765dd4746c37ebd8ceaeea1850c9d89d9472251b0b9a864f867d472de658f364c5ecb993b26e196b1a222865dd6b07d89b66cb582ee719129d8d6a861923eccb4bc2e42e29da2255cb592f2625f83625ca8e4c45ac28ebfb5a5ecc7b821775ccd188d9364dc5fd435c45cc57827cc526c5ad1f07968c9bb321ce14a2e431465936a391f61513)
(br 54
(k 8 15 0x4dc8989f09f4bc5f83284d92213b33ca70bf18524458c2fcd11925384489b1a25e89d9bb236336a1844b263364d9a6e983254314321cc79371d526ed08cb94337663dad1936d464c7997f2365ac97b0a31e9993e11b6b450d635ed590d519e38c4cd8f0d51ce2366849114eac8a3af214356563091a76b382244f9f631c73a5e0c74ccbf1132b22e2ab8f34dcb904d8ddb261b55c59722669813eac9a6c296708f2ce55c8d9c608938d2f16b2fc2ac4bc629ce1c6b18bf09f34c46cc96b531)
(k 8 14 0x19317933297967027cdf87d1a2dc9cd665591597042d6ca8e09994bcb39521971a29b86655932ac7847ccb8ce936ac9921a23323444dab25cd9f11f13689ae21e633a9d8624ccada27c65a5e17a32eb8858c22b1297a620b95c42e48f97711226ca944c33a5e8ce8d0b26b8864da133268ab20b94ccb693b0d690e9883765cccb0cb614451522ae718cf44c137625571574c4bf032cd12e434465ada196988508451cd2f0c288db32dd98f0d164c30a888dda36bd8d0a8635a6ecc28d0a863cc6ed1b225590f5d5))))))
(br 102
(br 106
(k 8 15 0xf109f33c9188917b246578449912f617e64844a6e1de38d8f19ec38c38578892857117b17b0d2d282dda52242245a8a50891843eae2ba833d7b09b13b2fc890bfa6e26d2358c16e4487184d891b1a5f85d49b09b44c71a8e1369792acc865830c57857996a394207728428450cd35cc5cae2172284cc9c6123664bf07b00fe50aea2bd47122cc93630e18b2fc4d8e306596e28547664891890a3b762dcd0b4a4a834cc39632342359917112358c25edd85f96e685996940a1224cb15726c978bf5b5e913709b95e4a84497b246b19870af665c11641764f84d9562fc1c65585597e13b5fc2fd2f26d6314314334c648b92bc684d69891bb09b38dc50ca09f1362adad24450cd361c2e439ac3912b88448b933a1af38a5c8b511234dad5d46d)
(br 186
(k 8 15 0x15627d171710c7adad6a4630c63d5332c26c31e718c79965a8bf4bc2dcc916737626c689e61732b65b82f4b515632e5fd230cc8698ea2d48917ad285eccdb2e05ea4644b7609b66426cbd5cc3bce363c38c4daf21e2689961e6648718b5ae632d2f51c45cbd8bb8bd9a3336ac9897543c4979a21a15e4698c954c66c16a8f8cf6ecb185dcbd16ad28578b71e66482f4b50b7324558d30d31561ecf325458cc56b438c734bb89f31266da55c54308faee54c2ec27d8b3cd37)
(k 8 13 0xf330e30e978d303bc8fa8e6588fa864bc870635874bc798a399634d8f1871bb3cd370f326e4bc3cc658b70b747d4358c1125b857a5e28e2bc2d6a3843a866999616e2243ac44a5ec380f6b1a5e14326eb19e60b74dc97b3228e1122e25095e58c5a9961d61d62ed2f057a3e3bcf361c23e79867d4710e63cb194332cd36244912f17e0eb4bd870b91527985f8ab32c28e659a625e664664f31991a25b8469961962dcd315466461d8f1994dc50cd331451c6b46755327611a54d373cc234cdaae19243c5fa5e0a35dc798678ef1e6a1b0e1e61e6638bf1732dc50ccb58c1568f8ef0a714727ccb28614309f32d7317e344b734db10156a3b3234ccb06eca361cb18b1996a184788731e16eb18cb1636652f6245d)))
(br 120
(k 8 16 0x5a88d99613159c9797a34431a6894a0cb204d684397a31416e3245a8c52545e8a15645b47d08714617b324688b50eb2f55950c3cd370bd9a252aea038d875dc63a5e3cc658658f334c13e224d31a228e4bccb46c31421c5096a0c719234c9516aac8890d6ab23e85a83e8a10c71a64aab234465868912a19375d44906d13112234c4c51b0890699365e84d98a25e548548b7344658aace8325596342369896a11b1a626cb697a2d42f4cb0913458905e99631412a64ab234417a648d11a61a63256d1962b26382855933d430b74dd75174734d6846c2957528c294bf3445a816a7d82d4b744ca50af2c65b4bf7e425446cd1032244caf16e2fc951a5ad09566434462495332c68c296aca8c681a4a53441b45298a16e0da46c9126c1a4bf0c517b236245a502cb4acc8a19a61a6ba92a0ba8d35c5a517317526c5fb3212ac6985284284b5564d5)
(br 84
(br 136
(k 7 13 0x34c5b4bf11b0bf33c718af08717e69b762265d45a88984f8b699e5fd751131c6c38af6ed471671a62261de44c71aea34d4763c18d6ed8723618ebaa5e05a8d329c7186199eb389b58c61c898b50d6ac619e5aa5e13669a8618d0d32d5952ea0ad90eba9130bb8c75d4950d30ee5a9c22fd37)
(k 8 16 0x13725e4389792ac4833d671a62e871831d372764bc69ace44c4ecbf11317eb585ad9d312ab83ec5aa5e34d4323c14a18631c648aa978c491318f3123165cc5faee1924da5e3cd8728c6341a22fd873322866987994358d890a712f34432468b0e31a5f8708898aa69844d433622fd6316a2e96e0b734467869a260b69a689a8e59c192cea7616a97a3619e51c688a3067a865b851ccf3cc35a615791a258d2f2664dc14638c5cccf1a2a18d68a3b1219e2dd7714754d1b0c937650cf30bca8e17351cc94bc18e3252f0c92dc79a66b6831c4bcb538c5f94a28e23c1a22f463946a18c7847c63aa62c6c4a861c63457701ec95325331574dcb70d30d32fe4dd850b398e30d970c928eb9864937344f338575))
(br 136
(k 8 16 0x891362ceb885d48930a2f428e658bf2042eab88f252862897b0a2f459c9524417e458a718534c5e8614d317a4d826c9b947614af032c638a751c9bb0a19f23cb7851d852bc5f9a628627650c8708726c51d8f0439a69b8bf5c433c950bf14317e678b19965e91214e0cb18ea393709b26e51cd361463c5cda50d350c9bae22c64a8f20d351c2bd370d309b19e418af2f46286789b2549156461c56c8996734c1366998e0af44ccf0c70d315e4d863ac66586997e988628951ad5cc5e8578cf1a616731cb186793134c5794e12a244c5614e1)
(br 106
(k 7 16 0x2249b1ad09a2eadc972172528da2d631ea983c83ca5e12f46cb90f891209b28ec78f331a6e4b904d8a551c9b942ba8448dca2648bf20f211b2c69792225e50b2a2fe7c42bcf8a360a151cd3565850a117e2e446d9519f2de5fcd2ab2b896d)
(k 8 15 0x5b8d325e30a6599513b1462dc58d2f38458c18b13647ac6978f316332c17e67b0e196196a38a3a5e22667a3638263cd698513159c5f9a6c48679430e34bc2e638ca399e8d851d850bf2042fd7117155ccb0e70b738c50c615f133c2bc4d9f10f228422435a3c8a151ca732c2e266d430cfa867982bd4732c9b9a6ac809b21ccb25e2dcd2912284bd0da9713245c489028c799921c667baa32cb917a2a838c63c8908947c63cb1a5e2fccb29411e3b85e9c60e30e32dc5dca37545e88f9e64a8a3b0a708508bf1bb2244cd8f0978c792f5cc25e6588f0cf28ce317e4085e9330c951c6e4c8865a66c7912ea8438af12f0bd32cd291217a648791432e5ad5b575)))))))
(br 120
(br 186
(br 102
(k 8 16 0x3544bce316e23e798c705f94225426c4a8a135428cd11c61ca11f625490c5b1246d7111b31632db1050ae2345a50b8949154394b8b4ace8f09b1322684e8b1a17169438c7b0e5625ad021edaba2a49a11a26b56d225770bd0c4aee3154911f14732c524c31c62925faf62f638d0f0979362f63d8bd9866840c35249b5dc65832d4927d573041992251f11b18d17b07b224b75cc5cca3182538978bd84496a2841025a91e28d1b157304e30b71aa2eea497e6784789f14617731251d572dc23e5dc4daae608cc85089d524d51630b5146718c71a62dd430a9a9213ea38c30f6658ab8d51829bab614216a7189b97e16a644c492a28616e9b9415ec1c62254712a4dd9904a8f35ec4f8cb16a225ad1531c62fccbae219b55c1e64bc9b32e38cb9ba61822dc79af60aa5a84389d32d4912f08930421ccb344eb)
(br 172
(k 8 15 0xd699b199614b79770d523e23e65830d776ecb9aa630a43c16a658d563563069b5a1aaccab61aa5cc5cd5b0d50bd92a6288f94234c5e85e8c51ca34ca70c514229c5e96ac2823ebd8c733ec28c287717a7599732c18ec290f0a71f6bd99306a946ad8bd996196759a22f65dc33ccb18e71a8e0e315ebd863b261c65a88f97b33ead8658b98e32d42bc8faf616acf88f98e608688cb1935ec5a868b2e0ab196bb9c6678648e319e5ec688cb3ad430b51a60b73ad430eb3cd37)
(br 182
(k 8 13 0x1d617b354304cb1d6a98a9b261aa32c1aa528354a56746ad890d56b5d10355d1674c69ad7257719b0a31e6344718b99cb32ceb1c919b1bb645d11c6694d68b58e3625770a3051b32c48294d15e438c754294d128d9156d4706a84499672411265ba2bb81124396a2365e8a517e14a6a99e0c932c3124496a294eb5040bf32cbd0cb38c68b420a533c6254935a6841962bc638b75dc2dd5b14a1ce759363263ac3ac67b42b9828ccf34417a204b538d43)
(k 8 15 0x608b98a10411731c4a71122fccf0b394e638548c717a2864bcc138c2544bc870b72fc17eab9460cf1d666d4314746c26c63a5e16e79ba6146608614bb96e1365f8c1147286504b39462ce79af60aa0d29b94725ec89a228219e30ca107912a30aa497131430c1e4c722423e2eead96e4d8184950c722450ca48e626ec89a225e0c36156b043cb39f6a085ed4955d7726e5f9aa0fb322282bd96e2f6608af11b13625e6898612f344bf14728646c182538af4bc304a985aa5e5b8bf38c34426d2f0bb95338c97a8663879879af64bc344336b19c61462ee718bd94ea3a3625ec58dd94159c46d5b04795615653823cbc8de71853906a18bb92f2825f99e16e17b1f4d10d11c4344890b70e21771c4c717b3454909b1a233c2923c96e4a8ab8bba822a65057b09b4dcad97e19e30c30d37136089524bf284d5794a5))))
(br 216
(br 152
(k 8 16 0x5a99659c335970cb5cc3945e866b325f82d4cb6143345a8e52dc16aad8eb199224395731a638c292665130bf6240a722589334b39820cf38c5f9320bf62433460b32518bb8728a48e55dcb731e4d8448b597e09f5dc654c4a8e63d130e317ec88b5ace65aae19a54c14eb58bf1c626d872ae09b3045ac7d8e3136c38728cc94626457b1ab98458b5b1ab385f99b2d635617ecd93662c7dade1c63365397304c96a5f8668e326d63053b4619a5bd8d1735f4bf85f85eb1ab58c698559c5bc9b18d5dc394609670e55dc5cd6b55c14e5aac665a5e0cd47cb986494e0c13349b0cd32cf31992ee614be97b0614b517a0e232c5a8e333c634c94bc635775cc2bc539130bd32c2bc6799ab182d4a719ab588985b99a16e13e5ecb79362ee5bcb3b0a2deb999613e19ab79a606352f5cca72b632ccf54d1b)
(br 102
(br 96
(k 8 12 0x1849b0a7106b98208872fc998799574dca50fa0da0fa2ac528af23c186479461a22fc5dce324c17e478830f24f81863c8af1f417e308728cea923c94a09f1e46d26d7b0ab0a32bc3c9961aa21e578cc9462925c4a705fd715249f1ad6841aab88e51372664fb3a1d625ea484f872b3aab83945ecb9a924fa6629251b2a0ca1862ee30d4725e688e50dad282bcb189f09f4dd490518871945ec3a95e0d4d105d15e29ce51371361d65eca708728c6d62489)
(k 8 15 0x4f8cb12f2b632c10e5ba364483c9d60f62ee18d5dd1b0b72ee2b64f84f9ca6591213e758754344978cb0cf46dfd0b7196c691206894a3fa634a7146448d20d25e858d492d44bc1a65b91219e8d92a1ab1211b56c1e4eb04bcb59960adaaea496e3cc8d9124f84d84597e5185f8cb0eb15b1ec9b2f4558c504099e0e333d1b2d45d03c83cab609f1e4a52fc27c29256c9f0adb3251856cc31465297e4482dc91023eab92f2fd7711b2d45dc8d8adae65b9120672fc5b8c70bf97e30c0f4c71e4a526cd5))
(br 202
(k 7 12 0x15725e0bf254d51673440bf4dcb58c797755c9d8bba5ece82fca509b30447c44c38c875dd470e32ce3045fa7615e2dc55cc14dc693942a4448d5157294196ab9633042ced78b99ab11358d930f30d54bc34d57196bbb1aa483145ecc119163c5acc6b8226e688224ad9aa3144ecc16b469694634b5)
(br 232
(k 7 13 0x1a6898b38b398633d1b11b28ca183ac51cb5b0a898bd32c6146359d15b44cd518931a18d2c64bb0a0e2065264b18b538cb394319667838d853326345a9d69786a8bf1734bc4bd631635dc4bcb19777a446c44c679820a09572fd9d3549f1a130a5ac4bd770d527d8d18d12f354355a505f9aa729121323556716b0f32d65dd670d50c11aa618e344d7b14909797e388d52d4a5)
(k 8 13 0x2c65e4bb8ab92f2fc39458cbb9c689858d2f7a41c68986a86a97e72872acebd825e33c710c7264731890f35dd670bd97e6ab1a0799a24a85f9132926a8790c319e2764bcbf3948908d861949355130d50fb17e72a5e4f838c0e2978c12fdc92d416e30c3acc2996899670c718532c11238cb533c68833ce31a25ea5e35416e50c8d99e11272838d1317e1ca3982fc4d8c2194b512f27cc1167182644979a20c116e7284ec9799e5f8c70b3af646c979a238846d6722617a3046382f4e32d52f12f2fc9902d54926c688225f1022577635492fcd5295e5)))))
(br 204
(br 141
(k 7 10 0x1aa30ca50c31969882e8d5112668244cb14e19a0e253ae625e7199e19a16324475472af617a518c499a9886791312f5ccb382f53132d8d54c6242f4991aa3aa51832d9f5bc2b664d5919a19acb8ac8cd38d7b1a30cb1a6ad8d19c6aba8e0c6a5e67860b4226d3b)
(br 151
(k 8 15 0x31c67830d7319e6a84c9d64c41224e8618bf3941aa33ca56343ac678aa1f418d2dc5f9aa6259507d304395310eb10f1d6608c5b3a18233c6384e8a11465f8ba19e6a99a44822c5fceb2fc2de5acbf0cf6158b0d18654bf63463ad60a52fc79b16b9814a634d52625f8c93ec17e0ca6099a30a6a9364f8c5830cfb1852fc44ceb5bc51d7f2760d526ccd8c293132673d8b18e3cc3358d5ccb389dac6e983ac529324c46ab221573462c6718bf4c433458c1c49d2f46a9361d64489892e0bd14298b1a1aa26448b0a09b55c26d33304cb)
(k 8 15 0x51c51d7b47c638d08afb264ec14aafb0a276ad8668a151c19a638bf524112618bf19e28e4eda32f6322334c70cf47c1134cd856356b35456c2828f8758d19854c57b1316341829898e32244d470bf31a99ad66585284e9962d69882fcb715b2f61ca334cb1528985b8c359d891410624cd13b5b4eb13b56c2263894a5b8668cb0d3196b5a62ce86687131217e658388b3b124e87928c19633c9132a2942553126426c47ccf17b2765f852b4209b44c44d4719a04eb1266a924ed5b35432c9d8c30892ce28e8f89d93613e5fb7623e16b47ccd67c17e8f8c311715f27c6193663c7396b0b9a3ea3a2660aae098ace13a265591aa1d655cbd982142312988ab9823accd47cf3)))
(br 198
(br 106
(k 7 16 0x525595fc8d92f0689861865ec4f86196a4d8a49563cc3ccaf133292505850c9ac6638a097e09b30c638bf6bc0b726c951672b26889b9af282c28a117ed094a12a4ec3944a8a093b2fcc28c89a25282dc5f8d12942949503494ac4a922e614aa498528435a668c9b2a5b469864d4319ad089bba219a30ae8a820951cae08d10cd0cd44d491436b4b3b120c750c74537644895dc3426458b2e659c142a1a3e2826588f8cb524cf)
(k 8 14 0x2fd572d60d6ac85791309b1a2112899572ce5bb123365ac26233d6b08b13a7585f8b726ccd0e50eb334c316331c286678579920e333cc49312f4324bf2652f0c91a233c3442ac224d113666b12798292b389884b9ca0a739410e98ac6244578892d5130688b509f394890b513a7599ac498532c29c898cb0cd2f61d533438cbd4c45287199ea0837667d7722419e6694aa1814e7199a0a994eb999e1734c4bb8bd32d2f2ce12f33c19eaca8619e98897b124ca360c399233d3115e34c2dc910bd2863cd5915930a19298a3609791b4c44933409938c5f99e19150c8d9a213e2246899a528b38cd2b216e33d2f12f19e4c84bcb5a626583344da62312529590cf4ed1b3959d))
(br 106
(k 7 15 0x728a507293326ccd0cd25435a9997e26e68b12704345410d15b41772b6cb8adae6cf8998ad9772e64d8bb97e89ae213313317e5294744c2952f0b7a5ea0b0a2da0cd56d9706d14a68866b261a265c334cf04d99a65d7750c5f8679774bc3345fa6e3265ec2fe52a6ec28ad86795b2fd3b64464c674bb8bd8bdaee608bb91b2d6adbb633e698609ad3422e2c98a19a2b68bd93361559)
(k 8 14 0x25ec39d656c46d710911430cd46c65ab61a222ceb62418a5089161411b335710bb8d10b1aeed68bb9ca25e7599a0b725e46c7999a2d49512f14632c916248904bcb512f3358923614279a62146142ca88994a0d319633d1b18718f5ec61d9d50d590eb173286678224b717a2bcd116331c55cb18cf32c4cd854bc55c4ed2f2fc2d497a624c82d44d889ae625e658d162419697b0a19614a163295894bcbf0684bd44d6d1870bd2d6c28d117713e32d9d564711c12f66b4c286b4cd6245e4625771775ccc2a5e226226b9ae21ce3cc5fa6e0bb9bb0bba5e5a8f361c32d930c2a36bda8e5ad59189157394c2a620bdae23d8224688cb1a58905ab0e3262dabbaf639d5902d4ab22e4da262c65bcaca5ea18bc8c3ab25c45dd7b4ecc1))))))
(br 114
(br 186
(br 112
(k 7 16 0x8784796a14a3acbb9f611f0c52d44b95b26e5b8d355c1935ccb750c13e2f610e27c5b9d656c9d04791f25e2d94a13a51c1c4a51124b9f60873ec830cd12e27457a4605b93ab98a092e0b95cd230b9224791570a3aae5e9a60ee0fe63499912559960c31a6a38c5067a8e152c297729c34c51cab32c2d52f0bb85aab648cc34dd11)
(br 172
(br 98
(k 5 7 0x998cb0bf3ac3ac29cc10a71e41e59917ebd82fc678f20f24c86e4a7304b5)
(br 210
(k 6 11 0x2b632616abba862b6878b98e319650ccc9d61c65cca18ef14329c112a38991825e8dd9b930accaf61d6978bb8eb4dc064d9d354a56641ed5b0992f533)
(br 28
(k 8 13 0xa532c2f48913219629c372674cb2942dc951323c85c85a9120ab2244d85a9965e8878a19373ac5a97b29cc10cd19646c19a538ab15e197634b512432c2249b13e29c1126a8b717e06a6594a1122ee5f99a0f60b5ba2ce9aa2d4951e41aa2559911268856d9d16a0896b4bd19d6146158d18526664cad937664991ad06593e448c299308914326dad2f464c38c326449365e81124d97abbb6a0659125eb3a0eb50cbd8b50c34dca709906f26e448a534626d99305f9)
(k 8 13 0x1824d82b666cc78cf1e456cc16edb91b97243a2236c29a11bb764890eb30acc8224cb13268b1a3361a21e426cc164c305d93420cb23644aeeda8878bd05385f93e32c7929432c614bb95b2fc6989b2744a81f4c13446644cc5dd437444cca1b1e2229b9123b23265dcecb7e2ee684c2ba20e8aeea38d3196dd85ba6e4cb3a0b712e132224fb1772accb17610f16e4d8b9996618cf02d4890b512f20c55982718b90a998250c9b09913612e449961725f97a2ee2dcbd8cb12f2d432ca39433ac2e68799e0eb32c490790eb32c5a8d17240bf5ec6d09b97e7587592f2d6878b5304a70a1b1a43c23628e658c29323096a25432cd1067a8e50c7934ddd))))
(br 102
(k 8 14 0x19e6a8b71332f66089983e879304cb1d60a532c18265a6618955c13abb8ccaa6112c4a926a83adaf3425dd2f2fc2fc1e4eb05b97e67a820cb2fc2fcc120c35455a6e1aa3ac3547b0d523c30c8917b12626c1e49f05f93e2d65385f936449820f613e75a5e8786787b0bd14e44856cbf149224d50cf2dc08955d7732cd309b821ca917727cbf55c061a6e4f8ef1e430c890ef5cc3324e84787f2944a8d29411e4bf0bf1565c9aa09b51d1b0a48d31064f8a515611220427c4ccef1e40f24f8ab3049b1732bc2e63c881043a661d62663f93a448204b9504bf32d23)
(br 92
(k 8 15 0x618c795f1ce21cd50d515e2466589f17339c5b8f60e71c66a8478c130c5ccb70ab32c2bc718c30e310e5b84398213321c47cb532c7b51c16a6094e1ce5ecb984fa6628e91857da316e12326d712fd5709183f9562fccb0ab46cbd0cb1821d6635d10cd9c6bb83445f94a3ac34577274b1a5e1ce2be61812ec6b5e15613e3d91233663cb8aae6aa6e13e3ec558e750c02044e97e918c265825cb99963c9430d14bc2dc718c299631a52865a468d83c8bdb722941b91e4bf12a918919b15cc1f58d35541)
(br 82
(br 232
(k 8 13 0x3448d85ecd116a17e5cc792dc2d43c85f96e1a11e4bbace6582d4a099616ea38bb98d4bc48d1b286678bb84cc2dc5b3ec51c9705e8c2524b51561e4cb1430e35dc1a5471771126352f33c9904d996065a466146115724654b121c632c5ec1c4cb6757707783c94e6185599638c68a8e08f16e6185baee9ba220952ec658b51472825ec1965590f19b2fdaf3420c2bb9a20998c25f8ab0268bf184b522417630c5b92326c1c44dae6055c71525772d6504bf05db1e5acd086184f96e43d772541495dcbf13e072679123c9aa1234dc5a92f09b4cc2fcab92f0bf4cca18de0b538cbd16b0de28e4d8fb25e50c51d1f5ccc1)
(br 252
(k 8 13 0xbb82dcbf3545dc2fcb530c1fc29ca0989254d118516a2ac2ee7d9a22ee57c9b1332fccb0ef04cd6732cbf48c2dc6585faae0bbaae5f8eb48c48c65a66fa814e6596a16a47ccf05aa225788987903c996354fb0791aa8788996a2ee979862ae18955d4910f1c66a89b8d52ce38c8f1331c66592f2fc8908b19643c32ce306093643821c5a99628e6791219638c1c6bb96a978978999965f97a0a710f12a4488793609b1e4b730c55c2ee9ba224bcbf04caf6224e31490b72fc504e30e351ca199e17e2f67189b30429cab97b1572fca09a237826c5a99633c6144d9320cb264e305b90e6886789b93223632cd166443c30cfb1b12ac354658a499e5a9a10cb25e1866ab32448678730e322457ca094907159ccb0892c6978188612dc31230a225f85b855cbf4442fd2f2a58d)
(k 8 16 0xd52fc1366189b91125e2dcbf6443acab84aaf66888986a97e6083c85b98626c7196a0d52fd2309984b9c6438790af90e4d92f03893321c478812fccb0354bf48c4dc9185dccb2464dcbf55c32c2dcbf32248ceb061b7699bea0539965a855c790fb156539861a257850c2bc4181c95665854a5ed799914e6782ae66549354312aba224bcbf2243bc254448be90f16e4d98616716e6a8ab98b1d68897e05bb4a3c9c61121aa5f8a394138ca199e30a26e4ccbf1c617ebd9823222824bd0f2ae3ac5057b3446f04bcb51827185a85a9c665815625c8732c61936196224bf2f41121122c8a998f326196bb8c234589021ccb184e4848d8966499068a820892463f8354bf0d543c9193a25d9905f97a2d5b11c42dc55c30d3744433d2f2a58d)))
(k 1 0 0x0))))))
(br 216
(br 151
(br 187
(k 7 14 0x6285ca861762bcfb0418b38e11eccf176122634c329c688ef0ab8892d4c696332c0f6304b504992214e5299e14a3ecb715e71830cfb1de32c32ce35040d510e7d8d10d6618b719e38d0f0abb161572ec65ae61963358d28219512ec586a8b914ac69574ec4ed631315bcbf)
(br 198
(k 7 14 0xbb354618bd3ec2246597e30a112a496a17f614615672e64b818527670889089244b517343ca70912826582c6529733a2654b538c334334a913b294bf33c17e19a65ad65f4b79d6196196335730dd97e1963357354c5cd572fe04b8a754ccb065b36654b531eb382f4888cb16e1c4bf2823ed6b0719732d432cbf58d31)
(k 8 15 0xccad65f4bf8bd0e358c6445eade2de2f4b1b0a1c632c3ec6194e2ae58cb797e4487d8890cf43c5788793e2a44c43487d32a384975cc1995cd8b2d618b5ccd0b0e58cb78c38cc8cab0eb985aade1872d45face17eb1a6216e25c664b797e57ceb1330c3b2ab995f1995ac39c7d8b997e17eceade58d851855f410f26219e5a94e0e2684a95cc664625312f42a45f89894e2d4890e112258c1225e8b94c58516b2de758b1832cb18bab992edc8b22e657c62c5fad631632d6313119b59c5cd333261733ec5cd1b1d6c395f2fe2e616aa3ad626232cd08bf58d890c99315bcb39636445cc63d870b597a63c3eca70a52fc32d415bcb1b0a5f5a309d9221aa1c62fd870fb5bca50a558c708c39572de10f61cb7b0a2ae5f85f93e17eb185f8b19c65a98217e1f655c5bcbf5cc3145fb0a1c62fd872fe0b52fd670e317eb1a620c51a2b797d3ac6f)))
(br 137
(k 8 16 0xbd2d418b224ab32c0bd32c69b0a61d470449960a532c32d992fd33060b121a6a38b985f9362d6524699964f85f8bb05aa8e65aee1965ac305771772fcc30e304b96a27ccb2641165f9ceab8af9370b9a6663d850c151c51d5b1635dc224c39331992fd6b0cb15f30c7396b2921565acbba8ec98b582ac9f09b2bc738af96b2fd33292c4856c57d49149294bf1ce1829b827cc3196a3aae6a87387d1570ab29ca5032d6354c54cb515330c2d4cf1a613673a622e60c995639c5acd361432d735bc32c5cc8b0b7b2ac993638c29cb98579c668d8751c037e44b1addaa698852aae2aeca97e2be2fca985dd3139c66c5dd7b2a661a6e88861864c9b30a32c5dc224cb2ac334d31c6a385a8cd0890b538d4733d1b0b518233469832aad9a63ac6086099a1772accb26d43)
(br 179
(k 8 16 0x16e15611e2fc5b84395e31e21cab32d331774ec2fcbd98550474448d3713b6ec17e6b57758c6358f18527617e61448d8d4cd6b02bd337945ad952ee32ac6b260bf15618d48ca54cc0b72453311266941624d506ab360b90cf0de0de499825fa461aa8b82fd23182618619415ac48c6793214933c8b99619e9d85f96eab83bc34ca72f62d45fa7637658c16a9d87d6e458dcf13b5dc2245f8b56359513b1572fcbd8224bf2d42d4cb29419e539c20cb6247199118b6145dcb51532fc153294bf635310af1a6182182539c617b38cb70d130a5bc3bd5b30c31a349771572b65ec5594a2ee9897e9ba2231a1a638d3b0cb276b18b70ef21d1b)
(br 102
(k 8 14 0x1123bc17ebb98217e2f260ab61828f85f96e1562825f86353365c15e9189997e47dbb32c2825f8cb06aa66cf8c15cc05f9962ec5256315e9182fd3b43c524ab0c34dcd55fc32c304bf02e6608d526c9f0cb9365fc8f0af9a532c6a97e9185f52313e2dd370a71312dc2dc5ac9f33618d48c5ba8231a17e5b9795dc5d0950bf05932ab994a24405faee618cb294891726a82fc10e5f93623d2304da8e4ed0f18f4dcc16ec28e5b85ba822822f69b9aa0bf48c698d516ec4b22ab834ccb0bb95660a8609b27c5dc27c5b8a751c33ca3af26983057313632cab0cbaee5acb99634c434c91a7612233c33cab14a09f32d235051b)
(k 7 12 0x19114a1911e5311312820bd3125dcc8a620e252aae1122945e8c885d55cb932c29246879157157276504972465c84dcb92d6322ab91219555c55d8933226e4ed7f141644a53542e426c348b98b89125c93b55c1335cd572944cd6b16b4c4d698224655cbd85dd572f6a496b17b2ae9d85e8a70e316e4ed570a7644a50bd8bd96e112c68adaaebb8a9ae62a6b796b4c511)))))
(br 210
(br 151
(k 7 12 0x2666e457da35fc3ec332998e1614678aba622ae60ae619917e678cc8bf3ac244cc9b91d6c282d4cf1d6d18ab982b58245910cb44432d990996141f6c9852b0a6a875993262ce8cc97e1f650cc15bc4442498516f0fb5acb18659852241f6b5b2e38c910915cd8d0b53262e65b8e30c996a38c5ba864ec2dc9d92e30aa0830c1dcb73ec71a1e2fd77)
(br 172
(k 7 11 0x2d464cbb982a3851dbb3545bd9d0bf0ef2b63325f85f996998c15ac38cb999d1731c66745baee17b56c675772c62f6c998218234cd550c6ec5acef0c9aee18a61c5b8cb5cc136dd85e9debda8e2be186b78cd8bb5dd37037655af6a396f2c69887386084a95ebb8bb94a2ee1226999e15639ceb50d11)
(k 8 14 0x2465dd111994ec658bb982bf8c8b3a266c4814aa093b35460ad60b73223226a8f22766099955c17e0af625231312accb0a716e27c55a362fe0ccb76ab8ab51c51d6b0cb4c411ac4a862e29b9820cb1362dc911992fc48cb90d31562ee5f85ecbf93617f5ec665572fd231435cc790a3a462ac5f94326e609aa668bb8bb9ce5ac45c1bb29cab19339d7726c2f22b6b8832ceb5bc609361950cb17c2accd21e4daee326304abae609711eab97f38c46ce896b09117210f5add15bc70b0aa38b995731232d310e72ee1ceab84f8e70e75dc5ecc3444305434dc1865acbf13230a5ac64d7109156c2ecad8bf664d54cd13)))
(br 204
(br 141
(k 6 10 0x156778e305bd1324444c32d2355cac866af6a38898c494a31226cb199a3145ecc14c4978244970b1973624a504396362432d2333541)
(br 151
(k 7 12 0x344fb1c616e2ec668bd0fb226618cf23c38c644d117a4c86145cd8d3eccb031aa9ba25286599a0448cb4cd851d6c48b582258d624aba625f84f8bb19633c0a51e4cf2fc33c891672e64b9aa1f60af2250f0892fc2c6718bf1bc10e1bcbf1f629c9f0bf32cc1)
(k 8 17 0xaf97e1222760932fd670f2528afa260ab44d8f4cc2fccd0bf5640c12ad131233354718d58c0f213e4499a2ce529595242464e817b50423c49a665f899996dc94a09f32c48cef091b725f84ecbf31a3444899e5584e8a52ec3445f95e37e33448c294bf4cca382ad330a52fc5642fc66a46c69aa1aa2f69db4647d9d0cd0295333556714726689b1231a3548f8bd2640fb17e6a94a3ac625310d547cb70bd8ac85f8c359c32d134cca3b7247cc15ac1a226cb999a624b384b8d315f2fa5acbf0a504fa46669676246251332c0224c3335bb0c30c344c9f2ce8789b84f99659d231ce04794a23e6689b23410e4dccd2624f97e6086082dc91196b381ce60a26ca862567294c893216e12323457c9d9121366099a1672dc9112313b2fc1332fd2359cc884ccbf44ca535557)))
(br 84
(k 6 11 0x644c49430cf0cf2e61dd8914e38c2fc6791e18638a5e25e4c8bb81c6448b54ed670cf50c2ce724870baa482d4a74bc0892953b2925f82953764511)
(br 72
(k 8 13 0x13319a50c26e5baae16e6ec5645ba7650d1b0fb4bc34c91869a2619a0ab10666a6222624655a666586996e2363bc678b71574cd67173098ae6658224cf65c2d4e34bd890cb23616a32d2f12f64430a8dab24c85b83896a23c614951562b2688558af38c2ac5dc9f224226a1823cb54bca099e25e4ecac92e0ab335233542ee4d871a6e1861c69d90e16a33c65861861b42b39894c44dc4d89b9c62ee38d4305a9a633c65a62ac84c4cb03299e538e34bd11)
(br 48
(k 8 17 0x262c48ce99e08d334344bb17a2ac5c8448922d65dce4ab209717a2d5310668e148c2fcb9a624bc9d11a25e046a625f85fa4666855ccd17225c4c4bd1562e9120b62d44b8bf2958932c172988490989721572e49514ac48529a25b8a193117728211212f32cb90b9335316251b0c497e0cd6246245f94a44834c895645045a8ab12e286564c49415dcc29726a8688262659125e8b51aa0d52fc6256725e724a51c465c4489b17e186156658bf189322ab94a17e724c499105b8d314a46ab2688658bf1591960479a6ac8439964d9125a8898898bf0c36e53104d89b90e38450ccb225592f511052a5e2664bd893220b522416a7199e0a1aee34cb517a6585799d355591672b22664bccb2e499)
(k 7 13 0x2745a84bce10bd16a355590ac99698832cbf1aa669123442826691b22219a6aa460cb25e449321722622e4cb0491728d865849344294644810a51a511098b3a38846d4106594a33459cb1866a361962d52f1674453120433432d332e444c34ccd50d890529892e4172528b22b22e469092282389aa265c9))))))))
(br 186
(br 102
(br 145
(br 95
(k 7 13 0x13a5c4224bd0870612f4b50b18b52254914a09d6b42da3a8d294a5e97107508f16d58ca51922da4e852b12a48c53a42942746493e3143255330467417b15b27489163305890c4ac6a9874463589275771530c15b4c9524d69aa2ae32413613e6249d1d45283a95613a618b8b4a6582949d09b30c2e24e8b514a4384d9927484a8a9989524d54cc27c18aab97f17f17f1ad7b3a41722246d055b125ecbf8bd97f5dd4935537)
(br 185
(k 7 12 0xef1d10ccba2639b126ce909b3cc31c6c4ef35413e2bc538759b126d991b12f4cb1891d22fe658659de0cc9cd744c6b360e943c744ef62428e628d56b49b1bb5f54901864d9de74861826c816b41dec4a926584a8c4a926aa660c7863ade7494e0f646cb59de15e59cf31aa18e27c2f58f18f3bc524af32d41)
(k 8 13 0x28214707b31ca4ab64782f46397f23c292bf94e2fe4f8c69411492d4312a4a665799608f31c304a715e9b8a0807931d471a65255b23c31c4cca094918e47851cb518e3f8998792822ee07963cc751c6993e65823cc74dd9716f1475fca985fc999de2fea4996266d1831d47292312304bf9961826c4d556c624b894162c2926a8f34dc18eb18b78adae218ed198f0cb62cbda6614664c66ccb04f90f34d5b51c19656c67c7790e14a4eba232443d63524624625491823cd3765c32c1e432d8f23c5386a98b32e29211e65d4756c55c9994763c9f0c743c56c6595e19f664d881e455996a49330d54dd7f6ec9b)))
(br 117
(k 7 11 0x1820de1e45fcab2dc16edd8cf224304e30b5182b983c8a132c5dc2f49994932c32c8f14611213e32c3f4bc4bc6797714927cc12fc2842ee5a94612a284224b53cc13e5598209f32cbf47c18b524a085b8b98c129c5ec9b146a3aae18b2a6718bf4bd0f)
(br 173
(k 8 17 0xc51ecc745c3128b98213e3bc26cc70ef5cc27cbd97ea98bb8d12e654c30cbf2dc55c55c891775ec224d31ad3246c4b535408f15e225172d447c69aa609f2245b8c3189294bf32c26c30c4d96a0b72d42240da224b526ce9089354c7026ce931c830af0b533c4d8ef2840c73546086396e4d8cf1de6484d8479462bc1ed1b1822f62d4d538c07b2bd0f0e92d4ab8578cf46c2245cc9f3042ae6896e6980c25285248735a694892d4cb51c1bc418c707b1af19618ecd96a4d8b595305aaa62bc9b34c11e678d30c931d970d519254c699c63454318915f3541ec57ccb1aa27c5b8c32d4b584e9bb54c2dca990618215e6594204eaa6498294cb27c27c3128b95f6b4b89aa1823548716b2dc57cc32fc1aa8b8b8ad654cc94cc3542dc748d50e916e5faa657d37)
(br 103
(k 8 18 0xd7a828f82a68d96b50513087a3ea383328da3ecb86bc6ed872d429cc91062361aacb9a6a185ecf30a10cfb3628c558ccad6538a995f44c5ecef46c47c54c1ed7b46c2d4f304496a5ec508ab28d4311f3046a8d78d186ab1a899434bc38ec9a8e15650c898ef5257318b0af5ec5c4b90bd946a192f06b5632f25a85a823c224d6ac65a8d5146cd828cb55dd410d286ab765e4c996aa38bd85ec6a8ab91e28d9b18d2eeafa823725dd472845eca18a1aae4bc50ca319351c2045ec4a8f6bb9928d858d9116a5ec1e451a865584497b17b5dcc138c2ee978b89aa1aa2ec54d7b0bb1575ed77524bf)
(br 96
(k 7 13 0x4cccd9932ee2665581b49b3422ee5f88f8ab90f0c34ccd0843dab5dc9b1af62c4cd6b225ff0ab13e2fc2fc2fcc928c28e4bc9b17687866c9b316ab82746493635e5d8ab4cdd306185daee0de5dce30a99c630c9b43c30cc99770d538cab1731c66482dd770bb9aaa497ebd827d571460ea5f863cab4cccb)
(k 8 17 0x11f06132c538e315e3aa286b8874a925a874a6e0d132c719560a754c4f8b716b4bd0f0225712da3c851d0f664d502fd9d5c45c5892920d37449515934234a0af50c9b8bf5edad05a99631224baa0cb2fc879a214231669810e6988332cbd8d52d409d54cb19965fa92f08b89490c37342826582c6c4a92e697e04d8cb524bf6349b83a8bf20c3165ad2f0953a46aa1e0cb27c1b46594e21e5b8af095634d30b885ba8e32cbd31a0d5735492d426c6990f18b2d4d283559b196a38a1874a6ebdb5ad8844c718bf2f665da50c5b723c2ce8ceb62a48ce92a1e6255ad1e414e5a83d9a62fc5b95203c9365a83549b28446c2bce91467184d9560e32ac2aca10e320c355370e943d970ab146688224408832be5a87189b2ac6899617b16d1e549146079524e908902c8f22841a4895246888132c58d2f0e94dcbf29577))))))
(br 90
(br 112
(k 7 13 0x16e3cc919933622463adad2b62b6142549235244ccd6b4203cd675ec3a5135041a688a6e14e44447cf31a63a5471b112428e748c20cf29c699410a751c19e89a5e54b0a14e23e618c705b9d6b9875829d7331c1f6b9986a48888e918a137444c761448cc29a63b81427587591e978bb9430cf4bcb704aab630a3c8973a4e3)
(br 172
(br 96
(k 8 14 0x28e28ea18538a1aeeda8a19336841d256ca1b2e38c326b98698890c51d229d730d326d4717e3681b4e92da99b5a18f5c5d50d69770af30ccb1aa14e9b8e3065a8e28e898a3850b3632c9b137050a8e4d9866984fa66372193336dca8e0e2d09d2c2847ccb1470eb112648c3055a6651caf99626e50cd326c19351ca192f26d7308f14a1362bc89132284e3014e23ccb51c9b1c918f4cce326ec297a0e233672cd30c505f93ab883156319718addbc219238b5a17f1ad1e6dd8d6ae6c9838ccfa8ead8c997f68c2fec9aee3465dd850bf9121c4d68e966db90ddb5ab68224b98e364ccb8b18bea6e5c5771932ee47d9b6d549)
(br 60
(k 8 19 0x33e65866c5b91f11e3726385ed1f724cb18f7c467a8e25e18e6e54738c3cd3761419ed692a5b41960eb7359b51c0da614cf0b799e32ceb6b4a708917e14743c51d9f6144a9a61c60cb1d64d8ad977694718cf65c1c6d294e32e7c453b422b64cc29df10ad9aa9bb0a1ad342ad8cf34c5ddb55c429c65c6b57d5dc6b46b4d356c354cd9731c61e626dad64c336e69ad0cf35a538e49a6038b9acd9936e5851775b465c2865ed975dc1ad7848917d295936d549)
(k 8 16 0x4dc678d69d604b8f64d8cf17e38c5b4d528415ec28c294e5b4b90bf1c618a132658c90c938ceb1ad56c1a638c6597a6346942f5ad56c1965e8c712a758d69b531aea83acad8b6996d685ed776d54922419675b0a2485e8e908f91250c5b4e317e6784bccb0a399332cbd1aa5b42f4cf29414a12e659361ad7846edb90cb9e16b5430cb2da19665cd35248902bc892fe33d471492944a8a4a5e35a5c54338c58cbf0cb0d6ba26e547614744744f0b6a36ae4826c34cab2245f8e36b4355854dd770cdb0a12a32431c50c898cb18551cd32da44851db90a3b3e1c626d97744e96b467c2e461cc9912d6845ccb65de156c61)))
(br 92
(k 8 16 0xf322238c11250c504e333d1b1330cb24633d892861c63a465a82308255dd26e50db11820718da4d88f835460b622a49b372518dc8369b9152e896d5cc44429db122436267844b2e1d639c65936182b98e350c286759931476bcb6829d472dabba5e222224798d54dc236308791d603da36679520cf3cc12a639d218e658a948d416b455c2b6a393617e9b8658749362ee3cc618e728c5dc9b9332fd970a188739ad884cca390e60851d111e45049b97e07b33ca922431e608cf11b224e35c435446c1ce2bc9b56c39d1351c26c30cbf32c39ce31b111b504504e90c73045046399615251cf35cc30c7394114138c659463621aa32ca31b1033dd15cca95052f0d51c632c312e6863bb63d8a736204535433c638f32a5412240c36bca09aa3cd37046db91849b9b16340b998e32c51cb99aa17e61bba3c8658c70c33a46a8c20c71ec74982392c68a94cd85)
(br 82
(br 113
(k 7 14 0x2641361c89907b184c11430c24bc890890af236308538c719e3542be6a8c725e998f20f2342998c48bd184c126e0c2a0b0a0c22360c24c97a4083553328650451d7714128651d8f0c10e951dd11534dd710991d21126a8c49821d21542eed8b12c68c983c8c15dd6d0792f23052f52450c5051b1632f223663a5e2fca9)
(br 103
(k 6 13 0x66d6d5242e23c8744b68d8b12a4843ae2504cb0870e21e4a706106132cbd152448479792c613e504618d5149204548f21775245ea5e5f8112a48bd32c1e45248929c1e46097e50585)
(k 8 14 0x3a46c489734519362ee504bf0c313708725e4cdaf0c71472665b8f64d81e45ed3713cbf1713121f6a39d25058501c4c10c716e3c9360b98f2619420e22dc0f20f2dc8c1312bbada5f86e56d224112d8b1aa49aa0bf197224b98c211765cb984d98951c54d3306150454cd19972e69780e230a825f97a10e10ea18a326623e69450d8f057b9abb85dc870f23a5d1266505971532825fae20c23621164484484397a308a30af3a5471333045c430cb8ba223e66d472ee11f51d530a34bc7919131aa0b0a141724c49b1153097b3ec49711bb0e2bb8c4ac60b9b36bf83cb2e362c2830b12e8b9a05792f6246e47973462458dcd3a231a57b624485048704eb1a97866cc6aa63a259d7745c1e4b70610279363c9865f82463c8bc982cd99306e4bf6ec66dd15dc305895b4146dd98d1bb6257d524cb)))
(k 8 15 0xbd98f225b90e3724e89a550450c658bf1c64cc4cc71b920e350c8d952d08dc9a5071a66d098217a31a0cb2fd910bf5e4504b9b7238c813120cb2f462432d9118438c5b823d1b16e33c870551c6518bf2a4890dc89d17734654d891424d8a391260baa0658f2112678b19472ce2fd231b95e47343ac36a6aa4644ba2cd86bc91b72608d7835e67c8732c6aa4632e2a4eb0cf17e24654c79b261973764d900ae60de5fb5e72cc162418213a28632c897358909197b2fc43c608bf1130cf196c597f17e196b3912dd8c90c938db919b0798da9aacd989065b6acb912e8aeea4832c3b9021025f833d491e42864cda12a454cb98bf0f3136c487c5bb192bb83897a6082ee579963ac32cbf17733c32c0cf196c4977114c11e63126ab720d552454ba21d62e6a1865a662a5a1225ad)))))
(br 96
(br 172
(br 101
(k 7 11 0x30a5dd471471470e32f42fcd15dc26d2f28c15661469a8e286bb85ccab2862fd5325e63818e7da8e75854cad99331c6ec58cc7192bb8dd85faf2324eb058db55dc64ccdb7266464af6a485f42bd93324c284f95665c2acbf0ab63d33)
(br 189
(k 6 14 0x6d431e66ccf9971c63bd772e664d4315b6646e58506e56d16d5e5490e75c42ac879a22ee53838c4d9465e866c718f629d850c99aacc826c5ba1e748c951c35ac28dc8adb3265c9d087b0a67dbb19210f6ec64b2663d33)
(k 8 14 0xb598e16b31c31d4761431d5b19b14331c50d5b7541372fed59973765cc9b14714765cbf94956cb5a1e28e13a694a4ab61cea194632e2da0c75acbd68451c6882dce938c6ab0a998a384d95b0dfa8e754891495cc4bcbf1d66385acad94333636b3e1ce2fc6494628e31e6ec6ed3754c614d29792926ec9bab618e26d932d6878738d54cc9f1713a26845bc5dd532e656c192eaa86518286559a217eb68bd0a397a648e33327587186a8e31864d8cc97e9982acc2a3e5cc5f8e30a3b2638c50cd311f2dc9b1f62fead98e0fb0e326c75a5e33c698ad9ce2926145eaee3326a824c5b9f61366195315625e7584995356c56c3456d1a66a91230a26e5e8adb3237e5dd490c74cc9f43dd3)))
(br 182
(k 8 13 0x3123421365cd891c65e856d8909b15b65c31c659db5cc66cb997b2b671863d972e62e654a46cc8df8e30a30c53ac878df8e31f59930e1362f671af2d686ecbb95b6b43a46585285526c56ce315b5ad991231c6bc97aa38d6871b4211208932405548c9b32da118f0cb624649c65e8738cb06389f32c63c378c7315730648ab17a6591217a0aa6488798e2266a9360b594a54c450a98d5295bb0a5274224c92fc1af5ec21c8963c51dbb19232ce3665330adb1254c56d7909b4cc5ccad9990bf2d62ad332246597b286688cd9bb2e6372e58cd99748c6bcbc8bcb261670cb5cc9d48c51c4cca3a46dd82fdbf0c764ce5ac6c48755991230d7936725936b4274759331336ec64d79625530cbb9218b6e468d9d35add8578bf21e1d643ca50eb0ddaa6e68c5b724eb1231666cc95dd49)
(k 8 15 0xb728cab87d98e3ac7187597e1c69981aaab97e0d544c524998499aa5fbb617eb98bd11707b51ca99d21de47c4ccbf10617ebb8a392e17a3a4fb28d7b01b5733542e2524d52fc6793e0a997e6782fd4935523051ae22f431cfb1420c72f4ab123063a46518b1956a484f9530715dcbf1571f697814668956a18c789f0871062ac3c89726c798c709f2fd3332ca50550bf1c6b88d10558bf3441ece30af9c6345570bdae26a91203550f6bc896141c6518cb9122b626c08b6c5d15cc5c48907db5a2ace31b429c638a30e73ac27c44a1e146bd863996c28638cf0639cec28559c6548b997b35e29c5595708915632c87345470a11ce3446bcab50c624274684c488a3d8629a10ea274c49d213e1963549b1e617e3a4e898eb88d083a50f6241d2638c49c6b88da1ce548d14ccb9)))
(br 112
(k 7 14 0x7d8d30cf18956c33ca708750d730bbaae718ab8873442aca50c91c63ed2f30a5b8619570c2af663825467a46a48295372ac1121d54934c97869a8e8885ccc901d4ef61428e4a8a75ccc71850ee1235cc34c618b99563b92a1566892e0c72ac6992322429c4dc538c32544dcd119275831d37156529e619e111294ab1f610629c478c319e9187189194e0ea508d1324a3)
(br 182
(k 7 13 0x5c86797e17e9185e87538c6481923eb2268834c71ab63ac648c98e30399c65ecbd33c33c3247748c4ccbf0d435a1566899e17aa088d92e2867593306491b17ea0a46d08918a10aa2ac6881d4a325e44ce7028d5b19e738ab38c177186aba26063a8e8894314746c5b90e698888888ea5f9121ce1a22fccf0d0a2246c5f8a325c2fd231531e64bceb3140712acd10d13ec91813e5ed77246625110e34bcbf14728650491828c918b7524bf33ca5)
(k 8 14 0x2ac7d96e2fc25e5f85f96eab8224fb0a30fb2dcc315e2fd4134411e5ed1b13e1114dc4f88d8a3504970de26e5047924623628cab12f2fcc708892f2fca1846c558559de23cd117b38c4bcbf50451c5f94148ccf29451c2dc2365b85b94621c504aba5e4b85b87585dc9546d412acd10d12fc738b9895044a365582f21c6b1a3623644c8f1e6a092e39c4bcbf33c33c16e30c38cc725d371422fc1129b8b707589551c518f655ce725e8883cc3cd4133c5f8a348cb9))))))
(br 102
(br 198
(br 116
(k 8 14 0x34838d0f0b521ec98274812fc311226642f45a8911e132617a09b18632c32d1b2f5b15041c6bd98b196d68c5a6ebb99922406d27c6111215e408910551971b15cc950a71de26c9d065224c911b1a641869864a9246871a6e33218954ca496b3323297e11b0612bc890d89122c826c2bc7b23424a9208f2245f9491b446c638309a64a8912d5310a72fe2ee7784797f2ce4dc539122ce19b4dd5717b2c6312b3b763320a55249993a15f524bb8a4986b1afe2824cd6b2fc1a6778d585ea82524cb09f1de4d86591b31c26c6594e17b55c2666588b624b597ecb8778c782ecbf19614e63a92b187785248331c524d697e4e8658ef46c2fc32c5f8a7525995cd23)
(br 106
(k 7 13 0x2bc4f8911124a821e5789125413e2fdad09b1a638c5b85f98631c9522577143095286b983685792a7181b4e31422548904aa825f99e17e1124ab320324ef2546589b70425444b5a0c95059904a8b1ad6e0899b5a15e57ca0b325fa460bf03f97e24a462ae6785b8bf97e16a48c55c55c672fc33c59d2322c1365a8ab93e69b624486988b1422ae142b982fca15fd23664294508d22e61992fd2332549)
(br 196
(k 8 14 0xcb204b512208d3846512a15e32c5ccf309546ca10f316e1c68d8234b532c2dc79858cb532c34c658a146c3cc34d1b1961b132c978f3524655dc890508a48ca0af2d415e32a9244996196688a08ef46c292329632fd2317311b32e5089797e1e658c8d88d9c62fd7b04c51b284b50b52f63cc1565f8e32941165a97b3aca904dcf3285230a12464c4524cc94a65850ca304bceb2fc3ad992dc284f30b51332625f823c4fa929185e94934ccb199071b3232d412868d82fcb718728ca908f0b755c2dd430bf1165184585a92358ccb0cb34c0f2ac65a843b765e99946db12245ec50c8daee3ac9184482fc8948c2fca532cd10d409d1a6658245772dc8904891215f4bcb5b32758a4a4646c46c46c891420ab23c418812453108d19e4c443c6991208932d23154116262b1a5e1d65184086d46c17a48881123284cb2d45d)
(k 7 15 0xa72a4cc99233219e54a1e08932d23044b3216e549a6236382d286582e64aaa68d8648bf19697a621de1a265a46248a51731021b49885488122c2e434424664a924686790203cc8d5245e99220458cb94c44c4910f3177246658339462c64c4b7224651430d13cc2d4cb34c3724486796a0dc8ca5e9ad4c51b0978dd92f2624489223629435675b1))))
(br 116
(k 8 13 0x9d8e343c0f22ae27c5d0bf32d4917a22455c32d491375ec4dc8797ad787989b04f9365ed0f64cc11570c31c611263a8e34c57c2d6578b718ea38718b9a92a9a1e0a527ca997b2fc26c234bf32e9d85f53b4dd5b0a9ade1de27d5715e13e5f9374c4136bd8ad8895fc62c28e3bc9b5fc9bb9a0d19de6186994e2b64d82249f18a2c6a499626e2b64d98ecb829c9b0bf95f2de4f9962927784f8a72ec27c26d4709513aa498eb9818ec490f58c4c43169d89dabebf85197f52429228c41b1254dbb5ec276bdad617317b2c65cd8952461837e9dafeaf8af8c34dd572fd23)
(br 96
(k 8 15 0x9d31e246136176878b79d632d2f1672e6799630caa462c679af625e25e17e4bd9b2243ad5f2fa1175cc32ab997d4bc136b9abe4f85f95f32c66d7b0ad8cb14eb395f1360bf27426cdfb76bea46aba9213643c6eccd8d525eb988fb2e1d643c4f83764fab6189336a495f18ab9aaeff8bf8eb3262e6ab91b0699a2adba62ae29c244ab32c0dd93e658a755d23047ab61d611267a3e1367788f99615671af6a3843d63029c891bc5f85f88908d2b691936ab855d0f32e2fc71af69d80c52fd231e609f26d5f55d37)
(br 106
(k 7 12 0x1de1415cccb1c61564d8718ab97e2261568f8e317e508cb973244cf17307914aa4b420bf116508b714168411b47ca114ac99122ae1862dc57844992a393b0cdaae4ecbf56c5cc478cb0af26c5ec2bcef16f2e665a8e2f62f6af9572825f832c5fb6213e23c04eab6b397362472ccd9bb5fcbf1891bb5cc9b55c26c294ab8dd8caafe4497e3bd7b52523)
(br 46
(k 8 14 0x24633c5498a18a468891311471473ac988b993150446aae5b8ad82fcafae65bc2f56b2fe14eb1a460793142fd6b4c4cb1a108d4c416e6988d0a73248918a8d861cb79d61d65f9314bc58c4c47589b2c6978698ad96b2fc28e5048926215f14e44a466581d64e97e48ca310f0892625fa5eab86793112321c14298ac68db1212f2742ad312b611a2044e8719523445514118928232d57067a762b6a394146c26e5b9e619e2de5f9314bc8909b1022842053b0a3b1eec9373159d)
(k 8 12 0x8f9470bf2460c33ac448b5a625b82dd31246a0aae1422e69195b1232251b0bf0b998b2d65fa629785b8cb05f996a493705cc952842243289534c194ab0cb25e5fa6216e3cc2fd573ac112479731de3cc344448448aa29232996918688a512a1a22f65f96e3165cca105faae1ec3cc8f22423e799460c594e17671a1e142b1855c9f2fd2f04490e246b1a360b22465085f94a0ce34cc791235e56c2ad8f5ec17348c698bf55c9d063a462944e8689562f62fca158ccb0d589))))))
(k 1 0 0x0))))))))
(br 174
(br 160
(br 114
(k 7 13 0x23e0bd6640bd2b5235f41225eb0ab3815a348e10e1615670e1525750c5ad647ccd1232ea23ec2b122e610a615672ea6a84dd8b17b18f33c2fcc4a461726a8679962dd672e60931867c85697333c758a49968f8b98c198b2fc2dccd0c196eb3a62ab86a5730af3125d45e85a8c309995a348568d116a57b520bf04e9962ec61b46918d09a916ebb97219636a37ac48cf2ea569c2b3a7230a10a07d96e3bc5db064aa625d51b)
(br 90
(br 152
(k 7 12 0xc322623eda8bf07491210a3a4b38af18d33e1d2daada5f9730af2ce569961d238a66cc78e959c32d136141d2c5812a74b162d60e36d58b2dcd30d32b44eaae1d22a63066184a8c1aa6698cf47c6581d28fb2e38ab699a38c32c61865b1e0e29855ad8b33c5acaf44d1b)
(br 143
(k 8 15 0x3a5b51b559c568678c90509f22ce6785797e306c285fa7e6a8cb9850cf2fccb026c57b423c82f63cb42f082843a4c73e42b4cf0bbb2e658eb7257507491330c658d0aea2d26983e4e931c714225750e2abe2bcba95a67a360c727e196bb9d21ad306af87c93f1d633d6b2fc2bd671775d5395b461416e2bc2bccf3542da678b698b3426a8568af89732c6a8d36151b0d355d1305686a4a13556b09f90615a2253932cabace4889c8649d219e15e5f9aa0578cf1956715a2d65f9962e65b5752e45241a53a41e45793f3556d16d59d6b06a8b9b8ab685797316d33d9716d62d1b0cb875b922e6e8adaba88d949254cd)
(br 137
(k 8 14 0x2ced8b0a0b932c30a65ace0cb66cd682ee33ca10cb19eb38f2d0862de1624284678cb1d60cf32d777256d0d08bb9a6b68c30b961425ccb3a5750568bf33cb99850cf30a57ccb1850d30cf2fc57ada0b91755b4cf1d665b1618733c142679a62bcc28336ba8af33ccb0cb2dd670d4ada186bb8bbae6614e95ac5ec5dd491b55cc19aa4aea2d6b3aae0d0b8ad4862d8f2be1c2d7b6a16e3a467b0a3062ee3e4b4abe0af34c65b1e18635ac5850b5e1c517535eda9a535250abe16b18f57cad1856245ed7523ccf5b51b)
(k 8 14 0x27233c5b8f30698579224295a16b354748a3175334246ba8cd95f1469c8bb89c99eb58b75b4bf05199e55ce30c48ee312142488b92b42da5f56b0b9624bf0c599b5b57532c32c798e79ab196b69b11751d233665b1206ab426acbf3526c466ccb0c7996488e15ad850c4ace1e61d2718b68e92fd7502c6b6aeac5996a48ab8668cf1672fc5799646c5aca116d0b918b5b5b5167615751d2b982b4e10f36142b4bf0ba9aa08f34c66cc717e30d3916e14e79ace1e666834cf93a537))))
(br 106
(br 102
(k 7 14 0x5091f1574dc1426a58959c172d08af173091b125f8e3112b382e5675d433c2d65d4cf5cd130ba9232fc448ba91f5cd8b0699f25dc9f9231733ccbaa6ece82ea3a5772d2ce8bd891b125d5671232cec58b3a3e23e236bb84fa7e5a44dc55cbf48cbaae64a84a879142675490bf0e309f93a5f87c9363c89199216e11f5acbf0c497eba9120f25c86183c8e313e5cc5f808f6857b11575112678558a34fc59d232845cc5ad131a959c719225a56d)
(k 8 15 0x167060c725752fc47c4494607d96e15e6587c98e8f84d8f915e5f9d210e2b468848caf17b5d448cc32fd670b717e5ac34450857851aea5f8613e51303d85faced08e287ca261f232e8fb4ab59a9061ace44c196d0aeac2847d7569c31c2f706aea1f244da53c2ce88f865af631d1b1e460ccf9672ea9c93ab68c597b17730eda891b321f25a434471b42b68725693aac48d08c398f35637e23ed0b320cb685b15acc4b0a0f928428cbd8cb67418b48d9d3120af48da1254da8918508955ad8506249548dd56a46d4ce8d08d09735b45b56747c2f6b598916b11b30c6384a9a72f657a3ec2b0611228c508da850b525b46742845b55f46c2e650ad67c9692dc30a5b95a0ab08f9a65b9126588d9762d657847cab18b04fadaaf942044b1650868b3ab58bdace67a264882ced492a6d45cc3124a96d30a1e6ce8a159c46c2ed9d15e28513244b9))
(k 8 16 0x28cb199a8d84d8bf32e32e74aae16962cbd8e9067523334f30e94e5371a90cb18e74835274a3e44d1b03525699611f6a4e95ac34c8f8cb0af99689a363c870859ce13cd991992363a5890ce88f90a57cc78cf70c639ab2f610ad884e8d30852bd13015ae893134c951a238c19e31e69ad615e6c54704b97a34421cad0f909533d8f13aafa268d88f8d10851463844a8b919d033c8f34c852b5673cc916141a2b6863d6d3a20d1624852b42ee48d6725467418e33da1254b69720855245c848ccb1673a219f19f44ccb6658538466c1bd38a5fa72344f0b121d659dc90cb68459cc95b43447249cba2324725a109199632e9b985075a26b98e4ace708b96746744dcbb985384a492a4e833d1332e62c3cd3716747c2ee344748bf2e65b8508953cc224cb52411f0f2d092332c0f2d090a1a22241d234444bc2428a162411e4e9677256d33575))))
(br 180
(br 90
(br 159
(k 7 16 0x13947cb691111f6b45cc6ed6b09897e5e4b9a22354cd15b1312fc23669a3e38d8309bafe2365fd6d56427633cac9770bf445bb11128c222bb96e2be18b4457732c196889aa0af0af29c2b4654a75dcd318a32a648d5053a4657ccb0c90c92dc62d5f38d1b05f9115dc5bafe1776ec9d99b1967983cd6d62567060ab256c9b88897e2361aa236cdb1a625670c1b7e8f88f9373cd85)
(br 141
(k 6 16 0xc18c198a35e47c2e433ce132a89838ad2860ccdb8ac797f18f624cb9a344cddadaa38dd8a9b0a5fcb9ab21c25b4719594e4564daace10e19238a6c55f38d3b)
(k 8 18 0x26662c4d95a214214a39962da56c9b98b3555731230a4c56b1793164c5110cf14732d1f0c2a6e26e8f9e61c531235a9c97f5b49b8c792126e628b69815e419751d1f1594ddb5033d5b26617f44d470b3aae9d8b39e6b68346a3a2647cb38c2a76c08d19771e644c32d1f2e447d590c2ab29bbe63161131952fd572b2a9864ad6988a98ac8c5a6226e62aae2fe26eaba662da2fead91f51c5b4b3a76de98230a5b4bc91f1311c6131334cb1bb2fc27c65a3ea98b3a7617936a2626d48fb16aba6e0d28bf56d6d18959c47cb3ab22ce70a72698ad8bf2d62b256d390b39a68f832a9c91156de11e14cc9886bc8896b2fead865d6b47d470c2a222b6b5b7a2fe9b95e2b64c42ce276c29316ecbca2216b51c4453b26ed39892fe0b98e32cee2ada5646d4e11b5655390bf89f4dc5ad1f3cd87)))
(br 98
(k 8 15 0x3059d181614614cb56cb98698bf27e9880d328e66b3a8f834456a764cc4ed3759cf30c91e62da4dcd50f316d3549893330432c32cf31aa9fafe1a20b74dccd0cd2fc1e4ad1b533a2b49b84ec9bb3a66848ccd05b99a9b90acc89897928e39c2fd3b13b1263cc5d85f93e2a617e4f96e16e6a8c70ad17e31ce74dcc10ac9962b69d8d38335a71e6c596717a56469d734dc65cbca8e69aae0c1564898b6827c69a266084a869a26ada8e1a61e62463057716e57d6707db0a59d594fc182778c319212269a768d8ad8878bc9f6518b99375641734dccb97f564bc8ce9a55b40a98c12ee69b3a9bb2a9089b8ca8d22ee2f2c1ada17f4dd592fc2b46d4af0bcb3611aea87998627ebb9c217736ace9c11b5685590bf714564cd98f2f27156d0bb9595ccb959d39)
(br 106
(k 8 16 0x5f8bb95f32d1119d05f879b3ac588895edda761562bc658b70bd9bb31677a768d82eec5b763358906097e998578c9316bf8da8da97eab82b2908c18c6972ddb6a2b53959c0cb19d34c7da8e36a1a69d83ec91b769face15e34da52442cec593315e1124e413ea38af44c3ecb9136c78afb4a0e313f2844d9a64389f93b2fc6498228e15727e5f93359ccd5b41365c8ad30215e2d651c90b464cc694909873029d8181484af51cc76744eca388db0604d95e48b7617ed2859da30872fc4d98226651cab99a15e638c95b418e2554727e0e74fcd2b1628e909336155b15919a09cb16ca9592fe0afb16ab99ada8304304b92b64ecaf84d8bf62d5703058b26c62c5cae679b3a195244ad17f61537)
(k 8 16 0x22232cbd172344276d18899ce46c44d6b069a8e8f9820c159c9b9e61a21e660a420cd4fc9b860d3f090aae9bb1608715716b312dd99aad95924244c4e43c2909823cc2ae9999a9bb3a33a0bf4448da760ad1828d83459d19679a7eb384688988716b2fcb3982988c5999066b3a33a648ad3cc28e4ed57304c4844daf0668d359d3b44459c59cd10873051b0bf18248468a72b68b385eab20c72d65f85ad4744c5ad5916b5fcc114732c23eac8cd8c4a46b3818269a26a39532768d8ac8688c11894dd673cc30521614850192ceb2a7981c67096e46c5c834c9718f46c47c6d5373ccd10bd4441a64ec61ace4dc34d312b4910919a22ce3169bb2e27eb9813762cb76655715b2624fd113344dc3066989b95b3459511b2e456cbc967385390dd99e31c30c4fd9b0c34eca9a36069a3e8db4e37e444a98e72dc4fd7f13122647d6b088a7ec48b38c1a463168f9373cc34d2161495))))
(br 210
(br 155
(k 8 17 0x186bb858ce72be1a63a5771233629f9aaba86aafe19a56430a66d732c65dc336cf8eb4fd750b79829d9e60c53e4bd93b073aea394cc9d656c0bf13ec58bb2b61c6314ba8bf5ece70e766c2dc738668e35ec2fceb17666d5f05f85fb3656c2fcbb67c2d4334c548426c5c8cd09f2fd7548c5ecbe98b2f29d9822f60e762cbd9f21f23153b0c16849885e53b56ce909d9f22be2be2f69d9f26f59d2b619d6a5230acb4235291b6a6a8175354c4b1666cc10cd93e9185391f3acf355c2e4704bc8ca6d42e51f17767417ef281cae8972ceaea0d2628bc9b51236a4314d485dcb72465c97e4a80e32dc5f84b986ad8bb5dcaf9d20ad9a24a869830d5b244b50bbb526a8bc98a2eede9954841d2bb88f8eb11f1d2bb83565b8f332ebbb3ab996356539)
(br 152
(k 5 9 0x2fe1961d218d34d8346c34c88b3a1cebf8f35cc16a564564c146cfb)
(br 143
(br 156
(k 7 14 0x749756a45cd5916d17260c2e6bbab25f85dd732ac03a982314cb27c2acd509f3e41a967c32a5b57360d5b2dc2fe2eacf8b998369d5b2c661832c6aaea3445d4c512a565470ac982af9f60bcaf65acc59a216b5b4c59aa0bf5ecb599e17533c7c8d509d15ebbae617e1a22fc5a85a98a5b8a398e2ea67ab68782fd832f258c55d8b15f19e5dc2ee48a7eb9832ab996d60c2dd7756cd3)
(k 8 15 0x5d42ea558af0ba93e1750c15649f614cb0608eb27c355852fd6b08daee33c3245b83349f33e5fad65d479ae60cd5cc489a61a22b615b2f6b6aea2ee1f6adad61f6c4843d5b675a90af87d9a28d8f35e42f6ba97905d56d18e7da362ee3e487ad6cb8c18608d3564314608489aa12a879215ac226b586396b60d5f1e62b218e304508508c132c2ee355592d4fb0b561c31c3ed832b6698cc95943d750fb121306afb12c28d78d4b0a18a0d518a4f8b71a289828cbd9aa31c68aea226659f62be64afea3856cd30ba97b5b434d5b43d57))
(br 173
(br 156
(k 8 15 0x376bb8d7b060f90cf97f485a95ac5fc67cb997f60cb717551c2d53b3ec5ac0c15b56b3ecbf1ce15e11ed7873afe2f26744cc1443553308f2d49509567c6fc6fcef2fe67ca36a45e4d4ae6ba84883157931661cb997506596ac48344fb18ab586a82bcef34d776a427c578cf1963456d4842541aac18bd179194b918a38218e62b2a32a0af13a3c8c118a3ce5ab8216a5dd7918b2ea315995b4bf48c08d344950b70af1952eed492a5b4d517a1aa5c8468850692da2e44e9aa5f82bc8d18767c3a45f8a360c12246a426283449d04e8cf254b91a935575074bca34c1a6bc92a61c1d2578d331465cc18bf1a661d6d0bf27409ad48e8ada315752d50f)
(k 8 20 0x3342d462a421ca2d46297e087aae5f96e33a5b40bf3350f0bf3ed6b061d855ad213542bc2bcef0955e4304658d88bf97732c5fc77936ceaea23635e3366ed9d1a95b44aaea34434e6591b61432c66866986bf91e04d99a8d8cb063936ab8c28909ab6a57531434c16a314d36a4485851af0a134d755f448c6299218323c4d82bc8f17215e332ba942242629aa878ab97515744c0c15e55728ce70c503c98510f6649d16d30a5a8c15d446c27c5d4a309d30c2d4b7355133ed470fb02d5572fc16ab69121a64d9850896750f3a445c1968b8bf33e5d4fb14734c5d4bf9ce9f85f8bb9aa55d33))
(k 6 8 0x889750f90c53ac5fd8518535e5aabe18a674aba1e0b546c30ab58608b55d4cb0a316a0a118a4f84d96e7c9aa7d8738af8739d68885b82d58535eaf82b26096a69a363363ec2d56332d79)))))
(br 190
(br 164
(br 171
(br 114
(k 6 11 0x67a223c99a26426c2b24d89519e2fd1109932cb508989b26448c5b9375d4c507384d9a61ce61ab62ee708f91812f259d230e10871e4b399e5685f97915a62cb385f8cd314c1)
(k 8 18 0x4db76334565791234dcc10c166426c2f26099a136e28f219213a698665231a6668c525432c718bf099302629b515b0e148cad1a919e15a1c56055b35ecd9a10a3ab6c48adaee3361672b55b1969184c8e93e4d3095091b02302ca8e12b49d06a46b08998126c8f0c359c59cc51541d6da99b56411e59c4f8aa1c646b2a6096a01ce66c61b7aad8ad98248cd32b4658e11920c5982384ad6d460431c182dd9a64d8bb91f0cb1d662d816d42ce1ce27d8b23e2a95a1d6ac8538a11232ee33cad1d27096a1362fc509b533447c06195ad49951c269ab61a962cc90ad16a384cf1993343346491f3ac30259cb50c719e708cd48c9504d8eb11f30da91c215b39d812b2136608799231829b86590f2464dc4dcc1334604c931575))
(k 8 15 0x64b2abf8cd18a30a62435e6ac368e130ac4ab64c45fcc12d419a62832d231a9302c49732d45fd853cc0f21c4b51ca32466891891ae66284a8c51990b56055b3a460456c604376bbace314c5a4633c5dcc932c7095a048d67316d483ab2a0dda4665b025685a8756d426e335bb0e26298218b34c26c4dc385672b466a4618219a918eb5ccf35d431c564c116705face9883c8c1714c28ad8c2ab2f28adb7a182060ab659dbb7042ce2ab925fd9508995a5ccc29c25a8ac98918218e4eaea05d5e51e437632b6a5a85e46555b0bf5dc75a1e13a08f2fc3c8cab32dd8c59369192a668ba84a8478bbace664ad167305950c1564226569c212a304cd39511))
(br 157
(k 7 12 0x30c4e48daee0bf394c283ecaf17e5a98217e16a44438d3934ccf067834ca72d434c679ca053b5270479314ad05a8e54443145ca72336ab97e336c285f83bd8b346b59390cd1a6ddaee9182fcc115a0c15dd6b1953a4c282fc950bf19a2462fd6739426c6c5852d51156c246cd95b18239d37)
(k 8 15 0xba97306985fa46e2818a69b8a5a8ab9cab385657306295937a678628b93422fd231f2b3b6a2ce60d790749755dc5dcc10eb0759cec5873af61b566cbd9823360c717eb3b760bf59d7348d574dc17e18a56a46ad9311c536a3942ce2466298b55c79a6e4c459d5b4cc3ec334f903057f2d432e62a3655c68cbb8deb068f855d133957900e9625812d5c50b518a3a5951133940af3a48988991f35a18134c609d20c719630ce9485c52d444c604e93142dc3a4e313612a46c6584a9d2f28fb23e18126c6098a12a1d21d26991f484628485f119714647d812d4ad5d5a90cd0d1b7a2aed48bf91b315c51cabcab6a383ec3ed1b0d49b12bc8797f3a4c486c4ad9832b28daf21773ecc48d48cb57c1b12451b34c46d5947d472624cd85)))
(br 100
(br 90
(k 8 15 0x1e62e626235abb86b461b2aad9d2a48304e92b6a3839ce91969f8568246b6b2aa48a39816d4d51af0b6a1e3145b4fb2f2a38cb03a55b26c538fb06797f48ccb05797f56d735241965b4fb0f35cd3f0525230af27e7d95f5dd670fb097112304ad9d231429cf34dd750cb0fb1a94fd6713f1965cd5b0678eb1f69f94747c4fd5f5ac342ad93115b14915b4dc56cad43c2b4b3a46de8bc9232ce15a27d3723e0e90cb47db52daaf9821733a448d792ce1955cd3117347c32d5f18b2b62b6bca6e13e29c6798a698524e915b14932cc507598a9b89baf259d7555c071b8ac184a99a38a62859cad1ad25462b2a5d5730a71969185babe013662b2ab997932e98aa630e30eada8e4ed1b)
(br 98
(k 6 11 0x28c0792b43698632cd30d305535465a461775d4a396b042949154292a39969195e0d5564214af0e715b136ba95715730c56ccb1549717533c2dceb)
(br 106
(k 8 13 0xe909b47c5505d5472e6c0ab62921812b45f8cb16b30d6715b2852313718132aa48ccab618756c302ada8e11256caca6e2ee5d54967459cba83ca920af51d5b5b42246885092126c5b42ea6656d524292ceb025f85cd812b52311f19d12370413691a92c09592549d0bf08928c1462bd812b46349509198d2bc28d755b53f05fa4617548d3702744988b1465fa46b385fa3e14627e1362fd491a917e9ba4650857d671774dc5cc27c518a148d490ba97e9f912071a8e4dc9da1e26ec38146b397e17e26ca148c12aa493f5cd5b3341b50af19a55d9d2fd6714926c21c6685597e0cea92af97315f1e6564bfa6e4da3e14921c2bd672ea18617e3bd2317f2ae5d5370e333aaf99a2ee4dc66457d8132a3289bb3aac94215f47c47c7d93638c4fc5dcbaa9247cab8b391f57cbf5b4c1)
(k 8 14 0x23e2ce569211322463424c45693a79825c4493a292989d215b3a4cd13f1211313a45b456982a4861ce951c5cc568919362429b83cd372627485ccf332d9d12311f61cb98cdace27e98ad62622922fe919676bc26c718bf26217e60b362b23365dc69a92177524c15cc13e26db509f1762dc39e469e12fd9d12a9b8c18609d259cad55c8504fd6748c4fd7346c1230ad43c7da8ead8608cd4fc1e632c60b3a0c132cb9ada0508f65dc9d0a13047395aa483ac2e4509e6ce81712752355cad0fb14260a6e2da0b743c738609791793a59b0e961c28cd49f6a39670bbace5b53f0ad1d21773bc384b689f32c27cbf48c17ecd8448bf32c1826a5775b4fb0f361c32a5696d5cd4902ac5b9e62422245f871142334c1674384ad0cd3a5372141d2352bca8e1d22dc9f99a4cc5dd6715b1e62ee74a6e13a19a748f35241d2c08525671a12b6604e91552125575))))
(br 90
(br 240
(br 155
(k 8 14 0x1b506a5531532b65fdc527ec4866d596d4352c597f276ca9d205fcc5b52bb86bd530d0aa6625a932aad9d2314334285591591124fce96d46a46a4b90c5564c15d45d4242da9590a99770ad35455089625756a4055755752f61d2565732feca8ba9d51d2564b90878b71c64a9590973a4e14e43a42452118b34231614e75aea315730eb182624650cd17524669936798da99527656c1d65ece70c11a962c39ceb57c30c6a84f982a9a2618b654bc862d9536a6246a5792452118d2e65fd590a12f23ac654c50c4b525645ec629721c6cd9821d6c595b5d557)
(br 164
(k 8 14 0x3056d03025696d3542da65b1291848d6d36a27e48c6296d32d9b16d27ec385b5835cd7510f0e295b27ecd98762456c3365f8e33ec2fc09b15a3db36ad84c85f99a7ca1eba83e4ad93f5d4bbae6050b1260abe748246ba98932c8f9e612a32e5cdb5098aee57cb98e11b55658d061db54c470b4219a3a5894445dc9896d098b0633cd30cf36a6a5591b518117318b5b5a144c6d5830d0b16908ea85ed216d5a90c1b422f6c699b0c136a75ab23855f0d30d3177312c08e156c758bf17330c15ab68e133c5cccdab2878c18c1ae62ea17ec485fb06ad8b98c49755fccb48d57)
(k 8 18 0x13f272272352484fb11b5e58706b5a932a748c503a4385af30e315756a4275954e43a4384755a94e5791af0e118a9ca663426553b43c0e128e2ae9daf2dd89c97e0254624af6bcbfa7251d7513b2fc51ccd6a52301bb13aba9572d687b5215743c66d975e46a4628ddaf26d4d199761c35ed4abe30e352afafea3a260bb8eb3ec35467a1ea38ba96b11b0af32c6bcc102bd89044b5265d7543c43d873a5470196bab5e1962bcbf48c6245d5a932a878d68c4b8a655874e432a9c9574ed5b035268cc117533daf51cd0abe4fd6d05ada9074b2a5d5390baa721c24fcbab06bcab616b07496b6a53956d6d1754cd7315b2ae0fb3546788d9a6c385dc5c9952da342acae61755ac5dcc1ab60cf51cadb0e87a722f2173564b6a72352316d0aae54d5f0cb0748d0979334baae669a7e8f838a74846db12d639c62b0609d31eca8c08236b6b76d08abaf2e2aa6b987396b2b27d8b591b48d31)))
(br 260
(br 155
(k 7 13 0x2920cd0a156575122da80c32ecc595b5dcb71772b65fce715b0955d4b982557562d532767489f9b505c8c35d4ad13f62427c5d4d319a4d9e60b91e55dc755955d459d8d0c115a2ea4ab122b617235290aa638454d8f2eebc85d577565390c78d0a76bc8315a162cbf866d8f066a46bfae226233691b1a37aca869890b7a56c34d8b0718bf714ca982c4854cc11a32e631edda462461236bda91b568475b361ce3155b5d557)
(br 145
(k 8 15 0xc599a0d318e4a833c6086253932c6a86aafed4a421576a4bf99a1964e451c5e4c384db5eb689504da8e62865865ada31415e315af30e4d86792a32abfa72d4aea2ea2225ad3b1894e46289d8658d38bab5e57a72b69312fc2da9c9750bf1d15d4c51954cd7356c56c56d81262222668668d55fc1945dcc532c2da5fcd51774445dc634635955fc5e58355cbf0bfa421aa32c30d7f2ae5f95a1312fc35466aea32c79860cc697eab8c187256365460d8d5fd735240d329c3165799656815ee285caeac48715892ea634c3ad663da92e603056d5fcd52222da9c96b0c315b306a4aae5f85785b539157354655110af5ac6697e1a633ca74ec2bc08d21d890a72e6bb99611a11a6599e0cd354bf4fd67)
(br 135
(k 7 15 0x624cd0478bab5e74bca2ea4a87498a0d55d4063b52604d55d55b0c0ab6ab83ecd51d2b5ada0b72b655c355872d6b6a3e15b55d7951c56c56d5701e44c9d261d751752dd771770e72b674afe0f2ab6748c595a61c0cd56c38c328f923ce91d633d9b62465cb98669360cf5dcbf445490b5b52524b6a762e659c5dd8708f1c56bce09b11750ba8c52dacd91e16d5d5ad6a46c4254b6aea315791792ea39e1f2e2adac38b997513a61d9556d39)
(k 8 16 0x5d5492ee2ea32a9cab65ac52456cc32de2b616d524f927c8f8a499eab82fda954c2f2a98c31b10bcb8ad08ddb2a8d854cad444b5a6212a35a59c35a4a8870955e466b068d88d9d214e6d51108719aba84f8af19679829d672b6b585b48719a5fa7e0c32da5f97f2b2163654bca222b26bcadaea1822f288aa62229f93916d15b2621462b647a92748a3afe17352433d5b4449cb0e738bf8c48d495b5d56d0cb0e31632b65f9d25fd4917f46c56d6b2621aa9985ad5b4e49d86ed6b2b65fcbc9492ce9f8bc88da3e2eaa48a3afe23eb58bface11f6a4a48bf9c6ad9310c59d21aab585389f1c68da7e4ec7c459c2bc12a315a92455b2b2384854e5871750af654d78f91d608f93eb59171ce9f863ce94c499856d831775fd495ccfb))))
(br 155
(k 7 13 0x17f1751ab1f60ab47ccd8cd9f6bf9c15658518562436a5e461aee27eaf865d79316a984a9493caba93b3a43549f95904a87095a5cd952f2ba8638d31c2c286695327ec49e62f259c748bc9721d570595056cc492ab38ad9d2708b9ab29c8bc8bfb6262c5e491b1a31a62cda8cbaf2d08699bd6246c4d09955d557)
(br 175
(k 8 15 0x658ac8cd16e5f8c68ac8cd2fdb51c69f85f8bc9c69dace28ebf86c4c493b2441c69f9c227e5c95926608db3632cd1a8e89b0a08d96b0e12dd3f59c99ae6316312898f886a9754fcbf13b27e44cb19c65cc33ea396b34e28ec488d983684ac95316b4cc9db0ab686a868dc9362c287496d304614cb12117f604708cd62417eb39132b28883a45d86696d62c7597e17e728bc9c6246394cb55d4918b0eb2725acbf2e6196c295301816c56b69d8551d1f)
(br 145
(k 8 15 0x2ee58d8b13f2c6bf9572fc1956ecc28d799b5b57f0fb5dc2ee9f96362ccb05d5396243624e5755e419a5d5491395e45d435ec4a72b697e1af242c49c119552434c5f850996bc8e085b5756bc2eacd85d59b67d7914932a5e57f1793824ec6554961c8f6ec3125e4d88bfa42a38b5a765258556c5245fc2fd832664fca11492ea4cc9f96b3ed730a70af292658cf1890e1524384a71f61492bccb2ae569852e60b698d3557f0bb2b6ab8668bbada659391725f816d524d52fc312a49969981fcb79961965681eccb043996578b91c2334a717333c5ac4446599a0af5ad6d049aee33cb92fd3f0578c31aac28ad0a730a678186ab8c1272b68b599a2d65c97e9dace2e6334196dd85f97354d111675fc8d83058355d31)
(br 135
(k 7 14 0x1f6172302b6ab630a61d1f18317556c18156d895b456c56d895e4e918930230a8f8c0adab586bc3556d2e6ba96b4cc28e26d5b4445b557013656cabb362b6c3a8eba817e6bd751caabaee0bcaee74afe1b1242568508990e70ad31c39c5bb5e35ea3ab62eabb870b0a749876240f6b384dab62b6564bf445490f92ee3168f85dd675cc624bc98734215368435ab69af625751b12ea61d9556d390684ca98544455db11794e4b5ab63ed3b)
(k 8 16 0x57b5e182b78b399e2f232aad96d4e45dd591675ac5e5531111672aebb8e91810ddb62c588d957222d08c19595e5534c42dc46c9caee10e4e47988d9d2c18306bca364a87096d32aba859ca75ac5ac5797e3353f071851d7544ce90525753a55b15b5fc17951d132fe34617ebbab68893917917532a242bf96d17f17955d5952438d3f272b99ce0b69aa35e5dcb393f3a4bfa922ea2eaa48b7ada13f3a55b0e91aabfa8e27e8d8b698515b4fcb3ad60c15242926148f97951c3555b5d451cadafe17547d1b0e914746d3f0bf1a62daa3ad6c393b09face13b59d790bcb0ead838d5b5b5390bc96d56c2dac18485832eebfa9217e34c558bba2e39d3f5ccfb)))))))
(br 80
(br 250
(br 106
(k 8 14 0x16d66cb58678e761c335230908908e8b32ceab60fb61c33656c9d43c91adaba8c08e31216155f1670baab66145d4dd9675b5231ce3ecaf9734cc59c57cc10918fb59c91062d6748caf99a2beac85dcc3ad617e61d672bec0a760cb1fc3a415a32d231233ed672b24882fd2333456c275872e613a2da5fa4651a7e15f33c2bd2310a2ea3481a46189b48d9516d30262c5cc2fd234ccac8a3189189615213042fe328891960bfa6628dbb2ae484bf0c6861923665572eab98679230c155c90abe66a922ea274908ce93f091b12a48c495b55c4fca4afe5d4cd0308c1334b91571232b65bcbb9856249104f9572fe5d4c104fafe5d58556537)
(k 8 15 0x3a4cd04f8a496748ccd4441235245ccf305dc9f2462eeb9a928885da6e6685d8cb3a45cc21d331334dc10e4dce919a488ac9373ac524b6959484c11970a4a1e4dce31115cc56ce915a7090a04fc9134c28ccb59c5f870ab2159146658f22221673eccb09134c9b9820e9244057d674fccb2443c8cf38410e3a4910cb4cc7598242833cb908d92211b2dc852221a6749c24a84887996b305216143ec9b8bb97313f57c2daa49631725e451c9f93a91996137292ab9a60ee26ec28c095a7087092a05cd5b15b48cad34c6089526e9082fc9f1495ccaf8ad9a74dc27e3c9c226e9199a1a64842be9f9791892f2a384d99917e332b990f52427c79a6e6687599d1494cc342c2890b3aac84cc7592351c9f8484c4a46a4ada6086583c8ceb325e4cd0492b4e121575))
(k 8 16 0x2da0af10f33460a8ead8c1a76428aca6219a2269895912a4cd730e1182624bf8908952b279a6e16d05b55b23ea3875a7e2b20d2c49735249b982384751471a6196a489526e2e62e64a94915a7093a1d20e95cc9b8f62465191b1e666848cc10ada465cccd08917b15b43ccd51c304a4ab20918c13ad6d4fc6d45eccd4dc2bcbc84a824b3aa493f15719a9b8ad384855d409f16e4292a30651856a262365ac5f9750bcae657d5712328c28e2beabaf289824d134dcc10608bf5ac13e918a4ae665891a364dccd04dc9119a5d4c1091a8e65a4262817761cd78fb2be48d6d51c9d93f13f5cc2e6136af90e58c6045b5c50cc9c55b4ce8c4b52ba93a157304baab2246564850c12469082f65f8b997b5d42f6ba9733127797f48c32d5f335490654c155c1d2d4874b12312899223125c826679aee48c6253f334524da89fb2abf9590c11a1254484ad0daab2684c50cd675754dcd5))
(k 8 18 0xd321e8f82bd472722e69fada13960c17ec19460d346ccd0c144c32c609d2ad856a6215a27e27ead9d21a6989131591d55cc5f83a51f226c7848ac6608989130b6276b185b5471b14fca4b6a3c8ad96d034c913a45fa7e55c51d592624eca490a2fe0d34fd7317e292af90f334564748bf06a5633a55b4e42e6ca8b9b3a1594e56d2929098a19a066ae68f866ab64c5952544fc33c33d9b062a8ec38bb9a157c9193f5b43aa2b2da96d27e54d1f266b985f9632b24842beda99a275493542e68f817e302ddb0627417b48c5fb7615e8799a44d9d56c24609d57cb9a26ab855d133840bf0bf34432d7348c3d8c1444cd2b2a482fc5691b48c2b446d9d5cc1ce9fafe1f65cd6b05fa4639d574c4e5))))))))
(br 182
(br 106
(br 156
(br 124
(k 8 14 0x1750e917f31c6784da3e2fd6311f55c17eab82fd57274ba94359c26c31c618638c32d4e915606893a7dace38c28255c9d2fd5f19108d3a434c3049f031c792fca50bf2bc3ec878bb24651b4a0d2a465ec2b56905184397622cad43c790c717e34c895d41230c743c21e6388f986ba95a26c7911a13669857810e67db92e687aea1231e46183c95ed285791a0f2af97e15f2b42be5d4ad08f2bd0f03c8a323d2308f34c23cba85198610eaf86390f2bcbf6449d07d9672be438618cf28c23c4895e1464d857c919360c315eba89117557cad0ba95f31c893a457ce304490e48c4d84e9a557c1862be43b9aba82ce9195f1e423c872bcbf2d55b)
(k 8 16 0x26c9d1123c8ad03cace43c1e4639f652815a294e9644b38448ad21c21c650c5112294792442b45642b56732cf104689b0c585f9d25d430d6748c9d05f96748c56caca1e2e62b62b66397e7d831cbf26ca51e426c3ecb994a488ac8ac8cb1364e86594a074a3eb99672dc1675dc9f95f063a4657c878f156c9d2fc8916459c5d4d29c626cc166410e55ca30c10cf3c47dab210f0eab1ab48bb8cf2d2c882dca517e78ab250c22c609231e2ab8b4ac60cb17e7888d27458d4159c2ea23d0f1f621e14a7d8f15642149f90f06652325c468fb27e1f687b4a05b214f110f0f16957508f14339c2dcfb21c1f6878879e221e4693a5184d8870a511213646b4a0b4982439631632bc2bcccb4a42823478b2a1f662da52745a47889d5d4bf56cd1))
(br 120
(br 164
(k 7 14 0x17b66426cbd95718eba823e226ddaa618d66d631f632d751635fd850afa2615f2dc2dcc118e7d8cb1531e657d1f16725d9316719623e66835e8f9125ccc2aea2c655cbf33c3c2a1857d8d5fcb797b18b2f633265aae61c724b385f8cf0cf50ca388f8bf55d9b11f17ec3aeabb85aa7e2ce19e112668af0df95e33d6732d23)
(k 8 19 0x2241222951331446c2bccd02249f30c558e71962bd130af47ca106196909f5dd132b5471690ad59d3f1572fc59d3b0ba88551c1867d94226c18ea396714756ca99962d65f8629534cc47cb3889936071112658d08b3abe5faeaa083145aab223610e8f823cc31753151308722665a8e11351d5317e2265645fa6617e5a409d21c579962be5faeaa088ac28564b3a7e226226578ab1131695d57311f0ab1732dd13225471362fc26cb3a7617e16b44cbf82bca1112ba88751c5ac2fc4eaeaa08ac88d99f59d3f6145915f0628abab22b51f1852b66586599a2361866055b1772941865088f3042b58519689a8e0b99362b4c702dd135dcb3912159136d288fae66085ecaf302ad8b999ea185fa76306286295132cea08142ac8b999a5a8cf97e9fae228e15ea1851cd289d56c56d3b28218e3046788f15ea19462ce438a093f2fc0c32a6529412865b8ab19639c30c156a39ce50cc10c12bc294bf44cd1))
(br 102
(br 204
(k 8 15 0xa9ab658d73055a3e16e1a6478a307b14650ab60af56ce30c90c93a45d51f0cb2ac56c8f869aea5087786194238d0f0879425ec6595eb9832c4d8c75d457a46a38b9856cc333a0cb2241dca11af0cb17334ca126c304e35d456c4d95ea39675a412326c5ad730c710f18ed484dae6ad891996a38678af38c2b6b497e54d5f1474bc0ef48d5b1c62d22b65797e1de8785fabe9d84d97317f09d32c9d831c792946797327e18b57cc12fc13e1965cc8904fae667aae698284478af18e224cb0a113a112b38c715e30431cc93bc2f62feca93a2f61e56307907958ca50a330428412431c792748903fafe59c28575324bf48d49)
(k 7 14 0x5042bec68d326c47cb91412d24fcbf3e4504a18999430a5505c927eb8848c890bf5045a8a095f27e11a1ec0b1bc2bf97e5cc224ef1252328464a920918d326c04d26c792d428254c792fc16a2fc528f2448b93e406591291942112a08c90c91671a919f66c62db932c2fcef0cb5cd2330e12358ccea823ca920bf1572f617e4e9632841de91992a49820b914326cf95a575))
(br 96
(br 180
(k 7 13 0x2b63247184d97e1332ee1367c88db4689846da30afa36adb0a0559ce899a205b84db0abfa2630a978b19a27d8638ed899b0a3e426cd144d7551c5642fd83068b7a2145a98559d3b0dd8c92c6b3a7e2c634c44c2dcfb2ea34a559a232543)
(k 8 16 0x2a64ec2d54709d97e0adb4aa3a2659c4ec67d3f12f51d851146f447c4d93a2a64fd830a38a3aae89b4a2765f855cbf2865a850d8759d7102be694a11c626d1351ca98a3a5e2ce9d87da862765f9f23463ecc38bf95757c2ce3ecb50bf2752352466c649232be06bde12845ab7658c284c91672c67d8bb9732ce2cebdb0e09b3bcb382856309b0af2feb196a15e2ec2845a8a9a664db76324bf48d49057c9b47c71891889887a3e7c8e30b990f6bc56d236643bc71973614a1097a1e5ec564b501c49b2d42849f44c63ca33ec10f11491b3263cbd9851632f648d490fb2c6614352509f25a8f21423ec285590aca1e31c23eacaf60bb9428797b6644507916a17343cbd94238cf91a2d288989b1af246a4992a385252311f2d53f04d9f63e46897350d75))
(br 90
(br 186
(br 124
(k 8 17 0xa088f15f0ada8e47cb3818e74a8e09b31c6796b47d5f2ae13f47d53047a46a4943604892d217e26c590af9632b4352644ad07498e0638c33ecad47d8151c224479c62c614aa997e2d264456ccfb0211e47d410bf54c9b059cbf1c626d632be55ca9a5e11e2d25fa7e1b92b434c9b0fb60471a863722ae59d2330e39a09b5edc95cc136b19f6a48f20e32dc2dc790359491e43ed3f2fc5243c9860c317e3a80c45f8ea2d22eb920ee08921ccf0c32bc1dcb70c33ec50422c7da925f83ed4928251ca19a614a0de579c62be54c5a5471635249b1e42dc28e579a633c5f84798628e28651cd311f11e678a39861f65f90e3083ed1f2d656ca1861aae5249fb021694230223ea396928250cb9)
(k 8 14 0x1692be1a10b9b42dd98f0cf57c791535a54111f4fc604624d499154c59d6956c3ec8fab23a26a43ec274d298f6446451f3523c8a9887ad6112b19130e909f47c4d87d8e933e63863ad6adb0203c8c8942528cf47c5cb9204d8f27d82c9122856951d850a091248c15e26c52a46e486145d0cf1ce17e59d232258105cd3f6040bf2fe17ec09d24da4633c5cc919120fb0bf48c31294711233245046d45cc719f66145f94a18e31655c6ed7f2c65f8fb0bf59c5ecb395e918aca7e17b31650d7328248ccf1e549))
(k 8 14 0x2ce06456b3a48992f6146142e66156b3a4abab6a393b28630a1f68fa7e25e1135ccaf99e30a12f614c9abe52819697abe9f813aab97e3ec18e658a51891632bebf97e748af8fb0a515e5face91a922b62fe10f2bc66c5fcfb2b618eb5abe74a8e27ea992f15f4ec2ce918fb0d0a5eaf848d5725e3c87d9232be0d31d43ec918136e6b42af8f2509d23ca5fc97912a484d8c72e6a19f202bd4727e979891131f615eb3a3615f51d7f61438c2a64bca12be15ea3a261422bea395b26c644b38b98e3684c5a8625e55cbf3e569))
(k 1 0 0x0))))))
(br 98
(br 156
(br 173
(br 144
(k 8 14 0x12313e2d2578b7057b3a2d2c08c1b529d8c1b4e306ac8c099357c67d771770bb9022445dc4094a78b320cb6fccd8488d35dc0f62bcd360d910d4b0616960cc30d348c2a433c34cc31e427c2fdbd3c43966a4af2d56b0619e23961f2d38e68c36fd910788b57d41e5cd6a55f0878f234c3525796a0f6664344b73c5775d430c37a5d5912d2cd8afb4e17e1956b16960c2bc2becd93617e6196ae28c3814a678b72fcd3a760cb66c7a5a71a917e326b993e1732946598619e2dcc98b9b4e7cabe3a223e13ecd8c3ba223e3bda75cc5f85299e38a745971a2b588789f15e30c7786097e33c3044d86092e69aee2e635269847b7665c2bcd160da5)
(k 7 12 0x698e716a0ac95e2b452b322a434cf91e421e10f1c48d18668811a919a20f2548b50a943ccf0fb16a7c9460a516e1772be65439da56649b0f92b479057999182ea8f91991f21ce4db4a4682dc7915e234b53a434a619790790d130430cd379c26c61b9a1e22ea3c81e4a51c439c1e4c35e4204304a50f2d2b321ce57839d8358cbf))
(k 8 14 0x57c5dca310f3a41d6678c32fc2fcd355c644146b9aea1d2c1a8e0791145e97304297a5f8b5a42ac83aa31ec88b566d231e218233c789235ac34ccdad20bf58c66d9905f952de8f90cd9863e4d35f43c4c886597d5dc2ee5f99e0c892212e428c1345695645dc304d117eaf82fd791695653f59c0b3ad23d9a6294484cf02dcc14845293f1213ac1466899e4687d96927c242638cf1592426983455924259cab1212d5771673e43445cc61c5a4bbae6ac89b484304e939d43))
(br 144
(br 161
(k 8 14 0x2b62a634c34d775a42d6ad9f61d62b43e456c27c7cb362eabb95a15e2b4c112f3acfb0ad61c16e758c398273b5219a34c32c1e45096eba85dcd3027cd354cbbad22947c95a2b61ceb490a1ce7485dcd304f9a6cd9873049b02bcbaad239ccf15a0ad3eca5055ad21f6d28d3304d11690eb1f2ce816a7cbaa74834d953aa2a6b48ca96904295e13e488b5754e7304674c3839cd355da503259b564738758f91956858f0739f21a6608eb54c3ad6b5d573)
(k 8 12 0x2d69196932c48cad9d23041922d213ed4a4665848cb4ab65faea2a65cc0a3136919921732ce57d230a9b2657cc12d4e91772bebf867865a460e96557315317348c48ccb14a19667b3616e66c609230bb5cd7707498b6d4305c557d570325532ce878b79673ec316b798130e6155f0a50a1305734bd4905a967304524ad1676742fc6985fa460ad23c77830d9b34e5dcbf56c56c2944d97e3bcc155c564ab8ad5fc6445dd5b5ac48c649531852ceaf861aae0a51865f86495a17721eab9362dd5b3a53b))
(br 120
(br 186
(k 7 16 0x1e4508a90a92943045a416433c8118527c5e90a31ccb15747c79ae611e34a8f8519963b86984f8bd1026595a09744c644a70c328c7d9a22e661c32d670c292332c32d7354cb18a98d7ae666c62ccd8cb5dc32cb3a46aba9233e1732d4cd2d23ac5fa7e0cd1466785cdad0cd95a644c797351c7b2d60af19a2dc9b0af146688c719e2b5770eb31e5a45ccc7053a3ecd8d08d139a6bcb499e1023459154c15e5689b39d43)
(k 8 14 0x6985a5132ce658f302d2d699b46d47075a7eb593b033489a8ecc8a3ae23455711b2ae5ad53054dbb55d493043363725a5ad18f5c428c52b22ea85ecd16954315313f13f5a5592ae16775466a7623e2465ed573026f42be4d8abb2e2b4cb5244eda502b2c7baa61dbd1d5192b485cdd52e22262b2469a239da550d9d16b015a898d146c34456a86a393b27eb49670a311f2ce1a26685e4cb44d1b0cb1bd47c898c097eb58605911795a4b9a86a98a1a920e71a646c54d6944c30c46d6959c694bf08d9a25c4cd55dc5))
(br 180
(br 102
(k 7 12 0x54c28e8799d17e978698b98bf069a8e5e5991a260832cd32462fd9d55c1969f899973196a3aea1a2a1810256ccb26c878a90ada46b98d11561025cc196b999751c9d82de5cc8127d4303d936548539a26989883390217956c60a7618254ca92fd11)
(br 96
(k 7 12 0x25e28e4bcd10498ab1ce25cd144c344bf0d12a4246ab93f0698698e716e18a26226548d151c3441ce68b4aa185e1530ab51d130639ce43d2f1755646148996a16a5d4bf15925e1335d51315925e55cba96ac78444bf1435d45aaf2332344978332b998509f26d4714334413eccaae898bf6944512f0baa8e55ca9a262fd63)
(k 8 15 0x44d430a199e9784081e4c91541ec44c978ab8f2c783caf22864fcc913f2ae5f90ae282864bc792b459db502441d5131922a95a17421e3245528dd507392f1d633d130679925183d86899eb390a10a4fcbf6741ec163284284e751c1631ece7156a1a26286b3863d3b28e50ca317e8888d8508a30d355c31e698cf46c79a8e0bc9cea39634bc39ca9a661a234d43051d5727e568a9a5e3ccc95d434c9f93b17950c18f46c658a144d470a1992286034d1b196c7a8e324ad1bd54d1311b2ae50d67063cad39caf8c94bc54c9797ee282b415a89a8614733ca31434bc9993f2a428e678f31964cc51d2f2a6c28061b363cb72142c8a8e2e6a19f214344c51d971335cc2b4b9a5e408bf5d4b5)))
(br 186
(br 102
(k 6 9 0x2d433c9f8a18d0a7e28eab94934d731492fc2ce5cdd12c63221362fd4954c35eb984d857b32ada8e2929fa461a2060ab63b8528c11f24d8c89a2a38a397712f1bb304a11792d42d5635250f)
(br 90
(k 8 15 0xad8eb0c096732299aa613f165592ae0e907944cadb020e74bca9352182ac807b0be42b225483acad952c08c17542a4ac85c8a9605ad12f054b22c28b225e2b48101a654942c8815a678b71e4608756e41d57909b07947c13e74ab6c085692f204f951c3e44d8568f912f2a4e750c1631e4f92ee25e678a99d6136608cd9a91636145f9f633654c4fd950cf376ac82dc658f33067599232a30d635cc12f2fd590c126d870f305594630ccb017e498f24d8710a7324e948d49)
(k 8 13 0xaba465ddbb18358c24c2fc8792329443c9b0a51365dd4911419e39d7b2467c83b8f90a510ac29431433449fb4a15343c28c54cbf48c39ca9ae60bf55d631490e74cd851490c44fc15e3487390f0bf48d790e258d4975443c2fce717355c55cd33e414629547147266ac8b99cd1cd48cafaa61d69fb3250815a33c11e25cad34c182ab97b2663ac9b44ca10fb1425181d648c1a4c1524a127e5f869833d5748c2925f8a4a5e1365cd4339c790aba262fc5187587599e978f3324a9)))
(br 96
(k 7 13 0x55c26c26d5b14763c27c53aae0f25f9a50bf58d230a388fa7e4f891844c9f51c58cbca9217e9daae698ab8b184693ea496b14954c56ca38ef4ed0f14715734c2ae899ce286336b592f1ce1f2be96a25e54c9d8a3aae1bd4bcb197f1d2a48614a9ad6524bf92f14955cb543c0e9755430a935a0c73a56351c2d549026c31c712d5cd54d7318f0e91132cec796a0932d5632f2af830ab592f51c2d6a3ab625eab93b0e91f639d4369581)
(k 8 17 0x39d3114918e3d8114a9863893174378638f61ce4693614731caf06f136619f23c83c9721494c4c28638b91867c89727e3a8228a38f627e4b9221f209b4c42bc618a99367c93f1e43e4285490752a49f84593118e1f24d8f25683a8748a927e56922e28a485f475a92e28e28c312f04f88a74922c2897869aae3cca91c446cbe84d9490a4936aba460d351d7317e2764fc29c51c5cd4926c07955d3b1635249f97e9184fc48d5729c5784693e13e2bc8134ce90bf28e11a17e52a9203ca9251d572dd0f04d8cb48c21eadae61022465095f11a17333d7d5245cc26c34d7351d310b98b1b9a9195f19143d530ad97e2b6678538bf59d3b444cd)))))))
(br 90
(br 186
(br 164
(br 145
(k 7 12 0x19eb39e61a6136639d25383a55717f62c3a5672fc31cfb07b0af0c595ea08578c6a826797f18b32e5fac61bf6bccd8d799f0f119ec4a8265567062db919766d671673257705299e19eb397317ea981ad631af2bc2bd7f1670f21c4cf30ccb)
(k 8 17 0x8732c10e65aee3ac32c32c519126786598619615e8998213628e658c28bb996619f61475fc6792f38c3047d8cf25e5f8b39430c33ec758a199e648568649f61f6609ce18651cd30fb0c719a16e699f2196528d78c29ce27c325530c94bc3ecc31f26084bd9b312c98eb054ca16bc6247455362ccf27eb98bb87599239c66ce317333c0e33045f8c33ed2f1e60c3304e92cec38bb8bbb1637a2b59b0ad0ad29c33cbf0eb0ee23c22cbf2dc3049b6bc18521c73b3618162451d9b3e43367c83e49b6bd53060b5e316dc860b36bb8bb8c117e09b1c6609924b8304b19c6529d20dcacebd864b1619e324334bf2ced7862daf5cc29c47822c9099e508d7af21162ee5dacecd8304e33ed2f43c32c32d7902c66799689b5e05dcbf54c5e4b199e658f362c1a6898cb07938ce90a9b76a18bc8c286bd8532dd147c372bb864c7cb6a0ad64d790e36e46e57766c66d8959d41))
(br 161
(br 144
(k 7 13 0x47cd31ce15a25e658609692e6648e71a6438e30d306488938c4bccb11f34d690e71a67c95b03c9a64bc342a992f5cc7d9824d832c718e768456418271a5eb48b5ab61c656d772bc2bc2259130e0a71c644ad22a6624ad33c33ca5)
(k 8 17 0x7394116928239c9b15719356426d535cc694a999b0acb36c78e72824bce30ddad25045a45a4890cb294758979824d84d8309420e25286691271863cbb863c9b21cd314a3ac34ce718f5cc07b2b45c90e294c71c619e3acc9071a8219b5a4c4ae66695230e66c282478e71a93cc518cb22451ca98a9b1e4bd730af17234c2e4cf11339cad0af19e19e5192f38c817545a456c225691d63049b0cd0891824dae611271834c6790e33434cad0eb19a4d86989b19a448e32a434c739a919a19ab9869843996334891c6408668cf1412d2408e72e5ad04d88734c13669b522b427c21cd35cc2d26998210e0890f2568b1ae6a099e1d212f26c26c8f31c5c8c105691e679ce07b50458c69ae66683049b38cf9))
(br 173
(br 159
(k 5 9 0x1a657c57ccf0a319a3a4e304f9a67d813ea395334d1f16b2fc19e6bc8523e2e63d842abe658e7)
(k 8 18 0x5ddaf17a2ee7c8b904fa464d85692330caf83e4ad09b5cc57c892bc0870f6918af9864d81e49b2bc10f21c3d8e948c23c8f9862dc8905b88f98627d212b4d30e904e98e10e5e91e3ece708f86b4870812bd2107b59cad33c48424621cd33e4578918f919e618e69ce5f823ccf30639caf9c60e34e435ea98e335a2a6909853a5330bf06bca545c64abe2dc484246d68bd5dc5b8918f69c85f847c8115f4845ea72614c332cab839c44af632c718cd9891736055308f86694215abc8a997938dd520435e3ec54d1f754a908723e196bc847847c891824d8659c65e81c460936224e909197946c7d91f2a5ad063aa611e698cf1c6372bd82e51b026cc71a63a89d1c6224e96b4f907d8bb8c333657d1f32c10e659a60f621cb59823767440f20b590e2dcd3304738c3066d0f73cdb9bf0fb69cc774465b72186c8813669a1e47c6fccb887ad66399f604e902bc439428f866d1f32ccf61547))
(br 159
(k 5 7 0xd095f48cbb96b0b9ad22e6668bf18b34c17a54d691695dc54d4132d1f)
(br 156
(k 5 9 0xb997b17b32d692ce0bf1ad32d411f2b1830c7c8bb8f9734242acb5228264d731692ee5fa3e38d5f)
(br 163
(k 8 14 0xad0c7ad247b5e5e423dad2043345a4d318616e7585e450a36679520cb5dc304698cb0cb3ac9b0a133c1d623c578a56bc29d7719e7197a09b0f65ac31e4da362dcd31ce2a6618e30a133c5dcc13e416946cd304d84789f1ec8d96b16e698e71867484d8bd15f3a43c4748b20a51e4609f665857ccb33d850c7ad21772d24d97a0d497a5cdaf2d2a9826c56baa34ca90ad0679e60872b4cb996335690cb3042f6659d613654c65d695ddad04395a19a5b8c10bc96b2823ecaf9912e6639d27c814ca11ab22479834ab4a3633cd30afad660833d1b31c0bdb7e4d8c190e0f6b196b31c58cc33a41e21db21d5f2d2cd9ab07d8f11ed6314154c3eca097b5accb6151f)
(k 7 15 0x32d690d7a465f90f1731a1322c28cd1692fc0b747c2ad8f17e6582b4b9a3667a2605a4cb2945cb0a0f6ddace2266482947c9d233c5b9c61795a433d670bf48c7484bd6911b0a5284cf040ad2658e92ce17e91baa0a12b4b38bf1c615a2dd1b061ace749f2b1a820c16ac19619674832d8f59d850ad052b1e694568bd32c614e947c2bc2bca12f218654c74a3e5f83e4a1063b1e8f8c95cc0e2bc8a105b942659670a51f2749c6a0abe5646bd57)))))))
(br 156
(br 173
(k 8 16 0xbf0418af3e42f660c9b09b57c27c7c97ee29d2064d5f0f69088315f3a42be90b161d2484af26c56827c6244f90e5ad8b18610e30d5f048c8f3e46195e5f9a623e2bca38cf8af17e91857d212dccb19503cb8a5f99e0878f65642bd212242be748af2424d87c97e0afa422b2242af9821212bce926c6b49087c8b995f484e92240af30c8f0b99f26086196e5f9a617e0b29099e15e3a4234bf2b219330cac81dcc35ac33d9b484cb69451c485893064ecaf8af90f19e2fd770b719e7c8518e939ce3)
(k 8 14 0x35e0d314133c504579962fd6348c7c8be8b1b1234ca0ad21823162767194e2466586997ee293f09f9962fc71abe242ac8909591361f255c2c67cabe2aec98d33a41a6af97e1412f46b4acabe10e5dc519021575a5210c32fccb0519212b2448b913f2d655c30d632fc2beb3947242316ab95a67a3e04198e34cf90579ce31e18b47d571952bcd3073ac61f2c796b2ee638b991731e5accb0a718b15e5dce315a67a422ae32ca30b48e72f42bc638c99a617f5a4cb0e35dc224cf485590c71a61e26788bb2618e7c93f38a1216d4af59d43))
(br 116
(br 144
(k 8 16 0xc095f56c3266985f95730c48cadac654c352ad98557d3b06f4bbaf25cc66c1bb17755d731e5b56842e6c99c557c5bcdaafa09b1c4e2b121872fae4b2a6082be7d93665c32d730b190e30c5cd5719a5f8caafe918c08c497f58c0cb57cbfb92624c115f16332c976141532fcb98b98da97eaf87255f614cb0af92332cc3295490578ca8d3684c9ae61a6c38979f61c6739a50c71ce34cf90fb1ce34d77039cd29822aebbae661c47cd32245282b4fb56d43)
(k 8 17 0x1422241c62fcbd2144915328217e58d4926229257d3f13f292504f918454c9104d8e3071a62b8a8e2be2fc879712e6a98224b997aa185e9232be9f8be826c7118b196438af9872e6b18d69a15e4624beb766089892e1362be658ab9bb10e2e6d38c32fd231232be9f817e9195f32ca552417d58cc7163524a9863abe0af97d1e42be60cbe8c21d4a15243ecb5a8e27ea19a67c856c112698e33e54369456ca38cb95f54c56c57c71a8e2b657c9187349b27eb9aa627e5f97a18e0b5a8e63993286ad89f94709f50cd33e40e31a6cda1e1a63047c8a55cc5ccc91672e65fd2317304d88f99643979087274c10c125c0f26594a31a9fabe0c12623a8c9071b263c8528e2bea92e28a39490b9a924ec9fabe27e35a54c30466cc719630d5f5249db2619b64dbb08fb2611f6fd5369c13aa48a4ac64ec31d475fc56c21e69a8e0f334d5310f24657c51d5b31d6b61581))
(br 226
(br 144
(k 7 12 0x15b2d2304cb17e38c5ec3052f17d5bc3055f06999e0e366cbe8e718b57cc10bf0a998965c2949b10e30ccb48d5752459c718ab89b17e38cbf98215f5252f1e69d84d8e32d21a615334d692b434c569f229415a57864cab95a6998733d43)
(br 180
(k 8 16 0x8d8a195344c46c9fa5e2a6b3833c69a2619b51ca9a5ec787998f33450450c978f3236a3850ca11963cd3f21c2be4eca9833c71a8e89a3655c38d2f30457c638c919a12f6146694208d92f54d8529c14111351d1b15f4bc9fb0a658698cd0f325e54c284cf11325e2bc5e8cd194cb11b2864bc771531e650c979060cb19aa38608d354ca712f19a4dae628e2a651d2f12f2cea1854d1311b4bc34d6717aab85e9430814bccd38c85153060aa6ab97e064a8254d2f04fa264bc61831eafa26a09672764fc51d5b0f154d1b089b761ce4383d8cf2a427ea9992a184bd472867c832c649162a4698f955cad)
(k 8 14 0x8d93f14124621450c799a6136142b995f2468d8b59971c65cd3f54c34c59d232beab863844cc8aa665832d1351c21c4e848d49304998a38568cb04dabe60a92898a4869afa43d67322ab82fa4d8be95a89889b0e5ccc8a860716f44e93f0649ce3787198d0cb4fd5f0eb0a395338cc11862a65cccb26c57cb398e978b38d33cd81038ab655da5143186196a084d8e319609f2a6428a19e632ca133419b46d4328e09b46c1028d99627459cc154c1c6678cb524a316b075a86a9865a36236ab82155730a136a498289832d530a49824ed572fcf1)))
(br 196
(br 202
(k 7 16 0x58cc15cc785530c9ace58cab8c15244fc1b751ca190236e50c9fac627eb389f9536edd51f228ec28438fb163322335432ced6833d633c254d215a446c485532ae069aae61d211931bf5a467ac6a1b9211b5a4ad890aae4fc61d493c44c49f8376b39e64bd490a950d8d)
(k 8 16 0x16b51c7954944c2bea49630c154c32d3f4bc25e3cd4927eb38a38b39733cdad12f1af30e33d1350c2622e89f854a9250ccd63415291852497a1e13f59d2330ec0b7a0a995744cb3b02054a26c0a86e48a198d2be51c2ce6586696750c32d8152446c3056755cf115f13f4bcb389f88993f11b4bd536ec6eca199a28e2a6dd8dda36d68a18a1ace2ce17459dad19a97857ccf0594bc608d19c135a6586599a898ab97eb1ad218e0439a68d857d1b32d4712f0c5a36658d35049f8f30cb1e60a316944ccb19e8d9e2c2860818b55ccf34c33c55867b363ec26ce719b1ce1cebf92f5a472c9798f5cd630e319ec3a860c592355dbd3560cf2be4588795f58c66caf9bd14222499982c984592315e0e252b0225ec3a9261521))
(k 8 16 0x2a6978b1a86908f931a4fc17ea9850447cdda8e899670579536ecaf9634bc46ca9963276c9865afeb4949242c28a9855cbfa262ae9d93f0e3226a19f2564695ad028eac95332c51ce346c61489afe08f9716955955c34a2855950c2a6b4ace2fcf10e31a56152f055cbface9d84bd7b1731735ed5730e2fac28c3957655491951776a44bd931e136ad08de8d08c792f2eedabc2be87859561c5f438ce6865ae62bc99b2a09b1c6ca8ca912d0ad22ee61cc99572e62e6b495b6954348437aac9670e30a99c6ac89b2f454c54d5927ec28a1a9215950c07d889a3ecda361f697a8e37e9f8dd96354d850a3967172c2b5a0d29bb44cbfa8e276ab9433e5690bd8b19732bec98cd98b18b5e45f57b55d490fb12f5cc38ce72a6a1857d496140fb56438ce72e617b564b9ad2a195f69521804c1))))))
(br 82
(br 186
(br 102
(k 8 13 0x718cb1022a44d8d10a9ad21491d228c5ba3ea097e0b9a922923ac639960cb306a497e3c8dd874a8ec88a38bf5a432c77967058ccb524bf505230bf03397e304bd0610cb5a5410a380b6cf93e3bc619362fd2366422432c7904f8ef26d231c661c14e32d2312358d7306710a0999571e5233a411e21cb1a46658b19825fa9250868868ab638c13e748888e96e42ee3c85f87944454cb19233042152f285490bf1c615e38ce91462dd4117311e0d6778ce9c60e356ce91131363bcad8978c138ca10e91493051f51d0f0a10bd38c23e79a924fc51c51cbd0718bf55c28573246a4982504102ea9490c7225430f308923c22543344f1)
(br 103
(k 7 13 0xad93f2922ee59cb595f29209f3055714918297850aa613e4e54743c142a482fd49304a38cc95f28e9ca4616e23c2dcbf1cd1c65183445095e428a48f2a0810ea4ae61392ce478458a098923c45c8350cd11732842861e4a30871468d8bd9827184e4b714613e4e4c12fcf1)
(k 8 18 0x9ca1e2be1772dc97a86152a389ca1e16757c57d392fd910a19f62fc05f95ead98250d391430b74bc6190f15625e5fa420c34e49f897a8e25ea18a39432aca95a430428e28ebb9490a34e4fb2a623cb70f329c50ca495e0b750cb3851a8e0b756d3931c4fcbf07d8dface9c9572a62ae59d4930cf10a907d9523c4af1674e5413442cea98908cc9674e55f27e52424232225eb49a2a18bb92f27e57cc10226b4827c8b1e585332608d151c3445a430d5b485390bb8a1305493ec28e2662665f8eb1b92ee3ca921365e8a393f5a4c10c8b5e35ec58d79532e6735494843aa2be24257ace0f2ccab633ea3a72918345d517a2754132c57c3c87c8d13ec27228c97ad21e45f9521492fcc11491475ec332a3a728789ca8211b28c9c82dca350c2928798215b4e4a188731c4e4bf3c4e3)))
(br 210
(k 8 16 0x31d43344f100d2e29a2788ad957046d23675471731122f4e28d150c3454133450d2121418e1231f6a395928d1b15f13f56d6b1472b2988a390f2be978b98519c63ec5a4d10579a290a8619a56421e718ac9135cc689e21c6af84d8b8ae6a192317eab8ab8564e350d3b30427e60855cbf2862bea085f94143ccd3a41995a547131304a1a2203ed2132d970ada42b9827e64487ab6518879435640b75dd5b17930c30cac95f3ed2134456c5dc878fb564e30fb12332ca08c33a42bc1f2332af835aee6886395e30c2d69186649f186af8b732c27c6199e38d5b2fd39)
(br 218
(br 102
(k 8 13 0x62d532ae0ccaae58ccb1dea483a5892ae908a984458d524524aba42060942c499d2aedc8abafab38cc8b3aae2c64ec9f89daae5f8664bf27651ca1a22b4863417e74aae91854ca128690ae61365cc316634bc874a421d2b1a923321d290842ad258d3b27e5fabe09790a15317b4bdbb2c66082bdbb0285736ec6fca9af6cca220718f258d993a417e748be98290a924ec1de312305131c6cca8e87850cb71e631a8d8b1871a363cc312b989b1c6a190a17a66413e439792c6a49692664fc5a543304f1)
(k 8 14 0x15f1635a48798208d6e4565692fa9c89c8a189ca1eb4a4219648474860ad24e5230678b3939344871571a2898688ad484f1068a723a5410308f1189244ad1992b2484bd8c092132c2922ce518bf242c4a46609110a08e30c128d6705a56355cbf25e123286b195f484345594e412311a43cc1122c09393a43d14333a17d1635a4fb074a925a50f14948cc11570c497d55ca0ace5653906895a624608564cf50c565393c43c43052f0c10b3a46c4aae4ec5f4e90be97e43d390bea72ac8878b3a46a987da8690b7a0e3304638a09a21522826882fce30a931c658f2182b18345bb565690658f20acaa66097e0d1564898bf3c474b3225e2fc688a083cad2282aface332aca720cb4e4a1844857c54d23312a4969286659423c43c4625393452121427eac84e5c92b2b4859ccf139157524d13c43a4312428f15249c9434858d))
(br 194
(k 6 11 0x8d8f32144eca3a2225e236a389da1e1a74eca997e6080c151ce319e8d8ac9e678874859c51ce930478b7ac088d85ecf13047493a0f1714888e91c52a58d15b0c69cd57cbe8789e60cb57c17357ccb3ed2f52521)
(k 8 15 0x71ab656433d2315b19148cd10cf81423a5476ecb38b39570bf8ef5cc164bf3a41a2b3a22a499a91b32059cf308119928511524cd1d21a27db1a15932c524d11530ab90a1421425f4cb3a4392be9891570cd3a4c4b9a60a92918a1a72908a48d1074b324ec55c2f655cc11b909f2ce50a22cc80b2cc93b1995ecbf048c79664bb1c674a92668142c48a4a22668e96341c63445ed9156caba72878689911672a6226a38bf28617e9c9521f2724ac8a930427250cc148456464497a720c71572fc51d0f38c30e58d911f62fcd12a4226688dd9672a40bf6dd630d161d910c1565d50c16644e458d43484850b1a42c684fd2f18943c2fd110bf2ae4cc4454727e9199ab48524cd2360b98f36248d99a31c11e5b9a2428ea8d119a1132ce29266aae19a19a8996762599304226618e32b4322689594e4f1)))))
(br 186
(br 66
(br 164
(br 120
(k 7 12 0x9f2462465599a19a33d4315209f32c28caf0cf2fcc9068a8261c54ca18a15ccb70a397708748c48c7b12327ccb2b466cb995317931c31d2321e60832c508c129c304c3a3e27e30475a863122ac568c69965ed673cc5ec38c758bf19e2ee60b365cc66c54ceb1775ec65b5e18959c6bd7348d57)
(k 8 14 0x34c2ee51c66d6343c27cfb30421e31cc119e32d23013eab98291827c9798233c4bceb055b76bba1e6681d2918eb3345dc4499616e334d3274182918cf1a6568658d302e64f9762accd16e19e5f8d30eb0e34bc5b9772a62ac1c62246333c2ee668cf27cc143c1526782ac5cc9f32c3125cccb2ee439822ae6982acc10b67844e8b990e0c16256308715627dd1335232843ac54c6784f9af3ac33c97b264fd731e11d62f622475a422eec985f8e333c6bc64cd7a5e5dc25ed786fde15ddb91935ccc143c51c55c65aee17326c17ec597332c3a4ef54d2314314719e1f6759834bc2427d9435dd8732433c5d8bf18e19e2243c8bf3342fc7588932c3ac548a18de9d228417ede952e89921a62fc6495a1526882fc32cb397348c9f8eb3342a4d1044ba22a4c927541))
(br 161
(k 8 15 0xeb15a15ad48bb99b38ca082b5b938a6846688917938cd2ad21520a918e738549a6b48b4867952a08a1173173504cd0cd19e31c38ccd9732d25e821cd32a4f10eb18e2a42f56930419e548eb06795a335691121127885e98264baa1ce3c44e810e639a615a67867ae61ce33c19e439a6718569925486589b3345a4649820e733c684608669126487d8669a62e6738c9376b48ad8208ad5a46085a47d2e6678eb3c4bd6b415267828ccf3c41132a4cf32458cd285bb2216e78941192448649d61ce2bcc134438c7586844f87599ea9871aeeb48cd99f1951d61c6d0897b26b9ab21d64bcb5b522e65dc5cceb6445658702b2509823442ec75992b98678d11d6c88b98c708938c38ccf0b71d6688c485dcaf38c778d13056939c30426c718648bf98f38cc10c932c324bd0c1345590c91a238d5b3ec38c21cad0eb1c62b4c90eb2f4156a99961d639c579a215e1a2224a9192284cf3c521)
(br 159
(k 7 15 0x2a659c282568ad952282688c9123334a30a713e0bf3c4718890b98bf32c2fc89334bd05f8ab204698cf0d31e25e95a1990bf17327c2fcab32ccd30a5085b858d1f2b66786997e38ca90b195332cc595b304648669a2b48b48a09692a464b1a2b219ead8e3192344eb)
(br 163
(k 8 15 0x112648cd10f11b5a4d30f10810ab3346887d9793256932cc28688bb9922f42758525c2f42e62f4548e3324b702d8972f45085e992659d614e1d62aca9043952ce868af20a92d63ad990b25099e1af1521f6bbb322f468899b0a2becf8c2834d855ac3c4d143c57c3ad7355c09f76cbc87db0a22827ceb19e2ac7d95216e68ad260854827d692f417a30464864952eaaa6169192a98fb3442f4648c10e73442f46599a2a57b077ad221e37639d696bc334f11f63a41821c62b4bd5a4688f15e41a27d85eaf2d2865992d68638cf1a22dc5a4bd19216e2f416e439a616921cc7192548658eb0ef0cb27c67aae31cc10af992192b484f83c8c91a64da461967885789f1de33ca13359907799e33e304fb0c132c2f4e96155b05ad850f1142548bd040a1e5699e2d21853c4ad1420439e2c28bd304cb1690bd30a608ab95269834c5e9121692f4c13351f)
(k 8 15 0x3bc5fa46352cd99205f99a19664aceb48ad86a4c932d5f05f8648bf32d210d133454b220f120426c5f99a6145cc2fd5f03d8c932cf10cb2ceb497a1672d257878992688678d30af344649672a43c45a4cd0d12a459c15a898bf2a459cd133d6350466d59066a46ab8bb9690e709d0479ce578688b4a42498cf0bf2dc196196b4a423c49f30438c688cf0d30ef39c39ce31e413e5f8e71a6c89520e71a62fca903ca460e343ccf19634c33cbf0cb3c4810c704389f57ccb091b2267a420af39cd12b42dc5dccf0f157c19e7897e34c9183e89191e2fc749ce5eab60bf2f42f563067ace548d150539)))))
(br 102
(k 7 13 0xd30892b68785cc7c94934c5245c8749f20b752489182878f218219951c9f89b0cb524790a495734a3c97e9186088908908fa8e60a1e14e9f8608cb2ac26d2308fa7e5fad216e2fc77826ceb0eb5cc29c54ce948d4909194e38c29cad9d201ecc714674ab65a49b51c5ccb495b1d69f8b4a8664834ca487910234435ad28d15a45491223e2ac2be7497e30c699f219619251a7e23e524a19d61e659c524cb48d41)
(br 96
(br 100
(k 7 13 0x61ace17744c2ee8988a1c632c538c70873bcbd51c31c458ab0e33ac38c75aee1963bcb3a4617e38cfb1472eec383a465a461162ac65b5e196758fb5cd4927e15a39cb4a8605dd9b0a1565e11671f6d4a921735bc38d2f1ce1ce778af50d21)
(k 8 18 0x9cab632c39cd11a62e6a18bf27e14e17734450cc73ec918659562a64fcbf1130499a2a18ad97e738ac9530fb51c9f94338c226698bf18532c24c21e4395a29c558b7344344c297228ad20a19ce2ac27c558a90ab29cd322439cb9121292186484d30c32ac31c439ce568524e71493ac558d32fc16e548524e716ed18438de1521bc9315f0de5582ae90952bb85c8eb15b21cc738c2fc34d490af17752463a460fb51c9f949614cb1e409f48d4916929251c13e30a8796951ca194921c50c292b990e909a617a3e8b91232bc7585cd4926615b55cd330c17748d490eb4fcbf1132867381f2ad8bd1561de4bc57aeea3873a864fc1f6c387d8759772c687b72a481d65b887525a30ad90e17e758979431f46f38ca1))
(k 8 14 0x48c61848ccb1d62466397266421cb39432b630c18ead9ce18e5f9f20ad9b93e40d27ca821f2cc95a4e8af8af97e5e87c9413453905b8ad98e18e0eb324a350ce712f05b9927397e25e2b632457cfb31c31d4109f9925f9c612f1d66498616e2ae1866395a1112aeb4949286898a09572d218e888a19e62d229c7196e438ab9112fcd309711212e12e2bc61a261123eca093f21c2dcbf5a475825cb71e6649a254831cb399224630c2242b474a4625e759923454903126995a2b668ad29c80cd95a698e731d69169284284bd0eb0af25eb48979531d6b999215e3acd150d21))))
(br 66
(br 194
(k 7 14 0x14114171459ca994744444ce28c5a22d38a088da8ec489994164cbf8f315327e51cb1a5e17e26246c39d7f0d30fb46d130759ce36e7da5e11b34c8751c0e31965fd1351d3308dace9d869cbfab22fcc48c5a5e9f982b48344a315b0e31a62a657ccb44cb395927e0ad32c6785b9a2a0a3611351d7f054ccb44cb3959089aa65658d1476956b3c456c304678f152521)
(br 144
(k 7 10 0x19d5a40cb18291aa699860ab219a24660874874afe55cc90cb192b98674c49730af32cf33c5491694e42a6759690ef16916f2d2a996b1572d216e71aeeb998216931c33c5b9a20c72ee7198705b8ab15e71ae6608c38ab95967461cb1ad2714304e9324e70684acbc22c6564c91a1694c10c134415e608e3163325693ed43)
(k 8 16 0x1d2cc8664910cf31aab9a629229275a1e074aae1576eca11b959c55cc952411128464a92c68dd94756cd2a466681a60b744d571e646c97a8e1676ec7189797e9d93f031d2f0e333c899ce14615a899921bb44cd350ca912f28e4443cc38c38cc950c2a65fa5e069a8e2fca128688902668ac891aae222ad85e47da265641068988995e54a8e06990e6087395e1827d889992a18a18c4ace5653f05394334c57860a1e48ccd345691692764fc1a2b4a8e524334ac91b06894944c665592ceab868ad22d2e29822d211b5a5c52925687c5312762369fb3a0548c144c68a8e4fc2e6aba920f320451ca48a4912cc99a0dd9e6a4b1ac49e22ae19132c738749a60a3644cf56c11b56cc70e71332d2438b711a5f8ad84397e679520e728c64411e30ec89ce578cc8af2fc33c73ab2ad9a22b24bc2fc13e39cbf1e415e5f91a548e930539)))
(k 7 16 0x34d1b0c71e61a68db1244417e8892f11b1bc2362364bce32fe32c46da351ca9b7a1a68f89798e28e28eaf889a224ec97b4a3ccc102be488284e9274d31b92227387489d9472a6dea1e37a226a3ad212f51c9f95f694c16043041d2bea9269521)))))))
(br 164
(br 173
(br 145
(br 101
(k 7 14 0x998bf021dbb2843a4478cf55c6ecc705295a5f813ca12f2519820e694a6085295a35462a4207d08f34e1e122533146ce94231c26cc53342b46a84e856a667282b463afa6086a57d3141f46299a1ca24231cad0c31a96745698218e1f4cd072a8ec28bb8d50a330c6798adc8f207d4cc3523e8a9b029099218a55c2143e9460c5484af0c317f2bc970af1464784f8cd15e6383e99e788e68568cf62430c578ad1540eec294a334b5)
(br 116
(k 7 12 0x136608c513a29409f26c5fb023020c32b47d304c909b18a1de648294c519d324bf3342fc2fcd30c33ca0cc97ece9365cccd0bf2ec1a63a8a5304a1033667dbb30a2f8878c765c9b0604e726d7f0608e11bb604ad30a478528cd2fcb50a506298edd89d0a51c25a8625bb3357d)
(k 8 14 0xcd22433443cd326c6384299e0d326cc506489b674674cd0dd99a1a4c52fc39c4f8bf17933c22c728c907297e4f88717918a7385fafe0de6798631c13a6bcc706197e2ece50b5142734cf0c197d3129083497e254d30c33848f2b455c5783db5e186bf85683596a1363026186919a508b38a1324bf057a4227c608bf3142744f8bf3ec30415e3e83e8f20f65099a13a0fa0fac0992302508a548427419a61942519de19a35e302569ad2d42fc14a5f96a0a50c11a4a148466b9a079484608b519adc85099d0b56144a826d833141e4ad3c48f3540fa4d97317e152c285f86a8c530421ca50d33844e8ab8d315e13a2944397e136b999a508629850e694a314bf0d506297e668d326cb50d317e0669362fc665cd12ad799d06697e28c6a49b315bb5f511)))
(br 185
(k 8 19 0x66c30cc90a39de32cd50cb3c4324778cb54c69cbd9ce22235426655da70355813524d9950d56e5d31952a43bc294668909aa16e354669a755daf62470b9a1aa0f13542d5810d5295af0c3384ad0d561451ca99950ad6bccb28419aca8d49592a65a82a64d9aa15e54c619967886b4cca8e28ed386591765432c5fddd66db90d51966b432d59181196a99921af26c34d211923bc5fb061d96a432cc95f4c514718932a39da70e8b3e3bd8315332c2846e4d896a3ba14a625cd305115e432c624312b797f35e65a2e60cfb1950c18a38c56b5810878f260460b2a29435ac09c25a8654b5372304a1070b5a304c90c106296ac09215f418a8783e9922845f97d334e9)
(br 135
(k 8 14 0x51c73422edc95ac48e685bb3a2fc24cc507b2b42ec6784d96e16e5fb5ebb851869a8e10e304e70791ca304cf0c4a2e14a5697ecd8cb99b16a336de8678e70e732465cbb856b36a3b2a17e38d1719d0ad47c62b7ebe8c49530b50384c496a3d95add8bb864936cb8bf05baee1c6a386b4b554c39ca385faa664b0e1822fc6f42fccd15a304c90e31ce6b4385850154e76041ece12b45f96acd85682b4b70e161471aee312cd81ecc705a98e19531cc11a65683059d38c38452b0aa38305855642b4c285696a564e76e445c628ce85a92a37662936117304ad0c515a7382b4c119a095376a396a71afa7485d8bf09b11258cbc98215e34c6148512a19a528e113a314a105f98a18a4d85f92a1c2c2847979136e696a0cd18930426cb50c1315bb5f511)
(br 195
(k 7 13 0x18a3446a8be8629420c515adc8609425f5af0c51365a85a9aa738738d5306648a98e719e14630a5a8c1a426a9e215a15a6a9110e696a50c6e51167c614b715319e30c5f4c116e909a616a31445c15e5a9c630cfb0c50ad17e26c31456985604b539ce9)
(br 125
(k 6 12 0xc916a3442d4bf18e28c4845a9d216a658638638639964385a8e9196618a30b50e9614658c927d470908b532c31caf0a315e688c197614631ce303492e5fa2e30a1466a857a86738908649211c6d48748c92fd7d)
(k 8 14 0x34c5f8e708f30c18a51cad09f12133caf0b515e618bf32c2ae1f45295a314a30cf06297e47c30d9d55cc10479c618e28cab9ce15e39cd3147146678cb50c22e4d84789b2b42d4cf08f25c5bc6794619e5782bd4719e6584f8af19e13e898cb30c44c624a339c0952bc69c4f8972b52134c34ec484f92e3065186688b94aab8cb0a52b459c27cc511e6197e6a84d855ccf38c56866c9f32c618336ab95a19e2ee19ecaaae23e55d836ec15760dbb31c27c6799232e09f3125ab9a16a678c318160c76d77484d30d30cf1860cb336bb85dcc355cc19a6dd869a42186314c92fc11e2b4b50ad13ea1827da90b5564c084d8bf6f4c50bf33a37ad7b4e2866bd7b0751812d4e907d0718ad2d5431571521365a98a3a4c939d7d))))))
(br 171
(br 145
(k 8 16 0x4784e92109b3259b0cd0c526c61b765ec324629793ac2f643cc317b33c31c608508c5334eb08713e5fcbb044430cd522c4cc355b526c568be98a5edaf06299a32ebd82097674832467b5e7586ec75b2a605792fd730bf0c314e67829c182b98b997e67916cd8568d18a08528a911ebeb7619eb9823d9b21cbf2ed670eb1760df9863ad9b06f18673afe0cd1aa378e717d3064381aa52976176116438933346fcc30ce9aa4db365ec324629d65f85d85284799a0d23366691618a3597e0bf33acd9365ec9f4dc3762a6568618ad1822d462b2e67823d9b3464f859ca116729433c438cd0618a566c6ab2ece8bc821d9b59c5295a5f8bc859c5095a5f8294ad6bc69cc48caace2a62fc30c876bc6bd7933c28c4f98ab986183551718647878878b760c366cc91215f4d18ca97d5cc9f19b1772b4bf5fccb)
(br 187
(k 8 15 0x8725c538d30d133c32cbf47c718758d798b26c47d9b18b32c66ce30c111f3ac47ccb2fc6542fd132865fc7787797f38ce719b19632a47c67b1669afa1bb2fc6ed9b0b70c347c5f819abd9cd396ccba2324b199b061b1a674634674bf32ccdb76d7829d2f23e2c65f8c1b7638da302b4b76ec4bce31bb3342fcc962d410bb0eb6bcb185d82d42fa66b6a5d98d2de5f91f1de0976e4be9c60a0aa65f8e326d8b0bf8758da8c515a5d97ec58ef23ecd8738c30c33bc09733c5bb165f85b8cf47c33ce35ed0f)
(br 117
(k 7 14 0x6bcc198b0f316e32c344971c60cd674bf50430662d7d0c5afa5f9ce18232c738c90f35059b16f0c927c2f2a998b2fc6785fb5eb983459b038cb72fd534dc6a4718cab166ec44c6258b05db1671b6635e2fc38d8b18b4dd532de5fc4bd9712f68c62c88b360b76cce586ccd7b1a31ac5aa60cd2859b5cc66c284bc8c55ccbf99734632a6258b1bb1595e49b85f87d32426d730c55f57b3050f)
(k 8 16 0xd388b92f1a921ea9b160f154c65c5f9cebd8a38c5b2a6257306197322c1869b8d31e218621d0f26c26e459ce09b45c978e72fc34e878d3ae65db361861535ccc932c25eb982d49b0c30bf136d3ae632d9b032cc94bd8b1bf5ec2b4638bb17e73afa16717647d0f02b4e314e878e717ebd85f8bb15a6e465d890e35058b0e331632a5046297b6ec485435f41895cc19a5fafa2a669d410dd8c32fc8f8ef2863443041b569ca12fc778c55cd9b22c6ec3597d2e623c11e334c32fd7b0a518b334b98ef28623cbb6bc0bf395410a716a78996678c697b0cab7217e30cb99423022946696a87830c5f94a316254878b51a666a821861c630c528e50d33345ecc10bf605bb5f417e29447c5298214147cc322c1a62825f91666b3605ab76699730a704a99a5fa1e095335412ecf9))))
(br 169
(br 160
(k 7 13 0xf16344dd9d3546386a9462b433c63a86528638789aa0bc94aa18dd9aa5cccf1f439433c5f831633c7e51f1e5bd6141e4b397331a7294a246344728c914a3e9960eb2a45cc33cad30a5a82a4973cc659c206a94a0224cf625af0449bd6c58b2f2f289a065b62448d10d10d5225cd1f462c354a51b13167c85f99e48c48d670cf5e49512317e38c48c2aca532c1d66596e16e2f265a863cc12a2942fc89142665bb1926ab3a17e33c758f95cccd)
(br 120
(k 8 14 0x63995065ade2fceb0b7af233ec5852b5ec282d58b33c2fc1a51f0a30acb0a5a8d798e6083148fb0a52829d430c71968fb260a32fc7181ece335e16a53a861561ed1f1966782fca313e38cc585a8a10fa314cb1e675b3630a2f2b98ccb1659c5ec142b994e62c37e5e57b0a762cbf2ced7a1e31630423e798448c994a30413e52959614d526c16e31c6187b3557b1d69b82fc799435dc354354c31e638ca5026daf2f2314c596a25ebd90f3043445ecbf1c62425399e17e16ea18f31132e6c19d6c3832ab98b987d33ccb26e59d23)
(br 90
(k 8 13 0x1130e962d8711308f0cb2fcb3a46d7874859cd79961962c66697e91891b9a24669b361591c2e686a4c114ad786699e1a9634f90629927586bc7499629c32ccf48d73033663a3e61462cbf1c6748748ad59c1ec1c63d8528c7614e90719d229ca30e92dd730790749362a959186294c1185316181615730a759c44c3349b0cf19a5f85daced7a5e878304c70b730c14ac9843c9b14a60887b0a4786086098b5dc3352330a4f860839a52b2663869aee18ec285586a93661a3e0b773461559047a466697e3ad37)
(br 80
(k 8 16 0x6997325c678eb0c548c2b287852899b029182150f1ce13691af221e376295cd1c41466a93a2466bd6310f0d54cc26c879c63ad3706f10f5dc33c5cd592146a992608ac9730a56f4565a90fa13739c61cd30e943cb98b3a462e665bea1521523e973085564c90d514a1aa91b9a9089786a52f6bc304e90d79960a513e2acbf19edd8a70314cb6ecef0b197eb3a460e3352e8860af2c38664918891e1304664bf6ec48c6a8c16a42fce31d69b87584a9b518a91ae60e12144a99235e48c6a8529235cc29495734cd)
(k 7 13 0x4d8bb1851af67c90ae60d794a888ad04f99a748b99af23e60a1e0de9d33565db3a6ec31c5b90f19a0d526c654890a52b4c16bc14a449bd0bc936d3b26152304294d56153710f17e286b99373ac658548a19d605fa42bb8cd4dc17727d37304334d78e909b1671d22a982878a18cb0dab5e18e43c7d0d78fa2b5953042a4758cd33d730d51de19a3a4bf0b98bf3a4c105d87f14e6357319e2fccb48cc9)))))
(br 172
(br 185
(k 7 13 0x4a869cbe81f63e87132429d794bcc16d44bcc50a192a286da8c533c50c286215b51630b5484c51d260b5a26e32c1a6508878509cedc8629e2e9867db319f6b4304d30609a64bdb9306bc818a90890b32979f6067dcd604b537274b0a0bc8fb18ad6888b3617f32cc351c314e71e660ceb)
(br 155
(k 7 12 0x2c61821d679ade5fd9b34e37e5fcc982d4d4982b78c687396a9fb060cd18a618628c1b3a5d85587d8bf9932ad830ab1f647c628f619a3247889994223e284b530cd518323e3063145097616a558eb1f65b830c65cd599b2ad1f0cd1562ed9d0b5314759e63266d46d4c994e1d6cb99b0af0eb29dcb11f34c2dd9f0d33bd430bb3a577)
(k 8 15 0x14e3ac30dbb5dc51d832f658c27e4b86ed7730c0cb7358527ea38c2a5e5a85bcb53941cea192f4840d5196a397b44c5ec30a9099611f33d8d58c2945386394733e608cf50c3cc9fb06788cb8fb2fe33c3ed8319719ebd8a387d8e75fcb79833ac47c658182a18e96ecfb04d8c13ecbf99709b50cc90951421827d8e938c1d2a19ce19f19ea19a62665faeebe84fc7484d9e227e28e4d9a6cd8c185a92134c1dea189fb06739561ce5d8c19d628e15e999431432ee698bb8d560cfb050d773c4c18c29d2bdb0e0bdb3229d2f0dd982998cd9972f61f65ed930bb97b305853a42ee614e9051d9b3a4c158d0f)))
(br 177
(br 160
(k 6 11 0x177634bd8b50a917b354354b507932ccf0cb16a2b418e3345a99657814a728b532ccf17e0b52fce9078b1a1f43325f8c492a7346599a6aa461233350f)
(br 145
(k 7 14 0x2bc5a8f315a15e4d89b9d219a59c7486245d9d2b98678c4ae67982ed775fca71f61823341266696a19a2d4c50c5294bf02fe4d95e0bfb065791e31d370312558bb59c4db765cc6658b0c6b16c18634ab0c36acc1afe5f8bf8c18b52fcfb35439433478b1a0cb90e3d8d798b2ce5785799a14ebf86a83a46b30cbf0c333cb50d3a8e18615ac499e5fc2d4cb97e9080f6d79772ce5783c8bf6fc2bcd531ccb)
(br 135
(k 6 9 0x734c283046799a5081eca72d430472d7333661426c34d9b0c75cc136d79853ec66ce351c38c3e49b39ce90a11c618e5ec7185b97e0e31ec61426c7b2dcfb3a577)
(k 8 15 0x4fc3046045296a37a385851c611e5f9d217630c5f8c708f69cbd9aa0bf30c5ec614b508731d4732c31c5293f1211932eec68cb9a95ec6358535408731cdfb7a5ecc105a8c72f6a393f18161419a5a856897634bdaee30ccb14319619e1365a8658cf4846f57b47cf33c432c66c66d6f1954fc32c5399e5a8578cf31c18257a425ec5bc18d33c73b26614b50c2ade7886797e18d19a3a4658f32d53f625730c496e31cca9a71210c331cbd83541aa5296a5b87d986c985ec7092e1e61892d4d52958505d96a9fb0623e0b51e66082d4c31c2c293f60d9b0ad27e34e2d593183614e70a11e20a12ac5d8c91fc23e23e4d8bb2dc578579860c3294ab1ce5a82bcc91a63146a8c308fb7a37a579821aa52a420bb5fc2bcfb09b1f6b798e22250c8faf62f63a4bf5dd37))))
(br 145
(k 8 13 0xbb95611723ccb2f61aa29c192cd8cdb7218abe89f8c52d4cb6a43342aca51b916a3240a1335bb504d50c48a5354349821766d46ec871861f652830ccd314e907916a284608294c31aa5059d32cbf065b16196d19410634d362c6a8ce9b932da91951a96257b0cf31a74c2825fb7ecd8538df8d50a0b7e65832ca774d77032d8d3c4a0b120ab0b532c4ab1267b761e619e658509de053b3a3cccd5041aa295412fd9722434c5f853b7607984397edd88366c29c798bf352d19761e6c586186098e2fc67af617662c638bb8e53bc678528a09ca2d4bf3540552d49094e266316518c4a42578c59de2ee21ca098e10e5043945a98610ec5860921294bf17d1863545a94133ccb2b41e6708d699a19a6587486a59b19b30ca09961963e5cf1413cd7d0a70a13bc2acc70745af2bc504509de6582bccb1de30c3bcd510f2ec32cc72b43045282d4a09965697e0ad29c2b4cb05a95a5f99e19e2fc9562573)
(br 187
(k 8 14 0xa18f30a732c344638d49863526acc90c36ec4bce33ec3ecbd8cb2fc32c6acda9f6634b50fb34c1563527d96a16acd8698748bf15a5ab1637634c25cf132c19e699c20c332c196305a91861965f9f6bdafa0d78c33ec30c5ed992ec38c7b4bc74a1e3766accd98b077b262fc6bcb75ec1c66a8bf15a08935470942089354709922f6be8b52ac3bcf34dc3ba2fd993721b5254197316728f1152de95a33e30c658344fb1967885ed9b2a59d7442ac79a6e19a152709921b95eccd90f6ed41)
(k 8 14 0x1129b8f12f63126557327e336505931871430cb5ecb98c9a1e3259b0f3196be8568d51e616a65a8267852867af662c6585a833cf11423526f4ad5ec29d8b43c0c13c4384b56d42d4953ec2d4dc830450b72142d78608b999e38cb543c6f462cb52f61c67d8cb3c59505692132c7c8de99ebe8c08cd0cb37a609921bd21ecd87459b5ec294f927e64c33d895052f1432661f64497317d32c32c2a8a52d40f1625bd0649bb6f465afa1c232d7333c0b55cd951961b962c6359b1f632d8964c19b2e67d96a6e42d57d3e517))))))))
(br 160
(br 161
(br 169
(k 8 13 0x23e4ab422b468423ecdad2d6856b1a3262b471b7a09b0cf5cc7192a272688ad04ab1a728324d112a5cc718de95a54b221521d63e5791c61f2ddbca2e22721c65487186898e7894a0ab1a239ca92e44e468833cb992a38c2ac649a208533c75b5a549c21a626c6bc35e6796947d730d3156688e33359d04a8ad2a47286796a39c33cc90cf34c34c3e4ad0953945abbe19238438418d63c956bccf3423ac7cae638db50d899d18b294295915dc62c528cd5a40a734ccd3e4146529130368a313931c951ca708648b48224a7142d78d55cc7199a678688a53adcd)
(k 8 14 0x1bd61c32e674cd99f5e4334bcb763257b066b2eb88b48b498d5dc35ab48c7b1a334cf063d975dc324cf31c4bcb78f907c96a32e3e5b10f95ed8f0e33461564a9730648ab272bd9a218e2d4ad33d9112f05a59766ccf5e43e416a6a8cb2945a42dc55aee5792f1470ad1976b59b0ad5dc2b471ae21b116a5698d05aa26cb97363ccf6d56305a95a34469838466b5ec7868af6146b98b791f06899b2a438cd333d7719132e18e66c678bb8f934c75b1e1d633d7b51c3442e5713cc344e755c5ecce8578bb9960b534c5599eb1ad614e33c33cad0cf34567))
(br 143
(br 169
(k 8 16 0x6ecbb96932663c37a15670b76ce8b5866956688ce85a8deb3add97e0f134433cbb97e6586c4d084fdb33346cce16ec2d26987c98e236384bd99ec783e4b496e3cc6ec734c799a67b160cd674764ce9f20a919ac68549461725aa7e2f62ae548679e21ca63db5685d15cc1f263d730bf0950a93e573744344b993ac887982fce532c0790bf31ad88e20f6748684713546796a0658f25f9ca09d2fc639e20c7344a929433c728d30c33cc638cb0f32742847996a362749c2c281e63358b2f65b8c717e1e62fcad08b16a7485f87b0b718e2fc5c936136669aa0b492a2d4e10cd3446a9569b870833d8b066b16384f35cc4d8698f104a9e64b84a95668830cd10c32dc142548f133c30a6796a34c3447c8cf1366682ac4d8a330a5497319a12a5a98e8d86797e0cf16a1e4729721f419e549c2294ad0793a41e4c29991e219a2d56932d79)
(k 8 15 0xbd996bc9730d10cd59c16e66ae67c86883ad796cda104a84a9a2bc8bf33cc986782acd391b3c45a81e49d7e4d50970b533c639c21c27483c8e132d85052b4a17b69cc9a6e17b4dd91193196b3aeeaf867863ca91bb3cce11960cb2d4a50bdb7a32c15612e549a232c5a9721a20d12a4614b546c798cb15a70af20ab2f66599a5cc068952bc8b52e4b3985025d393446584e45a92a32cad3842f6bc99a5dd5f5a419960d690568294deb463acbf19915a87ad61d668d8311b6dc32c19d3ac9f16e5f82fc9533d7b5e43945a8cc8c5869ce2b32bc8b55a4759c206797e7c8eb33434ed79a11d6e887c9a11d6bdae616a2fc5b8f30cc90f3365cd6b16b19d66d7b19b62ccf59d57))
(br 155
(k 8 17 0x1de0b9186728ce991186668394ef1edbb19d30a17e294344bb62da70951731ec6742fc4fa464fccd3a431c4a8cd0bb9c674b260c36ecc28d10d506aa464fccd030895354cc8a9294bf23c0b9394d50e52947095a0c30bb9c25692a0d62ce4797e1a2254d504a8bd35a5c8d69c2294e94e43441122e48f1421f4669aa2ee7493f1d65b8918e918617eb986a92362cbc848cd50c317e3a5776443943947d1d2da8da9911d21723a5232b417eb48c72f69c85a4bba1e4fcb758c1722e2669aa3ad5f0bb0b52b42fc6a89b02756f2b4478729aa167354bf2ec63d7b48c33243cd798f62cb706493638c5f9d6ab82ec9f0c758cf3)
(br 179
(br 171
(k 7 10 0x5685699e6d4ce8668cf1e2ec8cd97b6bc66c33cb9ad619e5ac79af6d08c598f336b4837ab5b2e5ccbd856b761a32e65d8beb7610e33d6b0528cf2ec61af619d354cd2fc1fc2b4a72de3365c4cc8bd2fc2d4cf03b94a25ce532d23)
(k 8 16 0xcf1c619e688bf21e16a618658688e325c344c31915cc7d0bc8d117e978e91aa1c2798bebca4a833663b5a6e42f6918b564466c25e72b228795a18e17248cd507d86a97e918cf2ee5682d5233a45b817ecd91615a5da5e19e7987285f8890bd2945dd132d4cb6d40b532d8f0cb5e416e548e50c91d25a82d58f3549c8cb2e419e6757317e1d232ce333433c7d8bd9c632ce157c0f2678d317730c5acbf0c319e172294bf1a238c8f0e30559c63bc2eeb597e2eca505aaee1de2fce52e42fcc899a6a86885299e2ee718778e30bf1dedd89d1926a9461de0bb48cbf30a17ebb8bb9867485accd06797617eb5a7219a2fcd531c5a46796e0dd90a5cc5bcc70e16142e46697e91863ad214e38cb795f1de2fca503bd231fc5f8b70bf30cafaee1e23940f25296a679963cd53))
(br 188
(k 8 15 0xbb1a22fc33c19ed7b3619e2eda746c38d831ce25e5b8e919b32c1a230c60ceb33633235ad78cf1af6146659f46c60c8d973336c78528b532d6951c51c196b1b2e5cc37adcb0a2fd6b0a513619ec2842842af66882dccf5cc19e3348f38c2d2528668b53ac67996185196528528b55a4664bd8d12e61963858525c3447197319a67a363a55f0758634cd16ab49960f218d2d468a36334cf0c299619ab48f914a10a6796e3a5531730a117216e4d9922be27ccb0cd0a56645497e196688c683accd0bf19a52b3219f2dcc195f68c3458f0a516a65ad22e617e6985f98638c334d13e557)
(k 7 12 0x6ab4e2dc6586cca9b1e1d633cc9075b3250b3a2aec58529d214219e668648b55a43c8ab8a9b1e548c293a5c819e295cd3356308518b32c32c67b5e3a46742fcf93421533adaf55c294284cf58dd10d7abe27c11b2a4af8b56bc196b1b16678b18b199e51cb5b260e92d58518325e2a6678cfb760cb51d8f12f12f6d5635a4e1))))))
(br 156
(br 173
(br 206
(br 120
(k 6 12 0x2a690828cbd0ad186908619a20ad4846890a394344344cf18e4a83c8bb95308130d211213423e98ad481ca6292aca8578579993147283885b9a24a8254711325e89d0e5304304c356454c718c30bc97a2f2cc99e394a5)
(k 8 15 0xca90a484654699a23325284e9720d32fce50cab5e6fc5c9bd153344d6887831ca312aa9870a460c754cbf09b2b269b761596b47395f4dc1a6224224c1565215a4484af834d9b56419e9085f95f15f48c274d330c0df982d4b3248434cd10b72fd770d139c7c8a2d28254b91822b42ee2bee69a51a53058115f2a621e1865faee52809f43c95734744c56a4304878a556431434eb992a38c2ee9190f294e16643327d86797e34c739520f66e4d282f63d98633c6d0a52f65f82fc3859948d331a51f64dc739d634ce51230c515ae88870d30b3ba22759160438ca5031ca560468c5298ad29f206786798a2a8618cf18a4a89d1b9048d776e47d39a60b520d31cd3badb9ad51cbb9836042ee54ce33063146784c89d34d5948479))
(br 230
(br 105
(k 8 16 0xb990ed19f26643045684d98a3c85a8e16b412a0876a4ac810e4c88925595154b57541f2ca9ad0caa3e4a8b5b466f4254e15a43541e4870f10f24a81e4951523e45e8d20f2ac8c096a0932fc3c85a92a628e131c1b92b4790792d42b48913a2f40d52bc548bd11f2d461b3618e61d6b1231125aca3b12316a984a82249508f26c6596a13616e619af32656abe07b1e4618990e21933e55f1a35ac57d53315810792d66241e5a903c95a0f24a8c113a6a8d20b56046044c98a1863159756521)
(br 61
(k 7 13 0x19917923e3ec568f107c95a5a9461366647c8e50f92b4790c716a5ac47d370b59f6b98a3ad20659f6779af1af2d52305696a7382b47935a2d50f21c246518f116a62815a16ed7a1e314918619e215a38cb53545cc2bd9b05796a9181c4f13145acfb32c23e8799e9085a85b8708d55acfb24616a5a43c83c8b53ecc70791aa878638e33c40b547d0f33c95)
(k 8 14 0x9d0c13c47d09d2243ac909322a410eaf96b1e239c8795a0ad3c4c51372460eb2dc629e21f66192a1c231c658908fb05543cd50991823e4c510f39c7909b1c643c5acbb953159242d28629867893706596a9185a9ce1592d46047892a314bf1b93126942d4e137ab497a1ca24624c43ccf16ebb8d68bf1ca7395304c98a2d4f90c50f92a65f87596921e2d4cf056887126265ad0932dcc725412a67862aa6908254d10d103c92ad6972079394c1079242628c081c6c0a42e58f927e68c0c347cb96b4b57140aa5644a8e12d45643e86792a7887898a5e8728f113a1a9764bd0518ea6087895a07d186164f1314264568759ca0b73149513a3c8e16644f)))
(br 212
(k 8 14 0x738fa3441ca568c50184ad355211af1a668b220d51f41861a63147b13edc953062a46246315b9354ad13a0ad4cc629ca3c89087285ea42f285f81dc3c95e908a331418631c5f89f0793541ec4f83d98662a4228cad3c4394394908fa1aa2749504495a2646647d0618aa4a8c51a531272b2218a3ac1363acc50a32b468d0f3e42b4b38a998323e72af60c1694715816643541f4c503e98a56a423c85c8408e13725681e4e531422411f33c7195a2a826479102629f207c9324d8892f415a624892b290843cd30f92fc2f4718438c334c708de159484315d531c48c3a55f0d318ea99364a96a1a22425689098a3943143eb320d21366947d2f434c688d53461aa34c9b1d51d51a4c709198e5e92a78bda07b08134c6187709519e719c21366247097210e3a43c9210e515a3eb7205697a3e8e516a6241c4953c5ad)
(br 200
(br 222
(k 6 13 0x908b90999ca05289a275213543acb93aaf283e9520cf2a6428658e90748d315431d532ee624d54845a451952394ad0ad34417718615eb58f254c17e61953205211212a41d65f9ca344c5)
(k 8 14 0x68b2a121090b5668c7c96ac08699520d52fc6387d8bf32c748e32941ecb90eb0cb9aa2a59904c9aa2a5211f5e50e507c9db0f11f643d997942426a9d252843c0fb32c7b484748d1295d10cc874a4233eb3b7e2be02956b1e521665b91536ec67cbbb46c086987c9d221e68daf654ad01261ec79152908b5b4654c1212b4790a32a4cb87d665810d10dc9d14844858106ab325f8638af3e4790792a4204349e2528ea9722f62e64dd53654c50e5062aa60ddaa66298e47cdc8b5b46ca8688664a51e44c8ca952031d6b1e41e4f129495172e88e59bb0dcabe0dca42b99a310f6ed6b3146ed536046e4069a42dc9bb6056b021edd98eb5890b4e07c8f252aa6e88e8b1215375475454db735e639b91af68d952b4102605b932a3b668cca8e290f5ad971af3724d86e5991b9604af852aa635ec48a997f6545c97e1536543e872972294e3795ed))
(k 7 14 0xcc9210fa4d97317318e33c699ad17e1722892a33639ce30c33445cc5f861a4262817ed098a18aca9ad031cb91a2d68d6b2a4a86b4e318a2a668b7a3aa32ade82142a5f9844386016b4ad5a468c6bd531211a32a67445c8e11c7654955cc19e2e4952fc654c09c6095754ad0e10c71c238c956b4b50d10e56541866899531418aea8cf0bd294d692a1c66541c6d0b7a146ee9ad1f4f1)))))
(br 161
(br 169
(k 6 12 0x2ac2d49f0a718e17332263cbc8fa2f20a7345910e333ac38d7ae65299e1d69f9e22425643444fa6eb48b485699e2e65a4b506093e4d9a60f117226cbd1d632a33daf0bb3a4e7)
(br 172
(k 8 14 0x3ac9f8788d699ecd84a8c51ad33d870eb09533d7d0eb5cc72c79a6e0b5254909a60e517a3ac5f4cf7946293f39c2d43ec7387396a16a698cf1aa2940f24d99b2e662a420f227e33cb50c50c5354f125433e9f8eb19e39c699cada82545e8c506fcd32d4658d11aa44ad2073a422f4d6ad2608d48d49976b434c7197a3453f0e719734cb98b996a678bb9733adcd03052131a30eb49a614727cfb17f3c431a8d855b3e61c69869878a42b49375dc0994846998a2d23c4bd39d9d)
(k 8 15 0x27c3d8bd1ce2f22d8bc8d32543e42e5ad6943ec6990e18a17b2bcde85189f17a2ac7d0d7b2a4d9ce19b18aca9a6295210fb03a58f35e7d98e0708872d5d534c78831c8739c34212abb9e235e7d84d9cebd827e47c67b6a19e34c6894e6bc5e90e1c21a62e5b52546d5f108fb365ad7911f645690628d55a4bb937065b1e7d88f9a611e176bf9ce1f64dc5a97d1915dc5287886894a3ecca82559534c37e629ceb495e15a37a2fa66da93c42ce69ad239ccf48563)))
(br 143
(k 7 13 0x15f2eee68618daad22d6d0ae6090abe2c6bbafe4fda915f67458c6d4ccad6cb8c18b18bd0bd5cccc93f3046ed690c1936bb8cd9d69bab21a21f657d7939a1bd32a2f2dd95a1ad5e4d1193735691591935ec3ecafaf2d48bc8bcad2ce83ed630678f62f4c18d35a59715f17b5a59115f32635ec786055f1a95acf915931e758c79955a46a43e5694fc3e45e4af9d664d7b5cd47)
(br 155
(k 8 18 0x3363ec758bf9830c1afe0f3735733143ac9fb523a4043c908f160ce33045f8d3199346618e9183315770e51e25f57f18357c1ca3263152130430ceb0e75a57367559060b325e46b50f0d5484314eb0ab21e18e13662831c1e4bb484729aa31669a4637e1e614ad398b2ecbd85d8bd9ca38dbb5dc17e6885f98a254eb64414a1c253b6a2f24d87495a2fc15abc9c60b95e448c7093f6a4c88eb2542fcda99131462cca8951861ad3a4b92b22ee7085f9d6e696a14a2b415a2dc5fb226284d8c10b718230d7b14a3ad9d0689d648c608a55e4b385b8eb62cf10d10ad12a34579070af2da84ab761a26f45ed7931467ccaae61bb34c484c51c216e484e367467470ace14e2dc6a8e10689c269b160cf91e32a629676ec39ac59b50d367438d7969c3ac34d8b2dcbf5a553)
(k 7 13 0x12f2d5792d205c99ebc8af9ad123385a90b960433c5f9860bf0bf43db51c65288782d66397e7c85f8558bb31614eb5a1e678d597334cbb856856852a426586598e18662c30d6b1725f82fcbb19eb9a46c883e8d118a2b45f82ecbf0bf32c2fcd118b3767194a0d143c5f8719bb6b45e9723aa634de8bcb6a342765bb1a1674e15a418618a674b999e1bd5acce97e09533c538ab38ca506794e2fda90cb0d133c2ac658c138c7d3c553)))))
(br 180
(br 161
(br 230
(k 8 18 0x4bd213ec284b50b51f66083047d05c4c11e22f4548d11f4c504bcfb1aa908b50c49633ecc10a91a2484f129414a908b896a305a56f41925486094a1ad2a4182738c95c47d157182998d317108734ccb0950d54cc658648c11f425439c3047b1923e8a131452a420cb1e4568891f22a45286598a1924a96aca85fc285975c46b468cd69924a833c7398a224314a1026ccb93e4a8890c52d42d4cb3245281e4b512a294d5484294d10bb8b52542846b4953142d4a53c41742844484a89290890996112694b52f414e2d433a284a731439d571a6909d517a34465c77ae260ab20f34dc2549bb222840d5284b585c4c132262b6a698754d692a354c90a5142324699120ee1a63243c8a12e24d8479c616b5ccc51a5224b506997a34434d7132ccd019e308bd254b51a216a2b418466953255ad0a9854cb5346538a9b5eea8bd0558539f6b184a96a54dad0bb8d1b1254c54dad6d4d32a4e1)
(br 218
(br 113
(k 7 13 0x45c66d710cf0708b5254bf8bd99a8b8e725eb187884a96a35a33c33d9f45d4717f19b7543c42f4cb97f2d4698bfae2d6ab21a60cf334c954c15e31c7d0a13540c932c8512a10a1466491212a6a84d8978f65a8bf8bd3ac254cb99e2e637e76cbdafe65cc156521)
(k 8 15 0x77466cd1b1251ca9870afaea854ce16b47c867a420e72e4754de9ad22437acf936078a423e4d529454c448c91a66686786795334c5e81ecb56b4449c223e19e3e2ce912acb7606b5472d455ce72e46ecd286997d2ee625216f41f2d282ee4f97b51cc926e66833cc926e708538708a39961bf66c559e6578798bf9566384591b19612a1a65695667867ad617273ac61bf5c46b4a72ae1365e8cf17139c2e2df8950cb2f4d30c69f615e648d509b18a738c719e19669a42acb2e35a2fe1934859736e25e242cd9cb35a4cd7b1cb0cb1a633c668c96b51756458d892d60d333473867992a98659d52a61d53c4cd29439cb909bb121a6325530508cb34c6499a35a4bc35a8faa635a23ea995a2f4b538573))
(br 206
(br 144
(k 8 13 0xb995739c1ecab98a15e1543bce73042546299e32c1823a8c534c33c578750892e62e6658e30cb26c553240cf3255708934cd10c50af324d50d50a39ce608d119707b2b46898a0e7077992355bb2e61de718f629c32473aaeca8fa17a05e90a5799230419f26c7c4896ec33c738d365c9f0648cf0b7224bd0648a12f4c10eb1765383bd9b34dd30a11aa197284c50892f5bd0a10cb9572144499222e324699821f62ac3047d142224bd05799234cd532d59)
(k 8 15 0xa39535e4564e70d321c6ec688bc84aaa637659d9534c66c3e8b9376739520fb1ce688b99f2d28bb8a94dc09533c2cebb8978ef54c54da12faea810aa999e056a26173254a733c254ef7549fb2a04399e4a83bd7b08527c7d0b98ad33cad9c2d68568e35c4a9171564c90dd97954c26c2a6dd8c9344324cb1a1254d6ab211b565713c41a6688d9ae62e61e654cb59a6dd8254b987238422416e2a8e1255d504a9736b4a90852f413ecbae2648688cd9733e5a51534dccd))
(k 8 14 0x325210c91a21a2de9522c63e42a57107d48426c2364bd972e6548518d9ae61bb1ec1ed9726c65cb98eb19e64a4210a2a4d1654c50cf0cf32472c66dbb3143259707d35434c648e71f24bca90b3ae62cecb8e32d45c8a52540c9754c692a05dccf25e7192a5ccb538434448434c851a439c1ecc911334c152ea96a34458cf96544849b94a1925c854c33ca904299e31a54b36376bbbaa7095a1a63c433cf911f7543e869937314cd0e31ce1521822a4856b4688a9aae16a1ad31c5ab2a1d5654c919b34c65419eca9526887894a2d632a684d89b319530ed6aa635ac699a0cdbaa14ed69521531e6cd9a635ac68b5384951570658655ad66ca9a8e4d82a490b2a6b4669bd1c26886b5471a135a6c4dbaa6b998a38a2a6d98cfb7218d3859b07d0c12e4a999b6b416a0a92555325eea9ad1f2305952b579))))
(br 155
(br 171
(k 8 14 0xef62426c734d52dc3443542dccf9a726c26ccd2fc3446549b34d530654bf30460c9b39c1a25cd5919d654528bf8b9b3a344cd0d50d13cc5b8e762c1ec5fd232a45fc54d8b2d40d160d7f19d5cc27c2fd531cec585f97348cc102dc6093e0ad6747b54c5ccc196730c304e718f2e65fcb38ca847b3e2fd9d48dbb2ec624cf871cc305c51f2dc68cc5b12186df85b93e052a4262971355cd60c3bc5f9cead8c58c307198b2e65b85b97ea985b9ce3cceb)
(br 169
(k 8 19 0x3140956ecd330c638c918b08f92a31652a426885599a1360b90bf284cd0d792a2e5ad2e2192285211a6ce834c90b3ab98655af1216759119d376b38908335cd254ce8d162c07b285dd35a5c4335bd2b204f9425c4cd294284b56d42541e4508bf0c75cd211a2628ac8ac8b92d5853546f414a3c5bd16a6a82fcf116aca8e12b434c7995b0f35cc3343343bcf362c62d676d426c5f8f307d07b1a6aca426645eb3a316bc8638f3614c105fb7a33a31431c6894a548b505c59d305590254a93cc2ed7706b11e2d4c73842546bdb5191314b38da9331a75cc664bf0ab38d9d19d56c5cc36a699a205291e2dc4ab6a5fb1609f9991a76fc6359f2fd8b0ccb16b983e98b674adb9a1c5664b19bd0f362c664c7b5a6357933511)
(k 6 12 0x2fd5f13ead9771ce19a2b6af9aa3cc2ec34eb9b3a15f6755b0a516e30a5a9f61b515b2e6ce99a8886289f03487915b6f4c51833ec34d9d3545ccc295f30c171332bfb6a266ceaee6086d51f0d3ae6ce8eb3cd59)))
(br 159
(k 8 17 0x33c3c4d11820c51a2c2ab233451cc4843b362b2b59791635fcc599630630630630658d9b565852e662cd30cd11b2f2336668cb31669846cb533662c658a56155305e4c154cbf0d130a17934cb70ad33c5e4e3069b0a39cfb0bca222dc6a97e0435e4cb16b1596746b4152e69ce27c5b8fa22e57c62d8325c6959b16b0b545ccb07d8d5316314c915f674714d699d695d916318331585073b065ac33a6b5c73166559b5e5a30548b546c888569961e22d41a26a8fae68d299b19b74c37ede8e7336bc98b6146ec698cb0f9334664d51ad332648608d56959d6e419e19a659e217916a708cb34c19a4f97e17e33454c3d86797e658b71a660a3ead811b66d7957d67)
(br 163
(br 143
(k 7 13 0x15b19a2d47881212b4c3336ad9a6056d9b376deb0a17b65467af22f2668d330412e1865b8af3843ecc7078b0a5e4cf0cc84ab0a709a50cdb4a5a8c289b63cd346c6145a8558cb99e34c5cccd2fe19e2a6acb0a789e61a61a2788b50d326c3c421559042ab20d2629821973363d97b2a65a87d83d982528e16142d5910d115a15a7d814a609f62b278b0a09b564708cd34d5b15f17b3ec27cab32616a31e6151319a4859b5fccb)
(br 173
(k 8 14 0xa51c250ba604338c614d119519a4a87098a1ce38cad5e4694305793ec34c27cfb2f26bc484c532c0cf3246995213e1a647982071b76609aa10e334cb0d54859d0cd0b743c30cb50b539c5e430d1b1aa648484af19d30acd9a61a639c618354ab9a6cd98a17a2c61bb3359f48c07b565211826485a8cd34c484668b55e4cb26c6b46549087d9522d4ad0cb1591f63843edbd285851dd1a5242ac96337a0f22223e8cca4204fa424d996e68d6985764c51951593042a4cc99233e43c6b4c93345ec71d9930ad28aca42ce8de9950b735a32c430cf94619666af637ac2af2dc84382e45299637a56b9a236354950e70a50c926c569aa46c658fa16a34a5185490e254fb04398239c908970ca9822b290a1e34c28cfb04aa364846a8cd0fb1de26cc13259d0cb0dcab26086f4ac9824859d2c6c2867595146484485593142b4608a519632a4a8cd5e4c7)
(k 7 11 0xda9961961ceddb3a33a7d86286099534ece8ce897b5e708978e13ec242ce8654c96bc6983049f35e182979f665b721af142cd8ce9d60af0d32859d32c03db2a73b363ac07b2bcc916a658cd31434c5b9f64d8658658e10d7996dc86b5af654366dc8fdb8ec7ae61726546e4e108514a659a21736e4a988d99b19b196336d6b7219a4a886718de8549c22e58508d952236648628c92d465854ceb3361a66598233632ccd26d79)))
(k 5 7 0x31cb3b5e1af18d59dbb67456d911cd0bf35e9085bb7663d8b06f5bb59d85)))))
(br 155
(br 121
(k 7 12 0x242bf9851211853059d0909a6182484bb9422d430430c648bb9a690852b1a1433046298e1b526cb52adbb0908b52dc3045b93e17360c3042d58554c12e8f8909debb956121304bb6ac1829086684389f09f47cc10b51823bd7709b25cc309f2ec5385e4ab30a304c766c186b98b994e54ceb)
(br 106
(k 8 17 0x61434c5f86989d30c62ab6908314bb0578bb60c6983d98aad84a8c530a52869c4fb4a728619120a5614d293a2e2254cd1e410f7357115b28426c508e3038db96741c655864d9d26cad9427345cc4d98ac1826d9d18a69a4212109099f69423db91f6c18449a6ce8448bf0c716e4da3e31434e1864f84d9a690854cab18687942c28508bb55cc1062a420af0d315e62a42ad8509430e31367d84da426099230a2fc639570c71ec54c254b734c73815b484c2942d39860c71826143d93616e2fc6390f56c30cfb27cf10d6b9a24223e3ed776d4242d4850b6a36a7d98236a9f8142a9a3e39a6942dc5f8c347c3eca160c2ac30cfb34d850e6b060c30af34d1f6145c59556cb5)
(k 8 15 0x3259d0e717354ceb15f08b39c61b3618e38c67c990c134c484ef01824f97f6d4fb0c7b6a7595b09b1c6344d4b3e5b82dceb0b713e6986559f1cd63cc70c15cc77aa617963c31e758719824fdb52e618a779cea185dcb51ad27e334613320b71ce18e619f62f438c428c517a5d98218e38c5f8a9b2a314352b89823525aab67485d8508bc8619ca3c94a1d2314bc96a0cdb06cf98d4fc1e41e59961418e26c6b1426a4675e509f3145a85aa7e09f1ca2ed9d19d17662aee10f3723c8a118a142998c70d32d58519b19b43c1e4c709b3365aaf2608c28738b71867297905299ae6830cc121e3a462afa2e2182cc9852846a4628d4af2614b556d11)))
(br 161
(br 185
(k 7 13 0xab82f485324254605b52d41ad5ec951b52f4314d13c42a66b47397a4842d422ed68e72a65e87183e99239c69a42da8d117b1a21ce34d21314c109f1de5fc34d1f18f33d9d06595e4bc45ca502d51b336c78c7b3e6786b51725e17a36a0f6bc9e2678579cebd831cef14a0fb3052f1ce90b26192196a98a98fb1424f91f09f39ceb)
(k 8 15 0x1d64db9a09534c62b522f671834cab0eb26cada8e12a7788d8e31ce4845398d0d11361a2539d619f344718688e30d11c65197ade817a4a9c625e29c9b18a5a81f46299e19e538eb06797a25e75af2bd8d30a71211772b6638e70cb33e38ca70e333c550e32ee2ee688718e719eada8e08f0bd1a67187194e67a36cd9e21971a23c434d2112138d7706d5215dc779824fc4855b0e50d6aeecf82d48914abd8ad97b3c42f4eb0c79d667cbd9711a26084bdb50ef33a32ed4aee25e5acbb8b59a6cf85ddb51776758f485a50d116a38c324788fa2423c49518a27e2bc609d227e3046294e3461de2eecf9216a4d30e30c145ca38a38ef39d7907919f30434d2119f3c59d61cfb0c717732c5dcd31d61f616e698bb9213043eceb6a433c33c558fb5dc12abb8c134c1a656c7b14a19e60b360b53ed2f38c192908b50eb25e78848577192608d30bfaee66c4fab64d8df82d4c90ab314eb0b533c608ef39d7d))
(br 159
(k 6 13 0xcb51cb52fecd85aad616a33630ecfb0a3acf10e72be3c45e45e43ed1f66c3a4255791f673451d1f61c17957c738e96147d8950fb47d9f15f0d31dc5f98a5a84f9113ad5b)
(br 163
(br 143
(k 8 15 0x4b9aa5cc5cc67cbd9f609b34ca13043050f08dabe1861836946949b354fb0c19732be6a81367d98257ce931c0a130c7b09f26cd31a5052b363d8c319b57ccb15f21e6796a1aa236678b99e60fb314c70af34c24216a8988766ccb3c58519b19b5fc0a73c59b6143cd830f35cceb0f109717b1a51a632cb51a5304fb0c11cd3c59b1bb43d855dc16a16e6a87352169d730658b74841aae68d49cd0c36e5850c29aad296aaf85e427c50b4ac2810e372748d566c1eda50c32dd852d43046aae6344fb034d852d4734d28695852d4d50c296a67434da53050f0cf0cf0a30c51ecc70af18e5ccd335433cd101ecaf614cb3c55b)
(k 8 17 0xda8324cb67416a304fb0d31f66287d99609b304e9614678ce8e68c7b0a0c13259d32ceb0b990f242c987890f196186528cf0b521e609216144bc6087d8629e2659bd078b1ec9853b0a75af25dc07d93eb98e73ac485852eebf80cb66c619a6c28305852f4cc89518130621ecc8659e217a355210cf90f6143552134dcd06aa420a12fe6a9921a6be875abe07b22233c354d32bc5e8c70be8d31e4648694d5284c106a91e26cb743c0a1192609aa73b3a24216a1a690abe0d33542be909966487583b91e0ee39ab999611e689e20b5444609ce628444614c118e2363044d96a2dcd31850b5305830d32be658cd9112f57905b9852d42d4d333209531cf10cf9462f67286197f18e67cb546c23c4f99633a30a28c65b4a324bc9827d838c66a1e0dcb32ce8f28ef304c91ad0c16a41b966d0f0af13638d871b957d852d43057d3a55b))
(k 3 3 0xe90e91876750f))))))))))))
(br 114
(br 170
(br 174
(br 102
(br 106
(br 145
(k 8 12 0x1771472663dc3125b84893acfafe5d411e598266598de6b85d4cb0cb0cb5257f17f2ea6b93727c31663d753122ae2926c5330d724455899827d9534a66d491e57f00c1524c36257f5ec9b6ec57cc586846855f2cc2ae11248b4ac483086f05f12648879275330910915ac12ad2aea3125ca8204e912ba97b061aeabb8c6861aee1bb1bc4f83386f5dc2748b224afafea4857c1fd775d4ca98d157157524cd9955fd372fc2d6d08655775245057514132a5d416626d411772fda155c66cbf8d29a10910916c58d5ac67c166d8aae674bfb2a2fe32d8f4cd73)
(k 8 14 0x4dc57c9d926156c79470c7a662fc1569981e50b28e26661a1e55c4cd6b173312a48af83cad6a0966d085b87195618669861a1e0c16845b96b2fc16e9b855cd31732ac12671a1ea08b597e077aae698b597e2ae2dca3a1e4dc5ed491bc0f25595716b2fc51c9da1e61966bb8489752ae17e27c70855842ad613ed085f96e3ca8215763c1165f96e5ad3b09d8d32cc2ccab51ccf13b0b743c19633cbd16e2bc4cc4e8b32fd6b0bba926993702cc8943c7189b51d5b))
(br 116
(k 7 13 0x33a469ad4c426cc1065ae634cbb89b9d6136ada1611213a1312ee8b93622e4f8c49062fc20ca70e31bd0f00865f8c2988309771994c49b91213e2dceb0448c24dcb31824697a17a1532ee46a623ac4cc890b0afa2dd37055d772242353134cc3)
(br 141
(k 8 13 0x5ccab09890233a46853912584c31232821975d5472625e82f42f4bf2245599e16e28e5e9823420ef4ec2354948c2a65e8c34c42cc408a494e2accf63430413e8595628211a9897a0cb112bb95b08d4c4234c130c5e4b9857cbf2c24649f09f2e65585f8b714e2ad7b0d3224cf0bd1a33162fecc8bbb42608850b759c4ec5ed47292ce85b90b0bf33d890ad97e0b35cccf0a4b12bfb769192217d18217e4085f82cd6124613e60b76182b391a6185ba1611a0bf5ecb0b2a166bb85389f5f45f45f9825d4cf0cf0cf51c2e6a0a462ce9d848a6216748cc12f557)
(br 101
(k 8 16 0xb9941133262468b3ab60bf4c42446c4b9a829185fd2351cbd02e94e2dc48cb312309f0a75dd47674e105ba8248d0b0bf17717b51c8d30c32e7089997a0bf48c2665fab61668998606197e91acec48234bd12308d2f49f304029d332822ac852ee709471232828582e63493a30444986d68a38314791993849d1723057d0558ca2242ee879061821062adbb09b5cd230ada8e698448449025f97aba830c68aee1c2758708be9860912fcbd48c17e4685f97a9885f4ca96e2325cc234e1156428c305f90a10a8c8428bf224bd0ab30417e7583848317a312376d891a13e274bf1672e655a463621b16748d4c58d4cc57c112ad8cb9d6878599a616655a8eb588788785585c9772dd4116b51cb305b98651ceb0ab30561)
(k 8 17 0x1562e99e23491046922618438c33ac48c8c97a17e30c20c559192f5330618832f430c9f09f13730c1bb27caf9865991a29248c11e4f97e6784d8634bbb425e42164f8bfa46cc9222825c8468caa1632abb8b99a11955acc78bcaee4286b8b907d10a234b314e34263c9b2f5b11732f618b744d0aee342214216d08ba2ee5cd951772e663cbd97ad899967427c5eafa2321772fabfa462fcc10c79665cc5acada322b65ac9d97e11a30cc159c17e989892ee56c5cccf09f304464e108f09f1366244e9ae27656c3acad93a5f8bea6e91b3e05cc8112ad8999182be8b98bf2f5752dd57051d1930c1734ccc326e1865591a28235c504bf28e08d1862f5a114713b1e4cf1c2598ca8598559371744f85597a156709222fc5c9d609f30cc12dd61)))))
(br 116
(br 97
(k 7 17 0xd68b99610912fd9509716e6080a22c25cda124451c89654b50eb04dc9731431426e2fcc515e4cc69137264b30e4a92224b51d6ca8bd93706f2d4c10d096117e0b742cc52cc524a392e08896a598976142d4eb059926609220b50b554dbf1a159c22cb3ad63045dca996b1825ba62468a98bbace16622d6b16b13709b3ec2bcbf1a5bd1a12d4bd08109b8fb17e4097a2dcb9)
(k 8 15 0x1d60a49d64dd0b6549884c49b2fc17456c8d05245d3ac288888629d6469220ca939154cb17e4b82a62a64da22196bb97f2d6468a98ba9896a0ba0ba5ad3118956cb9026d332fc234988912d4c10a0823c871366646bb1e8b97705a96e12e3625a996a9863c4b95b45cbb96b28e22e43c9896135dbd06593143c5f9720659724b89897e628c12f42244b8bf09b2dc2aebb8b58d0aeed89852e213a12e26cb70892fc57b2a3485ac9f10f1ec1e4b713317b21ea38b72d64685d10f08751c4988798517e9d86f44d93a254b71a4b30498953ec3c8b509316e1265e8a997b51c970b593b126624a3b625c4d0ab65c86b83789312e5f85dcad9a635c9f08d14917e4e89f32c68c4b84bb4209525d772dc51cad89d2bc4ccb9244d5))
(br 123
(br 153
(k 7 13 0x2dc59a7230c5e8b085e88d30c174468bd2dc11a618bd5acc106544d93a5f8af17a2fe5acb50bf1a223c5cc9b2dc17f6ecc78b73125842fd6b6542ceba97f0ab16e2bd8f0bf2c2b5b7a608498b71750af214bf85bb462ea5fc9b312919726a85acb30bd304cb)
(br 90
(k 7 13 0x19e234c107d16e0608fa6793123433c9f1561b1312a49868d86b8ca94708f0f6598caa763e81ecb314935c9d9c21369887094e8880c3445775242fa618be99ea3833c7d2dc5d4889534c4cb1110b59821826584d88944434260ac23e97a3622d6d0961111182222112a4b621475257f1475ac3056165419e2463d89735ce11a12e4d5)
(k 8 13 0x599c23541eca085b91b0d532c4ed6b5dc2543548d1c92758565416e444c34c4384bd1111115ec09f23432ac693a4486349d384d517f0b726c5389193a16e16e186bd91a2f64e92e33c38433cbd91a2f65b966688ba87d17b384bd0b70bd32c0b730a4b8c494148d7b354b916c0f20ab15e2dc41275950ab1123e85b829cb7274634b338413b2dc658a708d91a32c4e9864b8618e12cc2bccf34425c8c8b70cb0d748c678b31a41aa708cfa72448272bb91248c678fa5e826c5592312e35e3e9413544ec5985ccd548c9896e16e2f6504d531a8d851c2252335425c23c4489b48d3916e2ccbd08116e0a09475dc97354cb2e47f)))
(br 137
(br 156
(k 7 11 0xb582acbd1cebeac22fa17abb9362ee71b7a17d2ac5f4e7060afa6186a9530bf156bb85a8bf157304e715b111614c36fc182be8b533c3545a9c6ca84097d06939c174d51a112663c2256b2fa1ce598eb2f4b909705fc8f25c5ac9f1d6c28bb98f2cc5fc4fae60c561459d6133ce1)
(k 8 15 0x17e17a2d51b0bd04489b684b50df97a5f8e3444444ce8b531e5acc105a8c155c30ccb07197e6a88d8ad85aaee2eeb3a221115dc245895f4cf0be8adb7e8881666aaee16a3057d55ce708d8cf0b515688838d1b2ee6a9220b5624e157d4906158f2cc55cb397d0739aac788bac2608186b09822ac2b62ccd52fd6b02e6988c130a618879c23556b09f22e30d7d0e113e3558f32d3305dcb304f9820c15d58515358427c73aeec79aa9b87182ad7f4cc33c30cb50de9665ead60fa2e42f4e119b5dc5fca9ac204899f2666085e96661834c559663ace15ac66c14e87ad6679961d65ac38d5b55c3ac67d5b0d315b2ee16a4d98630468c4d97732dbf0bd15671a220c49225e85389f09f2d4122608c296a16adeafa2ae27c8b30c654654489c667a3617f61446da308b5ac34c22cc319530e5990f10f2bd5b0b51ce16b30c65a1ebb8ad9c6136584738fb09b2ac122558af38cc105589138ccf35547))
(br 95
(br 152
(k 7 13 0x18b5acca8bf97b5c430d770cf1865d4b585ec186b3ad62d6bbb622d6bf8abb3a08116e38aea5e9961732ce5fc54d7b6b42f57546c1532351b17755c2dd6b30418616e6591a1b12f46145dd8d0b996f0e35dcbd685bb54c08754c8d30511)
(br 92
(k 7 11 0x1aa0d22fa9c8d548c12e2be919aa246479261aa07f3544888548c75956123354e7024cd5091266558be93e2e9822fa1892745d17335a4289b9aa09ca2e2e9372764b8349d626626e488a709a6096e11b24c4e56b023cc320446c9325c584ab9752724dc9d95b2dc4e4274b70619411fc2743fa66658ba939354354308d2a72428505b110a2826a9229185b8853acbd)
(br 72
(br 179
(k 7 14 0x2b6918c68bd4ec2cc2f49d99eb086185a9232dc30c9d1562465044cd612f4cb0ada4630a12691a768d8678b51860972346196e2ee235494442ac5244699e608a48276cea225acc498d5dc25c67b0a2764ccc10cc9a133a2766ec9bb1a2c8624af96b2ac5a8af1bc2c64dcab2142dda317f2d6bb8c48cca762d6d09412924ea463664446ed2302adbf31a9193a684685370ab246246a48bb844a764e94126ec58c488d2bc13a55c2756b48d33654d5)
(k 8 17 0x54d332ee1869b93b2fe23c1744681824da4662c9d96eab82f4dfa462c2be8918bd1571572f5412925b99628248c1b148cbd32c9d8c15ac2de918b98caac2292bb8bbb125b8bbafe091b16d097710f0932dd3318b2b69dad66a8af8b5b1617b62cb706784ec3896a6a8459562e86fcd512e4685e4c48ba234c10619d656c6fcd51124ea9288888854c9d91133c54ceb24656c0b54453b5dc5859d3120bca229d9822c24ccd52dc584cb05b9aa15f48d33222bf857ccf15f2f69d8b98afa769195b46dad))
(k 8 12 0x73855ce734411a5b82e8ab91a7398223627212e4096e444449860b704f8f25986947948c9d0d69672748918213b07925cb711223691899982342ab842ad6469aa0739821825586096e2e862cb8860afaab8d08c14e455c60a2246855c2253332c5051b16b09b12e55c814e4bd1330b309b4ccc117a6a88d8d09aa0bd1fd390791794e55713b4449d05d23632c8881fc4dd0f26612a26d5715e469aa0eb6c48d85ba72628444eb266272d784f96713b26d573042fe5acab8a4a223c989062b3e9c8699572249d65469))))
(br 179
(br 67
(br 94
(k 7 12 0x1190c10b54448d96611230446cb338c659222c232e60830cb319e32c8923219e304e318510f196449191a5bd1391a62dc6f425d391221a6449aa0fe1231fd391224cccb2e435435448ac24449c8cb38455c3056b23644531)
(k 8 14 0xd11a642c32c2c26592223c988a71890cb504b90b7a166896e1572721a22cd1134c14e468c2898ae63449d133224345611332e4cb384444c11390b332c608a710f2bc2eeca8448d14ec08d245490894c4cb01f4a74ed6114930423d392d42225244694e23c4ec46846a824e45049134448c5a9825b99e1ad0cb5f443c990cb6547d05f4bba924ec98a225a8614b71121962325bab616e2e6344cb2369189d89daee4e5111754c49d182087a225a91b0b532c444d1048897344b7157166244558a496a6091a61830443cb310f2be4b9722d46848d13a38208ba82d08d0ad66646c42ada163dbd1f412e6885acb326423e4b91221e504cf1333059504497233c658688b92d42ac5a91a274910658b925c2d4cf0cf2242d4b3384d5))
(br 60
(br 106
(k 7 12 0x24c5dcc299d704b91851721b165c5dce30e36845dd6118f67465c71b323eb7a1720e312ad08b919d58413ae8b0a5b9221375dc5b844aea2ea33d610c79774e44e5611614dda10cf09d2cc5d8b76644e45858f09cb1ed0b0a7089186c53b2c2c58b0b4216e16633da10b319eaba822e65fc44577524362bf86b8ef5ac2cd614cd95)
(k 8 12 0x5d4b09110244cb48c32d310913042d46146b4c11bcb09ae17342cb098a5b85b8b50990b532c4647185aac25b8fa1961122eea4a2213b2d5612442ae3e8bb88d2ae58491304cf1611416b4b90af8b7175504cb0a096eb08bb847b0a2c267a7213b13933c699612d465a22708314b316132a5b8b90d0a225a85b82c247a225a8464b72c2674b90b30d2608244d6982584991f41a430a9188132c8d89c93232ab088c93933a614b096e32a8893a29216a584cb11b674314478b54e41c4684bbac24e4b705aad62dc464c2a464c89b8bd9575242dcb0a666084c8d097d52511234c3))
(k 8 14 0x2d523384234488989861868b846a462ae0cf234b524c4c9822fa42c91a3613129c344af16608f1391eca709db5a598378e12c2264d72d414e3d8c33051108885aafa24634c678ba48848825cc319e444b50c11416157b0b9aae46c88a46ca85a8469829885045d2e46b5390d122215b55d190bbae69c98509c94133c59ac27096e0970d748c4e96e2bc17b2449196e1232dccf0ef048a465b87199e558998912f6578c796619e1666b9122661335cd23305950ef0fb1a212ec297718556cb70ab33c3bc6b8972b633caf0b58ab16e585332ae599c21a17042464b9c202d9f65b8bb1a631e5986992612e31e7788f2ac5d2e4d5)))
(k 8 15 0x4085a8cf07199e2dcc117439c3f82dd472825a9330d11c62250f3541c43093909b1c66089c9125e82e8658cf2d43ac99099071304bd5f41124e83ad3932e21e4497a0991365e8890bd2664e996196156759820ba688d2de8618409962fa5b838c93089126878718ba0970c238c498fa5b825c7f2ae1c6614174499128797a6a855ccb0b721e5f45e9869189985f4e71745a9825c85988f16e35a5f4cb0b516e6883e89d35432c891330b98ba5b939173354b902accb2244e5612f4e103129196e1b11821c8305b12c2684b72461c635c44b1234a879aa2722c26a98618227234afa5c83c86c4ccafa7d45cda155c5f4a3a222fa1615f47f1234cc5f4b505d1616b4eb4e43bc43cb919e1f635c25cd10d0a4656c67ae65b8af0b70fe4ccab96616e68561354e125446c5dc5c9960e716e2e9ad304196b98891825a85b8cb112266608678c11967197a11b1824445d25531)))))))
(br 102
(br 198
(br 106
(k 8 15 0x2c65cc63c59c618bf9575cd5f1734bc31e8c8bf5ad3328215630c2250f17311226cf1046a1657c9d84ccf126e1e29d9862ac2be8c8ab5ac698b58e10611a65ca8259b262760b31962fc34cb918438c9150417e27d490bf136529410a52fe9b89b8464cba92bd9732d61125ad3b2825998617e50d175dc1ae3e85f9de1de6182fc8914a3c549046cbf524910b30ab45d4309501aca51262dc1ad6b2fc2fcd71c648a8267817e9d8234b3059b622ce9d97e6191204f91a658bf83f86d2cc4e88b2fc32c5fc9b0bf8de5d85e93a6b8e4852b62348274bf0cb18916624c4f97e13a2ccd7224614cc26c13e449860c35fc1865edb155cbf4dc08d2fc9f12a275410af09314a25433c77973234b31122824785ccaf1412745288932ce1173013e5bae63299622435c658b71a62ac9b1570890b3b125cc65c49ad6312aba664e81fc3588b2753b1a55042ae34abfa922e6a0ac60c315622d7f4dcbf24523)
(br 116
(k 8 15 0x1025f8275ad065ad62d632cbf18b26c8d0b59ae0c265821c4988d17b1964e8a993e3084989d20454ccc8235532d6309125f97a2821125e94a98862cbf09d2e66585f8bf91a4d820c5fad60bf274cb835dbb32e5cc811971062fc55c2fd6b234615042fd3705b9061261411849d2fc1063d95326c224136598bf17b2745ccb71848d4ccbd48c584bc8c988d0b75cc26c35c4f97a918428b991a27ceb0812e63c4a5504978789930cb2347582deb996e91848c9b12332c26cb315e11a5397a99a1614a65c14a59ae634c0b9b9a9894a4485cc4493e4685dc7591a14a44a6e065ae60fe5bcb30b993e3bc9b11e26e4491a918196b99633365ec294b9aa65ad310cb5dc7583489311213724410e358b326e4689b9024f8998369021122e65fc6d2349b09111e2044487f295232fcc3)
(br 141
(k 8 12 0xcb8bf4ec465412ea1732ea918504bf19627c10a5f9221972fc7191e1672d65f8b185fa5e3dd732dd3145c2f42dea08bd34c2e6a0956294bb84fa46858408255190a534414a98848a465f85f9121a8244274bf087234b309b20411a598f61891025f8d10d12cc4da4613124627423e98b3a468bd22449141584c305f93e17e528598b59232342ccd317e0ca97e5390a448ab0a512a0b32945390a2d630c8902e85f8b314e4294a17e29c599122d82cc8917a2946d3c42cc48c8f0bf17a5b8a508c8ab17e53862ccba76b59171742fc4eca09a62acd0ac228245c27c2245f87253834ca706f0a52f25397e14e38d176240d65845f8e30ab194a723485244cf)
(br 151
(k 7 15 0x32cc319e02e85b8a5214cf0cf16e708b95cc598770539664c4cb05284799e8b85299642ce32ac29c1861c2b9b425985b9d6b085cc4494e2d642cb71732cc1666191e0ab2f4679c60c30832957332e1d6b088932d0f0112b590a539410458ab23c11298996618ba8c585ead659427c558ac827c5b156b597a0b62eca52145ac674a089f0915958b2dd3115332c62d7745cbf)
(br 101
(k 8 16 0x312a0831298a2e48cbd18929248c8b85cd174c4b717314a8582cec4a926188b8af97d282625230bf30c2ce91a169985f54902e9c22623acbd0eb5f41f41c2418ab03f93a5f9972a42745790a9185b89197a2466190217e0d2214ab10252a82059d0b0a563ca9b261c69895620c8c8a08529865f870827c5d17e156be952136528b989b0d09525f97a35a29427c54cbf2f48948d335d462ccb8cba1614a708c312314a376b9852852a46cbb121a330c70848cbf2f43445f94aba85e862db11c24485dae63125d4c34c42e6708c302197e2acb997a2622acb30d132e166b9b2610a2ac6c4bf2947584f81a2ce88559c65cdbb12376a991a05eae6b399720c21c5b82756730cbf1530bf59cab0ef2160ca0cacb9192f58f48d335ac2d6618858b5a822be43ca09862be1a157c57d0b4ccab2cd6100b334c9f16e708ab5dd43)
(k 8 15 0x619172d65944ccbd1771912d6292bbb6a17eb38e896567c26c8108b9365ad310a086cd4142c5056b2ced89775cc5d0b593326e2d65ddb56ec282594bb97e9888592311f5acb39775cc2fd9118b16559c8f93716b5cd9f21448c598b393b2f65f89189dace6889b2e6c485e82fd335f4136918eb5ccc582e97d0bf4cd6b048c9b1d65faf60a91d65f8619e226c5dcd1295750d0abe3ac2cd0b033c5164c0a25c8bf3ac5ac59b7a2d662c3dd7319ed0a822ce30c5ac594d733c33cbf17f3ad3b1331861562f6468c32be75a6eb085dcd302543e88d2cd1911929ccf04894e23c679d645d43))))))
(br 186
(br 190
(k 8 14 0x18228eb584aa820b7504a183d85b99e62850ccf3051717a1961234cc4cceb2dc67a1608f16e1962fc9d0b3196528f228e2dc97937204204e91826185b85ecbd0aba824cd2319e408408216a0847986348619027894a0812dcb903512a30cc10f11024eb12091aae2468b97b04e9962fc8595b4cc5cceb2dc0d247829d7317e5b88d8348bf2dd4116b1d66099e04797ea08a08bf45c4cd0b29414a6089184e9192ccb985f94a5b8810ab0b22322ac6917e204cb30c17e26ca503297e678cb1d60d8ae62fc2fcbba826585055746c32c9b48c48cc12f4a91410eb50c29ca1ae612a30c50461ae6598598504eb43c2a42a59748c5ccab0794640a72ac7703c8b28c94a6585485b8eb14133db1584e1)
(br 214
(br 153
(k 8 12 0x8b8f621c49816e4e9c24f8c30584cb10a5985996e10a989560e319617a6195660863cc115f2cc56cb70b32acd50bd16e0f21191e4d52cc2cc619120bd09b2dc619960ab32d8f4c41365e8cb0d52ac5b86597b30cc143c32c6a83a465ab63045baa64bc3acb092f1d215956cd530cbf17b0bd3bc1e4d71b126c23c3c97e1aa1366181e4d52cc26cbd05998609d624d50812dcbf3a42dc16e28ebf9aa624c59661aac79820792745e8329521525f84e84197a17a1065b9522bc16e4e97e2183125f93e1aa27c2fcb75cc2cc5f86093ecb90a17e1026185e93e0c20ba3c96e17e6a93603296e27d7309b65c26d1909d2fcab32d23)
(k 8 15 0xe907925e67829c5d304282408919d21566092f2f427c26cab0ab45cd514315b4dc4c4a70658b748c7085b99ea08d10cf5e4156a186f4cf1a34c4bba5e1861022fcbd3a430c2f53132c4dce104f8549c230c30d4732c196b98bf2dd23091a8e2548b9aad88fe2860e33c419ea195648c5fa2e156bc8c3048ccbb62619794dc1312ad170ab30c3765ccc348d470b714730c709a21174c4a38988599562fcb70b733c2dc2dcbf48d415ec17e61865a462ac8581a5412f226e6196e1432dc18691996708558a097e5e432cc32f4eb0b728217a28e8b9d21472dc204a098638428e28e4d98628e5383043e95b51c29c8945cbd0bd1c228e61a6265865833d6350470a5e0cb22e32ead88baf661d473550f))
(br 230
(k 8 15 0xa723c2fc3c9193125b83c81e53342ccb0f115632c9193713345c246458c30b993e5399e608224c305f9772d661861a46d286954142c19685861912c49d225e10f224cb384a50bf0c210f1312fc699962a63325f9d24481d67488b9a6069a8e879962fc890a53c5891332e4246136878fa13748c890ab624c11d10a56243c5711710919862499922448cb9182d280cca8e44a1e2accb0cb2dcb09c20619566589197e18632c32d231732dc32e9196b2fd570919967582fccb0b748d330cb0ab48cc12a4bd0a39370b9505b12c22824ddb90a509b22460b120cf5ac1e45dcf1332528b5ab617e50455a460a52245dd412b611291917177246b5b623f85dd8928e504c785f85ca82918378f11a648c5fa2e2ee5045f9235ad571470b89966187084a9721e54143c5c45ac1e5712cc2ac8c982156305890c11890c12ad8f6bc43c624bf56c2bed18166d189d624bf0ab18b2fd530ab63d234ccd5)
(br 222
(br 106
(k 7 12 0x2b251c232b8a2e2f6b58a98c38c3ae23a2bd8cd97b63d476c4464b0856c9189b2145285991231e2aed0971465b10cbab21195c44dd536c4bf4cc1262acb911221e3c8d28a3a1e608a98c34dc6c42ae60936918a98ef15330c8b899aae8c887971232788fa02e4b31848513a29414a8c9c23c41bc4d8d71a146451c3f8d0a66186ab90f2cc1c6136dc8825285f8b31190ee26ca521448c26c4f8b3464b91e541)
(k 8 13 0x15328215626629d591126592f0999532dca192f04d8bf48d4145c2fc4bc3094e22eab97906916e2154133c20438c16e4d90274855a368582b65f96e11e464689822ae2fd1b08921e136558bf32c0bf48c7904d8bf1fcf111274986528c78558a91b148d410ab0c11f5591d15e4246408f10d32e420c43c393043c46097969432c918c12a49b054d0f2d6342a3b620a3a1ed8b2e4485645b86189f5aca992f4cc10a30848ccb2362dca91021233a4204f1695411172a6bc97e2821363c45f8d30c11314bcab45c0cb2fc55a2e5489b92f196859c60d32a4608bf584bd))
(br 106
(k 8 13 0x2e69188915b43c69a2e10f1a6294890d31563688792a6182fc9507929451c918daa48dd9530b3ad62feaf8c5aa609f32c77b1e918438c78e1232598c7a46d08a996b16e31691844a1eada661860791126199748c48d8f4dc25444848d4745c224e10878cb9a6a38bf5ac6bc6e57b34635ec78e10bf2ac68d592e2585330cd8c795748cd7a665dd191843421c6bb9232240af4cd193046c4a490f1574cc2dd371491234cd191e42e443d990919823847b17a558525193c47d)
(k 8 17 0xa999625e25e709161c21961315accf1e44494e16e54c43d472864bc4bd7745c2aeb582dd472868b82d90f22e2325b9c22ae32ca98c14cc33c2ace14bc61010e65956709a20f116b16b694bf3a44783d88f2cc1313c4791025b8ab8c20792fc4cd1921e2accb047996688788ab17e9782fce94dc1e43098261864ccb1d21d29193742ca506984586f14e42869912a3869a8616b1962dc21d5325e5f81bc97912878408b92ac2acc14cc4c46989986f1064495212314e14e2ac69a2e1126189b97efc8698b70bf32cdc8c12e2548978658b598627c9797e20c32ca917317e2864d95699834ccb384b08c20a72ac106609361967888911738c305611f4bd))))))
(br 210
(br 214
(k 8 14 0x48c8da8e2e646c6a82dccf1d6a0ac2030d9764c5b9d21aab0a6e2261d6a09734bc5e4538d550c5fca396f2e65dc8d8b991b30419e4283c45597a608b750c50c2f50b0911d6619d228e2868b89da1e6ab0e1226ccc78a0b42057a76bfa4625e98845ce918232c4dcd5061a7697a1eb189185fa76186a382fccb9862fe9d8cba82246c49d22be16e9b8d11a32829d9795842dc91833ca716e16661a7609f56c8f85999614e678679c6a385fa628d8504cf16e2b61c629ccf45d435ec42caf9470b98792dca39d62fe0f12243cb266249185b92356cd51232e611ec3821457c6f684d998f05b93a17a4da46bf875ac21aa2dc0f2598b742c35c4d8bd48d933a445d431730ab64c2aceb4bd33)
(br 230
(br 106
(k 8 14 0x18f594292bf96b16b594910a0b1e2825256515b5c56f18922e5ad8705249130cb5848923505c30a0b2a23e68d8722e0a1b1ec39415ad9f17f26e51c30c2e5475ac2c248a8287848c8b1892e266547079123245411891a331e624c5a82304505231bc584a49991a31d367ca4b120c99772b626d4744c6092f5c46ec6ed495ccc30a399638c33c4fa862fd1755c63c2249b3461732d6d08b588589b64d712cc5c55b1570b5aae5fd892de9181e59358533)
(k 8 15 0x5c49781e57123408d5c4c35944bce118f2ca061d2f07933d7123c156a39960598eb384cb63c1e4758cf1225b91a17774461d7112f63cbd58411330c890d22947084cc890e1055c4930c8d51c2242c2224b32ee3ad472f430d2314a6581248d17a8d82d645cb99612349109111a348249315941a4488b92f45296ec482ac4489116524645c1e41e56529ca5117234cf0910b355c6845b96b15748c9b91a25e176ab937294c30bca863ac45c5e461a76ab81f53b09b1bc50cab2442ad2f1234dcbd304246b997710b11748c8d08916b2442dc498bb9890c1112b8a46123525731335ac8d30c63ccc84c4b745c5045b8bf48c16b2e24483c88926cb99e22365f85f88f11226d2330ca50348bf2943048d112182665232f4e9))
(br 206
(br 106
(k 7 12 0x1b11b151c5dcbf8bbade5ac22448b0e2c226e51da32d6bd84ecaf96b5eca38b7a9201a94a3c8895c5b130c2ccad9b14cc28ed8a2e1575c4bf9731a35dc2ee918d8a8ebd8a395961c0b348c55b2e5cc5c5192c22e2a3ad6182332a3a2e1712b2599234cc7d)
(k 8 16 0xc3a5e708408d8ac2619170b09432056b18215604cd731dc448d1133584e132c5ac2448533c748c10998922e63c8911bd58468850d17304b702ae5ec8f1251b05850f156a38b0a666583625f899ae62496e2f62d6878ab12355c56537157524c117b17165c5acd897e2b2b99611b15dce930c8d0cb16e1960bf5ac708b5a16538d88d8a169984cc79136362658bf45c17e5b9a2428998565971772fcb897330c8b96b061ae2d89d218606d50d17304a50b71b116124460899b0e45821e4688317e448b916b304a701248951c0b34edb13043056108f4bc4cc4888932c102789370d8a465f9d2618a19333628b82252f143089665651991e22e57109baca33eb89822865ac4bd3356424460860a324dd611f4bd))
(k 8 15 0xb59122ae408ca8654a0a365296b3c433e4dd7f17b2fea392f02ad43236bda2e2f60b33c48917eb5830d7f147376b5a1e34217b51d991975ac51d1755c56cbd97f2de5ad3302cc1dc4d94a3ca864bc2ca33ec59711bb5ec7955c17b32e3c97eb5a826a8cc8d516b2942ee1932d652b92355915041e57905984ccbf274d509193661830cbf1c613638c9184cd172fc790bf164a50bf18640861865cc342c896543322eebc9e25e9d219e061cbfa665ec5dcb8a82598b599e6a881055c99b2ad197b0ab1f45c54123461c62d412d6b28f2b085e4c322e3444bcbb9652c2c38bcad62ca5ac5ad611a21652f452af2bd8234c314a2d661cbd1655e4eb0b1a5e5e42c65e597376b586aac28782ca4f99e2f228e8b8d129443c8b96b2f414a8c8a491a16f2350f1234dcc31a12e25acd555cc1))))
(br 216
(br 190
(br 112
(k 6 8 0xa18a089b9d6b0851d4318659cb096614e2c2a086297750c10634cb3aae316a1966b98918a51574cc55cbbae618b5acb9a8204789f24452a32a18998a19332cc55d47584cb)
(br 103
(k 7 12 0x8c91e48823c59a8e28e5393b1742446f57b58409129c6bac214e5f85fb122e611ab098951c594b08dea32a19412dc1bc719730bf11b29cab8e34ec11b29d3b2aebb8234538d74ec5eac22ca5ec55c2f5195e455855ac6a19822c23c4504bf1655cd2f)
(k 8 16 0x46c749575042ceaba6611a2fc1bc2c64d8cb234489820c126c658bf2943a460aee0b3996ab91b1d291830589099ab6b9810e65ae6918305332b65f85ec9994148c4ccc1133282529365ba2e2ce09b305732ee3acad862455c5e9828c92f17b2ae4d84cc8d14a23cbf05dd7317b2e65f91a749661673a43a4ab9732f6a38b9a5e2ae2aeada7625e6e44d860aae99b7604d982ab860a363a5790b7123282748cb10f30497ac60ab1f4488b985cd5730e266bd9662ae2ce9990e58c8d102b086ecc108d58417e469d29b98602dc8d8ba30dbb55c32ce3038c8d5049b9d223e4cc14a99859a5e658e95cc2363aca91022f432c326b98879865b85b85b8c34dc979d64689b85ed372dd775850b)))
(br 214
(br 189
(k 7 12 0x9b0bf4ec2cd4709b16656cb08559610b326c57b269984dd611612fc585731610d530ca3b7a4c4b702cd2328ebf982166266b099602dcbf625312ee17a918538b996e27d0b032646966624ada666a8a397305989b5cd23091afecb8089624b348cbf08d584c33a44ec504504b348c2fc6f5412dc47c5fc6f0489665ea8e17354c2fc67ac698a3622e08f0ab17a539821732acb733d43)
(br 153
(k 7 12 0x6cce9074a16d09475fc5c42e6429a36852f2862a631667d7328656c5cd5f0b724621697ace2be0d543cafae242d61161161684585b315f2e29194731ebfb261bd3a43a55b5e421cbc8c305ba1634297864ccb51c64d8f2cc30ceb1a156c2e2bfa4650d6f)
(k 8 15 0x978d52fc2625f96e0cf4bca18429774c4ab0276b3b4257d891a15cc29c4eda15dcbf85cccf1733165f95f2fe5b8a093163c9111b057a763457f2e6918979771a1584bc9730c326e48c98afe8782f51b286143304cf0ada8e6a8538ab4bc3042dd771311660de2e63465f96e6782dcbf06f2acb29473051b13b26e51c8b90b3a44c44285fb461bb29cc58ef17ebb85f9772cd2f0ada8e6a92216e16642d2f2fe2766085dcc33550f0b996e2866085cd0b3a4eb61c1ae2fcb70e92364bcb319325e7582cc61ac225e3168d99ed088da463764bcb987586197364d6111346c46c46ccf1d6bc8598eb246bfa8e16e16eb0a6e0a39775e45999e09133c75b1e232384b750d6f)))
(br 206
(br 195
(k 8 14 0x14a51cb58c784dca50a526d0b2ee1e223cd09472d6619d210b3a561286052a162e668cc33a41d2758cf58442d774bc15617eb591710f3852f059956a1897a164285ac5d1612f4528618bd51c2eeb58bb99551cb326e13b28667b1e608214cf2c225e758b58b5ae656cb390e2e659cb08cc9615adbb1bb2c221d650bf17329d77075a8659c584d763c4bc5ec2456b234b28254bfb2a21eb296130c5e8e12cc9b83a5732c24dd0b2dc2dc2dd3b0ad90e156dd8b351c245a131e2e65846651f2eeb593703c9d26bcc98b5ab61a15ad614ccd5)
(br 153
(k 7 12 0x2ce1d21d25989b0469612ccbd18642d71091b46bf8b592331e30c57c2ad8f42c97ae62e60b34645f9170b748c5844d8b330c85ae21715cc2fdb95ad571933162be5acb326e2d65c4b9a1628e67c2359163c59cb89531662e6c7861a16ca8d18c9ae2b0ade0dc9862f45ccb73a421665db95ac66d4316b5857b)
(k 8 16 0x2fe226b88644b30c8966b599b68c655731776ec186a98644c5b762fd6b4c45ad8f0a3a1e2fd2f0bf97730c6aa921563443bca3ad6a190b0bb9953a4a19614dc2ca8b8678c32c263c4c4cb18f50c54c9198f3a430cd50b2977524a396b286dd8b623248c57c2ca57d1b48c59d3b11b5dc6ed6b2c261846ccf1772766194e11a384d12cc30c3a52316e9b832e61a6e5848d96b42d7b1bb0bf04299e53a762f68f82fca75dc47c33ca721c5ecbb9472cc85810e608a39c219e9782fccf2e65b833d1b2e68594e3559512f10b2dc3845b94a688ca9912e25cc5dc246a49732f6dd8b6074afe11a48d951955ecb2827c893545fcbd1771d22eebd94a2dba22fe17ebb9b325e57c57d6b17748c2fe91846b2a2942ee919aa21e5e8655bb5cc6ed1951cb317f42c2feb285bae213657cb0af69b9860872f6a38a3b762f650c988a199ec790b45d57)))
(br 222
(br 106
(k 7 12 0x22cb31610792fc2cc2fca55c45ac8917f26cc31570b30d3224cbad622ebd856d7b1bb5bc2f6caaee3462cd611192c2b8986a38ca8b72e232291a6e08d1667485acf1046b223685592314a1ae17e52b3e30e77b1618734633e3bd8b2ce46b423c8d09232e541026dcd232c98c9aae1935fc2465f9975bcad97117f5ed9516f2e22ce2fd57085ae263d7f68465c21c654b32fd6b137097b422fea385fad65ecb358533)
(br 116
(k 6 14 0x4d8a50102c894a5c48d08d94acaa161122ee0bf246bd891a92ca8654bf5ac5fcb3b4234251cb5b322eeb08e6ae24682fc26d231e41bc4d85faee7894a618bd8bb8bf5e4b089191a5c4bd)
(br 96
(k 7 12 0x16e1472f57917916eaba2e2ae0c5ade5387590f61c870bd94e14a8d88c97a2f6b28b2ac217eb584ecbf55d790abad621ebc96158ccf0af3421575e49b94a15714a689615c42ae4cc184ab8308de5996323414aaba6eca8b191b1635ac4dd571a46845e56b0ab584b29712f4c3)
(k 8 17 0x8d8b396e5c40b70f654897912b885395716ed097a2ce0812dd7159423226c5fc2951f0a559c9b8759361f93115b51d570bf2042ac67851d4125e654bf85fad6594b723c38459ca399eb08344348791722a445c8d1025ba8621608d34c528a917e5b829cd32322fccf0bd8ca8b897955cb295267897a162ee5ec5ed712f45b0bd14a36a362e85996517a11a758548c58a716e2cc559c2594382224e12942950b05ac1f58b2a421e8b912cc9652e2286bc848d713429997a2e9961d62322f6644c597eab8464bb90b55d7f0a53444c4689435ac2ae9195b2ca28e0ab50cb5b2a156b29c20e12aca5040b325c48b8a1af22f29997a266859961c22ca42cb710b102678204b72f5610b78b597ecc9650eb1772945990b65433d714bc85))))
(br 196
(k 8 15 0xdcae6396b5874ae210b5c5a31a115b5ac6ed7716b2ee60863cc12eea18dd8afa3e5dc51da346c4c4d08b8b46182bba5e08d30c2ccd514a11227d0b3a5870ad8ddaee2a6b598f0a531ebcb0ecf843c75ae667cad875ae25ad990bd16e1661823a48b97a42c25e2e99e4483a4892942825282cd1316b67c893542345e88994a0b32fc5cc33cbf68c2fd774bc5cc2d659a2663cd50d1ad65e45fcad9795dd9f27c51c45c3c5472f4528c78529666a897a1633e33e52846a5e5b9960b32fc65cbfb3e9196555c304d98d50d52ae32c16ea4afed08a18c10a4922504d52ae43ca50f7196504a1ad6226c78b98cbb760d55257f48c23430d230b31126a84497a2462465f90f294e917f17e5dcab8858e12ca32d0f4bd63)
(k 8 16 0x85b0e63c7081d2a0b1e4ccc397a0779665cd8f28e4ccd516f1632f431e5eaee2fe6a98b13317a5059314761da303426a90b196b5b161b92feb589d897ad6d08bfb1eb181aa8fad6c3814aa08d52a6d09230c3ba2a38c59875ac6858f5cc45c11aaf9865ac6843a2678e129429445c504a52dc21e979c2dc8a0a162e816e46ca95042252f18233ea39432f442c37246a2e13724646986748376c5a8263c978c397f31ea39aab7b320bb94a2e8528abb1e31e294eb06882f5433043c4e9295777442162e8e90c11965847497a525a116114a708998a197a3425ac3493e0f7294e907494a658e17d57916333e55d6510b13616e27c4d9aa58417432e66cc998663c6790b23456cd098f3265dcd52ca2664bc2cd4311951cbd5bc23451c9797acc83bcc991a4bc64d7717f16b64cc7a26ab842d9321e10b4bceb61d71))))))
(br 204
(br 171
(k 8 14 0xa39632e25ecc314745c2042fd951a223248c5fa2e428b89172822825c5a12f604d97b1e54162cd50bf0bd98b1125f9aa3056b0bf08798660af205fcbf654b89865e4186a3a2e18b2fcddad674845cb98b9af237ec48de182655b923e08d17a609410bd3128b9360a7173149654c323416e62a2e624e95f44c4ad89799e42c4bc4498616e528b597922e08d48c11a4da7611a9b9866085f42dd6b67c28e44a5e2465e4b5917304bd033d8b5044bc2cd415ccb885f8a3ab6305170de99e276ad862547224609935ac67cb78dd947282b9a466a868cbf9632de5ac09148cbf136be8598a55ccc308d2165385eaf21894c491a2e74b9a3121714ec5fcbd97351caf98628e57c4ecb89a231eb7861afe5f5bf0e8867b468782dccf34c62c2fc67ace2b6cf9bb4ec3769d97313b464688af97e428dd91947c97887a62b58b994317f48c38ea3ab616b7353145d9d)
(br 189
(k 8 13 0x718a392330ca486eccb982376be8305a3376c489d857ccb166a3b3a1a25b8464b31bd2fc64d472826aad617a204163625411892fe9d860878b12a3b5a22e6f4d50619171a32e66bd412440de2f4b33057d14702cd23276d198634451c98ad645c85b3a8d851c8b88b9aa0a7304cf46428229ccf16e1828b9e21e533c6a867a2e55a860919362465ccb3048d95524bf15f246b1878af217e9b98618611a2f4528c34c49194345c0cb986c9a6e858ad91705cd5f30d23354e9)
(k 8 16 0x5acc1098ad6ce8ada8619e9788b861a4674810eb597917a30cc1147286ce8858468bf30ce925e758a3943091504d55bc2c660860b122d634430c5f8cb166608988cf13b30465ac697824619e5fa82b5861afe6a88b9d287833c54d3146cb5830438c852ad2f1313a451c5ada135435446cc319d5ad5b0a19932ca5fc9796b30437659d2f16b7358917f28656cb59ad35445c6a8b59867486b55910b63caf8ac98f11b2dc6aaca2b64c56b67426c7485949b3057d70c2d630cc10b7156a18859d2758c58c4b462766a83ad2f1366086a88f9826756b0891d645ce943d87)))
(k 7 14 0x3044792f14e6789796b27c5dc6098619e10e6088f2ac26c5f8c31566a829ccf0cf2945584d9861fc22e528b73a45aca09aab785653b0678a7214608b897a2766a86aa828d85e4ca97d6ec654b8b3a32a5e57f3a430414e428c133c6aa8628265c7485f98222468ad6bd85dc9d96b2826a85e8d530467430cc11aa32d2f14122e74a1e08114a618232b8afe6a9430b78b390e60a5e14a3042dc8590a17e65cd55ad33))))))
(br 94
(br 198
(br 152
(br 151
(k 6 9 0x71b365dc62d632de3262dc2dc71b663a57331e2e632e87ad614e3125a85599605a96eb58c59161731731ab59d8b45ccb2fc23c5bcbf07897e5ad670f15ccc99862ca59c32d7338d53)
(br 116
(k 7 12 0x2d432d6b54c54c1ed9b0b546c2d56b0bf11614116c9d0bf2345ccb5a1e02d8e2d885f8c25a85f93e2ce4b9968b84b8438185412664e8a52fc1fc5a8a0ade45c5cd3326c58c2fd6b2e61362944685ccb58de4ea662e659c23c498b713eb5a2e2d6136d884e8c223454c892d4d748c0642fe4b8564a99162042bd6b2fc610af14a7880bf25c578c2b38458e25a82de4f8ef15e308f164cc3)
(k 8 15 0x7597b2fc2665f86991319321eac84283164cc43ace2eb621673c444cb3a66c48998f1045675592fd6b32c1415acbb8b5b125f8918c48c312327c89043a2e7185ccb398627c91862ccdaae5bc5cd23016599396dd9731b36156b0b9a46b1a8230abb97e65aea31e0e309b1c65cc5656b32c8704496a2d62d44b99630c71a262f66ec2444199610632ec588b5ac3168b8b53625b97ea9a2236210e1362d62dcbf16338c8108b2e5750b70b75cc0cba2ec497e1232fd6b05b9ae17e6ecc30bf32db159c6ed590b796730d1354d1b)))
(br 161
(k 7 14 0x4bc26673b1e4ec1a65c8e91ad1ee2268c88c96e65874b2e0a74647b8e92b265cb30d50d55646593625e2ace3048b1e1ceac83ddbf1c609f32d5945c0e76ed5961c32c69ad60f7326658e36c4895dc3262ee4d8e332ca504b8a532c1525a9ae196448b59660b52bc5e432c264b35dc910b314e38cf15641b43c4b51eeba87887187d089294b08b0ab25aa5e0b51225dc5396b1935651917d18f64d6144ccf01125aa2667867a5e3a4eb)
(br 153
(k 8 15 0x749860e226443c618bf3a45bb0a15642c0bf5acc30ba986af8184b52d62ad5321616b2ac564b504888f30cbf0ab63d2f614cb0e913b5643a4b9ad608cb1eb595f216658748f72dc0b3ad65d487061abe898ac97e6a8af862d6b464b99960b542ce9684186448e34bc0bf5acc30559720afad6618ef564d516e2b2186b590b31e658b79732be17eb5a5ec2966196196979d62ea2be1aeb587949d97308b16e4ed6b244bf16b55c0e897e2246bad648ace17e3bccb8b35642fc4c8599c2ba9aa2d60891deb384d9730833bc44aea43821416a4485b97d2a57529410a362b385b9aab58b3aae48818427cd516b5d5972ceac97e65863c9b0449062d4658cd95f26c54ca097e30ca516b1bf2a6cb993059b2e64d670c35ed593a523)
(br 157
(br 151
(k 6 12 0xb398612e15933d67224b30cb9667d85784493215925d6116733ca7088848888959224d561430d7716b0489772fad8852b325858b2b21593165aace6797e0a50244bf2dcb50b51f40d65a9322b25399e3ece3)
(k 8 15 0x16707da4646c71afe58413e186bf835c915e427d872645fcc995e888166c287799e6a9610d709915e598b399e88ad616b59c5641f6acad66a8778618ef2cc16661830c9115929ccf1deb389b15938d1116746c8704896117f5640cf33e1ac91048abe2bd5948d6b0972dcd50670b506730c0cf19cc31aab592214a5b83543395e57c57cb7565110a50cf2ce29cb71992ce2e4d555c30c30c910b9049abe618354b528212661922c285286c58533e5ac911a3564cf0489a3093346b398615968c16661ace16a30d975ac6c4b5a8291a365f81bb244d505f94a26c35cb514e38b620a746c08b112564d548c68c1224f9aa6797eb586ed6714e23619e37646caca465fad6ce83bd1b64c5dc35ccf62412267ac20cf2fc538e32dc11630cbf1971f4346b598b0af59c8926e1867786b8c30915e49b0b517e538e3444f7))
(br 160
(br 151
(k 6 12 0x6599e19eb08196b7b165ac77b0a065b1ec29930b72cc678a55cc1855cca50548b51bd2057506bd63082082b994a5f4992c2678599aa71852848815265aea624a50912dc21e52ad66782c248b0a598c2aee3acbf)
(k 8 16 0x1572c232e2464d96132c32ce36f41c66594a1520c265972097614615730cb584e10678a55ac294bd8678eb19748c62417c6657d0ccafa918e32a4a532c32cb95d419e5b9172a65ac5cac22460932fa4f89716648c910678be923205751c6528529728d97e17348c2dd6b17213238416e308bf0612ccb95d4d51232ee5ecb7865c778d726c30cbf55c13a30cbf5ac71845c9b0c79932ae4d96b48c57d8502d45f8e221e40862614cb0f130c2dc205b11e2b98e329438c528aa0619f632e5ccc296125c610c48c23acbf2e4e904b86b89148cd505cd7557c5d5532d66580d278b7a0e32040fe5f8e25289196b0598a51c42dcd096b7942cc4d8d748c1ae919aad88d0857cbf294b5b1219eb09221222cc529728d8c2864cc35dc295233a4f7))
(k 7 12 0xb084b8b51532ee6184486197e919d20b912356426c48c44ab238c915fc5657504895948c2466195957da317f61c172564b3584d515908b24442c2455f14a0bf1ee48af22a648cbb8c9b36ac96a09754cbbb0e3366ec42d7d1935dc64d5330d11))))))
(br 222
(br 95
(br 152
(k 7 14 0x2f62d63623365c57517558d8b19b332bd847d6b674ab8b5afe658665412d62a6594614b58a996e59c716c4ce8bd8c5ad6baa362ea66c30ad8aa617532ed8ad66752f061ad62d6cd92f1852ce2eab59a150430d713a454d11)
(br 172
(k 6 15 0x12f5d4b0902048c56d1b2fa36a72276b593767c7597b17d2de25ec397b4cc54c9b96b16a5ec5acb78618d556d335d45ec4bc234e94cc5fc4ed6b3ad991842ea659610c33a579)
(br 92
(k 6 11 0x35412e09d5d5231842940cb58db12ae919522ea55cb59d6a0848c610a524614a2d85b8e95e5b14cc614be98b1850b75acbe891ace0dabb8b58c356d9f05ad752fa91a662f216e5f57755c10a458c33ad39)
(k 8 14 0x2a64cc10221438a360baa721068d96b2a4b70428810e21857532c0de389d2a08389112722142d4e90a91844493e0b59020c2999961a10b196b5f5411c51b2220592042d6478258611fc23ce4ace388894e4c313315708929c5acaba2e2ea1c4b533c2d45d4cb222112748d191e61a5e0d50d56c56b17117d2e2b58c28af1855fc5057d6c4276d8af274830cbdb621d216b2c63f86d6c54146c2362dc62cb3a824cc4eca09713a5b155c2a65adb12f2246308b58c308109d152918eb083102214a532c25c33c810eb2ae5496e2f654c5ed6b33e0e324654aae8da821233a46aa6eba84cd852fa5c42e2528d19635f419ec5aee19eb5a829780e96c56b246c28619335e4be8eb01b49ba464ec48d335f46c46c57d594246bb93b2fabc84e97d14a2a4558eb5ad9f19f08fafab38bf97d45d571cd17d4cc2facfa82266bc8bc9413ad754e469))))
(br 116
(k 8 16 0x2f6308428d24f82149f264246348eb274cb07d98657825c878866b81d642842a624f86b8fb2bc272348988c24e83896a0b73c4cc94115b4cc184eb3624cb0a10e1233ec4591725c22e4e9ae3624c83089927c2724e96e1f65784c9865c81172d4cbab216ad886a8d718287aea10f2343ac989f610f5659714acc97109d98214a4c4b5b622d6cc8dc85a93b6c4cc814ad89966650f51c9cb0a44851cef1d62465d851c6a9f65b8c105aa8e11e5042663da1e8b82954142c2aea08ad91614743d171412d42dea395916f63cb8a66919961aa9d825d0b10b2d456456d7d45c16e4ecbe96a2354717117109f5e5570beab633664d475d445c87ac6919ae2822ae25c5aafa06d0a52d57d0fe25d4726615b2c6bf899ade4584f84f96a0b535c6f1f61f677a766193628e0a52249896a0892d46f0b55049b842d0f25e4186085394a78829d173ec163305b110f182cc91a718308a08fb2e45a84dcc330561)
(br 123
(k 8 15 0x2c23d85c92335413b30c9b0ab26e5398233c2d67d9230c14dc9c9ae0ab12f29cc138c48c4d865b0a33c2e427661936368a1a321856c4b8999224182888609aa7185c81f4c127633c4b8dab0af616154cbf8c9ace5ac5dcb396b286ba8a086a8c32ac50ce717f136918a1b1624632e558e75d56306a97203e8c35049732c5387896622232c6a93638d7b1170b19865d473b62196b59121c60a71c44d9110891ae26cd525e12e6598630a156ba9190d526c25ccb1752f6b0a822ea222bdaf232e5856b67c7f03e8528e26091105285f47d3049b30a0e28c8e16c4304e3171362448a38504bc9962259730a32e0fa22446ca951c3553711728ea193608930450d975642241123e982718e15d41841473045d4a96b42ea54814982504a3b7215233d7d0439525049b93b6847d0d7385612d44bc0892d454cab5d4b88c7ace1561bd6b30451c9796b2cc3545b88c9822f64da46060b26a392f27654c2ad6b58533)
(br 137
(br 113
(k 5 9 0xa386a8ab13954c3552f05a91e67b0e28e54c9caf208f51cbf867a7216a97a2e1aa2ac10e29cc14bd33)
(br 140
(k 6 9 0x66d6f1875fc61d1b2c22f216a30d8764c132bc836267b3e3686583699ebd8bb8a999e2c2565a52ca5aa8631e28ebb8a39ce3262faad986ab8564b89aa2de55cc11960c151d7f0c158533)
(k 8 17 0x5fd5922c6ccc79470fb30ebbb2622228e658a998f22db10d51593050f087ad65fcbd864d7f51c2865acc9adec783557b10f5ad59664326cc939594362708a917219b5d4d897f3265ac9999615925c75a721728d8d5032c855645498219646cb5933060a66979392642a46093116b2220dcb9a43d6f15e5d5476c451d990bba229b8cc9b119935456442982998e089314a26630d594e489614041304990994e44082d5a527244861899ad633c6c54709939c25c4cafa2d651c39c978cf5f451c498892d4c10cb0b533c1cea3b262f84cc224b5304759160b34cc9bace3e855ccb0a39964484f9d6272599c2099ad612ea3b0a12ebb834c55aee39d930970ab32d7d0cb3acb95840fe6185a8c351c264e709b947147304c30b913215e60a2e1a61d69c9cebe82ac4ba2e2ee698d513939c5f025d4730c12e61a2e2727391643c9b)))
(br 151
(k 8 16 0x5bc75b1e28eba84c59910f1b15d4cf1d6b586c5675dc21ebaab22eabe86785c8c53ec2de5ad4128e4cccb1dec28266618cf1ce43cb308b05d43ccb059a660dd9a31966194e2cd0f16ab3899830eb5a1e5d445a8e7d91215932cb38b30a90a91c20858fac596332c2cec28eb2e49750416a224cb061912598eb07d304ab1ce30e2faba9f6b085dc658fe36255c14e304174a38b72a47d5d445d590830ba11e20c991821bca515e5a88b8177295171d6ba8af2d4ab1854cc06b2641ac8f1aa2bc6096a2ac7593361c58c594beb165fc182da93159cbb94718b54d0f0b30a391e2bcc13ece3)
(br 67
(k 8 16 0x1851122fa2b64d9871855ac448e34e45dcb897d13b272c39792d68887d8b52de8d85dcb5b3e182b7ac21de2e4504b593318f35aa39960b526665ab2392be85386c4e132c1a4c1065a8e1a4991b10ef2722dd3321e5cb0a0822041d69c9c22a433e4b9572e426e3e982b08cf8609d64cc2f8b59330be658999f60b33050f2241866085499f1fc3ed331d617111b68cc3222246346528eb32c2662d4c330432d8f5f429c8b8b51a622e888c10692b26a8be2de0b556c7d93e28e8f91619623c7d91f2dc30d0f26c33c3f851cc143c3eceb060a1eab88ba6671aea30a196608659123160a71869da3265c19ebe9c6ab8679172ee266a996b0cf4ed610c2a628d854d6118516a196b08b0aae2c26aa82224504879c64c432e614cb1aa1126088b9c6585335d41fc30c30a658c31fc1fd6119467c8909199630d33067ac2ab8e34e567)
(k 7 14 0x1753045d5111aa17551c992c22724446a83e98222e3f88b97d18711226c46d170f126e7d8da4c87883c5851c658575137304b51752b64ec5d5435e45856b67c2fa1e26787db261e27187d8e716a5acc150c1f638d75067b7638d43073af2c9871afea38c9867a86584bfa760af355995ec16a889612864e4eb08913638ca18c10cf967614c397d31e9c8c2ad658533)))))))
(br 214
(br 156
(k 8 15 0x5f9862467795b12326c504cf84ba2e17e346a08cfa2e1964da4612e2ac5f8c28ba9362240ca2197e919863f825c91a2e32c44c59cbf1895f4c35ec48ca08749867597233e33e5f5972c2614184246ba9a12c24098509b1c64c85ed752c24496a15f2244c844986758c297b17b68c5ecdd8bd97ebb8719770e356d9f071af667c2be5a99f30c9b61c59ca99430991872ea4484481cac238cc12d416a658e30cf1125f8bfa46bda2e37e2b659d85054d235d4b0b2663c59d8715b06197e3bd235ec6157d4cd5907588125cc28b30538cb2464b845c5d4bda825e47f16ac28c295956c32ceb194e1)
(br 186
(br 152
(k 6 9 0x3ec1fc8797b10f32d1751c12f1968797b51cc31230b7196b98748cb25eb1897a8e1d2bda8209b1861861ecb348c48c38c9190a2465f8438830712fc9b32c09b2accb09b19691982152061274e92dd33)
(k 8 16 0x878b897b1855e448cbda820c997b2b687a8e166a0b12308c281b343d7361443d7710f1eebd86a9bb32e5cc74a46a39436c41233ec313ac46c19f30a3f8eb504cb2861d6979525c8664bf9532b6cf867863c77aee2fead833d1722460af611732ebb95b67d430c32a6878749433ac2d52f04c9d643c2157b04c8c2304b508b1c65ec879122b665c26d0f16a21edd8224b53ac65cc2af6c38cf9232b6196878ad9855ed171f90718719d642982136d09b92c2bca8e30a196428c291230a598618c1196c98eb0890c33a4224d5182918264b31d60995cccb8e30879324d8878e3214c104e9d219640a46ee81664c8d1923224491e1089265990cba4640b4a185264c54cd5906582accb1d62cd734cc56432c59a66444890eb50426644a8619368cbb9734bc4446c497a82c285b89709725e2ee50499996548b3075a864cc89584e1))
(br 210
(k 8 14 0x28643cbd8a72f21aa3e9170c450c58428e9193b3dca18bf3542f64dc99afe05a9175dd892f2a18a38bda861173dd63266b082de8888c96163d4326e16f5e45fd6151d130316bbac2b798930a58d2f794910266cc9aa27631e2e65ba5ed88a092f2764cd611771774bd4308bac24bd11245d112f1612dc4ccd513b25e2dcf70f726e889c219361c9b8bda76133246c98bda76748c996316f4ccbdac206996aa38a3af661d1b1871d65dc58d8516f2e6615334bc1de1175859f31e6657b19961c2b62e638dd961d7950d59)
(br 204
(k 7 15 0xeb19e026d234cc9dafe266c99aa12f10a26c37a662de5e5473040bf4bd336245fc2fc2c65ecbf48cc4a8217e97859a8e8d86ec56d1944c1f6608893dd432441322141331c6266598c2208998fa3264c91a60861d7f09146da113b14709b64ce908d4bca1912ac850cd50449d6979c210f31eb9830d67624362b19734bc30cc4861936bd8136918bdb2e74848c879d2b989797ebf84f82dd535ec5cc9197f0e35ed6346d31)
(k 8 17 0x8984c87d8c9a1e429d2087b0e5ecd54ecb085ed4746c2468d9850b31d6c49615041d61de2fd7761c5dd6307d9aa2ee61b2697845d771d656d432e42768d8c2a8230a214b19774bc44c7ba8605cd6f2f65b93b58468417ebd8af8af9eea08bfac616e48d6f17759d8546c3dc5dcbf4442f6b0a6609db925942cc5cd8f5bc68d636152f17750dd118b26631e09197e8d87b889a3664d4725e14758497a66b7b0a58c32e6145fac65fcb3b1218f0ef5dc2be8db0a584f708db0a5faf6044d115bd4715b1635dd435e5e5244584585130c4b2614e2dea0b0a97863d611124bd4302251116e9d92f26650cf738461cc98bdaee58cb38a3afe2a623eb397746c28eb99a32c65dd2f064c97ae646c5dd5b2fec39670c7b764446ecbf236bd88d830d5332c30c5f8cb4bc74ac6c482a6c396719758d1b59531)))))
(br 230
(br 186
(br 152
(k 7 13 0xd1851c3ea879d116eb5b0a18532ea09b368c282d1b36d889785f8548897d4e8ad651d9919b1ce4bc4cdd104d9963a54163c266186cc96b32c8892f1720bb9965f91b25e2ae8895214730cb59773a42d499899aae5acc15c458c2dcc7aae0cb2fd6b1173a408b8ba32643912658ad9931855ccc7a222b65b85a8c317332ce951c26c5f8b70b51867484d9821962dda34cd89)
(br 112
(k 7 12 0x1aa13e658c789ba2232cb5865a8ec283e8659521c56114a0eb21ea3865a660e74cd4311e28e889120b918532c9d2c21c42c26a8b09963e8a507590f51c5853322487065266224166b096a7b819654b0a1662ee6591219629444844966b98bb8b31853ac3ac895852f)
(br 92
(k 6 12 0x32da315e585331f421e4b89d3ec538620896c42cc4e8c28dd96b43d470894cd89051cd516e32d8956c12e4c94a30a26654cc7b62918c223617e46d5725e0ba6595217763cbe8b70894cc918918b73ad39)
(k 8 15 0x879d21964bc30cfb1371f6918286bbb126c4b51112ac89091a1e08b3a4c30d72642e29ba2213a43c224548612d41ee5492e2accb02d47d8e27496e4d84cc63d2326c30d37304304658609563ec264978610a3912748c12d4e31111d22460a907f48cb75049b8b5a1e388664b59d246c5accb25e4497e26607f5045a832d412fa5492f26e388610b50fb1b11f68787db32a3865865b1217e61a664483891108793a2d4449d21ae4c89990f0613625a8971561ee548998a99125f99610f30cc126c0dc96a3e9521642a43098216a1cc659322863ec9991271bca0e238c05b8cb2fc712a415338c41305b9074a660e94cc9bb724486e4890cb0cb2dc719522c875850465aa6c28998a0a1e2dd2326e50c9b1431828f82fcb714143c32ce30cf50d77744a5))))
(br 116
(k 8 17 0x919b109c923275a50c2b925e4266e4ae20999864d9e2048c58d8526cd284db12fc8d22e44c85903f82b96a3c44ecc113b30c9b1c42d438c87b12312f29712244ec368590d22241fd332fdb10618830c33ec6950f10f17ec491218632c550378fb22424632c8326c274bf1863884d982cc94a326346b98b59a361cb1861d6b0cb24631424645986b78718bf58d85189186bb84bd472de54c71c64cc3624b182fc6096e17e18b2dcc993a9188908b30d6b66422464cc312325e5ada35c531)
(br 137
(k 8 16 0x1991a128e14a13698843a8ed89963628d8e226617f15b5ac89664c29aa342615610c4aae64d11099b1263cc28be8a5664c109103e9336645c8913546246243556b6645e5b12c238838a220fa294c169412e328b90fa9c86242ad3332c8d89991f2d626cc102fd330b3384890fa6a81f49126444417d464a53a238543052a2eab8988e14bc10e7082ace135426c448a5172ab85accb222988c49b31c21726a86aaee4c58751c1566582e4b33542c2558599ce60a66d8817e5c93a07b2e4a91321c64485c8fa9c8ba2d628e8d852a8619e978a19aa21e38c0992aea3bf24cca516b236182979114c5b112f2e44bc6c4d538450c9984c8c1222528b911133270b4a208684dcb624bcb08dfafe5f45c43557761c6c4d198764ccc888a6e0b332c6a8c10c1295330cb25e46c88a624e5c9)
(br 151
(k 8 15 0xe4852bca3847443ace126210f294e88c29c214e16620a62b981ce598fb3841666194a4c4354b9099a1e659121872a42a5630fa262448991317942c63797716a11e2644199e2c6658659125286a97271b620b78c4ac654858ca94c444498912d88b92fc2643e8d89c2b082dccb1851c2b08614e1392b98891c62fd390b31c20cb3840e2538c14c46516b28e1f62aca50cb4c4890379820b21bc7d0a5224182b99714c4e307585b8cb4c4be8e20ba4c4892fd99)
(k 8 16 0x4ed6b0918895ad991b109135448c2763552314a5b8c4a62ccaae0664bead6b78489aa332c4a8205bb72b597f2be6145ad792fa14ac4a66658c3868c57cd99236156f504505892fa2469da361d617d5049d9a509723c6a8a099648ac227629498a2216e3925f5230d5175390d096f694342608e888b96b1759902dd991a15856f7949116a17348ca18304294f2b0a1ae3ca5fa46cc9935acb0a660712d4624913322d614ac49614cdc90b7276174658c10910cf2ee2ea862ee58d111430fb11b61c63d410cb30a2dd6f177222a1922e88244448c2a466a9720d714e2cca18ba2dce109194746cbf85f85ba8eb58bba8617750c71ac62f26253b0385472d42a663d6f2d64893b64de505fad6326658378ef1732bebf982182b09434cdb10b91c20faf28709231122465c8cf1c91b59f0918b72e5334e4f7)))))
(br 206
(br 156
(k 7 14 0x17e04b986bb9022662ac698bf14e2e8b708908910a9989948c2ac698bf24619f48d8545c1569184cccb07b936918f145c54c4bd172fc1b45ecbf0bf4cd870f11560da16432c612fcc329438c61c739231a65c8aa1b95d4584b91f42fc5dc1b956c9d95f15f6fc9b04b88d68c891112fcc306ba462be4d8e317e8bb3e32e61cc784c8618bf59cb0b0a24616e7392f5cc5857d4cd591871663ace1)
(br 186
(k 8 16 0x13630c26ccb4cc7192f0cf50c4cc28e4386c4893a50f0c310f2666595614727c6196b2ee7d81bc558fb22432ce32ee979430fb09b30c71a6efc854d3313330c9797e528618e8b0e4ccd0830c2166595230ae20be22c31e5ecb8a8e11b225a10896144d17730a97836885744a1b625c8304fb15b1f630c8ba1e0fb48c54d0f4dc64cad8c150c61413291bf234a19707db72c9a46fc9121020d548c997242944489906f1f4c10c28c22464497e998112cc8c1264eb564186e8853b3608727c3a447d6b30c2e64ccd196b7e468cc1564890b739c64c65860a1ebb84f8d31771111d2a395930c21e8b93332c738b726c31eb9a5e22e7184cd59073a66b89772fd31054861097065a5e3085587d35599224e1)
(br 210
(k 7 12 0x609c944c17b46c33d43222209ee1857252f099b62091a6648b921ee2662fc3dd6b2459f048a860cb6153344c1c616699b0a0e2104a50c292244a5ee882442651317ed88246369aa585c92e414a14ac49617e4185246998c1295d13a4584a398f0c995b43c67c9baee3322ee719653ad8703c5935c464d6f06590ab59614cd5911302496697848ab2584e1)
(br 216
(k 8 17 0x11b2664445ec99ad62d6276bd8b5b0e5bcf71230b5a46999a10355234cd852eeb3830c558e73051304d96119e89a8616b2fe5bceb1875dc2eec3b0a9781c68d91107daf6a39ee2ae8984da662364449997e0d7196dc85faaee88378f11f61960de67a26a1830d8517e5dc30a5dc5d177725f94bca51430c3a8e899670c14cc979c91f44bcb591702e9126a8152448ba724d0ac22364bc3545dd2f4ec4ed5712f50c6d0f715759c30ac3a5e09930d7b16b3423ac91a662eea1ba25c82cd2f33e44c14a2cd190894bc4cc979855844cd67174354b092f2864cc599ee7084c88512e18213b615f9294e91332f618522d1b2ae4442a6b78a9ae611a614429a35acbb8c99867484448dae6136748bb96538c46cb59112fd131651535bc5ad774bd31)
(k 8 17 0x1c4708709ee4bc1aa32c890f7464216998dc96545c21ec2993246b58659c20cb4ccbf2945d3920f73ec31e7ba662665f868cbf02ddb91663acbf1ee999435ac50cb5a2605f9962d660a6646c13689a86528c3852b0a17e294eb4bc2d6c287ba4670ba20e220430c30c9b264186e89122fce911708d5acc497115322e2e6c486fcc98fb09f43db9346b5845986748ab8b58e33047491b44c5acab96f4bd310e49d146cb589b9311bb3a2c3b3e2de5aceb1b90e91aac396b43c11a2ce5cd2f2245cc61487865dd15cdb95ac11264d2f38c1b9614d50b31d69797e11a4d9434cd59)))))
(k 8 15 0x7242465f92f2a42463084b8eb0bf48ca92dc266d196730a0da685894e41369c9323a4d8811a7b87b89b0f738dd90464cb44c44ce30cb19e304f7624282ab97e2be58c5fa5ecc9220c32a4685390bd9333dc8987b84c93613216a718a932d7507bb3662438d75304081625b50419963dd994bc38c1f638b327482d6bd9632aea084bd330810b712346c1991ac7132ca911b08732c61505751993a4bf0d1b7268444c74b32342189304f10c12ace30e48610b271b0a10218622e2fe6196a4bc45c57999504710cb184bf4e5e529411a71846b0a26c2466148d3a46d464cd19e22ee64c30c4bce32e6dc997304315c9332ba84ccc108d0b90e322e584585331872664d932e4b0a117177186bd85f8cba4664cb51234cc8108d046a662d47d305b94e468c9793370559021d99312564cb02951932db1028e89b6265ac22c22264edb14446144b8eb023d13685614e4e1))))))
(br 190
(br 62
(br 103
(k 8 17 0xa916a196438c15d4304f70548c15d52f01eea196a2658d44432c32d650978b3b7a54a1e1667382dccb12f2ea0da9c98a5583146595643cc118f0a1aea44c36ec69a34bc1aeba8f2196b3b7a22631a9796765428eba9c22eaac8ba88d2b2608ba889b2a59429d594e4b55843b205aa9288b1a5844bcc10b8a5e50db1654ba8cf8bdb2a9c85d5491591615d431ea1b5a282bb96e16a0ab5942ad412dd391672b244ccb385730244b33dc3ddbd12a11165429dbd59c55c538ba97b2ae8d82a478b7a6c499294584ba8ba91144cac98a1436f4295991bd59c7b9590c7a86ba9828c8b38b0843aeaa0845cab0cb156a090f4bc11ab08978a1aea2cab08ba5a8cc9bd1571025aa722ae50c2641752f6c46659d14325e196a0aea1e22ac16e3c8a92d5392945ec5a858d2f6f445c37b3225eba8ab85296a9c979304e3)
(br 97
(br 176
(k 6 12 0x1bd1572ea304304305b96c4c6b421951c21eec69392cc4e460ab2266182af9475d593059a722828782cc1eec9b5a102d1b7a0bb2dce16c4234c12ae0b74dca09395ed7715f25e5c457c97b465eceb)
(k 8 15 0x2722c656d1113232a1eede9820a926460aea0cb236898f72943dc1328992310f226608918c13ddbd04c9663059509f05599646c9ca263dca51990cb5d45ecba9820c15d511272acb760528f221d7508f2ce55d3915908732c990deaea21d1b0ab8f7635111332ae1debb9822ee177634999572cc444eb1bb16660a5e24646c12e48c7913921ccb0eb4bc1965a8c515215b565754441e43ad2f2645dc5398232846c8890e2f655d3908721e6086092a182444f726d9719519910e6845bd67091ace9c85dd9f3dcb709c859932caa5e0bb9c9265951a111325ecaa723841c259843a463ac5289b5d4cb0ba96725e9ca2210f1ee59d952720de5dc9ca5e5d4c109784c8b74cd75182444266dc8cf8dca66c98d1aee66539565731650dca667b8608deb6244d570b399928237aa4aaeba82ae6097b664505750bdb3ad898d46c5d459d3b44519))
(k 8 14 0x1372864e49785ccef139384384eb0e491113337a60860a722444e59956413615e60a864449c855ae68981bc59ae6584584eb4bce73140795d49cab259c2cd2f0385752724a9d612a1361bc45c8d2ca71871aee1a138c88a5e2ea4bce7304b7091891a220f6599c227234233e5cd232b6b385657313e505750e317563416a718de47c564609361d6b092a5b8264ad88896a0b5584c1060a3259a261224e4ccab2739ae2462725d5731c658450c1eea18b9a5e5b8918ac96a9c8558a927d1105296a4cc5589d172282123504b70baa82528af9234cd671390b9b2699ab21561392944baee97a16175272272b38baac23c85ca2613a2c25c90e18d272919771392eeac82947928209d1fc7790e1564faea14a43c4b8ab44d73384cb)))
(br 54
(k 8 15 0x4e47384085f94a4bcc331a02ee899369c9864c818a9c986634e904d93930cc10e48f23a412a3098218a3048d9111d25a89905ca1618216a1de2ccc10e71de5c8f60a5304a70538b226cb09ad1d52c22be4db224c8dc8c1172061234b53a4c300d23d8f22e448c810b53a4c30b91027398a17718261c4c94e67a722ea326b08c3a2218674b1aac8628aca222223a46c478815e7491a09b48c814e4c503294e3a411a3b823ce926c69304264132918814e41a440a5e09b12e2464f98a264e92e4c30788c11364c86098a25e55cbf055d1325e4c97273815e6091a2c2304b5059ab24c99e0990991c426478a362ae1c4538bf304cf0e317e305390bb16a7488d8789d24bc1e21e4e90749e2388234430de608ee0baa8e5fc6ed7b15b524b184fa7674874aae4d86c4789d21e20fe74a365f8b38304a712f504770a72fc3ac2fcbc93767ce913b2c64d9574e4c3295bd)
(br 78
(br 112
(k 7 12 0xdcb2ebd8b52ae17362459c565734e4564ab90e1667b86b943061a4656cd0ae6315752dc282b38bd867d591a155c5cd331e459c874e44644648707347910edc9a35cc32ebba82ba8524bb875ae6ba93944ccb0bd87f16a9c8ba9521731869c8b70b7634b30b73ad61053825ca7166ba8bd99714e55d3930c29cd30bda726346354332d11)
(br 222
(k 8 18 0x16e20454a723a44c9110c50b71860c359d570b34cd390c309931439c61a3210e4d8478cb14117709c8fe43c99a4656cc32dc55ce72fc2825f9d6ba8628c69390c334c7597e888789d23487489c82669c9862dc792c24447498a1ce272c29192c24cab21d22d409b50499aea2ae9c99608d3a4858ba9852324e4cb2dc5049c92f2fc1361361c47f4e411e32cbf226ab855cbf4bc2a40f2a49334644d93909b1572fca09a125e39ab89391c57530ca507396e4e42dd0b055c479869c8c29191392fcb71d2348cf842ca9232ba8e92947048c939264b9)
(k 8 16 0x5f81e41c45247932c5251b1494bcc319742d750c32641ae859d21d2584295432661ce444624c314aa49220c4a1608c9964bd7512f12f05f8f265aea3898652825e6194a4c8859d2cc80bf2a4c30bb97ec4874a16dca7221639cec82fcb704c98a7389190b0bf39c694e4132628b54442ee16e598ab8d20aba66348f748d3917b6742269c9322f6889861d258430d116340cb42ce9065a162658d09b2e616e7b868ca711e978e9055cbd8591734ccb730cbf026697ae625e858b265a7252b2a0baa6645cb703c9865293908cb1a4c9721171472665a8c318a3c81a40a25a8bdb2e2647584ca66f084c8f262b5a35ae499d0e911126c5f845ce9132469611614658d0b70a730c5a89907496a0fe2d4c30a54cc8d1851c93b2bd8b50dc9669998a9c84086585ecc99234e4a196e15b45ce92344c9c166559)))
(br 112
(k 6 10 0x19e294564b38898d71dcb503cab259cc5038b322e626626638a26d88ac9134e4548166a39436c444d39314cb0678b315931418b33d670e744cb54e56104e4712d42d4bb0710952a4c31962b20974e51331511)
(br 172
(k 8 14 0x1863791734660861d9d46c45d430326614911d66287598261848c9130a1171864894a22e6096e74848cc998650c8d87388d986608d199e4c815e59835c99254c319629c29ccf04c8cf614d31d232a102bd9330c33ac1fc9983f92e16e758999662c2679321025a86fc538d3724cc88b8598eb30c5ab722662fe75b7a0fe2d47599e3c98a11e2fc29c4d8b99ae14e5f96e0f629c5f9961962d4e90a733ca509b9862f65845b83284dc9b6644dd6130d3316a3a4c14e424434c764919224c8a50c31230c321650de12d448d993a58d)
(br 202
(br 156
(k 7 12 0xca6084a99e2641e4b50810bf48c42c979660fe55ccf1a126433cab8978cf17edc9522ae19e30db93044116317b2ae2bcb986ed6b2c655cbbb422e6999860cb3a50b0bf1412cc538cb11e25eab8c133ca50b31d605f9865b8cb29422e5b823ca51d655c31457af6619d20bf55c2fcc533c2fc5dc2fcf704397e5cd9f0bf2e69796e17e659520c344c9913308bb72ab9c930469)
(k 8 16 0x2364bc18620b721222c66ec5252326e5285252326e608dd94345c4dc488a49372950b3a414a30c30cc12f6a4bb20c31ce2e697a924c85b88b982060aae91985143182276749361820a929cb71d22ae5ec9913b2f64dcc35dc55c628c15859d0bf067aee2fc32c591855859d16a3a41373a44cc9bb0ace8c2967584c50e719e0cf1e4438bf1373a59d3049105dccf14326e17eab982185376619373a43a465a16ce94a09194145cb709930c8580b22fc9796e32ca918a18621630a6194a748ab8738b99866146f3046144bce716725e678c1265cf0b999e1828b90b0a5167264614b99824dcc35dc69143089a86678608cf4bc3042f660a8e152136194c14cc9b98616111355c979822dce712f2761868b9d20c519633d6713718674a16dcb621d94bc067ace5b8cb0a54bc911431bb4bc2e6858cf59ca9132d88137244a51a68582954930ce91675858d))
(k 8 13 0x28230c710236a497e619173a49102fc711bb764196a4b42117764d0ac2488a49321a128609197e61a92489d20a4bb238a225a8b08979617640cb1ee2c92f24589149342889521d959c0912fc7105f833c5d1ee2c92254b121226345ecb1b4642cb59173a40de61837a2e1864d838cb706f33c1ac7492f0e91bcc3244c16642725f823cc31562ae5b826d392647912f0cb2362764dcbf1ee19630d2f6c41945f8b59d655d392225487583f89b30c5786189b1e4e9099bb617eab8739af13355c618de12f43cabaee26655c9b0ab9867498221614e232388bf33c6183acab99e42c11e3ac23d571042fd3313661832c791c53913907196e2d50b17e1991fc65c6649b6845794930ce90e307133c35c4bc8f30c30c9b0c33a4c1295bd)))))))
(br 198
(br 62
(br 151
(k 8 13 0x15313121e2622e65b96a888b9888aee858b090f32e1565dc87ae6708b09731c65043bcb98e31412ac57828259ae65bb260b33bc194cb141166718718cb225773542229d9872ca0d55656f1315ac29d770524a094a32a8896b64c2dc32c53a2298843c52a92bbae616f5fcab96b2a6262b39730529114ed7765c0bfa76d196659d6130c2bc444a90529861662dd412d60b314e5596b59c2a65aca743d730b38f121e6585489da1e5991215259d610444a0956548654a91e25049914121e3c4a538c0b98baba8cb1672e632d111aa328538cb2ea222478ab8cb3548910f27659d610a50abb622ae488ba122504d5173584e32d4cf)
(br 123
(k 8 17 0x4cc504b32ee4c4c314933c33d610345772dc564cf0b75ad43032d411222945b8234b31762925a9a267834549052aeaa093b2c261a361662466b8618ab32c2ee4ec7f04799e26c6b8bb9964c49b93b2d5af06596a538778a715e19e598b71ae32c26e618b700f6bb966a199e19e658618cb4c4b52442dc29c1fca930c32c408e12449d09d92e48c65439cb511a16a5b85dd432464dc9d952d79a207b14e9d844a864dc5494a8887889db5e1e2a08c984496a19664d410cb50c0fb47c659a226cb72ce097504e30ef4ed770ab0d10d71965ad432d435cb0a761ae5cc5accb504cf02493a08930ca50d111226cb51562d65785a8cf0b99ae3ec7784593b26c5798648809b5fc913ec25c4d9a223cb748cd5)
(br 137
(k 7 11 0x16157c8793e03894aa48b0a6661917173052aea619612accb04896a262658ba848a36a499e1492ac4f8739ae26e2cc5cc598a716f26d311731572a4a530c2a422457cc78a194ec99672d4cf44431e73868533292618266b9b2626c7194a1ce2924faee2922864899933cd5)
(br 67
(k 8 15 0x8d8ab9962ae6a85b865d330cf5cccb0b32766aad62664ed6103450b0b52469d99e13b2ccc30559a238d3719532c29c7185399698a220e32926783bc2ee52a6e68a2209bb5a889860b533d1b048d530e157cc7a660e11745cc684344fb16ad198f0b996ecc8e32942045b8e1246d6a820a55dc1562d4a554d4932c0e3504c792e5241762dc710c9a827094a18f50416e9baee0cb5049991b57c1bc5a8ab5acb301c4b514aa08a09c2679aaba89996109b96748c6589baee888659111492766794e27619ea48c346c4c448d75236cc8998651975accc8cf35559)
(k 8 13 0xb307796b2ccd5087966658bf871a6e196a1aee04d98688a6223650c19e292618b09965aa2209f19e38cb51721610e4af354910204b54448d85298632ca70618cf29430c990ab1362cc719a13541bb48cd52ea46ca19a2cc89d93101c29993b63c1a2cca466aafe1c22ec1666a9ae2666186a9332dc679315ac16e31e6a9ae13b262b59861aa67aae0b730c63cb59aa33d6106b4d09c218f2ee68541294b70cc8f12943c4464b95dc2cc2954126ed08d8999384385233541a233c61af62825c92346c18f5ccb74c57509717750c16a5389146c464789aa1aa4c59956495)))))
(br 70
(br 84
(k 8 16 0x16318633a62421cc4ace11731eb392a17e4cd912dc30d13067a624cc4cd131910cb59c89aaeb581663ac9104ecb595f30cb31d61674eccf21c4a96e44d6106799622e33c5296b44d430878c29615040b731eb9a628b84b8b514e5dc29c5b96b2cd0b32c24c5285a961282658b085fa2e29cb70b319658447ad60b729cb5816162d0f2fd41214cf0674b74c42dd6130d2f029cf72862c2525133842dc50ccb14930c9105a9969786995713716625c759225f832cb522e30c55c890bf344a50df8e30cb59c2fcb745c2ce7254930c32c61ad609a32cb54c51115722233c1dc25ca70ca2d60825999e0d22443ac678ca65a5e0b30b733d2f25499)
(br 72
(br 104
(k 7 15 0x678cb0d0a928d943061a66049a664ec5b82756716313a9d9375fd2314133c2dc973542cc758cf5842766a845cd559c196528b32dd570b71853542be918bd92330c48cc596e2f667a7616f33cb38b3a461aaaca928d97e32217e26659d6b32c16633cb758417e529aa4382862945a85f96e6786b94129261a3629245c4ccc332c17f2864b96e2465a830d1b1c632c2369d97e50c5b94a0bf16a8d8cb2862dccf354f7)
(br 106
(k 8 15 0x658e95cc71816a3894a16346c45c7d93311b504a51415ac0b252a765f83a4b72764d89782dc5783597e0872fd3316416e59cbf0bf50471294cb61416e7d847cb717e4d8e30fb282658718524b726e137164e32ce4ecbf295770389ae13e3bc13ec28b3ae626cd730c57857c2667d9d24dc9b0ee5b84f8b99331365b89986b564cb03f9630d6a49572d62d60cb1563f893524524712dc18b57cb99635248b0ddb622a6caace173624ab85ccb75ac0b2ca95906b12638ace9983586509b1f61ad631592c62c8654615d11649d0c286d744714ec2ceab8b70c31164cd7f4dcbf48c3dc5244bd4132c0d655830d3b282388650c313b2d445cab1641ac2ac5922cbf11716a12f504cb38ccf)
(br 90
(k 8 14 0x6b845873059ac238c7b33c13b0a5524bf226123524d712326c7130c2622c8398e2102564b5ac20e2a4897a161492fc978266b58e2c496130ccb0bfad66b419e4c4cb3dc0e25f8b599eb38870cf17e978a093b2924dc1c44c4cb0cf50cf710e17e1c61c429c4932d2f6c432c16459c7133c75ac25b8659590cb4bc2b27199e4c8708898bf35c2fc3589b30c26c6985989b35c124bf1342862694932d110b38ee38c388cb18510b1dc1d64c4918ee659610d71114c49b097a6242ce30cb13345cbf2dc222989a60710491dd33048c5285a3f8930268ee5f8710d6a485f849167524b304ba9216e1c53106f1662493606b2fd3730ce9)
(k 7 13 0x899112cc246659862d61594444451325e14e3dcb70771492cc29cfb26e749861c61065b87133c48c16e2e8918e244448ce96144444bc5d22614948ce95cc718998a72225599604d19625e5ac262a4a364ec7108fad64440e22c8b346cb7038891a928d83f96e7498610a1962665b8e244408630d333a51704bc4108d94e5045921446c9793b14122e5b8e26797e52899))))
(br 36
(k 7 13 0x1d2ac88902a64d96e35d111111a673832aa48c2134149445e11490bf54db10956248910261a6222215925e19661865966ce8b592f1eec49610cb50c13129c8988f30c5dc9899613b30c699668893a708654448aa4c8132779662b22926844cc664c35648903789791b564b30bb48c991041bc4cc619d21d2918264b35646912f22622435d23384d5)
(br 48
(br 104
(k 7 13 0x4ccab84cca532c8d8528348a521cb70e144429c30c5d8b51662922ac4394e88829c872dc444850889d633d610a4a362d6a1b3210e077a66b5943664d556455c524cb13b46c654266ccab22ae9b9aa2764dc3556b0a4996ab89d830d2359d1b13b2922ae9996e528a4875a762923485653b157524a5444bf)
(k 8 13 0x25e594991331864486249d0aba5e4c85acca9662245f9d2348478950950825984c835c59a7634cc32242ee9b9d21d218526464c919d259a66ac8448619610b2ac2698a70c98ab06b1a66191288869899355590b086aaee614758a4a46ac864c9985f94959c58537564c33a424626c32cbf0c31c62ae30c9b0bf524b70eb0bf30c2dc9b444e90ac8710af266749863261c4e719e44a625a8087044a5ec48ba658852741662ce3bc899861126593a88832c891332ec578b514325e09548cb9a66504b3354e11331c233c21e6a98610e06b912999373545b844a36b3838c44b3a133664d556410f32c679120cb224d50b390f225730d538d2f0389961868d8999571574ecd50cf204bf0538b532c44cd7053a5e1672251330c29cbf11714930d57444a5))
(k 8 16 0x3222ae46d670894c434413b2fdad12a34812a349aa44b2a26e10a438f708520426e1aa44465ace6442765faae689411a416a6785f825d5723668ace44c978e22220f72d4164388d10ce45c998736bc6bc7f09d89e1fc45cbb55cd5224a512f0a516a2cc2cd3b2ce6a88894334425e2c8d132ce10709590b26a8e90850710174b31fc43c9d93a6a8af2242741368b88932c5f809d1c5850bf48d333541fc389867494a16612f2cd952640e148d670d50f72dc2dd9129416b48cd50d523650d9d56448c214214d513a528ce91b564bf3459905b83899633ca50bf09d9aa14e8d9432220bf355412940ab34c5383496e295110b76746aab236235595345c9)))))
(br 106
(br 145
(k 8 15 0x69466443c2153b2ce16755c879125f8c996b0b39f6a49890bf6644c8c49127494a0c497e308d205aa924eda32d626468999266ac8ac8f70689ee1664ab321eea09c216e0fb1491f6b996e3bc26c1c54935c699d22de5ac5ccb591634212665cf2b121976e59559c2be59dbf189655491951f64cc37e4cd676245cd6b2dc55c5dd7f4dc2fecc99516b2ee0af2bee8acec4a762d65bcb991b322625412fc1fc2544d96e2bc30c5b86b95e5a84ec9b11255857cbba922fe5ecb98b39a332aa4b121262ad6b26e2d6a086656b02ddbb346b5b122be59d1b4ecbf3dc35c344ef13332c5acbf56491)
(k 8 14 0xcb09b15e4b81dc2dc85ae66b88902dce92263888926c2668584d96e6596a07711226c9989132cab08913644c979860d213b664e112f50463c685752b215f6e42be4bc91684aca920458b72ce48b425653305b8f12d617e87a66cc8ac8b5b329d8dd87bad6196978e90878e166575504a56144bc46db3097a82b598f0b38c78d21121a52f6542828d88998642c2fca0ad61129794ad08998b589993b465855644bc3085245ad3344c4a92f664e116b0e92265ad9515f0e93ec3a4b515652844a5e1de30c6985a96b3a55912f099ab230941385932cc6841964c82dd3730c691872d6ac82ec89143276598ab9a2166a09c22e60d24d85b87d9667482d4308ee658789120cb21c7b9a22920b2a08b72ce28255d3b1411f645ce92fca5039c892d4618af0bf8a5524a096b2fc30c32a3ed492fd670bf14a17e61a7611f2fcb724577))
(br 82
(k 8 17 0x1411411365a89701dc913a45b8b3874a9243843a4630a9785a897a8226c97026ca4b327485a8534bc1d2a092e87a160ee0a94bc2448713685956044a5e2d92321e0c214e1dc44922156a196a8899609f10e0b611242a5e0ba2448304bd412e4970892ac27c43d2f2ce3899625e1c4b70970d12ac5aa22708858918cc92e28209a4896a28248d173a432c389c26b868854c97a660cb5d497a822928896e5f8549891892fc6251b01222cb125f96e0a91316245311e312448505752fd2f16b1332ae08921e204bf0f725c5aaea29255d1332c2cc23cbf11221e2d44b94928265827cbf10f32c44b1297847cbf0d74ec2925f8a49a2b38a093b3dc89a363881962d4530af2252f2641ac2243893b2fc8985385a8cb14e4482465dc671961c45bcb75245ed370bfa92684aca765f92213b2fc9b07b9362fca9444c3)
(br 214
(k 8 15 0x97a864c86b83a52345cb702825c959584b70813a4978d112f0b34cccb42c2b25a8b7089aeea185fa761ce6885b9968889784382dd730d29793216631291a3625e205610690b30bf4dc911930bf1669d8ddaeeac8538bf4bd1130c153173266658d745cb71411534448d8a9a5e61a621d616e979430428ac92f1792ac43898a822e881098a825b843a46ba8878871562624089796e48c4c5676241414bc5d10216648ac26585dc5dccb50c5dc9d9664bc34d31444e1)
(k 8 15 0x123624b71a2488658d32e450c8892f39c2dc85888868a8673ab203089132c5c89b15335cb74c4564264e7114262624ba99623c196439324bcc30ac9962b24bc850328a49126586890aba8204cb09799642a861ae166888bb8eb50c9788b8870a728214e87a5e20421e9796e097194448d12ac2dc3bcab244cb174e17745642dc2fc13299ad650ccb2364bdd91332622fc8d8f70a48aba665f8659ee5b85f865ad626261a5ec48ac91317e2dc26cb98bf2ec32eac96710f2ce979962ee1631135dc979121524d8488a9089152b397e2ce4bd735242245fa7661850ce10eb392ac9a2888245112162dc4ecc31523842dc889d6b086245d3a595))))))
(br 206
(br 78
(br 156
(k 8 13 0x2e5232dc2e46b8d139c15b35c658f629ce1044aee2ee3d95b0b932a6652330c3443e8919723682ce64cbb94e26c14c5c84c91225e688af91e26c7f30c30cbf2943844a8a532a44c294bf1173a57b0b71a232c2fc858ac9a10b726cc36142ac738e112f2be6196656c0bf29470aea5ec0f6acae611a2943d8b99c2b3832acfb0a3a25fccfae62fcb70529732dce948d33097891986ca8b911325e7083a4c88b9a5eca8b91c25b8b989796e3446585b9172765dcbf29557)
(br 186
(br 82
(k 8 15 0x30cc38c38a39a28785fa2e22212f32ce12f642c28e222b5a1e46c1968796e19651d7b0d1a1e9798618650c51d113aca71910cb1e442ca985fa5e30ca7152998166999aa2ec43c4bc2a4850f226d331333accb1231731b95ec6e50f14c8c83c8878fe5ec8912f3ac6e53307f26643c9b30c7b043c8b933354790d53c4e90b59c210a2dc978bf070a3216e7d8bf2b26a87486595685a660de26c3c84d97e3acc30cb0cb0d717e5d87f35432c978bf091a666a96e25e17e19691a666185b9d6cf88b88bae226651db92d62be5c5a35ec2666a8858d50c37345f83896e18f4cca39a2196b58e96e41472b265b722c8619362be5ada343d9909796b30c2466aa661868b8979a218645cbf06192f68c2e25fa662e651d6b2dd57)
(k 7 11 0x1323a5591720eb21e4cc68ab22e845c5d4c45dc345913423223c2dc8c2372644e68f214974428e68b22684a9385dd04c8cc943344246cca66ac8738ac9325c834d112669884dd111964bc12363cac855923214b0996372564d09612dd33385ad073937246ab8dcaf643c685330e916b43c1e474a6616b43cd3089185695995642469990f06110f2f62c2998f23d8d316b30a0951129994748c48c4488fa8e8782dc6ec6f4ccb366448d57384d5))
(br 210
(k 8 16 0x991c230eac8e90bf0b0b22708664e1104de82658756430eac9a24c48d0851590f26585f8f705cc9db465dc44a5e26655c979962f63c51b30c32c979c23888582e697b465dc0f265a266193207597b276618b71e45f85ecc324468a22099a1e658b98d72dce92942661992925f9d22d6cf99148c5ecb888992f6643dc7a59917362457cb5b729989794911325ea3867d3348c51d777442fccf9bb1932ee898cca5e645572943dc55c791714bc7d0e8ad62d6a39912c25dc2b6cc899867c793c4ab92f0d117e4bd993223a4a55c5bd0b5b0a0619991e5330225994cc99173244122999a2c98748b5b3215e56c9161c15b43d875dd5909789516b099966a3a26cc89791324422468b2230e4cd59384d5)
(k 8 17 0x8794a186998738c35ec42c654b717433e2de998f65ec698ac9d26a82fca182fcc3294b709898628e57c17e389a35ac4d8b5861aae8b94a14a858b5913384d6805f94a42ad699ab265830c30a214cb166708564b33448d1590eb38498b5a2625f821443d1710f42ccb0379a22ce5ad851b35ccc304cc712766197e52a5e14726635ca52b20b70235234cccb2950b3a45ec4bcac9891a30cbb729993b5ac35c2b22ad331335ac54ca390b5eccb05930d931892b20b74cc61b264d8998cbad62669793b2fc30d572942e25283bca563c25e52a8e1132956b0a3a1e1675acafa66c28bd9333845ac39d7302345964cc3a1eac9660b8a8e6e468cdcad6624a50b996b4cd591593855b17b15f5fcb785baae06f4cd670b717eb582fd6b03dd335ad9f3220c496e2be5fa6617eb59d21534cc2bc5db1e4ed672943dc7d03bc5ac6f4cc9dace708bf96b5652335599))))
(br 156
(k 8 17 0xb3acabf8ab8eb5dc2a4689330bb9861ae33c48cc367c67cd126620834c918db97ebb8c9ae6ab8898304c33a57b075aee18f18f4bd935ccc3889aae5ec7d65430c3326193230466459cccb0a2e6c3a663322fe392c293220430c369333041822dcc33a46147594ecf8538618ccae6998558a72ee758d3345590cb1733140c32a4adb0a18ab9a2619e7b86185998a186ab8c28c55ec3153359c34c11eb398a4a829cf7088956979a214e4cc664689d6ac9c2099ae65b899842d331d2b997b32c16e9b8bbaa630abf8acab657c5dc1b4afb3e24699ace25e64c5bae62ce57d7b1591772244d9851235ccaf9d261826c4cce930c7598222e14e224ab33c5642cc4f14e14e14e2c89b0b75dcab34448c1733a52330c68aae2662e65dc8b85dd1755c5399e4442b611e59ace15e3883087f2dcc32fca5)
(br 216
(br 152
(k 7 14 0x8995712f1d28b848a226586ec9ba221d24582443c9d25b8b98e944c2dc711774bc4bd0f30c44443c3898616eb597e053ae69797b2d655ccf0978978cf22e2e9961868d833c61a5e1172eeab96b2fcb711717730cb586196b68d110b98cf32c4bc2fc97ae65b90a5486182a663d7b3dc30d77444ab96b16b0c3444aba26054ccaa46b98c9aee6196b3a4c1)
(br 112
(k 7 11 0x2c22c2b385acc315e2ec0ab4cd6b22659899913122b09aa0b32946585cccb44d571772c2a1830ec2a260913dd7b3220c36149dace888244224a70a73ec51cb309114e87ade326615991990b32442ac8794ec3839d7355d2f)
(br 82
(br 202
(k 7 15 0x1571731ee59cb76e430c0de5accf1864ddb9304226ab859d3b17f0915ad336e4d516f03789b0b30a4488488b2224d521617e2449b986dc84d982748878608b3ade05961cd524459cb79d22ce30a342b39aa25eb7a662ce5bc65d712e6abb9e2ae2866882fc598f20f655c591220bf55cd135450c5cd5733c104489d21d23450b2141432dcab8cb157304cf13730c1226189b982748a38911473a443d2f14955c0fe44a764dcd512f42d77)
(br 232
(k 7 13 0x5b8c31a2bdabe11b57ccdade0e95ecc3aa630ebb85bdaf16b2fecc8244b71ae304619d2187186c2a26a38749990d55c4a398f199059d99615b9016e3550f10f5ed856e4e95ad330e91132ce2f6889869b8b98bd98617e5ccbbb3e1d2dd85ad3359c89aae22244d43)
(k 8 15 0x679111e459c2fd130bf4bcb30cf157355e70790cf2cc5b0b33a43ec2fc598cf3442fcb71863885ddf5149594d0b762ae35430d114dc31e5c59f3223a4d708d94314e6792f06099eab8bda223422d655c4d83c97e999373541668888f16e4bc1e426d333543dcc10a393335460aae6186a84d8b59ae1aa5f8c29863c86ecc3304e91bc23c8889b9860af30c710af3a455c2fd3313b26e12f2cd331fcd5224224688448a90852ad2f0c33a4c8a1611129c5dcc7829d775949113706aa6e2e2a39ee26edd87b92a44d7b08511b222bdace1a16bc594914bc1b951d6b059d7b524a3a364bd99087aee15f2764dca3b725dd7b3a4614978979675fcb98cc92f5c43a43a4c9856cd5216ccb7216e30c6f5ad3304dd7b5945ed6b2e61a10b5b426aa2631eb385cd934bd710e912f2fd7755df9)))
(br 62
(k 8 13 0x2a433c619821872a4664549772ae6886aac29782ec679aa2ac584b71192c2618224b098631438ccf1aa978f20c319e548d509b157584c144c594bb9ee152132b08d5133345910b9b7259c43d610d08eb2e6e784bc9121ebb82dca710f1223ad2f58463c21ebba5e59daf61c6ec28e5ad8721c19ec3b1ecf89986793731e53897897b1e488b8b5e25eb3ade16b6e41ee48aee23653af616716e43889848d6726e618f21824a891b3e64443cb0871aee5cd2f55d95)
(br 72
(k 8 14 0x2361862762dcc3aee6a94313b5ac688b38f7286608b38bf05fa36678cb16e1772f6619d219e6a88985fb0e2eebd9ad0c32eeb38e93056105f9aa2be5ac99848d7f13b5acf70d1a46b39820c148c858d53a5991232f64ecbb84ccb72ce3a56109dafe5ec51dbb19633e59cb096e6a8b787586aa76c3a222f61a2a98d18e92f644d470b38d730c68a768d8c38b7a661ee3a54716733c246999473556b61459c5cd2f0a72fc2cc164990b7b0ab085f85ccb34bcb093731448c5ccb33a4c307b9572dca18c2a5e30cd10ab97e4bce706b06b33c2d6619ee2ae5acbf06b3a4c10d11332fc3dc9b09b63c2dc4da6e6a89797317f2e65bc30ce912359da142d95)
(k 7 11 0x2c251c8d86a9473a45cd2f0d150c2760b73a5475844ed7f2d62de97a1e1aa0a72dc264c50b592f264d52cc4484d8d548c2fe3d85bac25ac30ce9305331431aa14e8d82ee60986354e95ec2dc5f8b399e3044cc4c9aa2e66ec42d6135c2dc6a86a9824d8598c9ac216e9b9971776ec4cd7330c1234ed670c597321d2f34557))))))
(br 204
(br 171
(k 7 11 0x36645c9185bad62fe9d85ba6e3463469d885a6645c6fd8f09994a17edead614a266659c2b3816e9997ec885b82e6b598924426cc130c5cc28eb889babe6182fcc35ac5ad0b0c31c62fd17294e91712d65cc1d6529312fd2f)
(br 153
(k 8 16 0x7932c7092f05f94a24459959354a186a9d216e1226a8388ac9aa50c30c1c4449aa7494a17e564c51520ab1226a8eb10b0ba16b59cac9aa50c3549b8bf3a4a50c34c45916b2ce2d67b8e918f564c10b38c10a53a4979596144bceb05b9d2988de1561d2628489aa16e354bf0d530416e42ca51666890adc83a29186ab1e1d2a3afe12317e74ade10b31e749595cc16e3557f5c430c1d259ca51c26ab122e61aa295931d69794373c0a52ccbf9aa04f922384d5624a1857d851712b2598eb4bda3057d233dc2fc14a8b96e42c32616ebfa46619d250c9b)
(k 7 13 0x48c30a62d1b286df85fd592e2d18749d625e8b8a39435ac35445ce912f5ad0f0e912f2ce57c42c6fdd15647594714363dc31593a26ec7594726e63d9f0991d20b999e9796e3550f03dcac9d170c7593123e42ad6c384ecbf0d1852a765f8a9a628d9430678d559c98ad6061b0a48c9113b28652851ca194a28e3ec68d23244c79aa28e4ed6b1c24c4f709116b1aa4c42449b37a61830da32d645ca53a57b)))
(k 8 14 0x37a1a6ac9a21d20b730a74ac26449782bc898614293dc104bf7445ed913545cc4446a8b2932c38d19495bd591491870e94cd590d564455ca4b9a528c886a8b73dc50d590a52b2979a2488ac8c8bb215930d850ec985564411913843e8ac891922384d51240b730cc29222661d6c3ab23225c430cb717e0cf16eb88e22922dc850eb2f68894a13332c979c217e2dc73455d71322528991bd1f4708c3933564d51e43445847d04dca1ba289922122122bd9ee11744531073a265ad5709b986748b096b1d233e5ac748b28e943d87564c1)))))
(br 156
(k 8 16 0x9783551b16e3465dcca8c364cc39755645c8585931610d08f23b8d1354614b73841a2708c39952eaac89b17e8885c848ca09726185f8ad97730c112614d53a5950b311732c7785a97e29c29ccc9a237e1de3d83dabe1976e59914e61ab21610ef615590ef1864a865a2670af60d52fc1ec5f88894e6183d9ce37e1a26145ecc359c9d86147f2dc5645dce12d42225a853986c992e1aa384ac85fa22222738c296ead8548b913b2a656c5dcadaea57c2eac2af630a23d6730c59c4d97616732c6b89b2dc2e45d8ab3445045dd952b216e0da619725f85b86f2b21ce2dc9b1d22b25f96a91b3e2b256c2ccc316e0d11f43a59517b2be59d590cc8cb344e148d33)
(br 186
(k 8 18 0x14e264698a397b13228e658a0a5e618e70e713230c224368c795b5e4bd85e54743c3a4eb17b14732c58d2f22e39d4126634b7a1320a743c1ecd50a387b3544096a2c25e57b0a914e7581ecd54cc23661891996a0b7a3e85b90b13217b51cd082a5475e459c19654a4618675861af6a090f1a499ba233e5ec34462862a6e12665c3c8cf90f2ee18aada6e61a223a432e37e3c90f30ccb1874bc2b63acc51a234d430264e73146585844d996264c31d2998bc9331d61a314e584812d42cc29c749d64c96e1931d656c91a6645d9901de3ca663d82dd331d221e699991a2d29aaac85a861a1e5842d4879611a26a8ada860d550c5dccb1436657b0b73ac5842cc19759d9f48ccb0b73ad410b98b75052f0ac8b732c1aad08558dc9aaac8ad96e598658b73ac15e778659ae0f62ce3796607710e6596e91a6670887854a6628e2049991b0eb4bcc30ac91214122e42ae64bcbb9c20eb3466191744531)
(br 210
(k 8 15 0x18a8884c9a22226584b8bfae62049884ca36624a192f13322eb087595905f8b3244c52628896e1610d344c990eb1a22fc5ccb34bc26c1664892f3145f8d1444e717b1773129784089785b96620491056497922ea932b088987905dd6f5653717b09baeeb79222eeb18b9a5e2fe2feb185f97f5ed3b0914c51130c2141d62cd612dc2669799605ed612cc585771a29b8bda6218697a227085b95916f51c444a195b2448785648ba8630c2b2a392266474af62ee166665474bc57c5fd7719164c4457111130eac9430b32c65ed614dc6242fe618488b52fd7b1f631264cc295b61c0c35eda332ab0a7617330a978af8b7ab22bead859af61995657364c1bc664b728ebf98917b0b72e6c982458905f9956e45ccf76657f48c565614ccd5)
(k 6 15 0x1a432c9790a21e5ec64d71342564979aa1952b26a9d206e49b2e6bf84db267498902fd891669984ed8f34206249132a385b90e12153348c3455915951d7f0acab6a19aa1c22de7580c343cd564db90e1214385314bd99))))))))))
(br 178
(br 174
(br 156
(br 143
(k 6 9 0x6a408d6956b0c316e60cb53ec0bd97ebb96e63d372fa57c5dcaf96b3060b76542fc7bb5216e30cb95cc3526189f96e18f316d49f233c3e57b0c316a5ed8559d41)
(br 155
(k 8 14 0xcf8bf11a5f416eb398517ea08c785dd9f11e5fd232b20ad5dd7d17717e5b85dc8992a2fab38bf5ec5f46a5411412f448cac91a588fe1672f29197b2b6ab82f43148d5642ac9517f11e89828941195186384ac91a58811a4797748cbe97e1735642c5750512545f96e7585d4c584a9852c5a90b16542c4e10c32e42e632a6a57f48c6d4b10b16155905cd5942c3e58f19b3161c15659f32a185565a90952e4564b10b92fd23060ab25b93622659c59cb71c116eac9a71c12f262d7f5dcb5)
(k 8 15 0x5f8b139c0bf6a48d05dd7b3064a8629620bd5dcbf6941364a8bf1792c4b548c162468b53ec55cbd83762cc58af6162aba462f6af9736a40b919e2fc6ba46cf86c5235dc3ecbb8ac97ebd81626297e0bf2c4ad1a916262cd355d7d17d31617d6ecc596b196bb9c1058afa60d570df8cf33e919c15ec55c15a91962da8588cf8578b35ecc7b523842ccc7972c2a821f26bc35c614b338457c918fa1c22c8919722fa48d590d4b6a2b2c28e12c46c4385851857046bcaf8bd1a6196a08e314129c1865c97ed4aee5aace1732b673818639cb156cfb1575f513)))
(br 160
(k 8 14 0x4c41dc688cc89190b19e30da92b42142bdb10918cf5dc33d8b2b5b559c33c9197331617b2b4b9a623165f42ce62cad48d495d40d8b52c785eb1617a4cacec28cb85dc918f919b1bd0b32bd7710f33ec5b521c2baad6b385dccfb5233c6d57517548d73066a460ad6c57b5241c22e443da959cc1b0a6a8988262d49992b4cd3065d467c17eb5a62cb85d5b104c92a23e2f64c45f4bda465895a03c8b12b5bd1f2c5b522fa62c5acbe8c5b2e6bcca99b2f667b8219e15a4c58b30631648d756d56755c5dc6b462d7318f1c5066b5256b166c5bb1735d5310cf06c57757c678baad6b9a3e19e4fc6cc2ac6bb1e2eab5a62cb89885a8c317e3dd1f614122c18ad08f9ee5a81226ab065f8c19232c45ec6c5833342dc2cd230b996e9fb761976c5755251b)
(br 159
(k 8 16 0x304659d61591f58d1112443ec9b87da3e05f98a2c51b1321af1f4d5222d28a705f8cd5ccad81aa5fae68d86a9375fc2e688b4a246b59223c87b87b95a1ee5e87bb0616e2925d92a352614ceab22c467c5ac8d97a246d7839c58b5e2fd1114e3f8cb8d8ae633ab395b077a462fc354e75fc1674452332c39c2cebfa46c48614b3a460b397e2c5b15cd1b131060b5291ad6488889d64685fd232be5cc5cc1ee5d52323e2dd7f0b156c5d4c0ace1c2a486d57f5642ea56b126a865866cc68c6b8615a6d59f48cc387b9f6b391f0fb56d6b09896702c4bba925d5312dd7305face2ce6b865549302d780b7524915fd851675e40cb59d955cd2317357c26d5b4443145ac63c58ae6ba9590629755ccbf0b596e66d67035cb7037b365face09f5246bafe918b382e5672fd5f46cb5)
(br 155
(k 8 15 0x1a923467cbab4a292604654c2afe5a8bab3a9182b4b518216a0f2b38cd5fc59c8d048ccd0b55d549694b71e112334abaab209b1c65e8334bd42c5f46695930c2cc5f88539c1ae9185f89b3143155912330cb103e58f39c8587c9862f6336ad98b12e2ce56cba96621660afa0bd5d45885f4b139c1626198d2fd232b418148d5b0ad9a25f42fe62cad91a1e49b19f2b4cd06055b316cf97e2b65ec5bd3b31eb388588c8c154c5ed2319f0c099567d231cb62c42da756d751792ce5fd592dc16a7c83e58b175316ad96e17e3346a4ce9815d42d56748c5fd5935557)
(br 169
(k 6 14 0xd88d88dd92235e17e32c5b8c52d6b986051162caba464686595b11b316316b58c55ccb5030483316889ce98919)
(br 164
(br 141
(k 7 12 0x12311a123332468918d4a32246be95a33458b1a18557c57c59c59d5f05fb066ec675675fd2323431266891ab219a246634ad6a57d15f31a18a30583464910b38adb06376352be9229182c45f8c30c3305833ec30c67a32bd8244bf0c196e18b32ab3a46e785899e16e1f658ade2fa48cc2abe13b1065f8b70bf61c2dd6f18357c9b1230b7376d480bf59d232b53130a30aacb1a2325f46155f47cb5)
(k 8 15 0x43cbb8be96e15943d0b062ab65dc5dcad10f1772d56719a9186cd5f1ce2be61cb98e72dc19d3347b91a67c19a255831ee19acf8b169417ecf9832d47442b4ceb5232a5aace9195905b9592d47383c8ac96a91aea6a8b998d18d6942e616631a6bafe9196a0e6b1ac397317f6946c4c6b5e738bb97b31a8c86c4b51a556466a1e262336878cd843ccb5ccbeaee2ee8c8c69b517731aca866cb5332675e10cd5f415e2fd7b33618d32add99f2ad1948d670cd37a16a695310e7304c28eb2eeb7866844ce70e721e1ce8c8b767c2d4488e72fc46498b0610f2dc234c33349b05ba32428618be9ce48c3350f02b4668f26197e36246860999464384bc8deb621826c5952d57718539a334be962ad8468244c11e419630a16a6b8cd60c674c2b3e59c917440cb2b51305a96635cf72ce334e157d11))
(k 7 10 0x21e33460d7d0b51865f867cab8ab99f2fd231575f4c10cfaae0c555cbf2dc6946950f18b2fc33e918bf55c5a9aa0ddb861ae2fd570b71793045acd53125aa4657c33c5f815a2dcbf48d575f42fa1a92d58b0bf5bc6ecbe9de918598c297e1232fcc28b72d55f46d67)))))))
(br 102
(br 120
(br 86
(k 7 14 0x55cb197e9895b0a711e2ac34cb750c2dd3f0b326e2aeb384dcb356c4dca09492b63585d426e54d5726c791572446758d4c423c31aa9a6223659912166504ad84886d52456d3714926e4496213116b5cc629792b6a993716717b2469b89bab6ab89b9732cea090261848d4111f4fc48cada6e85856c0f20d65994a0de31a1bcb32ee44a921222a6ba9572b69b9862868b89b852a92166a1967504d5)
(k 8 14 0x5ac2241b456c91aae5889188b88bb122e9228d852817e3494a4c5b10d116213648b125b85e99608f56c295492d628626d1706d0f2a09aa10626e4789b8f219e22e5f8529862cc558459623682c55722454ca4a1e608618d526e2f259d3b05ba6eab8ba8d54fc0a722463c9b089295171172dc5d444ad6a18538c311750c345596f5b50c681024da2e62468aea0a2428879825b82365f82fd411a48516723655c16ebd87f50d75038d7723e52982678a182ac52a868b8e685b8b317e3ca826a92a2f231e50c9db1a65416e354c692f2458713f0a511b52467d3f2866784297a53831a21cbcaa61c6aba6214e14e1125cccf304578c696ea1a2e13b2865b9a211e0ab2043a9221362cc8d1bd09b2941b4529226a8d10528b3059a469b852891b0ea49aa2d6659120ee09894aab823ca51b45248d26c68859d3b2924dc89304c367411608529d7333c2866785f9432dc122a1a7e8b89b97530cc5))
(br 160
(br 86
(br 198
(k 7 14 0x58855b52a19372622e6262a18e2b16e0991292292173204385574c49b87086781ec41b1ebb96b10269a862625c8c20c8956a19a9292cc87c8615845ccc58678d4956a1862d1b0b72862466ab764bd4918b1c24dd910cf09f9a670ac2488a4867a862e25244bcab943705310f964433c3e4bf584a9)
(k 8 14 0x23e3c9231790a1b5a3c846c97a92585b932236850dad2c2644490a19492c2558bc91f2c25faf62f217b262de833d7973459d912c22cedc8f2ab819e5faf61914c433cbf246ab85acbf2f67c95229237acf847c5599ebd82fc8f99e286bbaae29250c6f4bf29415759c2eabd91b18b5ac5ac9147cbf2867cb320deaaebc94932226e0cf55d672922f2525931a917b5245258b4bd9908faf22ea332deaceb583cac28780cf5cd1b2ae98891865d2355d3705f4bf1a6216162919061f24c433d236dd57036aae6a8d4b260dead65ed575d5670919aa15f5cd1b52416658c5acb133c5b864c6d26269a861520f22a4cf05f8832a4f906d17d244e1585b1))
(br 230
(k 8 13 0x5244c42be4bd8d2dc6596b5cc32c8db2250c2ae4bc8f16b18f55cc9b6231e6c4cb11f033c911d6d890f5bc30d572dc64ccf98b306de8244de96e0fa7c82e455b264fc7ca3627e65b1ab082449b96b65cc898b05ac9534c26cab50c50cb598b5843e431a698ab63cb58a5246b99aa02cc6d286d888f16e58843cb10cf17243cd51e42ac2e4bd1f45280f27c8a546c1372fcb08f20f2b98b92dc1e4e10a48f20f2c89610c20f2709aa4a848c7d12a1612dc48ccb2863f82867c9a64c491aae2462fceb2a575)
(k 8 13 0x1796644dcb39732145ecb39911235d5b111b2ea50c5ed611751931f2b087ca86d8b5a17335eb08b9a6e36e215310ab50c4c5756346646c573137286c696135419e4282867c8cf186698429432ac214bf46c6c43e58d5845e4236d2975286428c8b6210a23e2364297e2ae50c9b0bdbb26c41312fc91af6baae6ee97d1310d350c50c98aeac685edb12ea2e61f2c987c99e4fd8d584b70b9091972167664a48a4b4a332c89751e5dd0b996e6342dcc6a925849135495)))
(br 135
(k 7 13 0x15b4ec56ca9aae2a69782dcba99e2c6888978978cb1cd58d751b1584cc986175445790cf0918a51662acd12ce888362b3a222ce6098601ed7b276619660b0af630465986276c38d16952f23422227630cb398b4bcbcb0ebea922622b454c9d973056aa67cac20b754c2dd5730454c5b9314445646a8ac8c6aa62a6ba96e29254d11016edc97d5ed833360d616e59a162c2304eb0c126d5730c444ab8304b70c14448d34537)
(br 145
(k 8 14 0x778b79973168b9871910d765cc5ad617e2e6468634d2ac6bf83697b344bea920ad6342341aadcaf633ac68d12faa4ace1871775ec2f6ba9991750ddb72bdb3a3c85ed1b06747926cd569426d7d1a2a4ab6197645570bf0bf2aeb58cc84d8ab97e6186ab0ead8d107916746d494ec59d3f05f8f21755246bdb15fc5d57b0a491ac6831a5b95a17b54c27cb70b723c9b09b17b354634ad2fd5704f8b726c4a81e59523c26cb31912b41fc26d570c5149694be9225fa221ae23c5f8ad17b31a17f6942c59155d1134537)
(k 8 15 0x16e1b1354a50a56645dcad8b7234c31a24fc8b93b05b9111a2a493f11105fa22c6833d8d5ac31a5ac2d6d2a2248a7e0cf1535bdb119508baeacd8bc9771a22ee8b956cf8baad619145c5ac675172358d50c15ae685b8d28cf8b1b62e6a224898d525732ae698a485ac2f26798a18a8ba861672dc2f26796b50c9502ae2451733c33d6b50c4ed5b2b4244c6a9269afa0b75f45f51115333e42c56c85aae3c82ae61c5697527e8596e27e2fcc1055b0e18d4c42dd3f60c85885aee8894e15b5f45285fd772b66a85f83ac491aa4696e0c69cd234ac95b16f17eabb062b614a5faa60b317b5248d2b62f656cbf5dd1104897b15a54c1f44a91a8885f4bd91ab0827cb315f26d57304c31752ae14a888ad0ab3043621226096e28656c694c11772a4cc98d4448d34537)))))
(br 94
(br 160
(br 95
(k 7 13 0xb755c3551915f2d68f8d88679573165e465aea5ad3113925e5ad730694916d56111b2d655c65d750c5aae9b847d390cb5d44c48fad6bc84c51b1964bc9c96b5cc31a48ac25685f42a5bd5846d42944e4b116b332da8c5891b2e66d756f55759c23e2951b047c744438d5634b72d648ac24e585)
(k 8 15 0x1aa9b9972ce2f21b955c9cace7188f93119659cb5ae66142ce66455ca95d45d5392b4352be8cfb5a2fa3064edbd6c42645486c45ab660fa2c98f152708ab8811572dcc698f2e437ab3afaba8d8ad6b08352ab95a2ae6a975033d575e51f1392365ad730d509db3e568b31d635267a861223624e4ad37a049a36598d513f2b4e10d29225cac215706f5570c34e5a933cad0e315a6aace2ea9885c96b161355852c41aa32d7319f31aa19790e1172b0832d6124432c37ac385aaeab0845c7396b19ebaa86da8ba9671754dcbc81f24fda9634d28e6aea2f63857d05b9c2d68b393b2d6634bdb7ab08b58e71661aabb82651933d431f43628f8428a911f0e16c49118d2e42a5bd58467d39614f7056b1a65cc29730de8abaea5685f4cf38cc2ace1771a9262c69961a95f4cf50c32c16e6795217d65d6716606b58b6358524432c32c34a4bafa5accf1664fc75b520cb2dce1059d8532c59865a7e3acb95852f))
(br 90
(br 194
(k 6 11 0x2c22365ac9785ad5931ab0a761626b4224764d4afaac8e14e40d897e9898d46c605371314bc25e385cd4e40c14c5672b221e97ad6a9857d1b2d61ee60470ac22be585671614bc4bcb59232c43c4b098d5653f)
(br 218
(k 7 12 0x2945baea11a6a86a8492242363549117450c9888932c55ca98baa862ea2ae9b84d92f50cb0b9a286be86a962388b08892eaac84dc2453f09150d811c21811c6a193b5f41c660828648b022ea44b5aac82fd3b0bf2ce4dd5308150cac840871584174aca322b221e61c9ba6244b7a1a84fc9789fab27d95f26e2c21661ec478a19965857512f2ea608d29811a5585592242e6b08aba6e25ea193b38c3dc9883dcc11aa9b93b0739ee44d4326c7d)
(k 8 15 0x2626b58113f16e4bc65ac20c0b5ab09a93542d64bc6b561604c109bb5237a2d6d4a7e2d6585811814c432c60af2ba84d8892262c297a7226e18233d43056d8126c449aa0e3136a193727e7b88d93f26e5f8a98cb143355130a9a6250d2f1372766a4175811c2b0826cc08d72c470a7204649158581272385ad0588c7ae62dc9b93f4c432c4c47126e0e2a183898252aea0fb584989730a99390c14fc9b11f2b64dc658c7ac2448b09434bd7504398226e50cd519635860850c989c6978ba0b5a7eb08b097d0fb5cc9b85ba32a19ee2864bc6a9371374e5131f5cd)))
(br 140
(k 8 14 0x2ccb099eab98d16108b0918cf22cb755c8d8b08c6aceb597e08dafec38b395b1816156b16b5842f6b09575e5591811ee63463c7b87b87baf667af21572f63c499065af62f6cc9ee0dd932b08679eec087bb1a8b86f4bb99e1ee8bace0cf3dc665670679eec6ad62ee2f6634e7065aae67c35465af614a5f4d695969418a4c87c9aac081fc32c916045ed9933c33c316489772b58d45c66433d7b17d60433d8d5ad1350c55cac8b730e08b9eecc8e68ac98f5e5811812b6b5a86a98b083e4bba860ad9165f96e2c260af21875843055730d37)
(br 120
(k 8 16 0x598d894332c50ca726e4fc4dca189d83056723ea981b49150c44c48ab61869b82c4914fda9061ab64fc5fc5ba6e50d81089aa60c361d2f28655d311532ae5295a1f6132ac85ba2e09ca2e7398a0995e450d171433ecd31961392b2ad8ac8aca722b2aba6e2a6989864d8b38cf15b2b2c38fb02f647a86609390d34fc25e5299e8b9c62b61662ceac8acab607130ca54e455d3704bcb71171672e6b584396361d1b0b398616730d1b2ae568cb54d310fb0ac96b56d174fcbf)
(k 8 15 0x2c5232b2b3869a3e2f21a68b95958455c0ad48d5759cac9614ec23c45c9913612e3042b4608da3acfb06d1572b4d350c3322b5571832b29c87da869b833c488c104da265d4ac93212e15a368c10ad634759f6a18bf05f867ace9d8a19ceab8738bbae6286b38a1ac297815abd89944c22673aae22eac9234e4182ab9390fb50d370a427259d230878ad17eb396155ca98918ad4c44e42465ed3925ea98b39234fc6149c8d51322364e59d0995855961c2b2c394e15b286be85f85f4c6aae4fcc08be962b385f858ace9895948c4ed0f5ac4fcaf84fc5fac233aacae612355d6715956c2f6604b38b148c6755918d55d310cf9a61a6ac82b5131ee15634c60ab2bea868b859c6c4c0862ad634a352b984395964d8d58475a7e4c42b29fab618a2fa1b57b31a0b163c9784c8c55644bc9317d31e4f8b097d2e6b58e716e2d8eb50c43d3b3ec8d)))))
(br 86
(br 198
(br 160
(k 8 14 0x32e989730e10cf3168d891996a48549376442ae4fca958447c47cc30b9a36524d513755c734645431914c4262d89cd525751a913f2e47088f8b32456125414aa1833d431240da70ac23c458419e2eec7b3ea19222c2355370d319e35224a6258832dcd0d5524c88246b195f62c33c91ae62be30d1f46c47c9b98b55c30a2cc911721727c82dd734fd611615acbf0b30b799314a67867aeec59af0deb165ecb593f5847d8598b0b5e199294d485bac25ad8b0a93ed8517d1af2dc6e5933520cf6bd611f6b980a72dce11ce16e2a4b599ec599706796e6a57306796e71a623262dc6a57d17732c5dd8f50d2f)
(br 161
(k 8 12 0x17363cbe829d135ac2c5111ce1c259c5b81229fb225891345c2cc3bc9d82c49745c5b858a2216612e5b9cebb8698fb09b39c55a7e6884649f16e2328b8b997d4bccb0fb07d91a12e8c87d9e21e2464c88a545c1e27b8893225aaee113344b30d10e745c7da7e2325cc9f8fb1a6b59aa22e1a615639d172d6b982acbab1e16a12264cb39a22222eec7855b26156b3a2e898ca8910711228b9ee16744c7bad68c86982eac7a320ab6a4e71636f5175f4cf)
(br 159
(k 7 12 0x13716b584584e12621233ed8111f16717e39c1913846aad61025ad733ed611752c29b86a8c1a2261c4bd730a90bf245235243ec6c47d98759c5853757cb50910cf11b1aa5f8cb2d4244c19a211b11b2fcb51a26989b98729c67498a2e2ceb582c4d33ec8d)
(k 8 14 0x2266742fec19752cd3723e62c1869b85ad1933c2fc2fc67a7691ace1a2c88b3861a6eb092f0b38d8af661a6215f59c2d46185ac2c5115ccd3067996157106468b50b5996c597e9185cc8986bca72deb384097e618619a678a622ce55c30d9d07895730d750d88c596a645116141aa5a9f217e18688a629baa61620d2254254a537a0f146d3116246898aea2220cf5d488a3214ad88f13444440722e8951225d5b11c25a869817e5b96a5850f0b74dc5d42946a8b764c989e213224511033cb53dc5f82d4d560c2d4952ea918bb8b399e306918b092a246585754659517d16e2264bc58a2234c122468f129448c1168ca225d433d6105a99e3c52f654584979111115f4e10235cd445310d30cf6f47c8122529e2988598ef48d1b61d49))))
(br 222
(br 135
(k 7 14 0x2c25aca983065fa76ab84ecba86198342c5d4b755c444316b398355c2dd7554d3705e58317b32660c5ac34c618cb64c33d7b66433c5f8cb162cd867b16b3aae2ce5ad6105ac55ccf5e45e5671e44c4b3b620fab0aeaa08b1838d5330e31644d6f4bc294504be867b0e97ace21630e97afe25e88825e3c96e44461d7d58549)
(br 171
(k 8 17 0xbf262918538bf46421d3711944c30659cb910ea08348bc89b8d26189b9722b64dca52621232e4504a523e16647cc318a18698b0618618645c9b9a617e0de32ebc931352dc88b90a918bca3204388133c33ca520c6a88f98619e47c5fb6e19e21660d610cf2d68f93214a2d667b16a0ace2fa15330d3744c7902fd67262a0a5e19e30c50c67d1f06199eb39315047385bc5f833c8f17e9c85f88f50567061a72bf93148cb105e5191a6a1865d312f217eb385e59716b17b5e56705299ea18679b962c67ccb8b3b2a2e5611e45842f6b0b1650cbc82164b88733c2f667a463e421ce119b2f661ace54a822162f654c8596e63c39c0de618872dc0de618d52fd234dd75)
(br 90
(k 8 13 0x2fc9f93709fab6b088985ba6e59cb5866d1b47c4449b1370bf4fd6154c33c6547d8be9ce4dc39cf13dc1e27bb3e1e2352739890f15f454c34ce72d6c088c99e89a862c226e3c426d231c27b83c97e26e3c5135242fc5ac5f983585410b394961cb097d4bc58456d3713f0d54dc5ec5cace2cebc8b09c24c54105d1c248c079504739372dc5057d0cb48c7d52423e9b891ace27eb08709235255311919e232c78d796e34c738cd9f631e9b88b87b9c2be87d97d5ac4bd4150d75)
(br 189
(k 7 11 0x91830cf10d130e2c6baa32376be88d97548d490cca2254c355754dc1ce3c5130f12c45f93126ead8354f10b70cb45c678ab2d6be833d7d39c3dc89a6e1ee15e3dc65a2e59c538bc99e8ca8623616ea185fac22924dc11732d7959c21617e67aceb0aea0b3b725dd4928610b59d6126297846d490a51a24c4598e719ea19612c541)
(k 8 15 0xc78f22221326a85b98a3724686aaea9b8524f72ea0b12b65247959d230d7ab615b355370a5524a1861a6278839d4326ebe8614bb98f64c326b3ade58c524a196232e59ca19615d54108ca863c4336d8a922ce2fc7385ba6e29291a7e28659c5bca1ac25ad410a19675045f8e70b73c49b82c29bb0aa98d7ab60b156cb3a461e22cea0afa9c85e4c7a322b6525230e28f263c1e5234dc3ecb59375f4326b09770bc99ea196b504292528295af56c35543143504315313c5750c105ad5b4fc2ea584b5b62a99490fb232a18f2117304698cf0c15257d07905d4cf1763547950d4104bcc315b354a50d550c989e237227e50c2fd67504738ada4637230ca0a6e18f50c1f27d867a82b3afa14a18356cc33c5391b59f)))))
(br 214
(br 156
(k 8 15 0x63cbe8b38bea86a0848d811c2505b91e226e16e3ec8d18f1af7355f08d48c57c30d236e417957d9f50456cf10cfa82be8fe0510ba6084dcaf96e444be9231363c83048d18417c3d8cf1f25f4990ada263ecbc9a906596e3026a8cf15b30d671131134dd9525e32aa08fa2ee16e9b8a1a3e09557d610cf5f459c60cb3a3e50d4138424c63d5f1855044082fd7748c2a57d2e4b507db5258456c56d372c22b6af96a2b62ce91b722b648cf10d11f63c5430619f258463ccf30a48d410162708b9585415f57b)
(br 192
(k 7 10 0x7896e162919aa64c59c445370859114dd5b0c348c44461a622ce97aa61614dc1e4cf8f15e44bcbf8ad922c38e299f2467d8bf91111156c2b69bac25aa7e0d7b1e244cf26e2326985b9ce1ee1e4c886796a2222ee8c9a616a738f15e4156355770d539c978b73ed43)
(k 8 16 0x54c31e3ec465af19b39c4647dae64dcdc8f11175f4bcaf61f60f15dd1732a5e59f50c64c5ed4350448c3c48883c51b5ed312c216156cb3a7615b0b7584988f22c22c248967262468f115b07d1c2b096a31e2dd7f0698a74c5114fc47cc282c45fade1f24fc27e5bb26b3870af6b0a8232218a7c8b71911910f95bd1339c3dc4fc2e4b12626982c58f3ed730689ce22239cd316e9b82b6708cf1b4608709f2be8988489ce78867a82a1b620cb5046549b8549c2b08b0a5e246ad848d951721793845cc70ac21c2d48c79232e4b51e233e2c270a829f86c5414c41c231ed88c79f64dcb51e21c28c9410b09c26a57d09f8cf2ee4c58f03858f26e5a96e26ebeb3e35e4dc78833d417142f28c94135e4c478b1e0e13eca08b95f57b50d75)))
(br 192
(k 5 7 0x16715b13b0d4a72b5ace2b69baae0da15b3856b1f218a738cc8d333d43)
(br 190
(br 112
(k 7 13 0xc3867acea496b2b64dc2cea0aae2ae9d8bd95750c58431e8997b12a2f6b3a8614325456d3755c30c678f74edb1033d435045844dcb3aae56c31436a862ce9db6258833d672c23622d4b3833db15ed431612862c250d572a455c50cb3a82cc8ab97b56c5054914315756d375d40cf44d431410cf34c33d571672ae57cc32542d667ca08678952d5435d45eccf836a862d65e5572c539)
(k 8 15 0x504186ab859d574ec585416c46c543058567061ace5886ecc30f92462c45bace9baae0618b5b9eb3aae47c8d96150445c738f91630b155cbd94133d4314103e423ec1ab661a6e10b30c2c53b59c97823e7cace4dd4155c47c1226796236267cbd858aaebb8678e716260839c7d98a7ca8612f5ec8da92cc833c978a19b159cc1af60cf3e430c67a8257d9f09787c92359cc1af617948c7cb3e26e5fcc59791835848fb6e05f9f248d6730644c24634962d8aae078ace4dd570679135dc598c11f2a1b329cb5219e55c3ec30d371a467d39292161504ad9432e575))
(br 156
(k 6 10 0xf907d33c3e4b72222ce2463ec9bb3e1231f6adaf606197e9195f55c8d048cab9751e5a90790791fcab9236547082b67d937123744655571e4a56e41864c8a99671823445f94a13218652aae0c34dc2955b654f1)
(br 186
(k 7 12 0x10f052b5e34cbca4632a4c4c386aa4614a879e230e65519524ab82941af5ecc348c30cd8aa66a891ab62b617e918919311235ec48c8fab661aae9b83e4fb1aa33c11767cb598f3ed910abb227393716b0e133c5ad7b17b19e529574642ee6a8e73c5430dc8b91e4d49310f119514a4c59135e0a9655b90b729c48c3ec3eca52622e47b0f129db11fd3f)
(k 8 18 0x1192b64dc16b4ed19322ab81e28b9192d63ed7b1af2e6cf93732219145d5750c43c46c4651161cbca920fb17e9f89fa6e26e34c918ca9312fd5728618724446c61cd993f2dcc79431774444fd6b67c54ca4a260c34dd570e716e3144c8af93721e55ca513b2924fcd560c5ac2e8ad859cc31aa9b93f1232fea49432943543542ae9b9865297227619e21c599061069b84098a19e2f661a92ca82468daa619ea18c1aae525316e42dea18315954fc704c78c78a555c5ddb74c5911e44fcbb95b0c3a2222246c6f5243dd4314326eab8a49312862864c55726c30e5f89ba26b08db93b07d0b3a1e5289197761c61d3152459d570af97759c59d614fc44d437846547093f2620fb46c4dcafaae50ca509894927e4dcbf0d31f64dd672dc43d6b6e42c29f852a862ae54cc7a62c891a1864fc30ca5052a92354910c34ec1831a26aa92bf8122ada7eb5889856c91a6eb3aae14915717ea9986989433c5b1))))))))
(br 70
(br 206
(br 156
(k 7 15 0x29c1f655823c791a2ac98a0fb2eca508f2fc27c2fca5061d372b6c1ab260861432ab99852fadc8a1aee226b0b26173294ad97766456ce10d10d12ec33ca90caae645c7d96e1f6538538d129459ca99772be2462c2ac91356cc315914a16e5397ecf8fe25e22e30c70ace2a633cada2615b294bf5ec60c48cd10e12b22dc619f629ceb048cd160c60cc30a52fc8b8bea261e24dc30c8ba46b385f51756557)
(br 198
(k 8 13 0x5f8cb222222232678c36f445c55ca199e22e658b5a22222524c34c42d655ca199e2166587893f0cf50d170cb44459c645532b2095122a988788d92216e78a9238986528618f725e2ae4fca19224c83ec6451314a659c22b23c26c5110cb18314ad88a90cb2453f2ae2c29d87d8f108c99e39cf70b72b24a888a26a19a22ce12359d59159464122aca6e0919869baa60449e2528991c21c2688618b71a92fc68922122aca920b73ecb5834577232cc8f1122a18d889114345cb58fb4fcd5)
(br 210
(k 7 14 0x61d37332ac84bca717b0c105bb623cb7247c61c60ac261856d1b25e25eb09f60c1254ad9a230eaca922d61829baae22645c294899f61f6cf897b22060a2ebd8d10528d5182bd9f61a2738689227b88bab2a18b58244f76c42d6489614bcac8688718bf0fb1a2608538fe5287d0fb4c43c460ab21593445f8b594e182c3922cf84c96b1f6159244d13ad3f)
(k 8 17 0x2a64fca18ad9492865ad7b25e1434dd590c19822b26a92f61c18752498a5e56c4bd592d687864cbd97d2462ee8890f61c5ecfb17b052af67ba862ee2f67bad630eac8a48a1af643c758c3aee97831659d1b61cad9434ec22e22eaca865ad5708797b61d3766430a644c7a622628996718f2869795f2c24ec9b84dccd8fe43c57c2365298648887a2221e4445ba62a48222e8a6259cb095b1534dc21e8889b95b12f2943dd2317744491525870dcaa62c29b842cb726221e528f111b19535446c46cbf22652b72236918c38bb98688a9208b9ceb98c79f61c2be93750d7b068b721176e4c10cb0a72dc2ce2fca53547f1433ac42c688858d56e49115f2fe5cc989370cf1cea1aee2ce2fd614fc5f4b095b1672be5f830491ace06aa4656cc32fd372262ce978cb9374c445d4355db1))))
(br 190
(br 98
(k 6 11 0x26e56c30d616c4b593b55c30eb09571730bf0bf6fcc2ace22eb08c296761d39276ac8de8b09f66654916b16733c56c56ce116e1935ccbb99e31e59c97ac2073aaeac8b9a5e244c145d43)
(k 8 14 0xe13022c459ca0943061b021ae70962d880e235d1b384b51412860e2c4826ccb2e62fca0a72528cc9112c205aa2eb39414e45044ed676c5850a18a0b0a6a5b131a1ae55d8118f30a30258a72e686654909c9f6ac9821112d4584599c22ce5b838cb50d2a9245c2a56b12f5056133c1391ec6f4b72a4152b0a92618a48b0a822ae2c2a09594e4cb1593020cf17450dcd6c44e438d2f1c4a50b09496f4990adace26eac88b8e71f6a18cca92608fa16b26eab8b0a82222585490d308bb4a608b099e6343059950c2ceab867a8622e30d614e45ac5ac8baae2d60b533c608a545d436044e44c86b9822cec389c8305390a4a5e3529c932619f6ac81c4c307133c2826b830c7b28259ac20acb0a9c85a835c504af99e5aa722a56123c2cd1138495))
(br 74
(k 8 15 0xaf8992d6504cf1492c25044c98626e59c4ec45c85a7e27e4b8a48b3a76678eb30ab08b08b0a82b5859ca4ac24c5890a48b0a82b9839ca0986598a49f6282718a4861ac25fa5e5b845cb996e1326884c859a32504cf0b7099564d350c3840c31c53114a385b105293130c678e162429267871181584249312c418b33c6b962246619328d8624465d913f292e6830ac2ca89b84dc6955c1a234a925042d634a86092092ec8fad481615ac99186368b09371372ce5853f0bb50c890d32a6c2b022e64dca19852923066bcab9676c478991332504a50b58fb183504b30b3294e10a19492642243ec9960459c55d37286309991a214a614f1564d5)
(br 194
(k 7 12 0xc31525f821c913445889889fac22c2a09961a95245853f0344f160cb0ab25042ceac953282b59aa2764fc4c47d852b0e18661cb72b2a483bcc5a922927d973262a0a5e0a9a620cf4c549078aa625ea48afa265281e252aa6b3b620b5a82564910713856107da92564524b3a7e1221ee8fa826a8ac94904896a9f9412651b073459db154d371b14c4665590a91bd262d899952511)
(k 8 13 0x2223026a848ac22365844fca498b444292529aac18cf81226796a8d89894332c245111aa7b82e8a09529789b8888d55244c557286898a1891aa622247ca185fac29f8444a94c59106c5490914c51b2c21615249b9312dc1ae8b8d118f2d667a860d31869886b861a62a4869a86889621ce19159ca494333c226e68d11c455c19e1a2739eea192f2644fc5251305b99e32c282658a096b33ca94bcacac21597841cea18d4a6e1c254931137295911ad1a9644b512321e35c3064bd4930c5247b9a2e6a221614fc4fd3712f55c322d7957332a1897a822be28673937246488d497f1a959c50d91091585591593322461742bd5916e488ac912295493547d)))))
(br 62
(br 190
(k 8 14 0xc115b23e2464e5672ea18689860cadace276cc8dd8539192c2b384d8b3ac2306bc92a44cc34dc2d473a5eab832d2313961c2e69c9613ecbc89c8ce96161cbc827291b3e55cc54dd590b098a0c52659916a12f30c584e12a45844bc30d615d4c11bb37a4bc664c6a2217725ede897b4ab088c8c6a2231a24462ac270b0e332bca9218216b3142dcc10bd98a5e45aca91812ea6099e1591ee17333d753045d44898d35c132678679822ec33cb731517464304b50d715b19e8b8564ab889af62aebaa2e4bcc505597b45c1ae8b96a609ce2b61327585a9821ae314b70c53e416a4786296e708ad8e132cfb50c07b96e5492f16a264b398616635da902c259a36618584254d72a4b714a7085849cb5206bac28d8b73844e4ba84bdbd584a91190e34e4464718e2528bc9613524c99e1322dc4e44c9862721663acb396e4bd612e45d45c85ca5e37a584a9179292528678deac22eabbace17759ce132d41)
(br 140
(k 7 11 0x5c96b50458430d4908fabe67a361520ba5aa2212aab8688b70548b5444c34dc2c2ba8ba8b3ab29b82554155c664aca926a8b097f11b1aa4a85644a9613545b9570d52aeb5ace9d8264264559661ee2ccb73442445b8408e211363c59a2212268899059853a2659d1113b2dcb595267816e4a8b30c9a265a99e22619e2e425caf1412cc955dcd50cf3ad43)
(br 160
(k 7 12 0x9fac233c584c32362c2262528b532c1c2528b935404b9867cac246c524b09aa05cb62e682dca9644ccaea4a833d3123e352644d511b5cc236b996e292658b997b23619e65ac223eb581aad9aee2ee8b8e299e39cb5a867b8d498b2860a9362988988b538c4c5930d56a573197042ccb2dd735240b5b16de99e0204a933cb76bc30ceb5852f)
(k 8 15 0x1ad08796e5ac9192a14326450da91c226e48b2227e2624dc264fb60450d9929452455c25470a865646a4c1a7ec89a20b74dc4dc7387d9aac08738d5244b90979432dc8d8718d11c41c2d486784dcb73e49fac2067ac22e8a532c27eb08e226e0e3605431436a4245612926a8989431a94dc6554913126ec8a22fe88d870870a360a5224388659722e6584a49c218614e4dd112a487286ba81a22e888aea32c6aa924ec5cc32d3123ea983ed3f2be4dc9dac21ce3549ba867b8444b08cb236a489baae0e76443553750d1302dc38ccf2a45d05cca910f444cb0e2528e11492e6584a9986286524645813552f734b5))))
(br 96
(k 7 12 0x16126eab867a862b250c910c309cb524c84cab209bb52d8922ce8619432b2588585391672f256d3708cb0219e788fb1ce2e5431672c24dc45d435649509c93756585185159694ba81592c4529f661cb0b4a4aa920d213e13e7384654333d810cf2445587d9810d226c489621565c861c7d96a34a55d79564c5)
(k 8 16 0x19e3142e4708a50c31791725f8708604708f22e4c52d427c7083ac679c25a8b92542fca555c61d594e43842d4e70b096a678a550c47c246b3aae1ce35233ec28c2ac261ab21ce1f28ba862d639c8b9a628612ab098523238ccf06792a292565851729793207092a29d410b09f62c25984a89726cc30fb35c3ec385411ae26cd305f99e272504c30d3384710e111733ca48bca761f650d393141e4585590b12b29c82ea3cab247823c175505611e4b318a1412cc62a722764e4d73844e41a6a193b2824e4e11c4b51b10c3161504b12441c242cd7091272678c30cf33a292618618cf2544e5851c4a50a19f22ce2ce9d941185524c306b96a30a529190a51627199e4ca361772c21593024c9364a85646a4c096a4a9621376c42d66c543604a48709a93025653931511))))))))
(br 160
(br 176
(br 94
(k 8 14 0x758759720cb2e53f0d71727c8cf13913916e3a4551342e41323a455195cd05c8e9155b50588aa5d4ad0b38f7204694e902bcf72046d4de9a134a74b520921ee4b93213925cb91f416ef28cf03097e748b911b2c4cd0d2a723ad851850f70b323c6ba363545b8b90c2aea334cb0b12ea569c20cf3548d85b9f51e527e1966795a2eedaace39a3b26947d334d086c5d33422c58513f1d61a562c598c49a74fc54ccf1d65dcb70f295a196bb9855f430a568831663ad6b1a536a615a12fc91)
(br 117
(k 6 9 0xbf16b306264b10b317e162678ca8b5058a92488b935cb706797e6585d537055ae65984684690f194d70b92fc234cb3346545a84099a2e4e9)
(br 124
(k 7 12 0x6196626c6540f261ace568aa0c32722dd6708f0792dc7b88f9d25a8fa0e91562bc598fa0b31d238c7d2d4524ad35411b1e49d07b94e35c275672dc2ccd515a70816e6985b90a1867482e9aa3097204e96e5c88d16a5f83e8328b71c532a268558fa2fc35c13e6b8ab2dc8d1e41e48505b91a4086548c9ad2fa13e2a8f2568429b12e4cd)
(br 159
(k 7 12 0x1626a45ace117217516259d950cf195354688fa0955d4b39c210b3441f4cf1953542162ac7d32c16e589673859f0e71c26b4694d89aa634b91fc19e3dc1e4d51f45d4e10d53a433cb5ace2e4b506110b19ecf99a2765cc2046a85acbf2e65bb3e19e23e33cb70ab32c3bc659c2354cd0d09855ac32d0b59c91)
(br 103
(k 8 13 0x654b10b13842045a86b4b72c49119516732a18962c2ceca98535a5890a4882157508514924567384ad0d5342292569851391c21ae15ad6985244b105ab2a15eda88b98f17d1733626ad955dc910c7922c28c282c87924ce1091685672340d1255950953547082dcc793b6542d445cd568463c42cad5f43543d8cb0792dd772d6b386a8204d7196354b53dc7d023c8d254708b385991a1566a9220ab2fc8105b8ca5887083e91a2ea5dc951628d82c479102384384912b4cd)
(k 8 13 0x32d6743c54cc183545b9622b45ab627087d9675ec0d554cb71834ec355470d559cbe97216e4ec2dc5f8c30b72b451c9d9aac1863cb759c659222ae384384cb1ce10f68455d8f19651c3ec26c60cfb0915ecc58bd9962e51f07498347cb385a9ee3e96e6a88785f51b47c0f747c9b2dc47ccb0cb23e43d6708f9732dc59ccb2fc1723f8b53a4c35dc55c878b91831d212abaa8e17eb58b188795760cbd91b0cd30659d3b11f5acc31ad19a2550b09539c266172d8ade62c356a39a710f2de5bb0616a7086a8e15ec2dd670e10e159d6b027cbf2dc65922c28156c79476ec659572d610f1ecab91b1470cd43cb99962ceb598621e0fb60d1f09101a8ea6697e21e6a409569479334254b388799a3e8669726a96e1a255c2b4d539c2ea5cc7b96763c32d6f0cb3bce15dcb3))))))
(br 164
(br 141
(k 7 11 0x15a5bc0ad33d955cc48d7b1231235ec6bccba8e0b133ca385cdaf48d57131173384b55d42c6bd9731751572c69199e2ea618b7a7657cbf0bdac628eb797311f18d5cd5f3dc1f26689896a185654d51627483165f8c59c617e6b96e05b922c28779c24b8ca85ba7ed08b989f0cd3bc35cbf0bf3ed230b71c298826cc30cd0d51d25a97e17e7d85cccd0cd2fca70b738c122c68ca98638cad3e583)
(k 8 14 0x1860678b7059d231e4c31a4ad08730a0ab4cc0c29199a569c22d430c10e568d21952b47d2641f40992541f47948d951231c23623e9855ec15a9199a6a85f4c196e186a38be99542ce95d451c2e65fa461232b42b4d1af665c48d730be95a42d8b5d448c5f58b1231aab9b3e1bd0ad66ccf06795a0d52ecbd97e91ace2ee1226794717519b2e615ac4ace919961aa5f42cc6b96748d8306cd8b5dc48d7316f19517eb98ddaeecf8d99bb17d5ccbd82fcbbb662eed387ca16c5aea2f62f68589197b5f45ed890f9342c5ace16619f42cc59ae47c7188face1d65fb065b82dc619f21f23ad0b3a557))
(br 179
(br 156
(k 8 14 0x18b0b10c32b5b16143e8615234ccabb7a06b88d2c44e8bd0b711e704b51c15ed850678b51b163d8535a4a8c28e092a2f65895a708d09851e535a0bd67c17ad8b1e31e2f5a1615232e41560d5684852e44684cd7d17d68c8f885085614ad0cf2ae0ad6c4cc862d8f614e12c45ab6a2ee16aaf82d56b30a16abb98616ebd8bb8b11771ae2fcf945c66c2fd771621852d51f1a155ccf0d51e52d41ae2dc4d2c44ccf2858b0a56815a2665fb6a6fd7d312685a30af0cb166c28ef17ebb86784c9aa1aa5c8b115a42835c65b0a2ae21cad1852fcbd48da9)
(br 171
(k 8 13 0x17a23e6189d97b05bb165acbd99517b1962f62f4ad5f5bd0d785a91e655bd18b32d8f07919a2f64a86ab6ad099e0b75d45ad991b31b35ccc796b18b1bd47d7d08fafabdb5238ad09f219611e63cd719e1aa68c378cf17a214bf0d11aa2f49916234665467d7d2de2deb98cf8cb0d1b129d97e17ebd9832dc37a5f840b2a6d41cf5cd9519517ebd8658cf63da9063cb32c45fafa33631edaaea56a4616b30c5ec17e8bb1617eb598f2dc62c2d59512366cb598f32c60cbd98f18f2d62d6e2832d95195714b762c6eccd8bda4632eb598f1992f5752b531)
(k 8 16 0x196bb8c58d8a165ec6c4b361442d3f1b516236a5e84c4b52f6618918c79c217a6789198616a1022b4bd172385b532c0919969885686597adab622ee2e691a661774c41f4e92d4bd96e0e132c5e8d08385c56c58f03a8bd1c25eccb2dd8507086edb16158f12611e18f615bb48c48c48d8532c2e6cc870863ce1615b11234ccb72f66aaea1892ee17a5f4d09776a46a5730bd63d231891893845ea7e16a2345682fda92f4cf1730bd33256a6210a17d48c9f83499e568b50ad0ad24433c2ad232fcbd6d41865c817ac788533c6192217a70b0a38215a362385852f437ec282c5852f5a90658d111e2fd231f233c614b312a0b92ac578951621f2708916d48535436ad08d88b96142d53f0f917a988b33a56b)))
(br 155
(k 7 12 0x19a85863d8b36217a385b53426a824670b62c282e6c597b2dcbe8262918b999a3165f96ecf862d9f19f3169895a1951954c44c5a15cc17e75b16ba8334eb0bf32e10b655733e41a1655731735f4ba8b9af6619d2ab836ab9a463acd08d0b0a1235ccbe8da9995d46d59506a5230bb16e6a8c31aecfb0a588b98c7a667b81735f4d742c6a97717d3423acbb9867482e6c59632ae0d562d7718b5ed232fd39)
(br 152
(br 141
(k 8 15 0x712d4f70c330ac185e9d23341662f45a8b165c23e619d22b865d6f2ee5acbd9062d61632d4bd8d8ad619e63d5765d750ba99e16ec28c28684c33a43622d5855d56b68c38a668cf1d20b166433c3849519a0692dc38ac799533c7095a15a5eb6231ebdaea05f97a2d4342385c55d5b16142e41f23845e8b96c5750b96342fc9173417a8b87b96e19abb866a4619ac78919575d463d6b20d731750bf2de2ea2dccb45c2f49f0c197e2345e9233343342f6668ad2d65f9f215734c919620cd32ce10ad0b555c4a8719622ae5ec4899a0b15d4bf1631755edad33d8b)
(k 8 14 0x5e8c695a334c28b7826cad186b98618b961415a4099e0872b4e10e315a0e26c4569a1332b9843b0a5eaea0b70214b915ae288d5acf91621ae1171c5752f45ccb186683897a34246ad6619d20b5aea568334b71830cb5d45e86590a5f85bccb1f22f4e919919916b67dc532a1c52045b8679f239c7099932a2f5752b58b02b58d71419e65b3e316c1848c2fd6b32a569a15d46c419ac6b8a18b60d950b79a1162ca85f91f60c214384bd665752dc5acd498d05696eca82f4c3684e95cd57))
(k 8 15 0x2641de56b1619aaf8598af9ee678afb0615a186598b59ee658918c69833342b59f55c1ae30c658b50b92b5b1185664ca8cd5d40cd4fc4e4ab8684c6a365d4b5a7e5b8ab8b599a2d62dd752ccd50b30cd2eab59860588bd6a4669d275830cbf05ab6a3625c9953a46a42e4b59ee1225f85bb2a6a8e6aea2d62dc734d516b0c355cad075b9aba99a7c83622d51b17728e9cb2a5acba82bed48cb1867485eaea1862ea7c95a186588d20f905fba26a98960c916145ec2f5751221952c4d69750ad2ea2d66a8b73357333d1f))))))
(br 140
(br 159
(br 136
(k 8 13 0x5a8ab0b532c5f87093e1a2738c10a99220c15e55918b3dcbd0d305596a7085597a1aeaf870aee3363122f56b0b55dc5ac31ab599b2d45ad5b1eccf59c2a6bc98b0b58cb2ac60ce709133c564bd3bc09916a2f5a35e42a65e9ee6b83d867829ccf2f56b0d319e2ccab59c6bc26c952ceadb7e0f23842b4cf17a15635c1eccf0d727c32c6794e04f9565f8156c597e678539661662f4d7196c682fc9b15629c5e4cb67c910a71c214e4f85399e085136559827599a19659cac8bf1592fe5cc5bcc1b1656c35c5face17e4a85f83d9ae236598bf8e12ac48c27cbf26c29ccb2b66692217e11e2cccb17335cb386b8c69772fc65b1656c7f062ccb2ce30ead91e14e3e8ac83c93659cd72d4182ba9590b52fc0de488c118329ccd3acb7)
(k 8 14 0x1a91732b65b822ace2ce6699e0bf2fe489730b559cf90f71675646697a2b23e414e7c99a2dceb0cf0559ee2fcf90f95ac33d671d60a709f3accf1562f4cd0cf0678fa384b51770ca98a35d533ac1e4234eb1c21663162e8599c24898d33454c2e4489562ee75848848a2ead856c6358b13ecfad65f8c58c5b1a17eb5832a608fa5a9ee15631ab59ad177654c4ace5bac20bd5ac2342dd6b33c2d6b08b096e1225e99a2d62c25a85b96133cf71852ee66d590990ad14e6c4669c214e172d896e30210e6796a1c22dceb5d4cb15919e2d65f85eace16e07d264cf31a2b25e87c97e3f8d48e11851c24f8ab1832b22fcb396e0b72fcf905399a564cf0b705f96e17e558a733448cc183ed2313257c56ace5e84f84ab12584e117735a564cf6342ac918b70bd19e5f8708bf60c4ab624882dcd30b72fc5d4cf17956435cac84aaea7084384195f2fcbd2d51b))
(br 155
(k 7 12 0xbd81823ad7505db0e30ead99a5baa60c30c15d4654ad99a59cb70eb0ef5ec5bafabb8558608bb99a5bb1e2a617e2cce70bf0be92a2f65f98631ab38ad89f3352305ea4617627c27cbf39c5d427d7d06f57cc30ef2be0bb1d64c9ce1864f8bd564c10d185f57f6ed232a662c54cf90a995f1232a62fc4699acf82fd530bb2de73aea08d48c619732a6ac9d62fa69d5b2dd57)
(br 163
(br 172
(k 6 11 0x1966f4918bcb0add816a3d8cb5e41debcaf6d18c2b2e246336bb84ccc111ac2b3a18168ccb99d55c60c6743055719d32d2319f2f6c2afe0afa46bc86b9770991c36745dcc130d7f0af96ac2837668c992f657d7933d1b)
(br 137
(k 8 13 0xc319e19e1ae5a8b78cf5242fead8ab2d6578dda66b0855847847b76c28d584db36bf96b19b2d6bb85a8c313e15e59873b3ead8b599e8881a656ab62b659873982ab85a8699c23865e813e4c8c55fcaf98632a2f22be56dc3244cf0a48fe33c1af2f2618fe1562d4cf26426c1864f8ad99ebb98a16aaf82be618c51664f866843af238cbe99e19e37e5f58535c916c42fe4f84f9a635d5746c3042a6c28c4ac25e857cc12fe618708c32d65987087d93e25c27cab17f09f25cc30b598687aee2fa5ac6ed6133ccb)
(br 123
(k 7 12 0x6ec304bbafe17935c5fccb2d4bd85a86b8c11f25dd7f2f68d8998918c15fc5e57b17b46d9d17f2665ec5fc5fcb52f68d82dd7f32d851852eeb58bd8bdafe35c3ec30d7f0b535d1b17719e65a922fe3ec18232d7f1ae38cb5077b065fc3ed774cd61)
(k 8 16 0x1a60fb23e4b87da465b8ab9661612dcc507d9ce6085848f09716e8f8ef15b0912ae8f98213e2b6d79572cc47c878c15dc2be47d1b11b2fab0911614c30cb2f646c2ee7180d691b3a3146099609b48cd70b7186bc8b59f2bf8bb855cb59867c8cf47c30446d7719ecb8598cc88d8b70c332db10ab95abc8679826288795ead86c4bd9572b446d9d059a36c4860d572dc2b65dd8915a166708b732c1226b95b06786f5dcc39832cd1107786f15747cc30c30871664f91a0d746cab96e2f65f4bb8beab6678cb97f2acc1524384448b711f0892cccb0c31492cc628af56c3148d8ab2d62b65799e08d30cab8ab2666088d96b2fe30e43d5b1a635cf9584cd))))
(br 164
(br 136
(br 187
(k 7 13 0x39c678618af1de19a538fa19611a618c13762759d0ad8fa5b830d7f06195a29c578f62b65bace05790f30c7389f19edd8618654ad33c66ab60be986ad8ce18b48c7786193e57c679963065f40bf2555b624c5889959635570669d619a658d7b1635ead83349b2b65f9672dcb3)
(k 8 14 0x674c295b1631d60cd2fa5fab637ec29860952442346199a385890c31d62c6c295617d59c5fcc397317f2b631ab38ad97f334634d195abe9860b32dc55b062fa2feab93e1ae0bf46c2fda31955ec0ef70cab62d670bf2ea32a4a85786197e33cbf99aad86b8c59672bd63625230b185f8d715e918b1b0a2ae7585f96756cc30dd95a56cbd8beae62fab78d795b59ccf091aae56c9f156cd83052330a08d614e10eb0b330a469560e2678678599631677d4cd06099a55833d671ae708d8b0ac48334bf1962f65ccb30cd1666b8ac8244d72d58527d5f0c30af07d2cc4c84696e688918b305fb06ad95a2e662cb185f8af96608d2ccd70d72dda3304e7))
(br 141
(k 7 12 0x346ac855c5f8669221c25a9f25b80bf56cbf92e16e5f4c2b5e1672ae8f8635952dcbf85edc909d6057d3e43868f95713e60b06618678c30cf5f45b8498c495619e4f86796e16e60c5fd592fa61b0a1ee352be8beb0616e16ec699a7cabe0cd624cd831a598b76255f17d18b57c5d55b33c15a26c5b88f33419aaf966314699f22be5ec66c15a5f99b635670acb1a59d7f17505fb7eb3b460b333c5ec68d892fd5b30d23)
(br 171
(k 8 14 0x5f4ac95f0bb19e19e5f8b348c44c9197d17d59c14e3a92a09f1d40f23a966668be92323426c59ab2618dd88715f0bba26be857c93246c1875ab259859976738c182b6bb9663e46095f5f444c44c30cb35f45f58303e4c35f4bf39c2cc2b662ccc97b23eba99f5f4b399e0cd56c33a5faea17e59821c5f4c32fd6748cad05f95f0ada46be86755917e17e91aee6185ecb9ab22b215a91aea6799631657c5ccbe8ddafe59d231bb0cb62d7706686697638a5f9f248d8318b1831c64a8af98b3062be60cbbae66684289d15f2ee1c61f2c5b06564912fceb19f0e0b1269d231a30cd69c5cd9f34a11e70b063326ec6bd9f1a75d57756cb7)
(k 7 13 0x2c62b6be8bf8e75dc69cad97f2ce2fe498bfaee618b399e17e3dc17d33460a6656c3e43e47d2d432a69c6098530c9115b12270856d7f3ad831810cf1f4254c5195304488e119a1732ac38461ab63ac8719d19d7d4be99562d772dc09d19a91aea2c6ac819a31456a46ba9c257c58cb985d49d132234334ac9c2bb95f2dc48cbe95f33ccb))))
(k 6 11 0x1755e4b5ab66741c62fc2f266ab6888718619111ce1865fab60bf5e465b16bab5e15b1825dd1165c122889592eac2844487b5e3bc2eed78889d65f8b70bf30561)))))
(br 190
(br 155
(br 156
(k 6 10 0xb99d61674cd8509197a5a8b39851235cc5cceb2eecf8bd8ac97b42c6ccbda4623e67caf8afb422f259d23075af273ae63ca6bcb3b360b142c684f962d57)
(k 8 13 0x3e4177564baae669cbd95b42c2ee5b867cb117b59c74a1618a2f46182fd7716663cb195b2ce5ba760e92ce5fd0b27660ac21f21f273813e8595f3e4c30b318a2fc2fd790df88730d6748c05a9626ba161f24f84f97a0b31162ec619627387382349b17519f2c4ad30c2fe67cb1066962186468588cd2f49b35c1ce5887391a18a3e49f2fd2330402349f48cc130c1ae919f20cfb525891313b336ac9ce4c89d85d85d8d32c434c2f4eb25c6081bcb12cc16ab997b30c3e45ccc30f925c684c127c2cc34cb1186ada167489d82de4d93b3ac72c6cda11a169d730c109b3ad8b0cd182bd86cc47da70cd67d732ce1c6bd869b167c8d38cab7662d5b42c1b333eb9ab206199abfb760d75fcd7aea2f66ec9d8d3ab65f84ecca98d2b4b98bf59d232dd57))
(br 157
(br 164
(k 7 13 0x16a34c618cd0cf86b9d287ac207790f19a33dbb16718d2ccd31ae3d8af858a1e18b2fd2312356c2c46192ed3857da71772cedd98219a19a5f8699d22b66b8334bf19e35d8b18916258456ace38cb74440b38c36bd232fc48cef2de33c2fc2fd6757d1b)
(k 8 16 0x15ad8843cad17ec182ae69a1674860c5faae608604b734e21e0ad43cbcb7616e6ecbc8c32fc2b4d333426c2d46bccba1ef299560c3342c4d316a7482d4e9615110589776a46a4bd0b715e16e2f4bf0da8f8b52618cf17a568678568bf2f5854e434ce905695f2d42eeaf97e05e85b97773c5897eef84a87098132a5686045f92adab769182f4b72d6c2a2215f2d41666197e15a3462445a98d1620ad2c4bd2fc1c215a58b52778d70599dedd8bbb0a91a360e133c2c55b0438c48c32dc31ad099e5fa46abace0bf15717e634b306697e1c6cf99e053aae7086796ab38668bf1d2ad9a61d20cf2cc33cbf0b330c6685a8de962162d38e135d1115b0bf19a5983855b3166b96e8782fcc33ed61))
(br 163
(br 143
(k 7 11 0xb08878abab63acc302b55f2b6618cb15734cb505b97b2d632d0f0d1a366999e1611362e4b71623061775fd9716b0f960d611812b42c2749d60e9584baab6618bc8758de96ab089b15a5e9f605885a9d215aca9867d8b5a1e34c1a643d1333d85)
(k 8 14 0x3341d65e8e14e4306cbaae30a8d87c97716b67c34660d9f18f6049f35e3bc2cc44ccf07cb1e2266796a2d6cf95734c162c18ad2d62d658ccb07d869b027c9d287855cbca2635c63cfb39d61066d3939c2667d87d830cb53e475b063c6b5ac248d7f0779d20d7a26678e916b2bcb52ae0bfac2609ce2fe1ce335571832b46bcab8ad5d4c2a460c32ea2dc2dcc5175304658629d2bf8ef3ec11e2cc66b061792b42dcc519e2f22dccd55c314614d33a42f45b8e92ea65a1ead856cd318617732cad8658d365d752fe22615abf8246dd9863766646ed9b34e56ab6056ab632cbda1ecb85eccf38d5706bdbb34a69d5b15b3ecd5887b461f6c1ac235e07c98517f584c32d46157b3ec5ecab19e15a0ab93ebf8cf6ecc2a462be33cd346d49))
(br 164
(br 171
(br 145
(k 7 12 0x4d826cb135d9b01d661a665f8cd97732dbb06297e26c33e4d9aec1817e619362c4654ad0bd99b6bc66d7f0cdb522fe336d7b32ddaea1812fd8356c2cc6b8cb0cf96e568568ac8dd9865886fcc33e43e4b72fc17ebd82b4b166ccf59c30c5985dcb732c15a5996733c3046d4b10b516260c33cc133e3585989b3344e9ae1f22222b4e719e1774cc5d55b30cbf1c11c160ccf97927d73)
(k 8 14 0x588f915933c61832d8b17367c62d132b25a8694e2b5e6d43e460b5236ad0af61a53e42fda160c1c2bb85b9f2077aeebd9860ac9d65a8b30912ea35cc50ad96e658b39868585a99b085b7a5686f567042d672b4b521c59c5b92a3365f8709670912b4b11971775cd59199199244cd33d0f15b16215a0b556cb142c56c2f2bb95a7084b9861322c4234c519a7c84f84f8f2236468ba96719a5699e6983ac35cb309126cb507d2b26782548d13a6185dcc5175226618cf2b416a2cc26d5b254b706196616e25460cc505998a30cad56c11e5b8c53ac2b4f90d733cb10c50b14442d4569222dcbf17716230644cad09518a2b44697e2fe44d61304e7))
(br 175
(k 7 12 0x334604668c2af6c48c198930c62460c5fc1226099a5f8e318b615e50c68eb30ad1ab20cb5fce10bf0cd38c6157f18b68c62d7b1595cda744462cd29a13060b76bcd38bf70c62c2fc609851a93e5c35fc60cc597363462cd49856241c6c498535219e6bdc55ed1b)
(k 8 14 0x704c3074b4ac183a4c19a61d234c2d42d51b1615fd8330c3a50b11109f1de2225fb069182fe69c70b06889cee182225d5bb48c8587db0611160ce75ec60cb0847b762dc664695835fc7d9d621616a33458a222465d4679961623145bc32cdd97f5dc3328598a35c6696e196cd9d2878b082d55b1110b9a1e6597f5dcc3062a1e21ebb95b42c3ec5dc8592e1f65996e3042d46ec444cb0cb5850f33c2d46edbf0c343c0ad33470b1212a2b57f0678ab2fc2b4ef0ca95a598618ad32dbb0b7196b9a220699de30c5b95a5cc2d4664b119b048af6df9865fa369185b8859d2624bf8708d346c2e6bd97f0bf635233e5670b72162ee304e7056cc317342d7503844fa4642d755dccb05e4d730442c5dce72fe598ab0618e72cc1226b8ad304b50e72fc196bf8d78ccaeaad86bdbb1af1aebf832d0f69d730668b71625f8ad59d2344533)))
(k 6 10 0x75874874a3e60c60cac97e0bd9ceb087397e1ceb9a26ab8cd86fdc50bf2f4162cf858b36da867dbf336c2a4630a336cf97b33c48c67ccd9bb61469aee2d619ed08f9058b520b16a45c99b2fd2355d67)))))
(br 90
(br 155
(br 156
(k 6 9 0xc281321d2e6b52328aa16e3a4ac8fa384bd0e70d708f48cb11951f41d4b90c7a2659ce106b8bf0d33a5a908f384b396e2fe197695750c568459c42cb71822f5855644d)
(br 171
(k 8 14 0x13b162d88628e3264b086195a31e8982fc56a76b387398f1c21733465ecca8e148cad8605714c4b75d42dc2dcf90971221d6654b730c1a67cb1e2f4e90d71860e313613662a1625c2fe6ec4cb2a6342e6bab029196eac88585f9671815d523089966246b3b1e2ce5b83025fc58b6a2fec6a46ac82fc58a464b816ed285bb2a63ce922659cf90b896ead9aa2a62b27393b06b8de136ac8970b129c35c9f42c11e27c8fb4261815b2c59f03e936ba96704fae6aca162164b96e11e2fc4f85f8d609535c564c30912fc2fd671bc5645e81acb7ab227cc317e4d85d59b30263cb148cc1)
(k 8 13 0x9d615a13522e45dcd49a11f4384bd026c6b869a3e5b8c58e363d531531af61431e67d5316ee69a948d8118f173604bb87db0aac85643e99b32a91a920569ee59cbaa460bf2dd3f0919eec7857c85b0a19f614ba99548cc685e8b9b021c2bab6aacafe0684d55d4618de0f65e45d95f2e2654c7825c6053f35454cbd5d45fca99865b8608c513235418a85afe17a5fcc334eac9d20caa922ac7385b986bb98f0bd0b730a6a85e8b73040c347cb70d716e6a87c8c33a462b02a985b8d54ed61)))
(br 175
(br 143
(k 6 9 0x63daf5e4d09a30d52363a434eb597b2eac0b0a30662c2fec08c0b0a748d48e29a55fc6a58535463469d851832ced08e2b528da9254c2e539)
(br 137
(k 7 13 0xe90c322218665aea13e33d1b1a12221a1604888d523c444cb0d4b5e312c28d8b4219e6bc26cc10c319b33c6a8489c2c2b8a8da925ac35218268c2cd8b684684c684f97662d770e12ee27c604b13ac51cf9525570eb5fc34471888b0a99953)
(k 8 17 0x2d61a13526356b6d41d2bb9791a9635b11a92d63525bb1218217e38da17153b0bb8f89a362ce19876846ad8118d704634c0b52236bc86591b1a35ac5b91138ac48d08d4b12baa7e06358546c684bc874b0a38cb705eb0ab5a761831b168cbbb4217a5658d05cd6b6d58118362423c4ecb7173336624cb0bf46d79046c912fc70b0a9fbea18d4ec6a58930a99859d81060559306342cfae62e6719af0c1b422dd8b55c0588952dc3acd0aae6b862c2557335d9f0cb3a4910795892456716738418d55da32e6aca220f76a42c47187cace31233662d8318338ac68c1b425f8e92443dc6256716670866d672e634ec2ab28da92048c88838dcd1ae588e292ac4871b1a22246d852445cc56858b0a7086a87d3020d12b46a9c27b813a2dc8d38af29a53a43cac481a2d1a46e29a959c386d19a902fd23714d4985635595257f)))
(br 135
(k 8 15 0x2ae0e95e46056b47c30616e7484b9861756045b9aa7d8eb074ac6658889815ad610478890e32f57504a8629812c5612dcb585683e8c095aba8d79832dd570ba96623d1101ec7c91e12a6148713e0f65b9a61f2629d23362c26a996ad8d39770a3b2a69d751470faaee66c51cd2b2a15ac4aea19eb395955c2ee91861a8e564cb0b72b22165e577056cb191a244d351ce90ad8e92443a54718966c33c70848a46b38624e91895d458b2a18b55c5d4ca8bf56c5d4b30c319533d670b399e08d3a4b732d771871bb2fecd8cdb2e0b1136ca9775cc162b998d11ad28bf9a561559445490ad97e2b66b8e30628719d22222dd7956c8fa8ea9835d110bf1812c42222dc26c5b9ae3d9d2222352748749aeb58bc85f8d2af235d8355d5b0b12ae15b18d2fd9f0d717ec196e17e4446ab4a1a51626987d8bf354354d70d72dce95853b)
(br 145
(br 152
(k 7 10 0xad8bf0c117f17ec195346c15ead86bafe32ab38bfaee18f35d531672fe16e39d832ee316a997e888b39531955d42dc11a888bd54c5d4c32fccb05cc5ccc117333c66cb997eac8b9856afe2ce6ec314cfae618abf8ad2fd8352557)
(br 173
(k 8 14 0xa480c12dc7cb3e4796f26c0cb2bdaf5dc13e525a30fb5dc30c2e9364a8d78444af0a496e4f870a722229d92ac1833d4918516468d3b0b3196bbace1aa30c2ae4ec79172c08bb8bca2218a302bcaae05d15a255670f960c30d1b1572fe6a8b38bcaaebb86557713688a9254c912fc2ae3559f17a1ae16e3540d57359f51c9b0d70af26d3b6042542dc6783d9ae9c847a3630a344d538418560cb38bfa8e224998c2a766b8c5028ebf93e4ecd715e14930a2fe6259f35c6191e4d9221491110ba5b8d29823543545ba76489392fcb1)
(br 164
(k 8 14 0x42c42cb718617f30c9b0ca986bb84d8ca8caaea13ebb9f62ea08f60c912fc34ac28c2afeac870813a6b84897ec2afe588654cdafeb383dcad162362c28c0aeac49aa0b19aec58cb0cab060d138462cd73dc614b10d730aac8ca9592fc2fccb5fc2fc709950bf2feacae62f236ad0856b121ee34c678b99aeca83165b9955dccb0ac8de65432d772fc2cc6d4ac995344569731592fd8d0bf2c56744458c2c65fb06306ba97b02ccf718535d470689ae6a4654cd93eac86bb062b25fafe306b98254e11623065b8162689aebf87c8d18569596347b986354244c49625face8d860d750b10c49620d2b9a58b066b81ae2cd8331a33ebc8c69956ec912fc65460cbc98d18a5f9a95657f0bf93e1d62b2998bb2fc67ae60689aebf8cd8dfa3632c1bcd516e12260cf91625f86359b2f65cccf59d57)
(k 7 14 0x2b26243cac49592eed48cfb0a1a22ae1628891b2fc31a6a8448bf18d2cd1115a1112fd816d41ae2fd570d70bf4e4b72d617e8d8da9aa32a568abb021125eb5216e46cb5b0a9d815a70a7211e2fd1b05887b35cb710b32c7c4d50d50b996e658634cb33c1eec68b135c244bf30a888b99851b530ab59892fe5d5810f28acb6a448ac8912fc2c5852f53f))))
(br 125
(k 8 18 0x8db066199b2ce5dd490cab060d505f85f9f2d796f07c97eb3a36c1860d5b69cbba9208f96346cbfb069896e1c2b582dd4913959d590cb2729983a4f908d93e23c89b0e336c28c3afe33e11b66d6f19b5fd4909f19b5fd5b0748619827c8bd1aa8f827c7c4d1ade2ea44d8f5842c426689ac2bf816e70ac20c11aa899225658517f17a17a60af21823e44f8b10cb1aaba870afe1895bcbfac2a4861861aea2c4122589752dc0fa619f22f51f695470d31c21a62ea70a8e16b30a2d67c93e6a8ab16b04994731e0f751d636941f2d2ad6b099b0810f72b6b5ae617546c34ce917332d3145c304e72ce9f93b)
(k 8 14 0x26259d1105ba362de88b062223065ba725ac63ca4ab223e2dc30c30cbf5244e47c93127c67aae11b13e0b746cbf1a14453123e2b267aa61aa15356cb71611d265865a721312dc74898aea59d111610871f2a98b3aee33c54c14e988c5ace0e7b164897e47c17cd760c316c1aee5b98f46c16e539670b70a7166b399e2ce5d8cfab6b5a7e04c55b44435c88ab2a480bf3044cb06352445591312b4684d55255709b18f3142ae89af21d66b8d49792c46a5591662fd390bf0c190b2b6a49ae5b81362fcb716688a7e11135cad8ad97e2622c24e55b1592229fafe11351c4455b161147116306ada22a4854d612b69c91e0eb0eb4fcd726216135c5848f1361362fcb156cb761ce7))))))
(br 210
(br 70
(br 155
(k 7 12 0x3625247485cd7731e0bf2dc5dc2dd8f334334c10d0aee342bd9d29dac20c109b13e2c4304bf48d9f18f44c3044c57356431e62c57d732fecf8c7973564bd96e18f2c442c9f059ae227cbda7617b684c30c32e6ac85ecb9a165b9d2ab85cd5903db3e0f6376ac8b73ac67474a66bb8859570f748d7f1a95ed39)
(br 164
(k 8 14 0x57c3ec8796e18b2b25f86ecb71975650f0c139c684afae60b75cd830acae61ae17eadb0691aae1572b25f85fb166145645b8ac8b734d7304c47c8e360d7b15f634fb1b115f5ccc18af860cbf6bc334cf1debd8ac85fb06aba468d873848b6262419a879311822fc9185f9131c6afaf60ef17e918c5abec1835e4fcbf30aaf90f5bc18519ad8abe12357c5658569c2463849116f4cc48d570bf1ded3b06b9a2211339c335a132a2de33ec4a8eb0860db3048b06888c286096e30a88abe09508f33a316dd8953358906ab5e304cc9ee1ae46c688c499a30433433a5f8fb19d30a6b922122cf8caa666a835c4796223633a6a97e2b65b85895b2cc2fdbb55d8348c09b2f67b8489621aa344778d70d132c67c6ed5719b4ccbd93666a4617b3dce751d7f)
(k 8 17 0x1f61223accf93b5ac2c43ed1319aa38d3065a8e1ae17e51cd5196b5874874aae5ba1e2ae33a02dc917355726cd48d13344ecb11572fc3345ba661952fc675834e52313f0b58b59d22fd3f2661a11228993351c9d9f60a73842c6658eb19d5accd05799aad856ccd1135ac910892264a8ad9620d5122668489d21ae5b833cb70b7354335112fd3b43d6116b3062d663c16ebb96b34c73ac23ac31e0bf48d5b67cc18b5a2619eaca72b9830cfb0c316e2c42dc16e335615ac614b09aa87a8e57c2b632cbda8e57d570b59f69fa3e1a63ed31)))
(br 50
(br 94
(k 7 12 0xfb04c93944c9f8c15e421e2e5472b24fc9cb0a075a7e51cfb0fb2fc3ecd35842465883f8eb4fcacae614743c51c6093b3ec43c1f6a3b624cc3a53b2725c86082c49db625c86c4b94e523035ce95ac9c855cb12ea9193f6a40af51c659172662dd0f17e1166999aad8ba82dd3b58417e5b826cc148d571852ae3a55905faee0bf5dd231a957c615594e537)
(br 102
(k 8 15 0x678eb09f09f23e6a9822247ca9216e9babe5f87c91323e2222b23065ba92b984882dcf955d3734c51c5ec18a6245faea1aac1ab6a489d9ae0c4af660d49276c583141aa5fb06a49335cc09b1962ac13ec186a9bb624bf23c3e58b18aa4afe306988a4835c9f0d52fc5ccbd98d1715fcb755d3748c5dc1968fa8e2f231e9baae1232dc658a38af3555b2664c40b73ac354f919eb085b8d556d3b07cb2a2ea65833cb717548d890b724630c67931162888e95250f)
(br 78
(k 7 13 0xd212330a349861ae30c698ac95b48c991f21a611e15f24cbf156bd82fcab85fa9261a461492c58d46c1226982d6489622ec5c9f274851c51d4930c30d2332c1572c4186a48a49a91623caea26595131026d495d44caae122c48cb1d41622ae7cb2a7482c59558418630a5c9591d456c9b961655392dc5841a2caa924c511)
(br 38
(k 8 13 0x748b099629228e7d93b1234dc06f2249f1227389189d97e6781a4910911d4759566083a8c10988d23c81a42d6ac8ea608e92441d4812dc2723a825c7d8e70919ae47c4e4fb2dc7530495047c950d2182ac96e2ac55c2ac12a6096e3a8812441863a85b9565c9a20f20cf3040ea144bf2dc910790e74e48109f1868988584b9867498a195524988d6911033cb724595172b084287592223e4b93724624698844931445570af86ba46ab8448f21242463ed49276bda3615e18a7d8bf0b721e4b8ca9a61f62924b87da6222416e8ba7e489d2062a665783ecc52dc2bc4b97e15e6885b9a69c87d96b2460de0e3244fb5ec276488918489f6a48b0a6e618488e31361ce09b4dd2330d570a4a464dc224e70b73eceb304b1)
(k 8 15 0x7d94e2ae4d8ab0ac8b73046a4ac9aa488618f916e1f239c57c9314716e4b8ab17527687937246564d52e41863e4e93140f226e1ee564971232bcd52e426e5c9d20ab1ce354b94e44dc1249b95e25c3c9320bb12e4c8af1562ae4d8eb3046903c98a3442acc112310f33c55c9c9ce4c8629f21a91d2ad85ba6e0fb21eba8a3a263a561137564d521407da8e619233041823bc9933c43c91848cc1564cb09b0f7344b714716e0f230523157564d502dce9654264ba873982ac96131549)))))
(br 60
(br 102
(k 7 12 0x304678599aa4fc7ca9216e9babe5f88882dd835242928881f2c1a92342c593b55d5f0c598f161244b74dcd302dc9b17f1572fed49aa9b81829db82332ce8cfb52ad8ad98b2ae60cc385986a8ef26d7b0ca93632a224b33066a57f5245fc354bd8ddaaec18a4a764fc56d331834c417b5d5572fe9b97e0b11862dc705951aaab93f26230646cd897f19504d8b33558355c3544f8c3445495cd23)
(br 38
(k 8 15 0x6187b03d96e2e49d17e3a40ea16e619722fc950ab0bf2dc1ec91a36246658e931411630cb10c30c358424c1867d9235acb10b1156889821f61ce3ed610e34445248897e222ac96e11351ccb09b96e7492215b08d986a48e360c30430d231ec988618cf16e1f639d5b23e38d471222225853b1394dc3ec619d2bd82dd7719e4c447c5f827cc15255f088ae60b116e4e573276609ce1d21ce0de589822162b2738859865ba6e0b10b75d55b1391865f8cfae617e5cc5fc2dcd7175314b109b19f1795642dd8335c2c43489b2fcc152430c5b82dc8b1865f82fcc52c53748d570b70918479863ecb72c435c30cb72e430c2ae1366ba465b97e1232e4cb0918bf1374e4b72c232c2fce931533)
(br 78
(k 8 15 0x8996117e6a85b8d53a45856b16112352498a220752e4558bf0bf0f66a848c7b32c2fc61a220c32fcb09731730d714c5844e5733ec7b2dc32c5b94e1962fc9b9d21a92921495fd9d35451c9f93b58442c6a9d21a639c2fd234449167c0fb16e9c8e717ead8264c51853060fb23e2fc95654d48614b3564d55249893b1394dd7b1491770b756c244f9262b98a49612b67384c57f0254b718aa49315cd230ad9ce2bea480de6aa92918f92624ecbf07c97e354564704d548c7483e50b10b56c2fcba8ddab29196e9baae1a9354888b705b8cb1aaad973060d7f2ea614d52220b7564cb525232be15b1832eaa49aa3a448ccb3ec3145f85645658f17e598b98bf33a342c2a466a82ec85aae30a564d52c25b8e94dd33)
(k 7 12 0xb70ab0692b25b90a32c74b2a0d218633c738f926eab9822445d41366184d96e32d490ac8b75cc44d3939c3056116109b48cab0acaae1392c2738f93145645649ca4661a6e4c87381dcb7384b90b70b30719d25b8bbab29b87391f292af89b9612ac4fc2dc9515928e5257b26612e2ac5b922122609f617f1a92542e6ba835d7355d59524352ba82dd735653748cd5))))
(br 102
(k 7 11 0x10f060a465f94756c9f91f05b9d210217f48cad96e305574dc1d29b9114c413b0ea3385993a8782765b865a8e8789215660ac20608e91aaaba6e1892fcd4ab627631e2dd370c526e5f89d85ba6e314d3584276b097309197e34d5b0c11d22c26aa6ece8ab8e94c491)
(br 62
(k 7 11 0xd10f930423c748379820b35ccb096e61861855c748e325cb73544dc2e4688759824386195b0c32cc1c2b99de4a8609ee918598ad91e2fe091ae65991355cc11571ee18289ac226e2cc7b8caac25b87787ba6e12a59913354e70c31a21990cf585752542c2a398319d5d4d505854944ccb0b73a50f)
(k 8 14 0x5848d8cb1d217e34d390b934444c5f85c85f9d60e744c911d448c5f8759ce4a98226e56470931098a2e4883855716117e48847a7246c48c2c2489572cc719823a85f84289ba7247c989612dc48c69a362c2488699d212324425cc3304952c438422e588bf0bf30ce91170b10e92dd572443a4cb0850fe2ae5fa361723ac9b89130435a2c4654e924460ac262848c8f0989862ac491a617e122558488aca46226879c26582981ce6196631561196091524988489a60ea5c8408b09226297e5b8b08449731a22fd49262888248c286892a12a599c22442542484798526e67422c35a7615645d3f23e4897e6a8ac8918e151c306564b71a209109127c6596e5faae0915244eca4b3a6a82b268a924c4244bf4459911f15b60c30c5c97e44cac862c17e9191e47d9f1fc57c2c52326ebd82fcac8b74dc226738bf56d334e49d))))))
(br 70
(br 240
(br 218
(k 8 15 0x2362b29c93f59c8f8598342499662dcaca362ae24511524112a48d092231616ebbaae2b20d51d2ab911684c6858459db11a13a4910914442ce48ad69f867a72b99a627222630457d110c58b7444acae6a497f26222635e4fd73584e70b591f0c79d2b0959048956b3a7e23ea39332760bd98d57d1b524fb05ed8317b4443628d9a75cd492725ac60d5717b05faa617eb5a62376b9817e99a92c1b165fc32c1a29f8b146c889310d7b1a362ce85eb0216b6c4635bb4ec7f18b0d11593368db1aa485987793b05e9665fa363761669da225fd7b0684b35ed3909d96627656867a9227258aae13b2fcdd86aad65fcab8304c7b42675394cd6748c0cdace376c58d399d376bd8dd9595cd4944430ea3ac233ab58a495930659d572a61831a716ebb97b5845dd8b4ed0f)
(br 202
(k 7 11 0xbf8a3b362f642c4e5a921ec385eda948d5b08f86a5a131e899594e49fae627e55c3ec4fc5cdcf18f55cbda4643d9d266b38c19130b5ace9f93318f1831d2a393343c4fc9d8c1a8e7d8a38a39d64e5875842b248c4fcd0ae68d8b9aae3a531)
(br 250
(k 8 18 0x1ad444a398b604b9854d7363460587033457c1aa68a4648ace12333573059c91635814fc2e69fac21734fc87ab655c21e66862c2b4689223125ad330cd17ec68244bf55d231f6b385ad0f3a4b0a760cb1d22dd772fe18743d6151c59c689734e59d048c6853f33456d47272cebb215924463439d832b2b9816e8d8e92b21c23351163446c748888c58b346c5cda72fcbf922342306ce8c09d25655757c0ce90e4898d12a133254b33542b259933304fb0bb8ccafe3e8669a20d13359d13304d244bf1115cc5fccc86ab1a4a8bf981312634ad0674bf0bf2b58312a2e6acaae9181c288ace5647485dc675230b7166ada2266a1ea48bb827ec196e684acae61ce0cb0913358d342a48878b9a7ece8c6ab2888684376ce8674cd635115cc0cd635730bf62d2354c21e60c9199d524acafe0ad34c2dd9d21e2ce91aae0bf23eb9997056b1a3ed3f5ad31)
(k 8 14 0xb38b5ab616b56c67432ebb98f1a733ac187d95b6056151c2d6c482dce90b760c19a888c596ed6ac29d93143c0cd4cd891ad2f6a38344913126a4c0846d7b31a9d888a66b3835c5face5655705b9a94fd7f1992f698a460bba223029f89f982276d4aceaf874851ccb1473a4624b3a225650f0245833026c4cc98d46c658244d119a25589048b12312ab98233a122c4a22918c183359d36219d2fcf90cd0cd2258946c674c49960d1225110bf3a46a43161d259b124886a5895ecc157d49))))
(br 194
(k 8 15 0x1ae8882dd3730eb08658ce99b46c998cd8888d561c57db151c9ba2623e52457c46d1313f47cd52c22265251111148d830748cda9287846d490d391b196a49d2af93f06ba8e222a4a464dde517715f2e67487482fcb71873a57758448caf98f28ebf88897f1a128ea4a2627e4ec37e878cb44d6b0c68c6afea48bfb3e4dcf76040e92fe226b5a1e14744ceb60456c8fb12de843d5b01ae2cd236347d9ee44c4449121ea487ba6e0f230e30e7c90f44d6119f1d6589c218310f5dd11033e69ae62e63dd2344474aa65ad31)
(br 218
(k 7 13 0x2d6222304bf48c74b1630e4453f2ae1f6bf86a49fa3eb9874875ae22fe16ec097118105b982b9b4233e91aae30e63d394dc1ce9f9330245a12fe6351113b6050f1471815ccfb0bf1d251c21ea3b0235ea993961c63cc68bb98f35ac085eb429bac22be43c60cbbae62e64c58d1731836351b187584342af8e898358581048d835cc2e67491312360d7755d49)
(br 242
(k 8 16 0xad94914946c1620cd4454719622232d6b16ead8708cf19f312a386051118151dbd1474cd610b73022ae3a456d115dc2dcadafea489d9470b756ca49f24c50f0888b0b0644d0f39c18346cbf8608b73a45dcbfa22a4abe032d115dc236448cc9822c417755d9f2fc31a8d8bb989664f71890f96c4334c10c1665835fd493160444c1936cc9b119f624d484890f0d755d812c422248989189024b62659122ae312a4982668c093b048afea48cf8c1b76ab97eada4619f31e5c4b72fe2a6c6889889b022de2bebf97130467c3358f2e25baae3022161714ed6163c31685afe2fe27cc33a537)
(br 155
(k 5 9 0x30227d772e213e5c55703a5771536b5815849c89c8c08cd55d230354619d21aa5f92355c67cb096e4e5a1)
(k 8 16 0x8d9d2488bba2216e66d57524c597f05bb0622216e3342dce954d31046cb7244335114fc1d24893109fa6266ad64e422255c6848d88d96ec18659d2a498b57cd31491572c2d084cd73292888ada8e2b65ccb70b98c116288a62738d18302b597767c3548d8cfaae17e8899a23655d8356c266634f709b08f1de35c306cc966166cea92668a48488cd2ccc58a49ae58860c910dda92ab82cd494cc2453f2fd7f0605b1524ab9330c69991ae55c224b3524685111b1304ce99a4e57305dd7311162cbf11b0914446099a1773354902a6ddae65dcc199aab8ab96298a462fe18119b5cdb105babec68bb848b06bf8488608e93e5895245fcd09472469f81d6a3b0e4fc5bac22b60e93e53f5ac5253327619d5fcb9a727d85dcbf1d211133abb91310b3a5490bb866aae5ad5b2262d68f82c4c0b0633a60458b0eb08a49813a5470334598c097e888ddaaead8e90d51a72dc67d110b73a5614ec1bb674cd4c50f))))))
(br 135
(k 8 13 0x11156c7c855cad8bab0a2a6d09712dc1566a87c9572dd8f4dc9881962e6abaee5b8bba22222cda9215b0b333456cbf30a888a49d22222ee37669daf63cc28c79110f6c1888b4218356c69c60d7731e34ec596617e678c1b0a5bac25ad3b061ad6226bc8ab87c8cd95aba8b152433433c34c67aae568b309517227c6785999a30a588225752b4d50b32d655cba96e32d5b0b911130c1543eda72dc63cc09aa33c154cd0ef3841f2698cd19e19e30c5b8ab1f22ccd561c18756cb71d2628cb58547)
(br 153
(k 4 7 0x4449c837a6e26e56c5f96e738bb9473ec4dd5f)
(br 171
(k 6 11 0x568b116e32c4f88885f96e09f2dc7c9310cd685835242ee89a720b9a728f85f8bb869b42c1835d8366d4957c226a4813e2dd3144444d395cce71732be5c42dc89b421ce0b76850b63d37)
(k 8 16 0x6586919a2e4a993f2721f266c9c86a8354ad3e53f2924ecfb0709622e4444ad1732dc629ce1aa03d9762ccd518a3347497f63c2fc74898aea5ba6e0b754cbb96b1111752d67db36292af8d384fd751d22ee9cb1e1d24e42ee63d75354b72fe9bb3e0bb9aa51d133165fc306a4a3e1aa32c7493f0870b7222a4843ad60ad2dc6a8e9222306b5a7e69ae615b51c0608ba6a8b75255f15f5ac98827ce91c29f93b3ec2dc196a9a6237616e445830b7222585774fc5845bb1e37660d6b11311330617e47d1b0c35fd4957c5dc354748ad16ea3874a7e4ecfb70c384524d5362306b09ce27e51c8882fd112dcbf87493b28e524fb0bf96b4fc19a524d344438ab585dd111f65b8e74c5731110c2a92b9abecf86a88586f1d23421bcd5087342614304d52dd614dc91))))))))))))
(br 170
(br 102
(br 121
(br 104
(br 145
(k 8 15 0x9b86f04696617718b594d5a6e32c5fd470cb166a0ade5b8504ab13758cc702b8930c15242cd47234d707097f0ab16e3a82a4d31562c6bf8d2295890b7ae251cc799d2fe04eafe6b8bb196cd859c9d89bafe524a3933624350a3ada26665899ace4dc31a30851b325a58921451cc4ac24686adb10c6a6eb39632d66242dd3b5942c20f71259f5745ec6248533acca824782c24788723410e6997218e152699261260a932c8d2740873048d2945043048d28cef)
(br 105
(k 6 8 0x11f2dc1bc5a842d1f2dc4d854d432d64eca391eb4850c6f02e93635c4984a83b9565ba3e08b1364681bd212742a4873bcc1)
(k 8 14 0xc78599892dc3ac598c39632dd610b30ba624a50b708b6cc35c7bb1e6084e8196638ba528b484e87f09d24c13a2e98a63813a638ba5296630422c2ca439412a4628624b08fe4682cc4dade0ea10e22c6547cc112a31a0d242d7508f0fe42c1951f17447cc10c12169994a5b956055c9b1263a9952cab48b091a08f23e5b854c31d2f5d44588332c216ba88d35c215892942942348b3ac47c9b820c4991b4bcc70438aa46c6f05045d3dc658851fc1b131e2e95d2d2469ae3122ea46d2f1895948f2ccb504597708b11f5dca308fa165dc9b2dc618eb03490a06921489186046c11d8923c69214314811412d4930429264e9660408b52822e966254ab0930a312a5b8ab30426e30c609ee07f4dc1a5430690fe0de21421469112bf9662ca47826d371575251f11f304b711f18223ea988f11b18208b304b719b5d459589166349ae08f5d4c7294f1)))
(br 185
(br 160
(br 174
(k 7 13 0x1670ba99635d6f0d0aea2d45ed67075cb51eed09cb1a132a91ade27cb30658d748d9f0bb9570af1ae5a967684157214d32ea988509d68f85bd233bc11f2142ccd528448cef03c96a12316ab09021ee509ae2ea5ec235612e4cf)
(k 8 16 0x19e2cd711471d6ca81a44c4816b58903b2ca90ae0b3a312be848c26d31194152d69121e20d320470a6212a35e47d312842cc8924633c33ceb6240918aa408c59522eb3a19e19d3bcb319f3ac851b118e19eab99f0bda4664d9d355990d89572c2b7824a5e47c77816664a2e23ea9aee11b4bcbbb261de0b7234685ad2fac4842b3a11a205611ad2c26499e0d792f5f439a508b31ae4689217426c5990a25e6bce94c423ec386b8cca3e61ca93ac0e935d9f163166678548b35bc77a4612f177324b5966142678778f71af6eccfa466ab1a28e5ac51dad059a5e35c67c9f1a333266cbe97b35a8fa6213e16e324d719631a6c4778625ad1962fab3baa0aa3bc4a8d5664b30ef069a3e98952d082042a4c928ed682d4c95f432450af63326a99e0649ae5482a42a59b27d1f3ac1aa2fab79662de658d713e67c2d63acd733c316b397b17b67cef48d75))
(k 8 15 0x63c1ae6356b1868f8b595d33c65c7b8bb1171ab32ed98c6aee176ab85a97722e65afe157304c98eb5bc30cef031ab1afe2bd772de1825dc919deae81129195d354bb8bc83d9533122ea6a96a55cd71063bccf52403259762c558d0ade3dc2d4bb2cc67852996a48ef4bc3ac0af354354d748435434d6947c1aa34d2132c61d752d461c908b52eab585596b060ade6b8b498f2f61aa35d6f2fe65a2e23e3acbd82dc3f96a2accb13619277986a38cc84fa425d40c954d691d6196908b48c11d633d791ad16b4858722c0856b4b0aca0d35dcc793e19ea98cd9535d4634d69aa2c616f2bc655631ad61cb30d51a6b4a425a857858c1fd7f0f74bcb31af0b361c16a59b1e5785993ed087b89f0f72bc2ac7f5dc3dc2bc2ccf76bc4f84d8cb4bc26c6b8cb67d6945d43))
(br 203
(br 176
(k 8 15 0x51cb48eb19e4bc830204cf20d431431d2c38ab0ab4cc0fe20d1f30e2241526b99e2ad410c316a1d655a6e2ba236d08779435d49988f828d412ca6b8342aea82598608a396677b0e0af25ec38ef26c286748f711f31e2a6a39ae286638458a196a504cf067a824ccef20c31d370af2acc908f94333c27cc10c313e2bd2108f99e27cb50c31ad50c5a96b5a4d31a32765aca381de4f98d74428ebf97b1756bc19677aded687798d625331ad2f617b09b3245c8b396628cef16f2ae5ec9f0d733d7550523)
(br 59
(k 7 14 0xd513e4bcb31312bc174708d52ac31c5c859d1f2cc578a60a627c778c75dc3bc4f86495e32c9b8ab4cc66c2cc579921920af324b361c2ccf10b34dc1666a93116b3acab1f447c34cef0629e20ae6488f88f34c51caf0a315edf9ae32c0aedf81aac395ea392f2cc9b8a1956458c38699de26cb38cb0ef4dc23613e4daa61a6b18bb8ba8c14c56b28e8f98613e2ac5ac50cab2bc46cb196b156598cb0af17716b5a54334d17)
(br 50
(k 8 16 0x5a4cb0459aa2eab496a2ac304b488f156091b1e479a6196619ee0c33dc7f1492824dc5dc8f92311f4c4d30609a6a1855c3556b48c304ab12350450cd332c9f13328623e32c11750cd35a48911f64c47c6594a10647cc10a08479a68fa625784182846bcab96aa48d316b116a38758d350c5ac5c8a396a41850a828f99e11602e49f0439166084f9529994732d2315e09f15267a822d66193716b186699de18257430461cd189b1962a641a8e16966c19edeb0ea18d322c286c48a1aea305170c38d35ac8ba620471125789f10699827ccf09f19e54810699a6257a821431ec32451c5d31228e6a99e12151c4f9331751aa624625475a450ccf2945d4eb2d466413e4ed7f0baae2b5a661755ad1713b13b27c6796a2665d5471992c61462d44f8a95d54148cd7)
(br 77
(k 8 14 0x2de15648d7f28626651c6ed432bc30e20c5595e9791f05595e3f86592321c1866a8b791f21c4786a95e08723cd33dc2765995915616950cac9a6133564d50449a613134d1f15d2cc504699962e8a09692622cc8118710652855ccb48c18248cd34dc9f057aba45c18257a660af45cd303f89f2cd410831470d31ed690d52242bc2d9663acb50b527613eab96348cd70bd99226e4ec9191626e1925ed3116f2ea918af50417f2de5ecc148d330d330cef)
(k 8 14 0x13e698c706aad611e7b8c70832bc3f89d9412466793714127cb305ad170fe27cb30eb31c678479a6a18a390b11b28e618eb0ba96a34c8b0c3a8eb589889f2ee28e5ac5aca39aa67a828f863850cd327c20cbba8218e23c6996a28208d4cc8f16f19555ca093e5242d4909690fea3a4616a28e6995e6585947d28665422d4718735e30e6353119e19e91848c952e26a8648918ea3557550411e2d64fa469982a5232de2464f83049f34c3f8458499a6294af45c35433c6ab2a14a355af1af195484e90c91aa29575067b1214aba8b8949355472d4d7)))))
(br 176
(br 144
(k 7 12 0x68d232a631e5ac55a8630c2d25dd4308919e6982ee3d88d1aaa195e5a833cb54bc34c48cbbaba58cc385aaf21d661a6e04dcc715335ceb0bf96e608609de195304af3245a8658a19d6558bf8ef03d88d3bcaf1591675acd548d33)
(br 145
(k 8 13 0x2d22de5dc2ec9f68c65459c35da36353b1a351cb585dd8f09bb1e31ab78cb68c7798b2ce1ab51c0d76ac65a8ec498d2aebf817b33d67316d7815eb39bb35c59cb316762c5dd3763c5ec635673bd3b57459c33cc586b8af575af0c5aea2eab39de1914dcc58bdaceb78b19571370d6b1665adec6a820cb16e1964f865936bf8e585c58b2ba65ade1962bd670235ad14715d5acd50d9abac4afe6b8274316d790e18b26cc92bc5046b58d3125484694607b5fc9f3bd33)
(k 8 13 0xbe83057d25438469b5a35a2fa7595615634c58cbb9931d633d412a4152193505ad2cc7581751f2ce5f46a99e5a811a9b8c9254254698408952d4cf0d30c915630e9b8c5a8216a325752ae7595204925412aa0952282c3840847d412545493b2d45586b5934dcb363412a5a8b586ba6616661835a6b9025784a96a18615e998b526cc90619472664a8812ac1865ac9999235a5a8ab2a423e618b534d6902aafa2d46a89b9864cd7116b1561de9d9330d70ef23e59c47cab2cc47ceb50433cd30598ab3243dc65ad64cc9d8369a66085bc282c599e6b9670c39af50463d5347cb509d9533ac609774dd5d)))
(br 221
(br 68
(br 155
(k 6 11 0x13328c3a426d4116f2824596e1161752dc58d8935c22ca32d45bc63c8f34c2465a84d96e5d8b797516a16a8598e2665bc9f0baafe18e508a997f2de4f86549f26cc3)
(k 8 16 0x1631415bc22c22cd716e27d7f0b71422d42dc5aafe478678eb50c2925a8a3b3228e1d6b5a828f86b857a8615335c2d4cb4cc35c5a8cf59c2ce99ad61920c63242b8751025a8b3ad64584f8af0d733d4120c2cc2928d9172d41fc67867a3e6185bd1f1ae59d412662de5fc35d670bb9755051f0c71aea1b362ce41825e598c33dc2cd1f0a0a3e6789f0b514a16a468c913e6bb0e2d82ce5b8a1a2e598c10a3a2e304999ae1992cc6099e14235c5998e11645caf16730c2f645cb59662a64cc20c59ad66b87596935ea18664a3ad68f992035e59af667a3e19e6b9671671752c659cd74c42a4eb5045d46a858c9db5e5ec5d5472cc14a428d71aa6785d4793acb51bc23e54c2928faee4ecb3b1a22ea185791f19e5a8a1ad6182286bba4228623e5aad26982c6a093b0d74cd8b0c6a7617b51cc6a2e0d55d53316d332b5afe1b1634a4865a2e5ac2ea63c634af32d330ce9ad5d54159d23))
(k 8 13 0xdea38bda460d548d631234ec58c51cae93348ccb1630cb51cab055ac64ec4c47584194a6584ed7f266918d362c5bc1568b9333042ad770b55a4304d31d6a182ec6993e15d3ac528c15bc7ba6e1862cc13e4095d34c2f6ae8c33042f6bba820b55dceb47c2ea286b496561c0b4b5a5aa76574575230355471bc3549da46999375fc62c2d429460af2c7aa62fa0eb5f4574c14ccb28c9b1e0b563d432a615d3ad410999531bc3ac60906a3ade2de6bc4dc98a3e48c4ed7f58cd7))
(br 106
(k 7 14 0x28430d931751e45c42868f86193727d771470a3aeea49715d4cc91226626606d2d54735c7785a8bb1a661c57a8614a225375a428e58c9d98f6bcbb9933162c650c46d470af4ed8714116a27d3716309f62cab2cc1863788f94334c5595d0c34dc1564f8af4ccc1099b1613e4cc5756328e16a9dafe057ade998bba8e7785a8c913a1de27cc14dd23)
(br 116
(k 6 10 0x13134c918b18a3a4616a978918b54ec65891a66bf8c78cd9475bc5bd63163266292918c488d51c9dafe2ae50415e608eb4cc91b166b82945993332469899a467789097719f24211a999823ad43)
(br 96
(k 7 13 0xde6b822d792ba4cc9f16e09f35c6194a4dc2ba2de5fc9ba664f8a548c22e2e956246284528ab1440d727c5791716f3bd2309f30c3bc9b891a42998999562ae22eb492106f30cd32342dc4cc31e8faa648cb29ae1792caab9210bb4cc5bd233bcc9)
(k 8 13 0x342698b716a35a2eecfa460eb5a54712315e2cc618918ca508246b6b320dab485a4d316a48ca92ba3a8152255230891525ab5a16abe8648b307b1563326489f17291869ad216a2ee48cd322406f2ac9f19248c48cbf96e758ea2957517131a45c5dc3c8285215c55d15d18b4ccc3ad21ad574295716645a450d1734c664aea821773dc47cbf94326e4f85c87916a5b8598628759692d49193e2dc5fc2d4918fe649ae2e24cc3682d49f16f33654cd752413e6b952528284b31722a4528a0a464ccef5d45942e25b8b9704628628d72341663c8eb1725a8b28b52462aca903d9522e41ecb51126985c5170b89493c4791562d4484c904f9ae5494a0599925488d133294ef6c45d)))))))))
(br 116
(br 174
(br 152
(k 8 13 0x5cc5f8bd0b9aee5b86fc8d1575043625f4d0a825e8a08ba96a684cc9c21b1234b8846c4d8d75bc5788d9572fd413242faad96b17a4fa2e16a16e5f86b8bf32470835c65cef3242f66497e8daa616a2e25dc2f45ab1e27cbeaea0852fc2d4bdade2e2684214c79772fa2d5b15d4c909b1a1504b897d2ee5b82f4d714e11a3325e91218d18d2f58b2b60bd73d672ee5f8c698f21eb9ad618f2fad88bf0999736b5715fd0b0811922e62fed692a5f42046297e1a1384b519d19d55cbf8bf97d5248d01845797e2d48d2f4c3)
(br 117
(k 7 15 0xa71ec51c870a310e6486b8c714e1925085da1e11a2846497a2d4931470bb282324459c22d49f0bb92a266274468953245a96e0d716a16a4597a1872ea13b664baaae5ad0f0935fca70b516f5acbf0b5abe1ae62c9bade08d2fd7f3245ac6b97327629c5a97f27c2f6b08b0a760911129b97e26e5a9412dc35c5b98f2be16e37a4e9755fd3342c08b244bf1122542fc0b32dc890c127c953242fca108b2d4c3)
(br 173
(k 8 15 0x1aa30c648186be96a2e65b8be86096e5f8d097d325170b70df9c665c312518ba96e5fa1614630d9b4dc38ccb8c916ea996b1a13122a631665c498bf96ec48a99928b816ac4b422eaa9b362a65fc5d4578c16242fe648b566cc31970d52d431666ccb86aafe8b97e38410e5f99217f2fc39e5fb125b8cb995336b98c35ad330858c30b59aa5a8719c2c49574ec67c1bcaf06f066c9f1bcc35fc878cd9990af654d08378cb0af2d58922419635cb50af08798e10f2f4cb45c891211663bc6598610f45c484354870bd2cc2365797f32427cc32d49b65c1965e86b8bd2d421caf0b338431cc938d47)
(br 187
(k 8 16 0xbf3542ec5e8bf42c4f86a8af8bf24c3549b8af14e2fc9f18f45c2ec46cc717e32c2fd6b2f5410578bd42c5acd54ec2f4578698c71c66aa8e30415e9b831d5f38c2ecef05e9951546b47b9125389b89b9125ac9d97e6485041aa5a89b9732ce29d412ec5f859d892ea584d8a1626ca3862cbf4ec890a09a62fc5a9965b859c898af9962e65f91213632d4908951c21644c892fe9b9860d551c5b8a3a1e1aa1975ec5fd6b51c2fe3795f2e66196a04db16bf9472d6648c58bb2f65f86599718619657d1b0afa366ec65ac62aec58af9575cc2ec45c5b996b38b9ad6a0838caf0c93bcaf8c497e43d3b0c5b9e312584b710b16e30d7f4dcb3)
(k 8 17 0x15757c385891892dc61862d1b196064a36b18d99bb5cc62d572ce32d1706a8cb27d6b0362c5a36af84499636217e64ace2be2f56b42c57c2deaba1617eb596e2be58c32d7330d410cb9615ad471ab1750f6316c4a2e0f66ad470509aa22e5f8e1192b58418ba96743c32eb597e57c2bc2fd755cd0b1472d657cc34cc2d45f5410bf16e55c2cee795757d0b0ef17e618e14ec11a6988d8a312a11626c8d81546f684b091a1de1421ee578b32348517b2be54c7b04a8de12ab089b30cc90429924f85ccd309b1a1254329925845f96e077aa62545f4cc9713422e638c6f234b087790a27cc92f4c1)))))
(br 144
(br 153
(k 8 16 0x979921668584489b0b54bcb09862dc2dc23439ab898d2c25e826d952952305fd232dc644a50b7a46684bf42c1fc5ccbf1de1872dc778d71762d64bcbf0b72e62be6b8ef08d2fd8d3ac6f55b0164532fc5394a648d080c6b42918d65f88f1231664d8b996e17e184cb234d52745ac1125a861cb52cc2ccc682a88522426d87325a116b08912f5b4c398d684a52bc1365b8cb1de1934bc72d5f1730b557c5fa161735c4af9861935cce58c35acb30cb9175c45c4b72be54d5b0c305f9865ccb71732d6322af95325e17e6199275832c5fcc697e5e8634ab97e29cc90ca98d2fcd50bf30c58467cb58d6ae65f96e17e16e2fd7f0bf5cdab48c8b023437a465e82dc5789b09b23c8d30c5f8e69bd2da1233bc54cbf1872bd950a9b2ab097b324c1)
(k 8 14 0x9195b17b2a617727c1542e98217d3048b17f56c2eebfa468b834c8d2da24654d952d4c9048d732b68b9872ee16a12345d77654d50cb032d5f64c332ab97b196be860a5eb98918ef17716630491ae608d5f55b26c5dc5ecb31d656cbf30c2b661c6996a1a65ec13e698bd95e5a99217f32c13eb98b9ad6196cd8cc97d56d5706bafec397b45c3bc3bc9b19665c61c61d9756c48cad86498211227d870ef34c5bcaf5cc1873bd9719d2fab98af5ecc351c0699aa918b715b1613222a9925a82ecc92ee538bb8abb2e2ee2bc48cbb2a6176af8608bbb0e75ac22ee3acab95b2fcc34dc2cc5796b0b529412f62cbd83a9a15aca71872c62bc224d32d4c918715e0c9634b19872cc56ca518218e2bd7705995e304d345d43))
(br 186
(br 94
(br 153
(k 8 15 0x81056caf2d49191216a2744097e24631aac9421a55c46b5610529020bf22c508550ef3252310f17e34a8213114a878bf6243dc3245088148c4903a8920aa12448c248da5096ae488584490b2fcde842d892d6312bd83d90b325310bf3ac324b595356c22c2160ea619361a5214a70d290a528d29465f82cc8b14626c5387b3252315318915e8b85f9661410f68b90b189216b5a6214a10a53a4687b6207b57cc496b09b54c38c30c859362fcb31b115b624891472d6564564b510b22e0ca5b96b18f28e2dcb562442c5ed8916b16a6197e988336b795b2a632ed19731975ed590d7b1a16eac8ac9e15ecbf0778bf505c909b0378bf29c4d8a3215b12c2918c20652f60f665a1e1123788304d88920c26ca109b18f6c4cb8ca585230af324c1)
(br 155
(k 6 10 0x1232e26241557718942c42cb08112c4a16584b50a717ebbb0e0ca2242c29197e2c22fd8730c2165f8694bf48c448c69532ee57ce30c91cf09291ac2a08af8c995b42c61885b2e58579)
(br 161
(k 5 9 0x789b117b1d6c397951c5bc4faa65ac0cb1c6cdaee2fead8718af6bcb9827cc930517)
(br 163
(k 7 14 0x499668d95b1d62dcb50b543c48ca99ab2e62c23bc7197316a75871a362e63bd7b020d23142308f116a65a822b65cc29c5a97365d6b0ad9ad2d487af20ad92332cb98ca1961ee2bcb50b535c56cc722444c5982d59719266d5b0a996a33e66d2335c28427d2317343ccb26c54cad8638b999687832d5b5ece345c10e328bd94126c10ead88f1962fe65c579612cc2cd732d42d5791733c4c3)
(k 8 17 0x1232fc2fc8101bcd28eb684bf224236b696a0a721440889081081624166408a56940b345d89216216b58c5a464497e065a6222e2ce37b12448490850a5112c48d222e40a1e1c668cdd9972d66b4de96a39a6b414e2244109270992d887782ee3bca517135a989922167581025f85faee5bd8b0d719611640b2e3bc65cb0ace1deb9a4618829c779922d4328bf1420bd902d29661427589214e04593a3281bc31294bf0bf43c508d2e4831a31ac7b62c4826ce31965ac24cbf18f08559c2fd6b42c2244a98616a2fcb74c416a98b262ee10ab3844996598538b79c926c26c6bd7332c2deb9ace18b26c6357335c35c4db2e1971463289b3bc31a6b455da32ce31659d7b32efc97e0aab0a46308408950bf214b9842ace08daee718409365cc5f94a3362042dcb3840996858309865ac154c94c438c5f85ccbf1a4eb3c541)))))
(br 164
(k 8 14 0x2544c413e624bf56c3169885aab66249b1823a85ccad93a2545a8c55f42d415956d1728e22ebe8cbaee12a2d52318445cbe8a1664e105f42b6a997e2b61ec27d2315b54c9b2dd1729448c294b528e5dc634a10950b5123734c694ab98408d309f2842cc988a52d46bc27d970a13bc1bd1e4a516a16a3aafe9193609f32c9189892326c22eb989b2cc2541d4b521c9bafa1020598c25a8ea22e22e3c865aee5285a865d712a62fe65d772fa3c8a148cbf30c30ca984d95305faa64f85a82fd5b27d172940ca4e88b95313e4287092a2b61e4b56b428216ea983c9865f8a0ae607514a5f84cca5282778619592e2bf93691822ed6ba20ce8f2e894a33ab88295176e41c62465f98d2942d5ad12ad8aee5f4c9014a8ba4617e618d204d8b697e52a4628ead848d6d5dc790528f2254197505236945056d32456c45d770c32821e5232843240f1294652846b4792d4d5)
(br 184
(k 8 13 0x2d44486ac9b295cd2b637a3e20e3294cbb92d29b105299755ca18295411d62a8d2848cd8b4a52a66e68505a50d2b9a5297d2d4c90a08bf90f4cd610810e6a665047505acbb8eae6b125f89985f8449666b82fd332dc5783a94e6482dc3124497e3a96a26e3125854127d0b141091afee68918a52a668cbd95b4dc50456cd199b2fe9baee1772cc216e68d18bbaf6246adb629b852a662464c4bb846d77295410d691263b2e0aba821a6ad856d234cd970a09472665289994226661ca98eae693605f89b48c750d68f2448c1102b09860a5177285cd0a1b7a19d5ec42d3711750d770c30a54cc5ad4164da518956cd5)
(br 214
(k 8 15 0x26691b4a44b6218411e5f89b0b517e4484794e2462d49f1e4608ea0a09662fc2bc8921434a448a09b1214a3031c7f24c6b8af2d42d42ee5ab4a538428329124f99226605f90a624610932c226cdc8f209f1469195b15b166a3b625a8624684792d40a330d2326605991e28cb551db1224d50136988ea10b4c4c910f0652fcb78d288532523504724d295312318a32413a28d232fc2dc6296685a66146274bc9c21e2091ac22fd37078966a3826d234ccc504dcc49470bf4cc61282448ca61902091a824dc7905386916acf98d1026984c4ad89b45c1a4a70859129986251748c2e6919311312f62de91a16a08a08d330c5a96e0f70c35ec4fb6216648d4116a1a13926c477a664c4a1b4a64848cc328e15b2cc918791b13253335450c2dc59a6603cb6264a6e262a08ad8a0a62698185331f9504b0a4603ace321479141184b538495)
(k 8 13 0x5cccba8e5f4e1173324a18d50dd9730dc8d367464871d73192beb62a3852891abe5642fc205b15f42fd534dcc30be95b14a305430e110f294294c31c509b29433662afa40821e4eab60852cd2314a6a8528d53254745c7144dc4094abc85b43245053113145c504c491748c4496e4082cc613322d4e105f8d891240986186186c48cc99d0c27092a059b6248c7592a6641028b842c750e12554116a5b84a9922460c25a86d10212a50986be827cc905966445c38d0b0a38a3a2ebc83428597e0b628cab97b30d41204f10618c9254c1295d5)))))
(br 120
(br 106
(k 8 13 0x2fe8b885885ae263c30eb8ad657d330c3ad622ea1ae619633246c8951c2554105998616a28e4ecb30a530cb5b2e10b2825984f8a494a5a89790b22c29252986b98618b707f17143c5ac9f2cc2cd99225930d31de1126182953b2fc30ccb1170a55041b45048930c9b11b13730c30cb9ae245c1975c5e92ce32c5ea82524b35dc35ac48cc9772e25acb98625d718751cd0b5ad884eca498616ac399522e13a9999d16b5cda50f299566465d7117ab6851d6d3323325e9716f55b)
(br 133
(k 8 17 0xa716b224578bb8a11362bc1365f9664084082e24494e081224a3189274bf05a94e2664eae60a08c32fe9886297e2cc8116a35a32acc8b9ae2449360c49123a8d3254b70af0599022d4448205310bda6ebb85aab66197e498504bf1732a62de9b96b4c44dcb31872764dc2fc9b986ad93e15e26c5982624e8a317f1315ad7b05d26c8508135a266b89125f8448504b315b1d64c4bf2145a93e0891c65992a09516a5997729cc909509529c12a5784a94e7184f8cb91229cb989b30c051b0e58cc697b30cb58c6a824cc812fca50978a529c3f82d4b314a5785a84595b16ad09770611162da5f5bd0ccad64f85051b032885185892d6bd8b54c4bf05f93a0852d65f85bcbf1424f91616e998b50a093e5eca73ac2f6102528b52fc2849f30c1022744cc618b526d3132cbd)
(br 97
(k 8 15 0x9884f9662bc1b449aee17e46c5f4758205730329025dcbf4c49f06d1d6538b98bf17d1b4b32441646496a0aa055654be8d25083283aca11025f97a0aca920b7624811d45a8c91635f42dc2dc2897d0f61b4910752d55b05f97d0aa4096628430e99832c814c42f62a9665e84ccbd3049b0ef13e5dc2858d1660b554cbd95b2fe09f4bd7309f12f1eeb995b16c2b64fabe4d826d7365c20456d1b04d902cc88dae215b46d492fca5062481194ca8a38811d42e61d4810556559909b1992ccd296317b4dca51132fe0a5664d2b2e332695735c489)
(br 100
(k 8 18 0xbf21440b7a12a2159933a5e8215990758bd15e2365990a1d64e84f92abc84296ad684d8b512a13a2559904d85fb7aa49992159502cc9f0af1664d90a2d44e86b4b332a4a84e9d635a44b1a1176c4d08bb826d496f46f5993aabc8de8d1b322142924f936ca84589b1991458d0a7224a505988914ac681fc4594a2ee5cd955242eede83ac5990ad68538294dea5e4d97abc872fc8a096b0bc97a52577071af26852f16f5c445c1129794ecc8aa09b2f4cc829236b1a22451c56d17664a50a98598bf27d171bd504850c690a5aada2765ac2b68b93b27c57c5bcb593b2be598af9d64c54102f49b1d622e57ca532aa09ad0b54ed770eb08931c13662c55d1b29ce304e93e224bf4bda5)
(k 7 12 0x54c9b2f61362f6a989f184bb899ab617e14324c3d93659809b504b30c11eda10a193646d7705faeebd84785a88daf6538b317b2c65fa6217ead9c605fac69898e0f605fb1ac585f9995ad311662a62e622c9f0f62e6598c756c31a3169895b22c286cc8b1ab65c47b2242f63d8998c493ead8b9a5e50456d5317d1636245057b0bf54d3126cb7)))))
(br 204
(br 139
(k 8 16 0x4f8b585198662c6297e33e5bc56c61c5ad8d62cbd8c52fcb705b922698c597b11a5e826cb719217e27c59cb99863047084e9aa2362ae60992d08878c11ec2fc6586184bcb338c6584f97ed094a0b9b12878a99632e617f32ca52fc5cd7d4c432437aacafe2fece837e87afe66d7d04f97ec486548d312abab615f2ce2ceb1b125f4196c68634c946d7318b2ce21e32ec6ac62c6b9afe2ce2b6bf9730bf0c35cd7d55d235245fcab8354c4a1e65860a3610f5cccbad610f2deb999717317f5bc9b48c5cc2e6aba1e13e55cc956c5cc43c38d5f56d7b51c2f608b4bc31ab993e3043049b6845fd5b32543)
(br 97
(k 8 15 0x44cb3859ab634c28e17b27c899663bcc92621493255b0468bd304ad8a52849b1872b651ca48579a6cb8326af92f52456cbca8e192294598a3ab63aca15cc03f966bfa7602faddaaebf97b4ecaf93611e3bc2f69d93ecb8b7ae61de05f4b35b4bdafedd83c85389f6546e4eb18e17f6edb10c517f2cd7b5cc5c4be8d1afe5ccbdb2ea384f8b99662e6ad8bd9de13658c2358d32cb38ab865afe2e65ec2958d6c597525230a12162e232e5799516f734af91232e0af65d931dd3717b15717b3ac5fcb1ab69d8ada9221618a65cadaa65ad3102c66253b1d5a117b2ae58cc517b57c624b88be98a5ec6ec0de3c88b3157f1bf2de56d5f4dc634bd97d14a19b5fc1d4528810fe8b21848d625b10c6afe2f6b3852ae607929557655490bfa762f56b48cbf)
(k 7 11 0x50c54c5255f2760bf55c75a5ebc99235465c6997302bce34dc2f4bf5e50b0bf0355572fd3b2e69189d89891211a17b2353b15314655cc102da7613ea395329427c3bc9b1475cc5fcab97e13eb5a461731822244ab4264d2f32443c5accb1892d64ec5cd533ac5982e6b5a1e9889d843d49655233842ce21ebfa761927197302f56b4c42363162456b4c4a52fc61c64d670c4ace65d7b2f29b92f42ca7)))
(br 164
(k 8 13 0xd506912f0af5dc30c54ca746cc96c422e2dcb50b530c5f92214222e7086c55f3245cc5f96e17f326af9bb32e192b998617632c1422fcc30afb6264a360e130e3dda1236b9a5e09b316648e116e2c66197b5dcb3046a5e54c32c3164d865ae65ba2e1225f40652365f92216a16a4d8b18ca3091a61817e6185b96a488e129412ad68a5325310911b109f5ccc918675830ccb0cb04e89f32cb710607ba2eaf97f2cc618625333bc2fe7b887ac646ca75cc2d42cca105cc9d3165ba2e1632be5cc7791a0911944a9026185094a2fe3bcaf9924d84d8cb02746b2445ecb9a665041ac508b30da5a9aa06f2c646cd5294236528851022fe6c48d8c2648308c48369aa2049108b1362c66591b2345a81ac91294c32fd23)
(br 94
(br 216
(k 8 17 0x29c5ac4bd173241b4428a514630e538214a75acbf0ef17e61822c890bf1672251b2d4057897992bbb5e71858ce368c2c6246b5b462ee7197e2c635a5ecbe97708d5ac91bbe1632d6d195312ae6b161a358c38c5faf63163165fade5adbb16f0bf5ac0af43d8f5dc1ee46d6b2f65dcb1a46cb87582056b48cd0ac216a166648bf1022ee48c6b5312342cc95069295730d7ac632e2fd5315362c15e30d13316196cbad62ee6bd5f2c22be45c57cb0a2636e2bdbb1532be48d8b1232d6cbaf61ad62c46c988c365d6f0899c248c46ae644a8206bda1225171930f75dc5dd1b2e63acc950c2941d63296e29c4c44497e19231e448648bf59c42c648b597ebd95e2fe5cc5ad6748c2cc2cc4da462465acbf3dd33)
(br 48
(k 8 16 0x2862ee5ecb3a6e16d2de17eb584d8759232fcb993a2bc2d51b6e5410bf0bf5ac4cc2fcb9a8217e8b85f85f96b1064ea46428a992346c5cc9b85b97e17eb5b12254372b58c785fad65796a98864c59ccbad61236f57b15e61d331bb46c9b9435644bc4589d04f9922f65f89516a598428eb6f5791231bd09d0c36f48da46e88c992363cc4ac208b7644e82663291a31e32eb590a17e235594c463c564b5a62de8af857ceb3125858f6bc16b4c50f042a625a8a11ec2a61676e56b05ab72c7a62584c49120a127454cac8cbad698b260b595e58c8d9312d44dc999422fcb304490f17edc85a857a2ea18c49414dc22e31ea0b7298830e75b1ebcaee18b18b5ad4126e262ac9332c291bc21af50422ceb0e78e7a462de2de58d232f6de8b99235dc48c6d5043acc3a6632817ea089191a328d9b1208317b2fc652e6b58b50218ca624954c5c9)
(k 7 13 0x2824dc15ed096a3420930de564892d42d5790b5584282d097e5981bb33a5fa82d084cc895845853748c584342625337342953104183dce317e3694a14a20c22c528ca234690b306f0e3294692543acb58b594a2d646d230eb0cb9735accea461c6c9aa607b21648c315eca1048c2a9162944c448ca51bc3120541038c8d1240c9a1618846cb986291a824dca12d5c9)))
(k 8 16 0xa084ccb713330d23141159214b31848d1225f45e4a51230b35042cc91bd22ee5a84d89b83bd41266918eb26261898869a463ace11844dc2dcb58492cc75b6216e1235acb30e32e6245a10b9b26bb8918448615049b8a130cd50758c2246489c92b2584d8b2a192282618a19c21867587854148c98afa0448816c44dc917a4a525424650417ebd97315f26c458989234cdb13242823853109130c4dc2dd410f74cd2319448c6986909b9026183ac611610d215e309864686982c259a66919771333ac989c22666a82242625cc31215b11610598b5215b1246249924a80af13e328c22248d0892042345fc5e475a864c45cd417e4c91593926a8c493305f9026182cd3318646842c7591b2544cdb90c713e2625789897e0d32864f8c717e28c57ae63bc85325b102669897e4084c4bf2340f74cd23354911b5ad))))))))
(br 117
(br 151
(k 8 16 0x5840ab2c24da262ea2acb327c1e4e314608b44c599820c3abe9996b1462d69897e16b0bf1824fa66778c38c3943059b0e2acafa26b08226a98de15344cc5abe0855045a9564d8bf2dc085224224428792fc27c2f4895d45d4548bd5854103ca262fc346718718f250d752d450c8b33c2664f831261cba90a9985ad3116b4cd8b2fc4ece342c196878c384590a21e324508b50f218e54aea7199709104497aba861c5050f63438cb52a5611ad16a08b6f4a90851522a6b0877b5ac38bd5a40cb5acbc96f18b5d54111665d990bb16a31c559a27081714ccb314630432e5991e32d7f16b3bcc3)
(br 101
(br 112
(k 7 13 0xc493e09f5cc5291238c664665970890a0b32b98d15ac2de538b70f2b08328a91a214e65cb9aae332312448d15741e5612740a935a9994965c05390e508fe1862a4ef5cc05f4651fca91deb9854b2e3c83bc5b95229c618bd2bab0aea91831c664ba94e918ae93e13e61854c61b32246baa922a65ba32312574246a0861a8e625990c3041b76a0ad613ab0830c13eccad634430d5d51c2f46886185e96e27c891421e5415d50f)
(k 8 15 0x21caea8e2ae5cc14eb5b161122da50827d8f1de2fc2fc5393a54aeaa0865cb094e2dc2142fd6127c344b9997041ade57c194bf58427d572746b46b49d5fc21c15f2fc891522849f0a116a3d8c7aa6ba8cb8b089b106778a7305330afb323565743c5992beb588f8ccb9e34647d6b0a495f6658912447c27cb5aee6086087907951c2f44e8b495211a3055d2be3281e54731422cb505aabaa0ac228e5743444cca918ad68aea822a61f549028c890d12750f08908793e275491e45ac3449d2fc5a85b9520b213e16479149304274a948c750691820fe2cc4f83c93a54afa04ea1e328a39122662663a8a08918ea5497e2d419721c650fa1ec29c4f9125097a0891ec5fc9f0328a127c3b8b722c5f8a48bf23ca55d4c3))
(br 96
(br 103
(k 7 17 0x4291f08fb36539652ee23e618a393b5e45ec1233bcaea7635c8fb2e22420c55829d1f1ae5edbb51c5f8ae9475cd6b17917752465d6b15b4ed9308fad613b5aca394e2d628e8f9860ab51ca4abac4838d5d064a8eb585cd475e57514704f9231212ad4717a53817a53a8e61832547156aeac213e2aca982ac7d2322cab9ad617b13e5588c8872422e8bd0831565296529d43)
(k 8 14 0x57419b18f27d335cca713304fac2ae89d9335acd70d12e613329d61136778a393b0b70deab857c778faba827cef1470b71f4b306f35c5fad6032aba2845f93e2d6cd835d6b17ea9890aca0a11730a151cae8ca4f9655e48b0b597e08d2beb0b5a10a06f1669095d5ac48c9b19515f28ed6ac21122d63286f5d4484b496b50c9f1611de16e5f864d615d5534ccc911926e24654ca384655b32eb58a3848d335ad7314714717327d6b5fc5ad77161246ba9de16517a4a88c9bd2f65956b2cc0a5464584bf977346919de17a9b8a38bd1471234cd6b5cca70a309f112b5a3e2ee04fa8e5dca75cc5dcb32c20a748d371472928f8b895d17352451cbbaf6292919331234dd7555cc3))
(br 91
(br 161
(k 6 10 0xab06f33261c26c429121874cd612ea648b097506b85594eb0b0e6784f9875cc19ec39772fe14ed789d8c3a822d25d5530a95ac136baaeecf850461d5363c5bc9f0a0b1ab59775cc29c5a81bc5d4ab29ce162519)
(br 176
(k 8 14 0x18935c899520beaea1c24485a975684a95cc04496ab994e2ea30e5d57335c2acb31733125f97a1ab68467cb785fb56c58ce9952fa6cc709a1192c38648895d55d06b57524226d730c92e66b84a8e10e12ac61c505753242ba6b5752d464d5f44d470bf2d209d634ae9ae9d82eaae97e17ecf842d6f17557da306b4d1aea624c3abe898908af98b5d42cdab30e186cf8b58afa463965ad0b0b7a162de9196b30cbf5cc57468d232be1ab5ad0b15f24617e85ae21735745745757d2fcc33122462fc51d7312330cd990b0634bf166d5abe4edad5fd3316f16f4cc6555d048d335bcc78d9afe459ab0b8aa65bc42d3361c5a461cc30f22ba7098a0c32742a6998c34855f17d16a0892d45dd692f45dca992a6b448c6c58f2faae86b4be9c2324c317d1a32825dd2312330ca95d537)
(k 8 15 0x29c504b985e9491e22fc856346358908910a2468c85fd232d65f8179575bb232429c90f22a49d6f431462c63a825745049b0a0ae24eda32d618b5050b1b1376b285395d1472de5cc31d1917e2464da82234b285049b2e6858ba0c957451c539162265cc8ca822324696513742c851730c31c28cb12cc842c504a38c343dbb2be346918998ddaba246a08c331257d3709998657cc484dd235045056b0c35dcbf15d16b3163327255d152a08ad9496242eead9868c8a097d13357c5e4c494151c0e151d990c75756b1413325ed0b5cd75)))
(k 7 10 0x7b10e5385a93e16613e6b84f96a13e4599231250421c464a71532d43162aa82c382248c90616b20d611192c2378a9ae6458b58a9ae62826ccb58438c954c284bd61d7533c28267833d5327663c33d4705099e8f916274ab)))))
(br 119
(br 106
(br 153
(br 145
(k 8 13 0xf631ec98c788f2f60de518624d6ae6c993635a13a478a31a5192c998f0af16628c954643164d8c494731e35a3cae6658305ad1421664a8a49960ca5e8598bd63d9715b2f632c378274cb2f64f97e31a15d2f64d97517b65d471690a1575890c6975464cbb1e175346a38bdb1eb982ba4e8b36244f97ebf82749f16665c2fc9504f8b365c574ba93a5e81964f8489165fa4209d1672bd8d2ea8c85e85eb1e31ee086544eb3e33ec697f31e31d5d1ab18f2bc60a42b9ad632a6840de4e8c12f4244304bd09dad24ab5a1ad25575032d8b59cb996f2f65fcb5aba0c92bc2346493a16b234c148561)
(k 7 14 0x17517143c5cd211ab2f6242242d0ad62d6c78b5a5e16143d3b2cc30ca393b14a0af51c2bd3b2a64bc1b4b88f25adbd12116b2cc2bd7b61c7b83c8694a51cd2857116b2f464aeab480dea392f22c28c618b30598f606b2fd2127c7bad62a64bc1bc9f26c27c27d0f4ec1ac2bc7b0b31862c24646b27c5ac6f06f26d7b30417532a8c8c399d48433a90ae60bf73d5d27c17e4dd751921195d45f93a1925d49f54c574ab97f4ed5b))
(br 160
(k 8 12 0x1e421c55c6f17b30ca10a12f40fe2449328e5c84582d89146ca30baa8e4ec232ba99137ab58c6a5e59817a2cd1b2922bc7bb1a17a0a12f4b3292ba85d4b317546d5d5dc12a3c8619422fc1363c837a363dc525750a4aea61aee1221e4ba8bab32d094a2a66742845c97a142a4863d6b0bf0bf2e42fca119f5cd751772d65ccbaac2ae8342cdaba6648d8ba98b5ad6f0b691917e5cd7515d584142598c946d7b0910b3236509610615d45dcb996f0951660498da4f97eb58ccaea584c963523)
(k 8 16 0x1610af2461690b36652346431a5a4bf0598bf6352322d3b0658908fa19687b2e46410f66575242b9a8e17e3122362fead97e5cd2305fd230b597543d971f42eeba9c65854705faa6584aba6e12346cb5a762765ac5ad470bf26e2d69d8b5ac22fe585472e691916ae8ab8bf1bf2ba634ba9732b6918b98ab97f56d770bfb3617548c3b891936cb80f2918a11924dab609f2eaab8cb1692f65d57f5cc5d43285cd211dd6b0305ad192bf96b4640cb4856b16b2cc6ac9b5854709b2c23225d56b196192a4aa617b189585232a61975d45fab69b86096b4bc246b5957064b1ab086357f04e857966c6ad60a15fd690a52d63255746424633c5995b5ac192b4afe55cbf0bfb1a2feb495726c2cec49570bf32e26cc49575dd5d4ecc3)))
(br 103
(k 8 14 0x14e42b162c22fd6b050a8651822c4eca194ec78c309db1eae84ed610b0a4628e8c8bf5ac4ecbaaba438b585ad692ba368ae8a755cc91470aba768c84ed195845faf225e1c6a39610b5916a1a426089793b0698e3066ce32c23d992a192f0c6aa625eab8b98a9a5ec3854c855e5490bcb1a5dc5e464af69d94e17b32e32e34c5f8b090ac6a765d497ad605fb5a54daf0c95dca48beaea4c55d0a997e11a2942cc9146429491ae617e2321a6cb9733242fabd8bd96b246cb97317e5e8a55d429c5c8a116634a3285ed73324122b58cbaae54c48cd7ae612666c59af65f90a1532445198b09185eb424885f923204184c96343245eaea2a5615051b)
(br 112
(k 6 12 0x13314a5cc2954727c61a1e5842cc5d45d4b35aca38b59532951914113319420c548508a515e0c35cca9195750ae9495d45d5414640a32053317a28e548439475742f5415844ccb084195e68a4665943)
(br 97
(k 8 16 0x4cc51c9193a4c478ad628e24609d166c6a6651c98ad62492f0918a9102294790528f21a240a1e1361ec4084594a50848c4e8ea294bf5d443c09d194bf152152a38a38c693a2bc8d0871331335749d1e45742a5755052311912f0c551c8d2cd6132c17b43d470650329425ea4621e284a507ba8e0c9ace5bd33032a8eb98b9aee266a999624613e4697d1921bd7b0be8c95eca9a6e1ad5fc5dd5d4ed610be93e5942b65cd495dc27cbd8cb51d57043a1e21ea38d317b1a35a468d472ea5751915d28ecb827d212eab98ae890a8eb08bd9234c45d45745d448cb4aba2febda32378b4ac2173585214cd6b1734bcc1)
(br 100
(k 8 15 0x5acb303d8584d715e458b2961232598bb17eb58116a3aae28e4ed6b57455c1211ed475ac12127d6b2a6a185a5612ae9d8c3a5e53866d2f09f2ec25e4f97b26c3369797b1ec5ec214378bb27cb0ad64ec5ad5316b0f62c25984284fac2458c993691a66608429732c22ee2ee10aab82ced78f6c696603d94e2ba37af62ee27d573053b0a51412ba29c7b15d10a98827d7b3055315d13b26c5dc4d8b596f5842d65858d2ee5bcbab2e0ae5bcbaae62f62f6cc863ae642a8231a45859c584988cb9672c29d9496347b17731ca748c634b58a090a18e2fcb988b17529ca51412d613eb98c6999214c39660a755cc14bd1b)
(k 7 12 0xa30a33442a6c5a66232276cb8d12c210a5a4b0a66b58b5b261612cd7f17317b5857515d0c10fa5056b1530a15044cd9709f0a115265d410fa4d899ac22825faea10e13ab09a26582cc26cb0aba31a53a76344166bd95d0cf9b11742d6cf90ac68c6ac2a082fca98598875cd415d51b))))))
(br 123
(br 106
(br 145
(k 8 14 0xc58c6ae611218d5ad411670c32ea312aea92bd859c30d7f524912741fc5cc8b17506d0feb9a82648635751895745b4635175fc59c2ad7f23661846d7317365d4158c58cbd96115f15d16ac5ad69d8b58458b596eb99890c4b165ad7515f0b9916b5afe2d65cc1857505b5896357f0c5ad6312bf98d17f26cb0aba4ea665f84d85a9614ec5741635fcb51635d49b5242ba5aad615d6242d5750bb12665ca9b1a26c2ed735045ac5ad8b15f26c24d7f4ccd705d91231233613ec491e5f8af8cbaf64d861827dbb1864d9970bd9862d4ae8bd2fd7f09f0bb35c5f82fc27cc35ec9b58537)
(br 103
(k 6 11 0x2ac5b89f5042e655a8e24d132e42d6b985ac5b0f66b94205aca38f658513224b38b09ae65c8f0b1b4257cbb854cb98b72f658d751732f62e6a9849ac68da820ab061b762da262eeb99972ceb582d58b4ecbf)
(k 8 15 0xa11ae5d57108b1864a861b3209538c65861834c8714a30ccb1261a62d4b711f27c8902be5b8a494347c5747f11f25e122a18de1c62dca494317b362a3aea5a8a1861a3e698524b5186789124d826d7516b16ea08a0861ad64f865d6b2fe4984a9752949d97ebb85fc2dd4307b4cc2fd6b0bf30c0d1b3a635337a4a525422e558d71122e430c63c50d4745ce093622e4dcbf1b451c14aa196b09b30c596642d416a7193726c4cc9d97e65c50c5fda35cc22e2d49b17ebbae232e18f32c8918f38c5f97a0c9156bf9610a38c95fcb5a664ec9babab480de36aba050cd35d45f95d1b5171371371b4c30c309b45c9bad214717e50d992d626e619221865d45789b88f1c6558c79371372c255ad21695fcb0aba2d626cbf4ccc1)))
(k 8 16 0x1471562ba2be648ab4ccb30b30b359c83055a26478bba3e08f88b3162d87b2cc47a8617662cb5852834d6b2cc14ab49762c25ac7b50c312999564eca70b308b33cf10e30c919e30cae9751b432e38cb985e99e45d43186b48a19222d69983785dcae9c62d65dd69324678c3584c10ab13b1410cd90a45ae65f847a8628651c1bc45cbf324e30c10932dc9185f986688ba83db1a51c3043049f07b48cc90488bf176122c68b180dea1b361975056b1a351c5855322cb523c5985accb8b62d6379611eccf35d1b0538b3029d8d46c294b4842b1a5d9c6648a18b30ba8b191e708378b312631a3d9927184785e98b38c4dad25a8133304599775d42958d18b5a43d8b491e719562d21770c1156b49c65e8214ab324618cf3c52f08111211e0bf5dc78a8211e3c45a4ab17e35d330bf91ea397a2dccb))
(br 120
(br 106
(br 95
(k 8 14 0x634ad9861712d51b057ad2112294c30c35dd7f08b9755dc5a80b746c891225a99e2ae236648b7052a3617755cc917b5d4c3175564244b556d4905e96763430d690c356cbbad6089292618c105ac892ce61ad222e2365a8c30c35cccf4bc2eebf89d97510b5dc2f55b30caba6e0790951164496e2f646ca50895ac67c61864aea31ab982f4c35ad7700da5cc89635c13322f5a15042a66246d2d6254b88af93b2ae0c5916d0b121711160f2618908c3275a11a15cd6b2cc22c5ad8731216d17a6256b2746955756c5fcb69693125ac1ad5730533)
(br 185
(k 8 14 0x11709f121294c304387f30c22c61822d5f21e47c892dc2fe6186197f5245d5412664f96611727c2664f85bafe4bcc326c58c4cca096b1121364a8a1aee5282bc9b5a4136a48a9aea5aca3ab60af2eaa38ab94745c2256b02bd6b45c55a86326998b3a825998e08b9472eea48a491755c22e5aa8617551d6b07d17b59d412cccf0b51431825a45255b45c26cad93357c282599335ac2e2b588b51c2d4a39410a347c16aa4844a825ad8d33cd716b09d169285472ee0a493ea38b5067d5b5c4a48b8ad25b91205088951caf97730c0892dc9d4cca08a398f2fe2256b2cccb)
(br 140
(k 8 13 0x2dcc986198256c1865b8cb5dc1861865b8ad98e448bb93e0792cd7b0892da5a94a2fe186baab21965ec1166786795361c2f56b2d41fcad85999e31e1872ccc799e3583f8cf67d1750c33c61822c8d96a15b5acc31a65989b05096a26cc69ae9d847ccf1a618746c56d172cc5bcb696911b5c4d70a132c27427c5ec9d32c32c8f15715f2aebd966618665873125dcb485eada1a15b5715ad470c715715f5acb3032c9d694deab6166c38bf987186b4830cb330533)
(k 8 16 0x31c892d428431c891171e4a5133304294ab0ab09f35cb30b52bc224a098715b45c5fd332dc6588b9a60b75d4978ba8b725ebf88b91e2ee2b671d6f346266bf93727cc314909ba926186184789d93e2dd870cc88f99e2ea63a8e2d6a19410d999e30d491bc50461a1e598458b50a39161ecb704ed4125461d6b2ccd71410b35ac618b734c45c4bc5797514345cc72662762a64cd130bb8de29234c9f11e4cd5b17f4dcc313b099a2e379ae4d843ca491265b7603d8ab45ccf18e30c30c770c34dc46cb5a3e27645c13e61a8e34c30c31d0f05b27c51cd31472ae28e8d93b16750461ca0a861a659d6b33c892cc18e2366794627c2cc9d92623651c7b09f1890cf46d8d22cd717f2b62c650458d171171e41e4c331c45cd315e13e6b9362b230cb58890a10ee2cc34c5c50f2254732d97))))
(br 103
(br 96
(k 7 11 0x5944faf22ca2d68f94605d50c2f56b5a45ac578a317a3e85ec7b04a91217b50ce31bc1123788f1165f82ac509c61165f90a09528c5f85f956bba2e1461572d6b985ed6b4645ece31ad225470892ca35a2f6b88d20da528b28a30428f6bd97aa1858c46ca50bc94a5f57b1b4295571652f6112519573254929c29cc3)
(br 141
(br 46
(k 7 10 0x32e35cb98b587190a14a2842cc5e4bf214629462d614ad88da059b62bc92245865c8f0a138c28e71824d772ca225431435ccb31731532ae35eb995b524bf45c2fc718478590c21023e81c919245b10c691e286524a10a494242850902c482f4a10fa214085294a1524146b98e31422fc815d4b5)
(k 8 15 0xbd0b51bca106925422c1bc8f0b521ca518d0518c3166a48952948906cccd97106bd8d2258952428c952942f64a84096ad684a8a317b294254b55f40a12d4e30b314e2857316e1422cc5ec1f44738ca305a942346634e323c1a44097e5eaea03e9492cca1ae623c5045e413eb9a2e13ea0b1a316262b995b28c1896351724413ea0aae19b5057b195028c49b36504810e45e96a5f85245282954962c5e97e50c2dc5c4336c6a92528bd5cca705cd490a097e674c965429c524b309f2e25f94a44824c9115b28617aa394628432a6946556d31a072ba9021ad28c49975324b506bc7b2cc578255ad08131aca96a5957916508f5ec0e423c632d4a51ad2ca28eca8bd147294a738c85))
(k 8 16 0x14e166858505632d42e63d8b9a164ec8923213b504bf00f68b9664482142e9124584594e2ac54c3d96b0b323255ae61655ac6344186f23e45865cb9ad630ead82d42e916cd8890bd5ec254ab5d41742f6418ab336ba8bb91917b1568fb0ec4841844829c41b0e2ac8b65c22d730559167190a518718719191a41412946922416a8c8f6055a2e5ac5d5948f50c1ec10a5ba1610a5d45ac5b8c96348b1560c55d42f45cca52142162ad732dd671892ea24c14c42ca716a17327c538418a7504ab0ab24c8505d2ea518c68cd94662c4c42c65ad8d2d24858b13106293e408b3b12dd90a102d183424f85bacac684296a33651ae64597e2c65d4c4862cab2d64ed6723c1162ad971062e614a4494ea189d8ba90b316458af16331268c6391e18911617a5796a0c6ae6458b985088f50cab08f58c11e558478b517a4984984491652b168b84590b29c8538d2f)))
(br 97
(k 6 10 0x2dc1366095b27d57044a26142ad8ad9362625fa3609b8de5dc4d98206a2362ee5388d95e3a8bb86f0ea609120bd196478b709d304b31372ca25e3042251b0d423c2b65b91214e978c126e64575294d1)
(br 100
(k 7 11 0x4e83faea2bc04291259aae09f224ba9ae26c5f96e08935c35d5705951f35d6b1c613e54cbf3041172249f173157304a717508fad654d7311765cd70a991735c2a66baea22e428699824d8a093b1412dc8b97e0f62fc2765f94607b51ca72be71a362660895d4bb94e08b2365f8850895d4a30a72d214e9985f9652ac29ca33042948587b31d2f)
(k 8 14 0x11671816aa09312b64789f15e10a1a49897e8d81ec46d771890a30b55d4812a6989c69782d64491626c5ac7b11b049a36a088d8f659446c9f2cc17335c5fa369881a4b31361476c4a18c39436242d44faea6bab65b8040a62478852ee71a5e17e5985288f16e2cd432ac1662f4344225315d5410ba96308f9a269847cd32eab996eab85f82d25f96e32c890a517508158cb3a6271a5e0d155c2fd3b0af93b13b2fcb32f412a488429412f42bce34c45cc4ec5a9665582766897e52a3685811e29dbd38c1464591b1bd1ec2249b2dc528a48698b750d65046ca71365eaf60e317413652829ce3215652f62fcab0bd27cc1)))))
(br 112
(br 151
(br 180
(k 8 14 0xa91612542545e96e0c75cc63cd68bd584b314309506790a2f4a75cc1dcb30b3584b50538670bb216ba8cd98b22ca30ba946175254548f219b23c62ccf22cb515e718cb0b512a085674810639c65e94211e31cd10cf0f615e5d90b2ce4ecc582243d8a733257863cb3a66312c58b9ad6ba96332c58c2e6ccad662c2ea99976898294bb2162666586595e71a1e14e50c32c770214a7254598cb152b982bc9508529c2bd33152718678cb0cf14e4a8719522c661cb358432c14a999c65e832ca5344ab)
(br 204
(k 7 11 0xa315618e1c6538b364c44c10a898d55cc478286bab2e16b28c55ae618d2ac6388932e4294e192216b99663125d42acd504888b2ac8538ccf0bb16332c5cc5cccb5ac226b59670c5aea2eab19c665c6345aca35cd41014e63a262cc65ae60a5504e32ad31)
(k 8 13 0x58cc38c31563125ccb096a1732cc5e442caf2c671b2611230c216b996665c2bca09c60c916a518164559c64294e0c352416e2a45293a2bd4132d77029ce32146a814eb98d5254214816c438c2d46a9160ab38cb9ac64884a855922b08648458b314223c5d2a4cf05a9e1174312156658e31848505282d4e314e4297a255b118905d29c61ce30a532ca94c444c53810a30ca494eb9a6219729d7710b1732ecb3055a1e316538c721610b28c214bb0a31ec5582a56318f59ca391e988448d51562922ac6a94a42c2ec558f6bb8859667184a8a10a91742e65988f14e10a23ce32946a8214c91521c65a9410b518650453956d699e0e34c4bb8c596b197316bba1e17a2a4a132d75)))
(br 101
(br 186
(br 145
(k 8 14 0xa921e6bc43ca74ccbf8564c4a1ea48bfa8e28e35a9995d2bc43c43d490bba8e618878619ad3125245494e99b2e1ad1ad2dc5385387f2a420c508ab2f468421653b1eaea6604196e87a9216718a2ac31632b5e9995e0a717a195170d54cd475cc11e1af4ccaf525190548194a96b429cbd17d574a9a66b08878af2c25bc22423c539612f415e44952c585788f4646343a262ca70284a917a538fe0548be4498eb78d796f18d2a4af5cc43c28e63c89047912d89612f431ca965d41)
(k 8 14 0xb59531a2312ae94906296608f34423c184bd1a253868977524a50e34c4ab051c6894a2f45495615617a2a46894abb852a62a084093126650428245d99524224bd1772b64c55d1412a42f5692845f4564274b72fabb817a4f8af1ec13a3d96e08942c4f8c32d62f5310c498f2d65ead29980d129d0b16e2924f8adabe9984f8d52ee1e5172942244c4b71991a252a822b60bd22e2d65385eb3252456d5d2249f04194a14e274892dc0bd504a52ac2f6bb93130d4743c2bc16ea08a72d21a25dc43a8e448b591728216b27d571575245ccb4a8e5981125b9a2ad8a08e316b08551d734c4d3))
(br 180
(k 7 13 0xaf51c22c628ae8b32bc0a7574548d12bd332c615e69ad631e11f1a65ddbd0a70d327c638c523ecca8e58d5716b15317aa385985791269ac215e43c69834c6ecaf5acbf8b5b12b98e34c4344598bc84f966698688d3166558548699a2578b58b758d43)
(br 204
(k 7 15 0x2f6a39171495746245cc5757d48caf82dc47a46336be9892de2b6bd9791bb5cd47061a8e988c78988bea46a48918b728e4195f50557193063b2e31e67cb78af62c57cc89672e6c9a8231a21e5cc22cb990628e579121a63ba6209f18aa38a3abaadad617b22e5acb30d356d43)
(k 8 15 0x17a08308348c89065294224a90a510a688342598638a748c10e214a53449d1b16f42045495e99ad6122a48d88a90d32f53116b2462d6418879bd1bd12211e54a464c49d0bb8b3a46a4ac613e292918b30854c4d355c2c614e698b70b722e57aee2ac5cc5ac8b9a61a255966a1813a35a57a6631e0a73562dc9d4cca948d610ce834cb75045fd470699122bd890418af2dc225475ad77087887b12b59491a633e2bcbfa8ead85b887a8e1a62aca3966b084488c9671c15cc68469b76ab831ac58c49ab2fe2ce57a664485fc578ab4ccd10d5342505735ac63c4ccaf1335bc5bc2bcb7a66b3947032a3ca665bafeb0a4616b2142de67cc7ad621e6bc57aee38c63d736745cd7f4c55d))))
(br 106
(br 113
(k 6 10 0x5d85291e2cc504a38525752ac524b50ab2ea08b2d48f0ab284ab8ba88b28c55ca3966ae99e12a10b2d44a9664cc254a494a574af)
(k 8 14 0x1610c22ba3c96a0b999e46833c8d5845a412a638cf57416f2feb08ba96133c951992ea2c2ae96b31c890578cf2d22ea504c7254a3ae63ca460c32e6ab8c59610cf50d8d1572f612a2f58d5ac2bc5242ae45b326791a0c25a8ce85ed4755ca18f2332504998cca921a14cc7916aba8d693b17ab4a322e60c224c4e83d8a3a868c98e2ba3b84a93b2860f2a09492ba679562824ec3586ed6b5ccae84ed8d28e28e5ad730cf2be23c6ec9f5755705acaf13e23d5d2d428e458a3a2e2d56934c17712215e91a92c68638448b3634bd15b0a098e17f31d172cc166448b5856d1717b31ab59668c99e11716b504b311f16b2865999eb98a388f0f623e44ccf24619e2bcc683c98e59986cc827cb309f15b09f44cc31992cc2cccf224246a49415cd5d06191e16a17a6193e2cc0b330c952bc2ccae859a8e50ccf0792ba2f4c75a4a1))
(br 91
(k 8 15 0x10f0c35d462cb588faee5d4d3062d41061aeab585d4cf624bb94e14eb1861830cbbab62eab5a46246b39661762cc51d6b34d730a70a3867a825385cd4128e5988f23e59d6b0ccafa5acbb94756c2925994162c186b3a768c8b582d64796748c599a60bb625632ea04796647cd322cd10ba94e069ad226e9d94e44830d5f15d5049b8558d351c9d96618610668857d3307917f5ac5fd3b30ca38b5a8234cb305fc7b2762fe5d9862d6b794e91815d255412cc5042acc596b5745494e1412cd3b33d610529a22d656c3d96619246420c5ab12189464ab0a7156428549ab2c6152c3ac2678294d10a994158429c418ab5cc8c99e0ab33c62455a3259aea2d631a2aebaa8245c5dc2149d8ab33c5ac5593b2cca7075049224d134d43)
(k 6 10 0x14e18e598de0469c6528b323c4f81648d1736245cc850cc867156c38cc98722d8d0a910a30eb0ad2095142325190a95042c2549ad2d422c64956ba99e33210a584cf0b099e2f48b8d15a4af)))))
(br 106
(br 153
(k 7 14 0xab0d58ab45c97aea51c9d9660b3224bd85e9960da17e2842fcc395631e4dae22f64a95d1e40a545c1750f65ab362ad4723c9785cd2f2fc8b5a421c5246597b294af0528575895d42ae5f9928b8af276ad85f8d69710951421ae4d9475d423d5d22414687863d692ea1668791e2425c4bf03797eaeb7a31e43c2acbf5ec51c4ed7b2bcc1)
(br 139
(k 8 14 0xc69572b617e6484896324255c6255d05999229423652922c6b4203594a5f8c59572360ab2fd732cc2e6458ab11e0a5142ba98f1bccf50431a2345089516628c6b4c69166782ac508a333c2cc5a8a318f35c3364d8b35fc6f6842ac30e5a46b18f6246f23c2ac112244b51563048f2941fcad9693254304d95b2be6b85d4c398f5a406f2cd7516a048b0e1e4ba96abfab64782da45b360b522d5b0c3a3659830e22cb556c8f023d9b61cab05aaeab999e19e2fe33ca305d4cf5a4ab5ed47)
(br 160
(k 7 13 0x1bcbf057d7b0bf46c930c9a1e51cab2760b997e8da5e5982d4ab04795650d8f17b2862c6057d1b574b51e5a12842f45a8c7956488ba81bd7531a558c6b3619b5d4ababa4ec63c5dcaeaea58d7b0bab428d92619b5d45b4ba97746c68d7b51ccf051d9d2243c8a10af19e64d491752f611e5246f136cc826c791b45ccb297b0bf33aba92a091193224bb88d942a488d92a08933d99634a5)
(k 8 14 0x5f8af0af2f62b62bd0f51c858bb94757c584c498f08f51d53069966284cd97b15e06f6ecab33c5853b057c6f33cbba9219327617f2ea9b93685846c6f51c0d356d4743c2bea490b25e16956452a765f8a1858d8d08b24549090a86b4824d1b2920b1b5a524c7b1a0d690a86c38c7856479525750afa9227649aba06d5a4bd97511b146236498a495622c47845a42c38584930bb86f24d1b19b1421bca311e2ac46c8b5754733c50c478b9037a1611b134574b924cb314907950c1ac37a8e678679420795c4a52bcb5))))
(br 103
(br 141
(br 174
(k 7 12 0x1576245d418ebab3619b65cc3ac635eb98b1aeea0847847aea10aa4abe32e5ec6c4bdb5e2fa5e55705a98d6bd5f0b518728c146245a16b5774ec5d466cdd8d199b376d08af2eabb8cb85ddbd1973125ab5ead85a86b48d2ea2d4a361c6bd5f1bb5ed47)
(br 204
(k 6 10 0x504bd057d415ec5ec192bda82ba86a0bf28c5285f9162e83798219216628c524bc88f284594bf45c850cda864bc55cb197b4ec61d470890ba1ed890a097a07b5ecc914aba8c1024d2f2fc2448d214a7)
(k 8 16 0xa31a111e28cb514a674286699170bd11a11a4896a2e65dd95143192bc90a2822ca58cb99772f62e6a4b661b166c6bcaf9bb5ecb2afa2820ab922478d18f6122408a490a5ab42c48b997d1796b4af8afaf6b08548bb9794640fa5984497b29c255793241412a4bd12a508af9470c928e5388917117a204a10bd2541973425b5412f431ad6af2498684810f2161346458952a42ccd0942be96a17a15766c5e54704995251c66c815046b4a0abe10257cb18a39632f52f2d416aa097e30e0a92f65ea825e43122e851ca92f4b502e8812d52f2848f0afa32112204b51525285e82165e8fa0b6204bc97721628e5e44090b2a59b2d414acda3207b07b0a9504a11120de4ab36648cd8aba825f9460b899b312a48c4a8e8b8cf87d0a3a5e42c5e96a6358705aa8e336624d6a92bc90aba8c1)))
(k 8 16 0x14714a29c5ed772762bab085a41b47b0bd9569094e1770a711e429561565cc379162ea3d855aca0da5dc5dc7b5ed1713b13b0b51ec471770fa61c50461cb523c0c15ec7b29c6f03047b5ecc5ae628263c4a8459920cd91ec3a42282484a10c79522047d2aca350c18732459d411752d50b0578790790670de8cea1b0e312b197545c0b22e8fa0ba94719c5d18b24c5294e429562ea634a185aae642cb08b0b162ea2425cc5a95f2aec58324324890ab5945d4b545c485950b55e553053956a19472148b0cd9160ab66d7508b88d32a192b29563562864ed630539564596a428f606345d15318d61cb198b2151718d29cab0a3842aca294ab0beb162b2a997e45858cab30e18763418c85081624b091615610a2c6c6916ba96a4ec8f05f9162425d445c484a72c6de8b4aca5593b3052f))
(br 133
(k 6 12 0x324a70b52fd3b14114a578528a71772ae14a64d6728c17a5a90a18e2e65e58d16a14eba8cc91b2ea61ca313b2fc4299205294e429569782ea8789785aaea14e2ce5f97515e52a62a08a08a52accb)
(br 100
(k 8 16 0xbf27657c45d571771992ea14e60afea189989d9022ee5a4594c15cc215310ab098b164593b28c07d14ade9562424cc4a9362f20aa379765949d83049b09b22422d8b0468de5d93b28c2ec112999824ec7b29c28445c45c57ca55d4999361765187b31d2f053a765dc2b63044291a1825053b2fc09b6bc6bd7750408905a8f646b620f6cc8ba5842e2ab9932fe61c1ed732ce346bbaea304a70499412cc282c6a625fa5e06bca764d7517f12f5d46f51c56ca38d7a822ba5f8c157d1b)
(k 8 15 0x21e2be5043059b23cb18d317e01ed7351c28ec4851c7b2d45595323c2a65a98e11e438bf05491e2fd4132d7507b1652ac312b48b4aea2d22f6559893048f0fea180852945d91658cb515631e11242b160ab1025657532c196b9987175316b385658d2d2a98c49753462ea6258b10ab1a6218950cb985d58b4c4b319b14332c2d4855dc4ccc58998b4ac634a32d750b4a668794e1892ac8f3052f0286bf8de25eba96a57c19b1ed7523c5f8bb8a51995f4af85085dc47a5e5aaea2ea5ccb18b995f684bf5051b))))))))))))
(br 174
(br 112
(br 78
(br 173
(k 7 12 0xe96142ea6b5f92242a6c299731255c44c749570e9245471753166253368444dc10c2a2668474a9234238a33e59c950b597743c48ca997767cd5b422262bc6299f705850c3b4219f32eb5aea226caae631268a7238667cab8748896240d75ac894cc32c48c73946047a465acb767c2ec224b755c851750cfaea42891afea38748b3ad65d5a3044a1e38e050b36c4ba2ba8c4b5a08948ca3b3e28e898df85b9335ad6731d99)
(br 145
(k 8 14 0x19f28e52428d893421f516b2bec2b321bb63da15cc0b7146cc989342c28ee0951e42dc519a321e2e663b324482dc7909cb1ed0ac234238a1bb6858f32a266d68d6b1acc8c6b8205d54167d993423360ee5d8bd8776fd39139635850618bb1bcc68625332dc6648f0c6b3255c685755cc4cca48ba9495ccc71a1614890af0ef2ac1862acef18e35c1bcaf28cd118532a6241c34e4998f2316deb4218b30ad098933a6b4b797b244c6ac2b383b96115e15e24c618579460de5d9ae0b996e4a87703c96e448af85dafe689f61612f45d8b723c1861ecaf1463422fe5ad992c25e8ab3bcf7)
(k 8 11 0x52416ea9a722f6a3854d8f26e57c5ed475d42dca39ee31e6649d8b718f4e5670b9996196b08d10749963b818ab09d23445ba6e15e77832d130cb2eaa0848a924ec28265ace065a8e878a096e5249d9f6312312378b7175342b08c4afe9b912bb89c859c898f2b08b3b1214644d9916b17b625750d1a661614cc635633a43a573175266b588b9372be5ac6254915f22e99ace2c258ca38dd863a8e18edf9335acafa26d08bd83c942092342509d21ce27d130a49852c28996e4ec5cc688b09411e4c6ace0afb427496707744d395dcb3)))
(br 90
(k 8 17 0xbb859cd12660b32724cd8b584508af292ca8b18af1eec6868b1212318f50438d531971c6a38d16c40bd6c5bd744c4aea0508f68981f642972b083163c8cf584d70ad8a6cb81e54727231e57c63d6114cb30a32ee48c5bcb09662462cd731dc22c48c678bd3dcab82cdb35d45789134423c3dc9718f2be5989c87928e679c6d08478d11420ea59816b2be4e4796c4d0ace0612cc888888f2dd86b8e967c0f25986c4d0966b39461472726783b9665251306b8cf1e4f723425c5989d89d96b222d898926e68423c62db10a111636269989714e0a72b385c8b344c25cd089b8976c4679ee05c8b31e5a1059172c48598b926ed88d88e227250aea35e2ead089b8c6ace2ea4bb621eee0abe5245d614684699370deb1e9d9331370c4a6ed086b9371c6c58688e34ccf70598b911e38c344bd59caf0b3316166998a144d69)
(br 72
(k 7 14 0x2ec0ba5095b30a448b599e176d585842dc5d91256c45946c38558cf58c56c11e5082dc4faee4dcbd22438ccf34c5ac25c32ca12dc0fa3c8479c6558c38ccb4213b62c62b0a31e9197716116b2162dcc788596b31d9918731479091b1e42c8b28c05335c790790ee658e317a21c25c952bc2f463c63d6f12357c38ccf2dc1c64487191e32cab15e69ace1c62bc4482bc5baee15e1758525ce9)
(k 8 16 0x1231662ac1f623d61185342298d0aea1dc9708f1461466788b0c51c62dc970a319e5982998e508ba9731772d27185cac21762845d4c719928da11f42cc0d72e4971562cc3a4cc946c28888ab13e28c30ab39a12cd730c2ace27c1666789f34c51ac207d5b161434da1185665671d25791a0b9196468951730ee5585794216e2f46647911617a5794616e31c5d4458f728c2b65c8cb142578f61c62bc5d8175852e411e3ec5096e2bc1462ec698ba5c8c2851b426281acb90ee23c658d12356708d3a42dc508c50a32e45dc7d5d4196348249a25e92e2ce2ce699870e30919722848d2bd690b91de5843bcd10d132c2dce333c85))))
(br 182
(br 156
(k 8 14 0x67d6b48c32e62da518d48ccaaee0cab3e6fc3cccf5ac0d16f4cf63c1e6b383364e9953bcbf0ddad65fc6fd9f0d1a66af82bd3363c1a242b1a7ba46cc80b338d8b57c3dd3b1bb13b68c7459b59c6bc1757351168c6fcddad66ac4ecc7b5abb89d82fd9f5ac38c6b4cfa1e15e1c6ba97e88888888b3e7387196ead8d68f31bb5d428467c5dca33444cc9b02bc853458d3dc182d68ad8cf8933bc59cad98e2ce7d8b597f1a331aaf8b5b3e5dcf7274859632fd23624624bb95f15b2f65dcbfb5a33e09d67d2304eb3ebb9de15e57cbb9c62d624666cbf0af2be718c4aee17738d8d1233cd6715b18239cb58368c55dd1319f0d1afe66ccf826c9d62417f1ae59c891424eb1a918c699e0d59733764e84e8b91b58d5dcf770461c18ead9576246b5770f18af316c4838dbb66d6719b0e35dd130cb8d69a2b3b1e0ef4ec62c62d8f18f2bd673dd69)
(br 96
(k 7 14 0xb18f30778f759d231c1222684ab8b3b12bb85f8cf95716a718bf9eeaf87d8e316b55cbd85b8dd9ae1423767d9363bc66ca99c67b8738b319b2b62acbb9c63ec19b38cab1a63ec9b44d470bb8f311138d670dd95e62c62c46c2e44db125abce29217e8d96b5ecf74ec1ce8980ef48c48cf7396c7b3215748cb39532be51c48d8f6240e76ed8911363c71b42ba83ec26cd717e17e77a46246af8b4826cf748d8f5fc1ee0ab3dc8518e5fad63cd33)
(br 72
(k 7 10 0xd10b538ccc8fb02752334471a921233bd332822462462aebba922662ee4cd673bc1125dc36a92718ab9110af5ad3b2825f835e5dd1b33c33d470cf15719ed09ce312ad86ed470b731e2bce35a5130b716a4ec28ec48b9871a8e28e44b42ad831ea38b99476857725ce9)
(br 78
(br 145
(k 7 12 0x19919218e448df9de266b3835cd13765ccf328c66c32d332d65dc5ad3b0cd941050b3299aea738ba9f65f85fc5fdbb1a24d857d7f1331362ce62cbfb3edd86648963457c57d7f18d2bcd1133142b99ae04b95e1865e9a25ccef18b3465dc624bf9361892826646653b6ec5fcb58dda76e4b1a18d5ad9f0af1772fea4af615f2acca99b0ab5d457c9b0ab5ad332fcf7)
(k 8 14 0x32e5cd7518b2ea899570bf3bcb38b388bac6316af8ab9415cc2de65cb9aea55d331bb51c266b9859d332fd6b3a42cea09e61e617e7782fcb9942276689ee13b345670bf9ee3c82aea493651c524ab97e74807393650946345750a11de4ecbf2262822fc51c9b1972f62dd490bf4ec2aea4ae674966197684c48624b3bc2a082d51316b3125d45ad6750444c1e5412dc5acbf3dc51ce70b597e3dd3b17b17505fb3a634f70e76b43dda17854922577043ca31ce30e89a8e1572d6e482ead09891177259751c112a3b327482d674b42624ba855d8b3125d5994cd5b))
(k 8 13 0x5ddc93a42ae7487182f5753a59707963da1026d233dc3427d9971c61ceadaea0af5dcad9d2c48b38e918b32e07963da1050b92c4aea17557ca38ddaee0a13dcba99e1733dd2346c5d459c32ebb9752242fccb97333cf70c316674ad6a08bf8625a32fe7b87bb421ee57ad20e70ab38c39c3cb1eba96b0f348c59c39c2f4e92ccaf0d5ad62bcab81c657b12baab62ae2bd6918f19b312a38f31890c6ad66245ccaf9366b862d6b2fe6244d97e919ee9982bce32b62d65f862c7da461ae679ee2363765fad22d22465a51b2d6b3a762ae5d41472be8d989684649662246785fc684a135a7b87b8d0942e48c4aea918ca9ad17f17f2fd230ca9ee55ccf033c2cd5757d8b0e35dda11e549)))))
(br 92
(br 94
(k 7 14 0x38c7b8448ba1362fc7385785793617e4584d97728cf748c156578d30971a548c6797e15621e699c617e44c519ce08b8930c23f86d08f96e2fe499464cc9705f9372ced0a467b824c973a48509b9a626ec38718918e31ce9cb5a2461c648caf1390c4a7271871a824dcd31233ed670e31120af38ccf44c910cf16e19ea38bb9d21c61a6a395e1235ecc589184da8e578d339c31eb0977063d614dc68cb09772fc57c2fec7a6e4da460cb214cf3dd21)
(br 54
(br 136
(k 6 11 0x14735c13627215e4d96a3a89ca1e7383129caea77848cef19eb38608ab07b157624559530ab57c28d0f4e4e30b09ae2f61a62bd673bc71a7604dab65a8e315b4ece9)
(br 66
(k 7 16 0x1611ee5d92e2ce5583d8ab1e6598cf04ba6e718a097f1e62ce43d395cc2ac891464ec2fc2d5391391de5583dccf5043a42ea76b589997715356c1d259a825a49d9921e616a738ab09d90f156578ef116518899a63dc678739120ab39c778971461467b85195e33ce351c2ea484e70d33bc39c59c999413bd730af1211b15d4e705f8ab2bc4e575236779461762765585f86522459d730ab28c2fc3086c5854e459d895042d4d33dd23)
(k 8 15 0xb0848c48d616858f3122d248c48ccbb1263c0f691827c915ac5ad576853316b38218948d614ec2ea2ceabb426481f6ddb423420f6ba8d0a42342e0b0a34a2fed69a117f3ed61091624614bab2ea387b8c5382342c48458531f626c63cd28e7244c495748d391330ab5ac5d463d851852d299863d752aed08c7ac29184690f09b34c48c699561de48c7b91625c43c47cab28d4702f89b4cc1ec698599132ac7d89b51c3bc8b0c4a465ad671231ee9d98213628c2bc518ab1e63ec242919ce0ea4d8f6182ab8e94e4690c10f717e2eeb3a6e2ce3dd3b28224626626e59d2327660b1e03dd233053b282b58c90d30d71122267185594660834c7511638d751d2a38798b5a4624659c71b1e0f623e3bcab11a146648971231e62ac7b91615e6fce70a315e71871871ab6698ad96b2f687a8e2460e91c651aee16932426d2363d374859d)))
(br 46
(br 96
(k 8 13 0xb89691470fa345211a12d451cd08a3b8a51863cba8c5aae5dda10e316eb8a6e09b2dc2f84b89f16626cef1712fd330738f71c6c49a10b50ea2dc508e351c51c2cca33ec59c55c850bb946ce8b5189285370fb15f17e35cb51469d85f85f9a22cc2fc519de3421ee5b93e99ba22c25fc3423ed8f2eece9891890abb122aed0b1e5dd7517f2aeaf8705850a30ae33eafb1207b28c624912ae1c6908b5684625754e45d4d08908d092ec29690f71575d58951c3dc51a762be136342b089b9e64f863d212ea624ef15f3125acbf4ce0d)
(k 8 16 0x31ac4842a363084ec852c25c42ce14274a76c4869b425d42be7497551c998625a42ee48c310bb98525c610a15a41ae9d99e7b88d88dace26e2fc25c67ace31a5ccef34c4dc284bf2ceb18d089b92e749221c607bb42918718e92cc51c7b99e5a8c51e41d25989f0b32ae6991116928457c3dd3318a5d49710f0a62d27d81fc999ee5d4970d30f763444b120cf3cc898bf1f63a47b8ab9c65d90a07961cba8c29773dc3dcd0b12518b48c29c111b28c8518422669834d8d112c488d9463a4910798e92144456308546c704a12ea5aa720f20e325c679ee2d6698428d10791ee51a6e1a6488a39750b8a6e1eeba87b937684851425a8342e08850c22ce4697609b12e3c9a61ee518910a12d539051aea2d42ac658b70a348cf74cd21))
(br 70
(k 8 15 0x7785fad23c8e934c2663c869ad27b82c2919ad1e63c83c9ee08524ce92bc30a7b86496634c34d23062cc2a4651cd3147126578649234cc3b07b96e2ae91ae62c62660cb25c5992376c1bb68499a46b995e1d10b725d852e233c3a467b427b90a0934e499b1a908778a39c609ca4232cd30b39de578f6236484a3890ace2dc8892e15e10a4b9d215e67c7382bc79242b3a4648838c790cf3dc15f51c99a2613b24c79ace16b34cf70c45acab8578e71c63dc4cc7bae642a420792cce913b444b50898ef1c64887196a0d326e5a9ee2d233a9d93759c25458471a262fc7ba6607b39c38cbf0ef1e6b3aae1613422ceb9a461a12ce9c9262725b8b485b96b6c45acab8b5ae6d09714cc2ac4d87991638d47484c1)
(k 8 15 0x3cc39c719820a12d45b8b99c6225a505847b21456c5852307b38cb50b70ef48cc109190aa09463620f21c90f25a8c792306b421e64e4d0b5a342c68608b51461775a4ce8f2e083cca312262ace0e33b2428d0891b4a6080f262b42635671224a8578b096a09316e4495b0b533ce30b096e6fc508584af38cc144c35c598f30e73422ea39cd0a462f65ba720d148c48d33182778498b738c5a4ad8abb421762d4c90ef48c5ec7196e9b857857aea2dc5ece70d1182182719de1a2798658e3585474845a4608d09692d41615d52309dac2bb86098b1ad5856931a3285dc970cf2d45846b8ef48c584d08b73044ec5b9475a5af0c696e48c1e4b5504f7)))))
(br 202
(br 62
(br 123
(k 8 14 0x2fe51cb0857a7231a4e85b8c917316116e3c93a14613a484bb16e6884d942918274bb16e1ad2757722434451d7f1a1292292bf9120d75842926b9122922bcd09a22fe50a465a85242d4af1e40c25a9a216a5099e1425dc68c2bdaf0b09bb62d3b26e2d6998b59425a89c87b485691372420b5a424ddb112128e4ed612bc1c63d8b56845cc51cb9afea48bb89d94915e292bbb62bd85fd490bda9238c7b13b5842358b177684a30af16b4e42bd3b26eb48d89696645ccb597f16b23c5fcef4ccc1)
(k 8 13 0xa38a38c3a725fcd71772de5a455cc118f2eeb0860afe2ee59a6e32e2ee5ad39177246bf860aae1695acd0848ca14cca4ae6778b98c79476fc12e8f8b99de35e578765492e2509821772dece9572d65cda10c7ac25ec5fdbf0bb9633165edbf6ecb98a148cf317b2662c2a38685774e462c23cc155ce31771333bca48222558b538c7da7618f18b584585bb2e6918919336846bd7714933cf30f305a9e6b0a82b38bd8b49365fc56c678c15cc1332d4890b53046786095e718718719821825aac23ed13))
(br 70
(br 52
(k 8 16 0x488cf97b2e69c97f09d55d230bf1614dc26c5fa7226e2cd7f4842244e4c12f689816627523276d696b01ad2fc9d24469a4633c2923c96614948cc159c4cc9c86799728e24699ad62d6196a38b35fc39c67859986aba42778608d6891ace17e6092234cfb0b31573042ac48ccb17f176688578688bb15e4b93628e55cb39660c3304a148455c55c9b2ce519e606853948448c9d17f4cdaf03195e2662fe90b5e608305690c5a72909a67b85f8b71472d6214684a48e48f23429093a1476c4c48c234217eb585b857a1e4ec61aee9c9661392ccb584ab42ad868539224e9)
(br 72
(k 7 12 0x48c26e91b3e0cc8d348d0f087a464edad3bc2dcd09c60c50c332c6794618a5784e97727613ab59372fc6cc5dda106b63ce30275232fc182bf9c650ace0cf5ac5093716b4cc6854709bac22fea395738c5ac55cb58e330451c9b9a61c6c3ad217f51c71a921634dc1369bac21deab85a9c6342584bf13728ebf9ce908c28c2a8e30a5b818657b0a1365b8f61362ce4bb420972bc5f859c9730c1dcb75dce9)
(k 8 14 0x171133664d0877ac21e63bd211e43cc136908de3ec2ae248fb4dc55cbf87b96e1e6b3a661f69d9822460a335cc13441c62fc5b90e1766882644cc3cd57304872cc242598bf17638c5b855d2134451c9d8b71c6608609324d81331ecb5a4259cb317e0992cce905f9de1d23cc51c748d09e6909662467b8e31e426616637a422fc484e3304af21444c798f7079a82685c91611ee684790598f2184e90e716717e998599c60f67b83d9571243dc3dd370af2ae9993b28cc10698c155c2ccf31473a426cf70c134271838d772c231ec287ba4618248da14dd216742fe3bc793123a428ebfb32342ab87988f97f1235dc59cf328c44cb3aae2eed0851d7f4ccc11770c105ecb31c6a38b726d7f0718b75dd5748549)))
(br 78
(br 32
(k 8 15 0xa30952ac28cc1161276628b08c32cc26610f2ce4894646d232a64ec2ce9dad65f84cd232d6156a394948443cb384d96e12e2225f8b75dc5cc5dc6397e33216ed09122664dab612622e5f85b85bace698b58794cc1365b9f621627c2fcb725cb33a426412e2824ccb33a468a1e0af48c2cca38d143d2117e09197ec48bb97b55c4e585089a8ebf8ab9213445049c8ab9213449b6fc48cab8e94ec3ec5bc614614ccb739c0c96fc9d96725c18a6b89b48c4844d8a3304f314933e6340f6518b5a42608624d0982c286097717b3425cd9f13b6349992e1f60fe6b85791e09530cef133085664a08a0ac234cbf13b16e0632fc891a23049b48cf7)
(k 8 15 0x2d65f8df9676846b4d096e35a73822c8589b2665b8c597f6fc9d84d8bf342585210a49a22724ec5ad332fc336a4a422426b5613bd231bb2e63764d8890bb8e95244cd896b448c778888893a59f0ef3122256756c4ec4ccb722205d2fc2665f9116b4ef0c5484c10614b9a4634c5316b1674ec5ecc68bb86f67d23037b164cc62b5a5f8bb8971822d6585234844e44d8999125842722dc9db3e3364cc9daae5f8b082245b9225fb5a08909bafe584aba465f92a2c2142e08578915fc684de8c155d2139c31428cc10312cf8c52fc2ce5f92a9192216e449f626625c5984b8a148459cc13cc34c3d89088925417f26ca11bb1ec4cc3d91224269a4607b284c13dc1964e44798e26c5dc5f8bb96e3426258525c5c49d9330b5a424dda11472eea48d0a7230ac49661893424cc910454e4893a469))
(k 8 13 0xb73dc89166314851a133a312a488883d957524890ab93321c850f710a2dc4cc890ef38c9b30437e2c69d8608a4a1658cb72fc2dc6852133e12e2fc2fcb75dc16e5f8b556c276c585fa92678678459112fc9098271816eb385f8b75dce33ec5246584394926e5f8b389b946608508d314631d213bc4cca384f89716e09b9762dc8968461d495dc5cc4489b09f14225cbf05dda134cb70d316746cc7026c7b1c6d088da925a85a8a392e2fc448b76255b3a4911330b315c678f71211842ae508624a162c14726d7f31255d490a10652ae5f8778f726d3309997e28c28cf7224c11690bf214950e91ce1d25d85f94617e55856c4b9d25b85f85084397e779821829992210a116214c131469))))
(br 222
(br 52
(br 96
(k 7 13 0x48c35cad9ce4dca31f60ef5a45acc7b0a1ae4dc77877a66d08d09f6b387384c89d12e6b859cab2ee1462ad4708f5ac4e9de18551c39d771de5c4b31a5169614a10f32ae5fc5fc779162d23bcb89422dc9b4843369c8bb96b2a6778bba6e2ae39d3b2fc2ead0971153175169242d0ad61362fd774e4a386956906d2bcb8a762f663cb58b5b4217e26d754ccf7)
(k 8 15 0x34a2b6b88a3b0a0896146134217e0b72ce3169daeeb08a382cd8b5841d24ccb32aecb8bf0c3ac263cbaa6ed08bb9471d15ad851e4342cf8ad8ad9467383144c8a12eec28b5ac230a3421b163d8531462cc299731e598a13cd670baaa613a59d6b15707935a18b685673bd772fc5fc6782f49b142bb9693dc10f6956118731663c17e6ec4d8de30d776846c5853a5390c59852fe5ac5acaf264c7863d231e42465189715e6145991a18b31ed093a0d08f35ac990cb9660996845b97ebb83461233bd8b16b3a4bf32ed093a32ec78714c7932c2a720bf5c49c89cb0a508b09571232a60e95dda10d0a46c79712645b8b497128431e132918da5e81d2d097f5dc2fd71177584c293a9b84c832c9910f1a659b2e0d31b45e93632e5849d0996145c4a151d21))
(br 123
(k 7 14 0xcb2246885a94207950438c196d88e35041e5a12d49093b0ab1429caee28228ed893b0f24e49086b9671de6792e13633a6842759934450a461122842844ec508892f4b50b596a2f5215a41a168c2fe71b365ed4704da8e1c64e56963c5843bd39316a98a39972c2b585d58f1672a6d0a6e19e18b5a4ef17b09b5a4af4ec31e66d7f17f59cbd85e8715d42ad6b4ccc1)
(br 144
(k 7 11 0x1770609b11615dce75d45859d0a1182142304e735ab4873860ac2b885e8b58e70ef62d5768434ab08bab425c44cc918bba6ece9671427985dcb726666cd095317715768413699ad2c7816ed2aee685390c11ad2e25dd7f2c218256d7519b2ee584af51ce3)
(k 8 14 0x1372722b633c5986397a778d8957266608fb0cf06114219e3c96a1de609e621e34a609c634215b13673a8e24624677a6e13aa08d08d09de585390779822b6879f61820ea2857719e142919e628e56c33da10cf63c56d390af0f24e40f25aa82bb8c138ca302d6519e61debb85182aca32d277b1e688648f30a0aea5a5770cf2d23cd8f65c182ceac21773cc31e79a661612d44ea82d086885193a7d8685171412d49d8684b566c2ead0b1e304e359c16a508428b495b22c89063c23d415d4cf2ee1691475d463c67b425a9121764c85a8cf0b719e3c94216a579c613628e4e55b27456c5dce318f4cc2fe63ce30e32ad471611c69b98216e5dc5e8a396a16123cc13ed13))))
(br 144
(k 7 11 0xd5a460d117e918d18c3ae62e633d8d4e5a112334255cb5862da131a9caee09b2c29196b19ec7833a61460a46bf96b034d855ada151c6142f65b9492720934e45b9bb28e675a15dc0c14dd6163ce3066d235fc6757716f316d08b198d30e9c8674c2a6e26ec7947584e7)
(br 115
(k 6 10 0xa4aee33c684c1444274cd9892ee9182fea4aee2b657d391614edad0b195651c2dc684d293a1566994719e448bf8625375ecb08bdaee2ee9c8cda8e608638625391492dd771570b55fd4756d13)
(k 8 14 0xb58b5ab618b266b58c4ab65ccbd97f48cd6831691ad66153b06783c8d348c60b3e2d69daee12e2fc2ac2ac9d9a26086899e34230c524cf5cc2bc518cb13b33c60ac22664ed851850ab30a4e8c295e18f5ac558a112ab988d8c131a6645ada118f2d65045fd4967431e678b5a66b98a0863d6b4cd8528c342558bb98931e634af18f13a51ac207f2ac37860a6e2fe46c93051b7e634635a118d66c1bd6b18d292bb93a2d66797e91ace2762e6af9ad19f6842fe5b816ed6a72d086b53906f525115dc45c8d91116e13331e8b93b3041616858731a63c316d093b292c498533c45c9d8d1b36ad8d889cb4218b6c5b535a15e34c6091b674236d099d6243129cb1abbace26626626ebdabe1261561565f96e2d46090f5dc292bbab634a6245dd632f614623d9b29216aaf8d08cdace16aafa8263ccf0b516e5fd4744ce3))))))))
(br 94
(br 144
(br 172
(br 120
(k 7 11 0xb48cb065ae630d5b0afab612f30c9715b4cc9b0cb33c4cc4d96618612f30d692d61a54e46f56b56c5ec5ccaf9660c35ad5b4cc59c5ad5b33cbf19d0cf166de8c6b261756f4c6aee14317551cb319f28e67b4216616631ed18de19e42868d436742cd771a56342cc9b5a4684b48bb97b6940d2d09bd5d44ccadb3a34a5ed8d25cd1)
(k 8 14 0x10f0c12d4304ab19e68868cb551c51c5592f19e10a33c5aab625e156b98bda8e07d6f4b5305870579564bc5f8b34cc22c35abd8719565a89b17b17637a4d8d0922265a302d25d57f51d7b17533ab98baa6e2f616655a8668851d752be0ba9c6585932acb781c6cb94366d69038cc166c91ae631a5d8b494332e1616f4cbb26326c6af6999ce5ac57c28e27261936cd85a97616a658a1af60d68c33049b11613651cc6af6c38b98b989b28e4bc33c4ba86cd89b9432ec1ce33d435ec33ccb34459ccb865ac2123634a19a25cd6b0e30b996a2ce5ccab04d88f1c6baaf65acc10c7ad21962fd7b25c5ac2fd7b48c5ad8d4ccf7))
(br 92
(k 6 11 0x30c48c48c8b2fc51c5b9c616648ce70971470919a2df90f16e7382cc67b0e4cc5b9c65acaf14714345c6196b34c1a2498bd96e2866786786d10a5dd472d60d2a721534cd752fc6b830d6113326d37059d331ad6b48cf7)
(br 52
(k 7 11 0x609c6255a558450da10e706b93232c6509728422c51cf71862641b4e71a131e30cf126c2842cc9d06f2642d6358c348c2665b92e5f8468bf0af12e7384c85b92e789a208d0699470fa37932368c785d5a12646848d16e2662642ac878faa39822d25c4a138dbd)
(k 8 17 0x51cd739c0e2788ba84b9e2509365842cc35c9b85ba86739a20608e24d826d23182688609427b84c814626d8f11a378a11260d64c84d8a10e7265470a12dcc138c097342688f163419e7898d1433059919d31ab08978b734215f584136afa6612a2fc5cc9b4e42661246b5ad2309b142bb9ee0c11a56658f09cb4abb9a1177634e31690c98e2d08a18388c15fc3056b16f2fed2b3203dda32663c49b1960e25f87b8c1345690359475a4e313a17e0f14cc9b6645bc5fd47099af651cb7ac21ee63cbdad20f75a577695ad18f13327264c3dccfafe91891aee06b48d6b0b5a86678619170bbb425a49c9a21ee5f87bac24b88b8cf38d8d79491))))
(br 156
(br 182
(br 113
(k 6 10 0x2ee15f24c16a216d1926c4b8a09b2d4d2867b1a5dcdf85ab462be99ab2177244245690a31561752acc134511)
(br 116
(k 6 12 0xf48dd844b2e24656cbf6b5590bb8897458d06d11b09745ca08c32d60b532c65cc79ae59d2319756c892e613a177274610691124283096a5fb72021e309122fd3309b45c9d08921599)
(br 123
(k 7 13 0x26c6898719916b6948517719948c224919864e85acba9ad274d28970e712e224214d297e678688b5986608c58c584eb325d56b19934aafa46cf8b58c597f19b2fe0bf3bcb997f5ac5fd5f6643bd8f48d330d11e22ea1a2c78bb9590d163da51b56903458f2b24488b88959c5dcb398f5a42e459ccc8d124416425c892145acaf848ace5f99e13a23426ca109b21421430c688c796b35c9d2ce448332794d297eb585fabe63c25c6b8bf59c9148d8d)
(k 8 14 0xc319618f182438b70c35643051326c30c30d5916e07d28c6589111e679a20ab4bca18d716e11231eb9a2648c5ccd18ad9a20b3224688cf97365d33564e7056c30c27577236368688b533d5916e2ea624678d29592eabbad62ce565693c45cc4cd9f48cbf12f26631a0daac86193618297b2e0a1136305975d446cc78c78855d42ee918c127411b1b4a312e0479469193a31a0dad29223055916b2b259c870ab12e979a2193146d28688875d497ae627648c2cc2444ea4661891a8224609148c3693a5a425d5b0a333cd12fcef))))
(br 222
(br 112
(k 5 10 0xd224625c650af0458ca4b88bb0a5c8e30b9146688c293a2842bc5189d0971963283596638c61)
(br 92
(k 6 9 0x8d84495626c1567b83a97e3a4738e328c2c2518b19ee15b4ccc3ab216148d6b2225782b6579ce1c646ca30af11b0992d25857528cef0bf15e7482d69995e34a518614b093318497059d772664b91212e22ccf3dc85)
(br 172
(k 8 14 0xb19672ee112b48b39852d21966ac8daeec68f898531e54d75068ace186bb868ad20c358c3455b5d41867893b17717e918e71c64cb4613237e22c9d9670bb9a2c68634f11ce4c87b8f170c6d19909d30cd086889b0ba9a238c7d67c38c39c7195b67c9911b2761a2284dd99e23659b1a5189d8a984cb3ead8c343c1126883e9e22156961c264b08878609566884c84c8da5f868868b326341325f8d1614f10bf0c11a42fca10c69a62fc893dc2fc9190f3a56b1971230b754c65dbf25eb389b8cf891b2eadaea63c5a459d852c22b6bab0e2c20ef48d8d2ea0a13bc8781b4599de5f8f71e2c298f5ad33)
(k 8 12 0x3446092f16118289823d9f0b739c2650f1427181c6d093218450838ccb90e608558870c1156688579c6b3860a5e7785d49718217525c2ee4b8ab2145a45ad3330489175284f70930a11824d8bb8ccb1e5d4d119931a2d2baad6788c797517e4bc2dc5a58f0b731ebaa6617550c6b8c585fafe2fe136a1b1e1ae38d671bc62c2759f2ca30e5d5a109763cb745c17ebf9861362fe5dcba9ee2ea5dce90bba2e30c39c992fd230788ca2240da4c8678b33c47b97e1e2ba817eb093a0b32fc8795e284e95ac69))))
(br 198
(br 112
(k 6 10 0x1ee1c62d450aea0d211a092428950fa6885a8778cb16a16ec5b0a30eb48ca4b8b08329ae13a28ccb03bcaf1ac478cb345230e3159344b3)
(br 172
(k 7 12 0x2fc448cb96b1ee68891a66372b49610dd96aec82fe7b9bb2245fcb58bbb765f8489e5585a1089089344224b319733c2d6d197b48dd11a31d148cc29691ab5ec5acddaee342c3b4a12e39c13a73b3e1ae8d85a98613a17e2749918516b48cb4a66778cb8c386146d274ef09d46cd108b13b26e2ee4d92222428c48c4d92209d9363688925cd10488918b26893321430a65c688b5afe91817cd15dc9d3dc8d)
(k 8 14 0x1962fcb38891671c62fc9504a97e16e4bc9b1671676b4890bf2ce1ee449c6bb86884edad2ce5f8392bfabe09d2fd6b04e96eb985f8d159cf748c59c2fc2864d9ee34422e4445b869ad67b9121173dce35dc54c2fd1b11b59c2fc69ad6b4862d6706ed77684b3aa655c62d5f2f60b72fd6b33c1366b88d857cf767c284df8d65f89bace26e2745ada53bd2379491059c5b9a66783092e1ee4484ba221ee33cb48ba17e38c2bc97067888a2e719a615e34ce70cf08b222175344930a345c2e93325cf71d24287785d09b2225acf71b4b9)))
(br 214
(k 8 14 0x16115e1ee444a307f21e1ee518990449231467b9a242848c7b8dab48c49870daba80499ee4b85b92328cd10c596e8b90a30972342132345893a207baee665e52743c42dc5dd23061aeee88658e357cf717f2ee9784a8998d12245958703d0da5c97e33262445cafac61eeb48918619636c46ada31611f44c89191145d77795a511306788bb1254cbba26126359c612322c7197e13612e5f9e25a92219f3264e86157769416abf8b1b2e63d690893e2ba99903c4b531eb48b4af60c758cb497b61458caf97b1e20e91ce448611325a8225f93457568c34ab28cf9a516a2ce87b0a32656d7515315f56c4ecad96633d7b0d297556c64da310f6ed7702fce32d56961c32ead9871532b6c28b399730a2eaad8748d29753bd235ec32ebaad299ab21c62660cb0c28b87d1942ace32144e81467790a0af6149d0578a317632c850855a4214ad848ad2d282493a4b8519666887184b8978612ccd12d4e1)
(k 8 15 0x1773dc749112e44e8b50bb93a3a2c385aa360d11122ee58de56243680ea918892e434691b9216958c30a5f8d1112b595f05fad6ccbcad29ee34a62469599008a448e7695e5614614f10c296a22e5dcd18c4b32d29c6899221853125caea10f34444861a4610f33ebb95b5d4246cc85ad9961c2d6b999763da5065da36956905aad210f5fc43c4eb0eccb4208d89db666fdc968c9985a82d4c77e56309d1d22d41668d9c6342878e486ed5b2e64eb3e31e5ad3361c1c65a9a35a448c8785997e22466c97ae658d990dc93a3c468c1de4cd9b1a36cdc9087b1ed58e4b2efc8ecb3e665751232b65a46ccc79a15cc5a56311f2e613a77830c8d97e5cc7b8ef6856b163585a56155905a4f725430ab08cc9a2ac81612bc592cc4887d0c2aea6884b8599c65096a0d261466425448849614d1274e1)))))
(br 120
(br 172
(k 8 14 0x18530e30e8fa36169614fb0b50c30fb1868cb7a37accafe23e2d2bf99334444c8f8ad97b3ec3e2bd84e8e6b4aad8ad9665b4d110f10f61d735d43ec31a5a8fb17b2d215ec6ad68c84796b30e3ed971871f64d8c98cb1ce23e23c4a8c12dc22c5b99e1162dcb305591619e2ccb7634d150c5cc689851365d46798d2d21f64ba5e0ccab6c381868789b61d930b31361a5332c9b46bd84641de689362fc6d026d7f6b4b50b5af663da50bf16d33a688bf9f642ad20fb5a425cbf17f30e4d87d8cf64c5fc5fc68ad2326b5966c6a7616a30c30cbf9a22fe5f8c69690c35fca19369b8b9823c77af65cd430c10c1136c99694bc2dc61cbf0bf13a598c6ad210a608c75ad33)
(br 182
(k 7 14 0x23662410f2cc1f4d1685750912dc22e17745ca09536849b07da265d4dd88bae6c784385b9ee68a8606949133c2cd731a2a08c15ac13a66445c31a4e99957cb31eed083dd895a421c465131bd5a47bb1e1692d44d84d93a60844c1dedeace5983bcb318ec9863982b5a6631e3dc6244997e31e748b3ad69d8d28ab97f10acc8664a15d45d57317b10e0fa21cb5087946659a211e1a2659ee3a547)
(k 8 15 0x2fd8d504c4aee10acc8658c697e59c286bb92ed082dcb5b32ad825d2f2d62fe5ad3326ec2831a5f94333c28668ad23423dc9b0b731e4bc5a42d27bb4a0fac68c6ace688208a118d0725b97e4bbca48864c2dd3b17f4cc8d85f9335ac3454304d96e97ae21674cc5dd430bf5ad8d0d11436857517b16b6342feb89852d6999756c44bc8d89793636223668b5a5d44cca10852eab5ad22e215e428ba9324654714131a0696b5693322fe24c0724b9ee045b1a5a5431375c433d415d463d2f0b398214328ccf1665d47bad6688304931ee4bc304438f722618297b1e4d85fd130af50d191f5bd)))
(br 186
(br 90
(br 112
(k 5 9 0x123027d691ecd712e38c38cb303a8851ac17635da10c23e81d4490c21c44e966688b484b923194a1)
(br 172
(k 7 14 0xb715e2cc7b95b1ce09b3dcc119e5a47186b863cfb26cb08e6ae618726ce70d0b0e74833da51f663c61cb338c2b6d29850f71c6684f8b5a1c938d6d345470fb1ee2ee33ce32d2978d18c99692467b8bb99b2e263cde80be2dc878c2448996b4fb1230a13dc38b1a3a42bc5b9c69b819332e919122481ecb32b615e918599233a4610d7166344c109ba46246b985fb2e63cf70b689b304599c65a533)
(k 8 15 0x2c238c44c35863cd0a267184790e448978518448d646ce306f21cd114712f38c4bcc13ec5dce48a0b720e21b5a106b4890a9912c7a8e1c5b10895a4f7071aee3045dd690892d230468b125ac63cad85bb260e92cc7b84495326c2fe4497e0b71ae7b98206f16e609c606ba467b8e70b338ca10e31ee68b420b31c6c78919eeb4a661e12246087b8890bf997224e908938c38c7b8873443dc4d96b1f638cc168409b32c6b9ee09b3dcd11f631e71ad2a38688d08d08e91a138cb30879d234271865c8bb4238d7722435d231240895dc918bf3a4615056d)))
(k 8 16 0x5b85b8b339c21cf71233bc38c3dccb8878fb38cb8b1e1120de2ace31de59a8e0b728e73a862c212363ca9b425c53717731e48c21d470bda8e28eb89461465a4f7055a2e1467da8628e9796b69428416e4d8a13dc43cd11c414726cb485586b95e999ee10e43ce30d11361a27d843d4738ca31431f63dc63c879c6978d2de8c4877ad608944c21cb99de09b35cf74cc2460b71f54726cfb18f28e2ac5b8fb38c08751d0f3445a4a3a5e2663ed435b438c54c91a6e0ada8e6884f92f3ecb5a1e0ef4dcc7061d732b66ecfb26e344b5ad21860a33ecef13638c5b4878fb3457b19f2d231d430b69563362ec25cb9ab65ec27cd739c226448e31365085bd612e638cfb07b1f65ecef047956284f71613765cc3bc4d8f70f735d9748d33564c1))
(k 8 18 0x44b421c6d684d88c8fa2159d564b680fad69ee1f61f67bada0bd98546ca19f6122286349a25ad596943445640da7b8518a138c290871ce1c64cd5909b26e7b9123e87187189b1de978738a398f2ce719461c61a246961112284f70bf91b3eca19332d6345591a5bd11b1822fc2bc624bf5b411b1825b8af28e71a5e28617e8d84596339c9985dcc114333c4892f1ce57ab20a11c634443ab228c23d2f08896f2feac8ac95e15e518719614bcb338423625c2c9a2584718890cf088b1e362bf912112308c10e228438c38d7f1963ec5acd6a662a6c6899a5e18d26c1c46b8af11216e689336b4224e350c9b922f282e6d69a3236a3835aa3b366854325e376bb845dad28e54c99b1228e48d3b026d4725ebfb1eb684b85789f35c48ca38d123c35ca11c67081b57f1b764c3ed2f1934dc5fcc98d1b1a0d719e688da2c6c3a8628626e46ca1afed08a394330e57865d4317eb5933564f72d569)))))
(br 182
(br 120
(br 54
(br 164
(k 5 9 0x2fe324a381ee6b5c12b2d29890a50f331aacb92c9977)
(br 184
(k 6 12 0x879a20fb43c4d8bf97ec38c3a3217f28668af62f655c61c2d57b4ec61c7d96b23650c8c87bb9a345930725591cd44c7bb2699872597505a5)
(k 8 15 0x286684bf8d0831e57dab6847ba66c98c99436444ecc98d0afe1475fd3315950dbd3120bf94331e4ecfb266608c91432fe1e62e6a197f312388b989b2145f96a26651ca19121562fc915a465c1864eab209b2cc60b1e169224b509116a714bf4e42d44d85985998627c558638e71864d84e49f28e31427c738c326d7344c2662d46193614a3bc63c459aeb99ee31e5ad6717f2724ec39a13abba724cd6b09314a5a86782757b30e4e4c4aeea097ee08214634732f64e4b294a3266849d0a511b2acb50b5033ace2ce459662746090e09d4e4a1859a361862c65990ec889c9671591ad5a48b14718d22d9108906b33e3bc61916272c8b7a1de3221ae9d99e59d1b073aee56c1bcb327456459d39304a31592361916f56b08911b1564889d0c4ad6644ac94a9c8635a13125a45acc14cc2ceb5a825f86087d8ef1366189d8bba725a4bf3dcd1)))
(br 78
(k 8 17 0x2ea654c4a922fcb51a227687844ca3b3252533089aae1a25cd750b3b1a196166c5851c1bdbb2e65987b8cb17e228599a2bf844d191a216630cbf0b35cd6b0e90b334589665330591335c468a8617ea0b420998998c31a44ec891131d2266ac96639aa18cba82d2ae20b74cc5cc564b3873a26999661665ac9d9f613916b2ce9996661b3210b37e5298f0528c221435c738af1ac294975642d4f710e6884eda510f06186bae689a66cc89990f344344a3304304654c494a3c20d16fdc935a654345990a563559052b8264a92c980b2ac9a115718611230c745734e56b2862be684c488c97316732c214bf5ac2fd594cc28cab843d975d4bda8ecc82322fd6b22e30d5708c9cd6645ac665572fd3337ab885187395f24c28c6f0a330c2d699842a725f857a8e68ab631a62421c684f73121eec88b597e286ac8c6a926889c99122619626c5f9ee18d34424d3959dc113b28e2b29cb5a1930bf55da55c577)
(br 62
(k 8 17 0x1a14640a564cada662d664d7b1191875cd1311b30e3059f061ca34ecabb22d2ae2182232564c89421647b84cda113b5a58d37a0899ce598c719616722659a2e1567d8b88c9ae64656b0898cb2ac32caf0b9ab2464899662290a10f2e6a38c7843cb318a34250a8e8b851da15ac182ac98f4e57566434a8998d0b53dcba8ac8608c914a3dda50f0ab2c68cdaea0c12bed289d99b2be5d4a5715930acb1abba920c715e4e4a510f30469442897244684684392d40622ea9c94a18e448a188b08b1432bca4aea03595e598cb59cb515928659cc121c1670ce2b26448b2958d0579664286797f0cf2bcb505b21628e59867a768d85a98203f86f2ccb50b533c51c51c50ca3b42784e49991442d4390823224e461294664d0887a8e4482d6a3a1e60aea518658af0b533c34a489860932d4c13dcd1)
(k 8 14 0xa12d5710a3a1e244c68b4856cd085965485059b4209d94a5f85296632c85114dea6608532416631c4529418e5295b2d25d4de9420bf16e429228bb321a126c3048908d9651165a85b8bf23623659cb302fd1b0c4b518e1ae3bc35cb3939286678f722d8d08f31e11621c3499b51cce85ba865057529416e2fc17e9d94333c2dcd0912c69220892443049b02fcb70bf24c9b2cc1263588b11e2dc2dca30b726c304c703090e19e518bf2cc6494a429a21a264c66c55cc98c16257506fde13826259363416ae89c1175784635c95dd49))))
(br 156
(br 104
(br 123
(k 7 13 0x8903e92e2bccf0bf1f6528679770cf2fc6d18f0bf5dcc99220b393b2fd7727424417e3694a234c7ad217e274c115f2fe26651863c6d0cf2944789d1366085183692e34a488852e45fcb39761bf2be15f6fd7f2e62bebb93a58c28c45b162be33e58d8b1332bec6ace5f8429630fb2e65fda52dc5a45a4d28da0dac684893313628c9d2bd23)
(br 119
(k 7 12 0x8704395e2ac5f92228c34a48982368236314438da5182e972428244af18f0af214a30519566082ac57972438fa10e02cb4a618c391b24463cc110a1864394617e28c9b091197304ab234444c98578a317e12eacaee1cead8bf86656716b24c59ccc97b56c59d3328c1465fd592ce57832d5b06f5ac4cd7f1a35dc09162d9959cc68bb96b5ecbf48c9d)
(k 8 13 0x624a509366ca308f2ce0a52aca344419157cb294a1828888895e9785b88795e0a52bc43cc121c1acb508719e2ac3789316e5dca309790b43c304ab0578c22241c96aac8fa21e2ac3ecc1049959122678c116e5a8ba06d22c4e8c795e13a18227511173286c7aea276222cd98f1f6978ad89306259956cbf96348c3043048d2dc48d732fc06b2e4af05d2442148d0ba8ba1664282dc851f4c102445d3045cd872ea2bcb50c11166d44b8489b52bc63c63c8b5cc6d15b2e61c15cd931435dc112bf92e4eab27381aeacb1e33cb38c7859cd733ca319305a94a659674bcf3)))
(br 54
(k 8 14 0x1567b85a9ce26614a48d410c131e5ecaf8b93ec39cb526c5fc5dd932d62d6c3900959099b262d2459eec7889b1225e31e444b9635730aca6612359caf97f2ee0c6b76b3ad658cf71592d4644c69f62461e46449d08713a609de5f85a87d9a3282529c61de39c618b49f61460fb57cb19ee3a52308f8519ce448790e72e47496a3124cc564b518618939c9b1692667b8bb98f18618f224b53a45fcfb6ec48c58cc896963c3dd65059a46bb88b93315b2ce5ab121ee45d111671f61675ecbb96a30e18e7dab6077936ada66acb2e1822445a461d5b15b5dc99ab21ee2c657c9d8baace7d858d6745c564c495f4cd23039cb948c56c48ce92eeac96a5f80fa3c96a2442e51138dad)
(k 8 17 0x6591210a5f82667b87d9d252831c4e94a44b26073912c984e94a13a5adbd2cc3a43a4bf0bf1de9984e9860e92cc529f62b273ab609b0bd9865cc4d9de65474832a4d8a21de6184d8ef15930dbd2849d0a11364283bcc6874b2a13b2fdcd34a2892218d6544683a46e4c49ee266acb9a19f2b299b2a4e839a234bf3dcc322410a2ece902fc78573654e927426c4ccbf3dca50790ef0488ef26c9d3dc7d48c3cc2251713b21630c2e64ead639d5b0598c10c109b2e699ab22949d10f2d62e6142305592d699aea0c73ec2f6b9b1e15e2ad332159316b1ce14a08f1ae1367d9760a513343d732cc9d3a41f6cf93309b63463426c9d35c285733dd2311599)))
(br 186
(br 96
(k 8 15 0x57dd11e664cdcab263c63c26d2303247d64d5f2a63cc214b568417e2cd2334216638c77b1ec489990f028d973edbf31238c744c496961d470cda6662c4ccfb4bc6ecb98e350c1bf21e38d473ecb58979532f615b564a99471135ece71e60bf39d230bf0ab284718718fa31e326919367ba66cc8798e716a156156738b521c1ce3bd5927431e738f328c56c8796b1563ecbd828ce32d5471532be5ac5b97e3dc38ca389d4bca19a22a635ac9851daf66c2aed79470a52d5890d6b9217b68c7db723163763ed476257717f2ce68c35c6ecbf19213617e649de1975643bd892cd3348d49)
(k 8 16 0xe25a4214cf0189c610a282dc9ee5282cc16699b92d09470af1a1166295c91c938cc8a82342ac81acb32b6185b913318f3dd691f45cc2b65a4e74cc71863d333dc1663ecb9b9238cb4a5e2d21ee8da8639219b38cd095331eb4a8e368504d095928ee486127461cb4887ba238ca18b4831eeda8e8b8a99436fcd1b4211211256d47172c48b987da8e9782ccc90e232e7348907d28e372b48e91e533067ad20f34cc22c87a8e2d25c8da12e2cc7242cd330c45dc4cc8509b18e215475a4342e49f1564565b91f45649d345ad0acaee05f94a3684e959285230ac9c948c6b577089624490e8852b72918e4b2605d1d2da9ad5dc79524b5))
(k 8 15 0x12f39c7d214222438891f118f6848d08706b10eac8738ba2fc0ba979592348507b8fa11aa1b4a68851c6ec9d94325e7d87b96725ec78b39470bfa8eac9433446f4bd8d0afe31ec39934cc17e68b12e084ecfb14308d8f751cfb276d28bf92f30cc39330a3897936bf94312f07d5fd331bb30c4ccd16f5ad1b42b263c59cf313b0719ee2157f0f70af38d1b51c3ec61d3b4bc37abf863d7f3dcc384d8f330ec99894cc27638cb9a8e24c38cc91735654306b9e650c2a6a19ee17e978e306fd7f3dc718d1a361c6c88a197f236c387b9bf1c6c4a8ee08da073afe46d590459ce0fa5782bd472768d9462fc2bc61d1b1f6978bf943143196978999ae1824386b9460cf4ed673cc63c2762bd1b6ec6bc6fcd795e61cb797713b33d4332633622e51c7989316e2bd4317b63c66c51d234cd7f05d31e50c9d9470a51b5893dcd12d569))))
(br 198
(br 70
(br 144
(br 153
(k 7 12 0x1922447b8b906589b17e488c78b72d25c8ce9855649712f18630a32c1676156b1175fcbf3dc2dc65b26176274579e61b15acc99d2528af874813aca9d238d2f6843bd590ef0ef2bd6b2cc16b2fe74b3213616157cb597e17e7393a196798af16f0cb63c13a22cbf08b13a618b995eb59de0ab2fc4d85fae60748665672446b2fd6b3dd23)
(k 8 19 0x3325d8e9052a2e173166b58a12dc798991a24e82fd731e657859ce91735acd3173226738b48a9ae65fcbb82466897e32d5f18b12322ecf848dd15cd6711319614a24465452ae65fad67b84581672456b2fc6b0ee1f44a8cb15f26c5c84e94208b2fcb38d30a52bc2bca13a434cf330c2b22b2cd97734263d670c30d32cc126b38cb15e2cc3447d06919724450986918345673161226999eb59de1731531a15cd954bc6559305dd9545c0fa4b8af9222b21de57d9948cd11951a23bca55fd490b316117b3a454cf330c2ec28c25cbb3dc2445993a68a6e12e30e1928baee1deb588b8d116e52845c68aee1ceac96b16b3bcb316111738cb58d133d43))
(br 156
(k 8 16 0x3dd172665c8a5034b7a112ac93a0651727b8ef1f62466645ac33cef22c294fb564910611222846c4699727086188504eab21f426c748cb17e564910af385230e90913dc4e87497e5287089133c1d25286985f96a30c5787345789d30c999eeac82fc850913dcb90b38f75643dcb93ec0fb66c99b3e33e5c97339c2e43a4cb0b92d434cb31732bce16145909b1232ee74869159264448ac85aa225c87483a4696f431e7b8b385d9ee5287ba2214a749721122e44c82fce92443a4e716b3ec39a3a4913dd596146d1991220a52743bc8b3324384e8528b3282c3810eacb0a27442b321e68d9460679224589b9de1de4e97e0da04d96e2fc410529412e46d25c33c3697605fa82664a51764e8618c297e14a564c792e14ab486599e14a2ec1369b97e2dd23244f73443442ec282529ee5c830ce956495)
(k 6 10 0x68c34d431594ecb91871ee2fe61c579af2d69d82e5371c26987ba66c28a18871433dc5f87989d9ee2fdaf0b3ac6ab83dd3b46cd1)))
(br 78
(br 144
(k 7 11 0xd2de8f62c22cc25ce965426422c4c9d2528ca9a62466141a4a505cd332849b0611a21642ee9c94317364d9515331edeb5e2d6614136ca8d114a91b322ee166b58deb2650cd3704266d084cd231f41e23bd490e9332de94a1b92c299850936091afe50cd11a1097acec2a66cc84cc9b0a51662d691b324dcc30c326e50cd35642b2bf8acad617e3c4a524471)
(br 82
(k 7 12 0x1dd3919b3661663bd771412fc7958932a32e5dd591730692924d8b39122ae1c4a497ee09e2074a463853966431c384d71993cc7781c2b397531c578ef21c245590998a0aee214a49e25f85f82465fa722767889e17e30d9916b2ee186c98bba76a09ee688132345af0704616bce11b9245391d21d24dc1363a5594cc4e4c8b5e1a22661a559322488d28388e9725493c4524e08244e14e59901047bb72705391753c41c4e950585)
(k 8 14 0x3a585564a48309852927082fc6d141254244d1091524ac81861a69b8b5266ac94125d8514904ab2a614a48d21136547d0e91331d2c28af9771d2a48c2b322d669ab2599e22b216e63cac8690b7186508429a2708708619422b2368a09573441a4508d12b24a8c288b8c30fae08ac8f7222688d6891624895dc31e2263e83e8ef5adbd1136541ad1a4950c3b0a5dd591a22b23eb4a6242d61b95dc9d88f9c15acac8c2141174a1614284c292a146689c25983bc7b922744d683dc9134412ae88585ad1a2ca8779772f6acb4a17e17eca84a8d11f5c102dc6191e2cc166478ef1961484d6142ec6647b946564d10658b30b316a3bb0a508428578c31de348a1254e148d39)))
(br 144
(k 8 14 0x1e2b18b09ee38c1ee998379a230c136acb0e1c65b82dd955dc9713717339c6589996b3bd230e71e218e2ec431770a13cc48ce70bb92319448c6547b5cc4d9de5785c8689de3243bca11ce3c48b03294a1a2919ee2861ece3078ac638c2fe50cb495e1592bd8714325e7b92e12ec983dc3dcef4e432d6b48c9176c13325cc90c30af3cc5d8578b996625e619e2192192689ee52810e3dcc925c38cb70c32945a4598a52ecb904c84d95e285bd48c48c508ab0bb25c618b90e71c65b9220bb15eb48528a195e38d77173099b1eb4852aee1222e652b422c21c6bb87bb266487196e4b8324af1e25985d86495e2645089148d956bc2d6b98789a238c2446882fe789365cc688ef1ce38d331731de3dd6b5a41a2998294712143bd4909b2924e49148d99)
(br 120
(k 8 15 0x4ab822b2d6842b322ce146ba959344332b3ae631e3446442ae68b82684345411412542eaa9a9252859c4bd730c32ce6894aca8644ab8e0b2e5cc4a94ab585999716b2be8c8d1565930d10a53321ee244d154c6646f4d15ac4cc59cd12eac78cc8f725eca8664d114246448ab2159192368ba885192244d16b4564136599924646883447d96b136b199931c955a4136368d69132b2598284a50a56547b848ab2a488d82956331c136599920ee18e2449b232558af25443c5289505295e51857865b5eb384ecaf1962ce619ee122ac9a2bb8cc94903f946598cc852a9232810edeaea276b382bca52542bc5a82bcd71de529ee688baa320cb19d292cc9a24655916b0f732a524a55cccf)
(k 8 15 0x15e3dcb70cf18e25ce1038c972e5c125444848ce166416438c952645041dc71b82664a10950e31ce579590919f639c5791b28c1724b82dd41294f73446b4344718b359c2ccbb85ac8759c5ac9187196746ca3644ba9591c1071946564d10c33dca50672364487d8f70f7222518af0aba22504294f725c2ac7dad6564b91b406fc9dad273864864b5a71b7a0720e322cb191b704b90e098f5a4f71695646d0738c79e6ba832c9dad24ccf70e10870f3564a50ba8af21c51aee48c32c79b5e16950c9d9333b67b8ca2ce2d6ba850d7558c8daae0a57245d443a72a09a2089564565c91c2a496a0af0b74cc2bd593441ee4d8b91de38c24670b321ee0af15925cf715628c6d11b12316e12ebb9ee44848cf732246d6934416e7b825ce30ab3dda51f634a12e30c5fcb39732ec5b9ee9184b9c20e33dc57999284954e491)))))
(br 78
(br 214
(br 144
(br 172
(k 8 13 0x388438d70e23d8d307126c3e8524791663044cb2a32a4886589799326c07126cc992e2ee599e22ee28eb997b3bc5ccb197b0d1936c99e6618488c2b2a07bb32b1851d232b6b789caf617b13d756fc35c638c31962ac4b8b309168c48c5bd99655933442447786b85f95618a698779365ec51d5b30417e6992e2f61a6788ef1e61e6cc966c386083057348c57c5bcc29931de598b997b48c4f18f2f61363bc59b262bec28918cb077b2659877936b98f624661448d7b24430a5ecef56d33)
(k 8 13 0x51c8b8b8a66c28322a398f6144cd611770de5f9321a330ebb9992ea5c4315611f5bd19913348cd0985091868adebf98530e5ed470999475fd5b14716e31577051d7f16f4cc0e717eb7a66608af94756d99147614b08f0aeef292209b1ec21e4997717b51c2fcb710426c2dc4164c58cc38c2af63486b8688c50d11dc478bf39c344bd89b51c1f46884d9227b8c5855a8e266bd85f9927798216e2e20cb356c9ae6356c383a6ccb26bd8b7ac2a38bd8b7326bb9663262fe14964d736642ee67cccafe1d23bd7b4e418ab7862ac66f56148d95))
(br 156
(k 8 15 0xe91330b338433edeace8b839d5b19f5ecb3ab222e48858dc126622eb088b6542ccca8911634ec6258f3ec186c388797b4cc5a863d9117b564b0b2a16a2f6998d31d209b5dc9169459ccab121d263cc488798f5842cc618b568430d59384450599323042bc6b87d9663489b0822245dcac8ac9363e85844d8bb89b1f4265856f439c2c2999de35c2d499936ac8f616a30a5dcac8d27489199104d8bf30c69533564c4922368ba97b19562470b3218534a3c8891231ee4883ea2e2c25ec136888c35dd950bdb2a7d85985b9f62f63425858530ce103bc224e95d4c2ab22b2b09c117b382ca9890ab17548ce14cc95060ab22ce2fc70a46624ba81ace112e67c63c930c499f0f75fc6657b384b195f2ee2ee5ed9548c26444ab22787b858cbb899af6ac96705dace15ebf9773dc2cecc97b2c65fa4609548c518dc97ead8b38bf1233bc39c77ab2609220fa654624e1444d1)
(k 8 15 0x1e40f259ae21ec68859923032d3364c7b0449492663d8d139c2663d9ee0e71ee449a6ac8184d10309a2524b30f270830a30ab2524e90998b88fa0c9ac234985099b0ab8a8ede82d5872920f708f39c48cef4cc8783cd332d47b0c99974cccf97b0bda6687b3209b52426c87b0e28e619a6ac98206157b04cb2687b0e32634cc31a20e964d335641473057f1592922b274b263265fd771774bd951912b656456549244074ab65ccbb96e51d956242f64cc5cc608bfab6428bfa92ca843c999821a261da156434251c89245990bd85984b874af65ab0e3c2d190f56575099ae23421eccc88cae23e861cf89331b41c42147b1a63a44cdf1614664d156426630d850adb0e13b5fc97a1e30abdb221662ea64c97b0a2b2bd88ca662b24649b074a664bcbf5c4696f4f1)))
(br 144
(k 8 15 0x1330d351c2d65ed471611a27386658f4cc4ccf73043564cc7bade5ec0e90bf3bd6b4cd99177525230379470f65ecb307b8f6608316d09663055706fd872f6bb868b2609b0f67b8d316f13e799572f660864d572f62dc79869a8e3c44cce92cc411370b0bc2998b08bf96b2e63d8f0aae3e97b48c091982b799330eb0848d5730e1ee1333bca3a46b7b42342585850bd9de4dc13277982bb922ca8598d70cfae24d84c84d94745c61aae32259c324a3ac21a6b5b0e136bd8d11772e2654b59870c12b658430d7726c55cd109b1a228651d610d13bcc51f5bd09b95b5d442c1e64c982186598698a39deadb0e12266418248b0e30aba9a22b61de60ad6326326166166b5b0a246ad8b992ecc8739821e61deb99750ef2eab08cf8c9ade5ccc79363d8cc9930ef2ce326b996f48c914cd59)
(k 8 17 0xab8b08ab9a2b881ee368bf18e5ed710ef146cc90f09b06f3bd331a21a217e77aae15728c5fa9252851d852b6133745230739991de9996b1ec24699a1e18e5acd3564344a488d8f717b33e4ccaba264bd7119f0d15bcc281d2f4b2630eeca66ac84dcc31f6624c29591a25057717717344c5c5591f42fc2d6adab25dc295852443126455b0a0ae21a248aee2b62925eca56145dd59744346b588789993b56c44c978d164c2bec9a923665ac57cb5ba2c294a14667c878799932d65bcb995b4cd5966450450cd10d1282a48c396b1a2acaea65417b315713221536641416150f13767cbd85f8b7b0a999195c44ec2cebd897a1e0e2baa820ba999a20e92665ed7117168430d411b4a5059b321191e4c89755c4392b389db224bc5c5753447d061ae230e998368978f34cc6196b61418513d33345596f4f1)))
(br 144
(br 222
(k 8 13 0x2660d651ddb13317418766c55d8b06f5ec97654344b593356415ea3874a6609b30ca383bd2328e2dd3376c30eed9161a61662464d9e617e7b84d8990b34cce36545844d8e3266ac8f21561f41c651ab22dc38cbb050ca3876564972e426c3bc738fa0faa3850ddb2e461ca1ab21ee2653707d17e3bc0c6ab972565333043d0579661d25f8e31693260992d669b0eac8d10fa30834d5926e09922e2ee61cc297b30cb91c6a38305db15e186ab90b0ef56425ce94cc6d)
(k 8 13 0x5ac22e699ab30e3dd4708ba8e3446185a5477b5730c5ad25ecb9a6642c346c88689471714ccb9744172b58d10a19a217e9996b133286c38998f67786893339c5acd35643446087b8c14cc1664c8d10f724445c55d331a21a226491304304998598e91364c8999225a4af65422c4c81c65793215e458b99a22e67ba8e2c22aeb89a10c15a5332e4664c38999993dc5a4c39c6ac90a2ee17751c50d8f61c196a3ad628e246b5a6630e28e5ac919ee28e5acc134428651d7b1435a451d871475ac2bc5c4f74cc8585dcb099b2e22e2e8a8e0d33bc748f75ac30ebba86b99722de17750c50ce31eec38779860a1ad2cca660d33bd6b565a5))
(k 6 13 0x1370718f71671e638c30cf71b4a53320f7294d16f434422c618d10699eea3844c7bb0a5c5331334dc6d2e43441712e4caa66b3871a26428b88c32663455907b852ae26187d16b5641f517147345a5))))))))
(br 155
(br 171
(br 96
(k 8 17 0xbf98117f2e644cb391a25c56c9d97e17e5082c4598a317f56435c2b2b7966208de3160d6628359721164ecad9ae13b224b327c5f8498a316f2cc56c35c7b27618a4593e3161ac1ad3b17556cbf1d424c316428c7684ac96957c2ea8597b0c097f6ec8983e96208b1f485aea448b08ca21616e28c8b34442c5a559276cb8b7866d7567d5b09191662c22d5b2765f91e73885885ade2e63145993e08b35d9b16f4ec126cd89d8411864f9360d70d73457f0e718f27d6f62c35c5d55304ba1662d7347cf3056c932be4ecbf16e7183425a473b165ec9db1e19b26c9d88b13e30cc913b564ef)
(br 105
(k 6 13 0x2be72c1ce3cd8b1536ec2ed7318b17e6ec718b7ac259d3b13b30c38c47a16b489d89d92613e24d8b18b2dcf90c498b4ec13ec09a73245b867cb705b91ec099532e62d0b56c63cb79a3039d9f23c4fab62fd23)
(k 8 17 0x57c42cb395f62c57d810a30499ae598c709330c54c9d97e18b42cb73e4126cd8598b762daf17110b34ac4ab61e618e2fe7385d9ae17f3027393637870abe1c22fe73870ace1ceb791e27632a336bf85db027397e918cb85db1e19d604b796766c42c91afe242ad89d85d8b33cc738b762c3ccad8b4b1613e2dc569f248ccd074ab62d25fc336bfa4656ce7073966c58f909f18b26c2ccd73ccb510b31e1a22cc42cc717b05095a499861265f8a996e7c86b8bf0b32f6d087c8bf6058b0b71921613a50b1cead8798b397f344734ad16f5841367397e9193ade833e7396e1ce648858d395f0b542d7b05aa16adb4205ed8f1e4b316a2845fc1725d8c717b2cc5fc56d6f26daf07905d8a326cc907d3024e8b09c22e43c24e9421465045091ece9ce1122b43b8ad9666184e8c52fc42c2645845f93a5d95b0e721656cb519a6b8bf86a4bb18e2fe6bb365ccf348d75)))
(br 191
(br 159
(k 7 11 0xf321663ccd839c6b4ba8519d25ba1663d8b0dd8b76c416ecf82dd9f384b104d9ae37642cd5845b3673ab21e6b384d87c9ae384cd03150b0aca16508ac9162ece72fc3ec2d41424f9f61f6c79ae2fc55815cb507d1690d12d48f22cb39761b163d8b3dd23)
(br 172
(k 8 15 0xe70b557c3dd9b0c715f31e5a8c142d730e72be2bedfac631a1cd2adbb0da99718af088fb9a615ab0609cb33a5d81e6ce8ab6d4c08e6b0ad5ae615e24460a161b52846299d2ea21638cc166c18eb1858d852d4609f635658c58c48b02336ba9d2bb82ec859820d73cd871eeb48d498d0c299d234244614cd891274669420daaead18d1b0a0eecd8c292230aca96a5a5f107b879922336519421a33dc28ce71f664860975302654c296a33618a6ed730d71ce13e7b8fb6ad9f0f7356c68346b9b96346ddad2e285d85d969384cd8614ba95f2d4b49f61652ea5a99d30a1f6c6857da35a4f72f523)
(k 7 11 0xf70b3a167c82f6d9abec28c5aee0bf3e4748488e11d2bb83057735e2cce712157cb71950b1b2a33474aee6484a98118534a708e7b2a34a7345699a13618b35cf31f619a708484cfaca739221ce59c17673a420bb39c6b8e15d426c708f333426c57cbb0b530c57caf37e39cf76bc39c324d2b521bf3dd890d4b56634635811a95ecc5abe1e159c2f67babe7099571523)))
(br 176
(br 145
(k 8 14 0x276c793e0b32bce10d584cdbb5ec5dd5b67456cbd966778b98b9b1e6b8bb8d39730519debbb5a5bcbf0d186bcb71f6c2aee1a56acd183bd776bcb9b2a35e5dcd5ade61c39c19aa08d5aee77af617328c6acb798e19a5a87daf6c7aea31233a0d5a7656d9d3bd7717761c624ca9b35bc13b5dcbd9ce6242bd6f1e616f6247bc79aee77b5e0f32ecb7b1e908b49411920a095ed38c097b30ab1b5e5cc6ec2bdaf61c11e7399d5bc54c2ed7316909b6bd7b0af11ee9b1e2c65ccd705aade5ecfb3dc61c2dd3b17b3763aed185796ec48b49410a09debd99568435e578ef5dc2bc0518a69d9ee2edbb0d71467d90b63d67)
(br 91
(k 7 17 0x2b62e5772fc9f9c616738d8f05f93307d5d4e318aa9859c2d44b8fa57a763ec1c6a982f654c9991238cbb02ea8f9125d9862927daee08d192a9a161f642cb30d08c50ad192baaa6352d28d2a16ad8448b5186312ada7621656c604b54fce90b31822d218a3ec74aee2d2b9b3e0bb30459b5e2ea5a4598c163c50430459a76b78cf8c0aeaad874a7e7382b687aee624d385d97b63c35c56c7b1af08f3a46b8c52ec55aa630a314b48af4ece1)
(br 73
(k 8 16 0x242c39970b50f6cfab63025ddab09f5ed5336639c23c23c74aa6858ad847d7b0e956d7705a57b67c2fcbdb0e1cf6a416a325cf67cbdab6216192adb2ea99461d765cb38cb94618956cb389f67cbd828ce91ab3bd774ec17519a3a50b0638a638d7b54c5dd3b63c216bd867c90aee9d86753b63cc3833e85b423255b12158c2d29d8e5874a160d72653b14c5dc858d60d62fd7b0d71de30e5d4e956c3bc9b0bf0bf484684e90972f6879af10f35ce354da70bba7658cf3)
(br 100
(k 8 15 0x35c598b49821ce4ec39d0b5dc2fc8fab619a0c333473aee2a6b48a9977025c4f9d2a9ab6908b48698650fa9098233835ce318a31e4ed6707d0579491f46196a31a5c8bb93f13e2ee4ecb5604e904ea1616a304c0aa6ba856c748d39662b66b8e34ec5dcb49ce1c6a9a4227e5ec54d693dc18631ce913e2766b8bb97b3bc7b99a3d85f8d716927e7b8e72822ea61c61d5b1776f4255a11664fce918a51863c55855a7e2e63344daeed5831e4ba3e5d8b78cd27e8585dd6f4ecf3)
(k 8 13 0x6697614639d4105c91a1c2335410e10d5b9a38d812d41f48f85a88f982d79850b54fd750e116a1762ac3c99550444d6968422c485693155303e4ceade11e3147dad2146bbb9a3dc13ee69829d815b67d9530ea98bd9860bf6ec738718899c25587496721e61858dbb2b6e7aee30e2ea177244e969413a28c73cb33a4b391a376b4a162a6798798ad97b176a9b4e0ab6ec6bc3dc674519c639c6b8c76ec3cc5a43dd3f182dd976a985d8e71412ad7b0c088d19aa99a52f65a50b63c6f)))))
(br 156
(br 172
(k 7 14 0xca82a6c390b3366099708f9e6182ddb1e35642cb36843bc7059f30e91ae61d263ce086accd8b1b7676474b4acb8c788fb2e3a5a919768d771691a961cc6ace0c526c2eed599b2ac5ccbba16079b0e5dd5303159754dbb19f1335ddab1972ee3159b0ef0ef5dc5dd0f0c51cf1ec285c51ab2f47bb3e1a6d3ae624231d637041567785a9a9173284f347c7d8d099b0d0b7666d772d219b2d4f359d85)
(br 91
(k 7 14 0xc58c398b5a463cc5aea57c1764cdab21662c748e305d9d2282c2b52bb8ba98558c0d59c2a0b0a38d7b0e32261ae35635c9fb3e2cc629ce1955dc352859f24fce919f226708d49a127ebaae617b1f69198f59c352c28909751d2d298b0d48cf9c291867cb139c38d776241697358930ad38c29a90a11856957739ad08704b3b1224259d85316b28316e6aea39ad084a98b15ac48cf8e31753858554c694e09856555b)
(br 145
(k 8 14 0x30e59c61d7304db8a6942e4b28f72fcd6b161721958931a1bb284284bf6545cc1ee31e504a10c5342cfae6ca8c5af6342ba863ce159db50c4ab633e2422fc798af9eec598f346b48cf9a531e6357319f5dc6245aaeae68588bf2ea3dc3cc0a33dd41284598c398f3166bae61cd5d462cbf19b32a2ea33e5dca3625a556c2e65ecc3857b160af254e2b12a087096a1de79aced48cf88f0cf9af624d4aea2fc56d671673dc16767dbd0d0b3e6a5751756fc62cf718b2169f94617615e2ce698c70af18e7092a2ca5dc6ba4215e17670850870ace478d2b52588479672fc11e6545a4b92ec5a4e103d9c24e8b395e7b86a57515e3165ccf718b2cec787bb0e1761c217a5c9ee42d3f28dbb0d71891a9146d0aea38262c5c8d72ea5f8c5850ae67b877a42d387b8bbaea2ee9f96318b0c766d673cd85)
(k 8 15 0x1a127e07bb16a9b0a0e1734b50519de31635d532be2ee73a82156226c295f1ee2f67390b18d30aecad21752e6e69853cc59cb98608f92d24fdbb1bb0d71ee6bd5361427c73b4e3520bb54c7383a5772f661b4e1756a48f06a57354c1c1655735dc62d7b1a92f66555b2cedd8376a0b2a0e35dc7392232ad38e1615a10618bba16ad88798b37ea98a9a7e1c639c8585f9a930a27eb98b998ea9bee08fab66195369c316a9b1e518b998f0c11762cd8b18559cf31bc0cfb1665d532f618754d5b0b2b3617ea9a162ce5ecd190b1e339aad98b5dc56ca9a7e177734d4b1e518c28cbaee0e95dd5b2ce32e62c5d45d55356cb195f2ce47b9e17b175614bb89b54cb19a307b87b9f2a995f62c216c597519f615a91890b4b8ac28e0b2e38ae68b29a16a55b69c0975dd8b3cc93))))
(br 186
(br 96
(k 8 14 0x35db50c0b6ac5848c4ab52352b98d4b3a56c7194231e16ad7838cb756c35d2373426c3287119d1f45099208f8d72d58161448c6c46c5817145e8e681c47d6c4ca8d89852e4b51231231b46143e96a1650f31ee5ab0216ec48c4a46e68ce992cfa7e0bb9ce5b805bb5ebdacad49890b56552303c98948c624a13341af154d8aca654c952465c65450a3e091ae654cc9142ce8da8ca0cd96a745cd142c2857cc7ae65dccfb4a0478ca738f3142628d095f0b999b34eafb0a5bc67c5cd8561ccbb8a07ba3e3ecb508fb0a2a6cf8d0ae63685dc64b3a2e68f8a118a909a61ae32e7d8a133a0ab485a52f559)
(br 90
(k 8 16 0x7b1460d4b16749852dc3a4bf0fb316564e703a55965c7986d5a3352a498b0a9b021f6ac8b90932b2216c79c22dd8525c6147981f4c952411f35642d9731eda8afb0a1e661573564b307b1720ee598ad03e85f8a110b26cb7946c5839aa9b3e39ac796f070aa6136d7b0a478c796f35e599ce03d9c2858bb1632e64d9ae08f6bc61567054c8f08f1ecbb35c0d354c8b1562ca4db167b8af85dd9f524fb08f17327cb79e69186695915a18b624611971c539a316708b92b462cd198f32e685b560462466d816142a66058518168c2a6c0b16302b9b3e0bba92c083eae6216cb8e68738a99ee3eb161971f41ee3e95aca8c58b718b18b2b4b99976d47347d3846843ece16142e637e5bd8548cb96c53f0e70d70d78cfb52c58589ae738fe9d2246684e154d5b)
(k 8 15 0x1493521a11cd6045518a18aac85dd235243a4adb526482eef0b3a0c2785591e1159615811231e15dd49177342614615596a4a1061bc25647854930a0c2a661e63859f6fc3a47096e30a5c50f7343a4734e16a418518548cc707b4cd592f6d28f21cd3843b256b2a6842f6e49a105dce172595674c2a822a63168589f8ac87496e3c863c8950450842ce91de17e71992bb89f95919259862ca10509a56a4a4a6635233aacb3e2926380f7325536a57b1950b98bf0e12b5c9675411490a0b16e6b120ef0ef6bc699921e4a986b8e68fa3761dee68bf62c292778e12b45dc7097315acea82d8a460a98f2e686c59d0950aad4992ad99a0cd8d59660bf38ca4af60f32cd8b324d2aee16e0c566c6acb3565850a48dd9a930aac98928426c7b8d49955241ce62ab264833abb96f2e62f5596952302fce30e9604c956d21)))
(br 121
(k 8 14 0x316b396361458cc59672543364ed672c64989d85a58b1bcb3b1e09f33434c7b87b9a2b78d786989d1eec595a1665dc242b7b16c296314935231a27ea495a282316b4b0ab3a4609f1672ccd71a631c618bb1590b79a69197218f5dc648f9090a765989998b5a49f87b869aee2824e85db0e4fc276668915bd232b42d25dc376bb992a999b15361c1f4aca4613f48d671dc5bc176b7b3607d336b7893060ade64959091adec7a762de998918598ab1232456f1a63dc48d4162c324b486499a2d2099b7665d6963c64a42a99362ee1c330ec7b422ee648c7ad21cd5dcc287796f48c684a10b7a461a1714699826483bcd330e216b7ad2ac82ec7ba46a08cd8bb1693353f5cd9d)
(k 7 13 0x8d67416ece82859d62c5aaa617b42c2f68596ea482dd8b7346745bdcd18154d8f1a71f618685851b162662bc17ed199d5242d4489a962cb70af13b7340892d4b762d8f32a0bf62da55dc7145a9a556c3165b85696a9f815b2849f9224859d121255a1)))))))
(br 164
(br 160
(br 72
(k 8 12 0xcf2b44a8a31773068f859cb112ac486989fb121de5cc3bc6795a9199a28e18351cb7b0a0e32c659da10e32dc47d475dc59c66a7e3163bc15a7799a09d18b58ce72fc684c485ccc5b62caace91ac21a647c5f8b719e19d34cf907397e91859d23306342c5889aeeccaae1c6126af8bd96e30aa38898ef23e35ccd12327e58809333d9b44cbf1470bf18b38c2bc77a3e13a6ba7e28e38c5f9a11131c647c5f96e7c835d73033458b769f9de3ed2360d1b)
(br 102
(k 8 15 0xba82cabd8c731a5f8b51830ef48da5091b1a684ca8d2b3a50848c9f99d284285a51a5625751246484487b8e333c3dc6484485fa3eba8449663a57711b2ea1945683e96a34cf918b0895cc2256717b2ee5ccb39de2b5236c41ee38c950fa2ea2ea778ba9ee1de5dd57224708c49a514717755c9184498eba9a1285990651926640b351cab0ad16691819547246508920a113f2eea3b3216e5a9230e3324892c460c66c68cc5aee12373c69ae65ed95091860db158d9511f5ec6949197b5b432eb685b4b562c65d7b1b12dacab428d8254a3ba26a415a25577306d88bdb4a2ce5cc59d8b30e35ec1a46b0840ae4b2a1c965423677a46bdb3a23633a7caca0956c4448a399e4fc04dbfa5a8ca2b4f906b9f22da2f6d28ad3bd2320139a0ad3bc71ba26c59d19f0e355d995d479)
(br 78
(k 8 15 0x19511f51d751832ee15a2ee3e846cc1b3ab69a951cca8634e12ea5b43764d87d69455da90a1654b73e460cc68c5977584baa7e0bd9831472bee2a36b69950e755da10c6b8a1632f65ccf746cab86556d16d6757519534a15ece9c2918674b69a26a4694ce9d135205fa46baada24bc21ce5dc2ee4fc11ecfa467084a8bb95acaaeacc812a1f4ce8c597b55ce71d2187585851f2ca834ac28e4b2a73826da132a34a5b9a90bd9f61f6ca91f1ae7b8e29950c59aed09f2b0822ed09c55843e59508bb42c29d23c25d59d18518328e48d7b1ae22e24c615473a51b5b479)
(k 8 14 0x16d3126c4ab8d8aea24835e4fd752242c8c91b1124d48fa18d6d43e4919b565416656846b2a7087c9231940b73e4bbb1a2eeca8a38caaeeba9a11f40a169cf91a748ce28d7abe65448d610cf1f265462cd299548d750710e29420e25bcd146da15b5c916116108d72470448dc927e47cad654715850bd9650ca93f5cdb50e96942e65ec74b2ad0a363f26a4d2ac22c6224e4aea3e86bc48ce8b1635ce71f238c694ca9a10bf6bc7b91f13b0fa3dcd709d966748c591f3e42fc9f9c6b085cda122628edd8a38d760c23e5f8bd99e1ae919ee0d74fc679c65d51b5b479))))
(br 125
(br 78
(br 210
(k 7 15 0x1950bf17b026cb748d473dc748688655d91120f751cb1bd691823c68cb748daf0c52da6089184f97e3a4f90d98f58f948dd118d1a3744e16158309b17e3e4d4b12bf86b4d3831d5f684cd995091b423a2c28634e13e58372457c5b47cb066547915f32a12ac196d3051b0b79892fea3830ab1a8e8b99518731265523276b0863891ba25ec9986156d1c233eca8f096a2c23e4c2a6616d6148faf62f6d4a8e62575)
(k 8 13 0xb685cc325615b45b58d714ce8b98b9afe5841615fcb9ada5ab2a182c483056d192625751d5175144d083e8953045ab0215f1bb33ac18951235b51b11b0bfb060bfada7babe0bf2858948c6242d5813045fcf97141ad0c1b5ee2a46b682fd23675610714c15b4266cc989089674304c097e5ccd4942332604448b698264aeaf087257f067c915fdd10afafe67581091302b08246c1b86122cf9996242244a8e918333246c66589284e11810684c4b0a5cce11896046b460cddb12b6a36302122c28c296a2da64ac2ea8bf99b2be5cc664665d10f92feb685fb02c18c1973302b083a59b05a9f2c195f625c50e2b06324192bbb3635a67435ac09d160c3844cd77665230c08ce9a76146a491983664c716f19b5fcbba661a960426d23332cf86059f352c3a8e1821f2c09a90c12d5895d5cd))
(br 96
(k 8 16 0x17e33ec196e324ca82c64fda72fc17e5a9ee27eb3826cc93bd2305588f0b52dcbf0c959c08f58cb50b7324f76bc11e2de5b96a3246ed9f1895ec16d3258328d870a3adad282b2f0838c7b936dd8bd8c71332cc7d2841369187d2b20fa5996a0b796e5a89f97b48c63ac60a124632ad48cf96f2dc7d13f564b6b4a1361de3e8498951b45b4b794664aea02ad6360c5cd6727e48cbf13e51c3ddaf23e0b3192b39de28e306ac8d2983336b697b5bc38cd48c2ab213e0fa09f3dc459365b824c9b2fcb505bac6488c757d1b048dcd79c2d4b30b31776ed810b565448c2d59558c57c2eaa3b3662460c4a9471ee1462547b8facab4a16a1666ecd2a8e1ee142dd87b95f1462fcc1b4a09b28c5f966166b396348c16a624afa465dc59851d23694b196eb6811a4ab2a2ee57d810509ee26c4a8fa0fa1466b89b5b4c91671a330e9f98312366cb19732be2bec29775657f)
(br 90
(br 141
(k 6 9 0x5f93e598ad82fd833e4b713f2ac3e4ad95f30c56cb793f2be8b827c8f92e16e47c6149f18e7c8d7ab61ae9fa8e0c317e59c3064d93e0b726c2dcbf09b30d5f3dc1fc9f9c224523)
(k 8 15 0x911e15b461caf93f6043e4604c48f95b4336c0879614ca8c296d56427ec288f3842e6c08649472b22b261848c55187565a91947083449fa8e1bb51d23147246bb891ab2b68738d389f89f66d471af3a233eacb061c66a5771c2c28da2de47c56c4fa4614259d3f1f57505d47bb06c28a388b94756c2eaa39833e4af9772dc57c9313f2ee649590689c2162565850ac9753ce3762c4bab92a396317556c5d58339c564b68c29225f8604d89a56146c4615c91af38ac0b9a0a11466b8694c29a91e45dc744d29bb51cafb92376c08c6ac64d85f8a130d6d3dd235fc2b658cc4856d476549db4a1f256c3e4ad9a508fb065996351d870bf1a547cbf93f35e4989f8c3aee6482e60f718358c9b126d79775b460c912fcb385f85f96360c5d4c19620793024d8c31ae2c6c286c5472ee3e9ee59d7f1811813dc6056705f9ee2766b8f22453f48d61))
(k 7 11 0x8d98e16e564518c32340b621d1b2fe1462dc47c5653f21c2dcf90a348c8d0bb0bf98e5092358de10c1863abe8d97714730646d871872365b83896316ebf85f8c70fa18ebf94209197e564bb1422ac48cb718710e10e9f8bfa465191ae68d69950ad98560c9f95f5fc0cab3258d835fd232b216e584e9183226614d68e9625a5))))
(br 145
(br 119
(br 100
(k 8 16 0xceaea5fd591a50c75d44ec792ceb684d8a11621865f8619752b5811811731e4604b11f4236568598ad5840fa4d8b113e13e56aea04d8b3186448bf13eba8ba95a1168d85f8b309f2b5611e45b46ecb693ebf85986387f16217f26caf13e3e8bf17f30d993341f46b83e9660655d422c4d9615b432ac182856d27d7f4cc30c2c47d1366398218a5fc7142b5756a433abfb2a2b26546a451ccaafed78bfb063e83522a84e8dabab020c19363e8ad3345ecbb828459aeed798b1475fc345672e6798a382cd8132abb8116598d760462b0630622ccd58521)
(br 210
(k 7 13 0x5ec062af6baa8e4eccf99b6ec6bc6bd7507556d19adda7e4ec30ad7af6c18cd8669a90d4a42335bb03049b48435ccd66d4704d99a09b335bb0cd51d831755ed7f0519751bb5fd8319f5ed8b04cd7f08b69d8311b754d4827d33335730cd2c267c5ed831bf1991d1316e7b06189485a90cfb9a674cd5fc3843e86ec7d13a608cd5d55b)
(k 8 14 0x17330edd97f5642b4b98bf59c16d2ea3e899ab2dd9821824285d57311b16d5fc724ccaeadd99a30a1472b6c2afe15aba973484244274c510a3525b4c12b2182668518cd166b28628bfb3a9086a45f9732c2214b36d462c46cc48312b38bbb1666aea2ea90b522ce62c6741bd1160c60c675475ec59c908cd62431a889895dc5dcbd8c4ace2f699aeadd8714c498d6ecd4afe1bb60cbf97517569cbbae65080ad5d4a13341475ec182baa6650b762ee5d45d5471875640fabd8cd266c19662b2674d0a421676844cd7533a4e8f2f0859833583336615471af1aeb98b28605835855b09d1822cc2cccd5dc1bf30cd716659435e598c133490afe0ac922bb88dae6182bf859aea2ee5fc0b6dd8b35d4cd1892ee56c2b66386255b67c99aea2ea46d7305199f7142c4cf8c0a66c298d5fc9d1ab1bb2feba8bab0602a87d66cd39835d55b1835cd21285cd)))
(br 121
(k 8 14 0x1f705da7e30e67ace0bb03b8c92ed672bc4784ecbdace67b5e16733d8b1cd0af6941f451cad0fe6485194231615e27d5909b2ae9083845795ab396a15e1f45a85a93e428ab89f9ce07d484b3890b062f6ac96d2bc4f98209b1422d4428234c11929095e2ae15a5a8a127ccd5fcb317704859b2e662caf0c592267ace0b396237e0a16ed47484af0a3a4259c8f13e13e13e3c8a10a12bccd5fccb08d0b9963234c104d99a2fe60c26d87159614796945cc4ecb99211dc3343dcc11874849b28462c26d7327e09b4857f32418761458d8b1a75cc62ccdace29860d3f1af5cc66cb683056d30a8dafe18358cb693b62c9b0b311e28c2c49b09b5fcd12d4d7)
(br 123
(k 8 16 0x2ea2be8d85ed5f19d2b22f6348bd96346c46ccd2846ecb191ebf860499afe11e5fd6d0ab58c6042744ec585631615ccbb8b1abe5fcb55b458c3492118116d714c286932a4e94204e85fcb51e58317f1c52d55f182b69a96949b0bd942136142585632d45ec9d0af8fe2d46345aac61162d4afafed2822c6d3245cd333358b0dd97f16e34660d1b6bc2e65fc8d94212622cc903597358cb53340ab19ac59af3066ccd1afe16a2e6d7a36aface5f82ce57cb55fc5853b0bfb462feb993606256369caf8d385aabebf9362fe51b163160689851365aa8e16ac6afe5cc2fd6746cd7)
(br 124
(k 6 12 0xc70bf8599821a55fcba8c29611e49d28c28c2355719517f17f284abada4e8ba84eafe306ab8f22b618373433ece8c1b0ad284d942bf9225f9ae1cd0c196d0fa4d9731571e41e56117f1755b4bf694d708f2d4cd)
(br 112
(k 7 13 0x1620a35648d0468ba8c1afe598ba99613f0a32bcaf9592cd7315935da50bf9750a3234b308d32c584d77349d02bd611125999a2b25d45fcad8cb0d1afe6bb0a15af08604cc9464485cccf15e23ccd0d719625435d5919a4881562dc8932cc290a5082c5850c1afe33cb38b997f5645cccd2cc146b98519a2584604b111b04b8a111ebf9622c25184b8a1071275756142362c585244d705d467966508cd2b4b5)
(br 107
(k 7 12 0x1732fe0da12a519573242bca10791632ec146469571473062357f6942bca12442b22cc8d0d1ae62ae5fda916d16d60c5cd592344ed616940faad8c1a7664868cbf1a35cca13042ae195584bf98560cac91a2ea37e63468cb99751e45cd5760cacb4a21626c3d93b3242ea4d837b12136ab9424e8b19750c187b5d4b0ae62c6584baab62e60fabaaae3025641a8cd95b6157f0b1aea19f5d4abae603ca8ecd96331642d7f5b4b5)
(k 8 12 0x18317633c60d3f1830a31592eaaba16306c597b1830c5654b29a54845b4908c58d6a7e484a306896a2423c84fca32b230a909422ae28ca39896949d26c306908b518328e5197b2bd7f08b2162ec11eab862a161ac57848976bf860d570b50509229f82d4b719b19d60d5727462490ac6bf93619b16ebb88b2763065dc26d754fc58469d8958c69442d3f18d07ada55b4dda7ec1afec597e15e1a51f57f057b5e13a2d57f5d43322aeba85896abf8bf8a335e0b16bd752bc0a134a5b96214262ca30b527d9f26c1f4c199f04eaea61c31d9f28c2fec08910d28fa2459f2c48f0b517f60c6045a93633a314d28ab97f6645fd6317f62c9109d1af2d5752fd5b)))))))
(br 175
(br 171
(k 7 11 0xd397b39c7085cc42d832f6352c59661a909d2fd8b1995cce70e4b1633ce302eda32fcb98b98c096d62cd19c660b422265cc44c42ce316d62cc10899ce11338c668b562cd30cb0d32cce1042ce90e162cd30b539c336699c61c6071b42d4b1660b6abb8718898e334c3165eda12fcf9)
(br 191
(k 7 12 0xc08b5090b52738e2ada0609c6ac921306159484bd9ee13a2cc608d7a4221650860d9b242d297b39c6a4d78e8b4a166366d19d266c5b4724599c2c187b8e948466c3a647da3724d4ab25ab0a18d44438c6585aa2217e32c5aab266d851a9325771a518551cf9)
(k 8 13 0x19ad284e8cd28418b4fdc52d4385850bf1423244fcbb93a1ce30a718b297b2fc17e7385b85091671b3a08b624cb2442b27384885bada718c73042fc1e4cf08d0478b739c74b4a488c90bb9c660b62122122668c28cd6c46596a1990cfb0acd97b5cc35c334bf1733a58b1771593043046799a71b4e8884fc31a5996ab985a85a942c286598b09f5cc5b46155925c27c5b4b52ce598d099a5f85a8a119611330a5a83e85a9a6c5863ace599c20bd85fae67485b4bf18944cb516e17eb3b4216aa39f21816bc3166245fada5a830c2fc47cc32d42fcab68423e62c9b0b52da5f85f9425b9f218d3342f662cb6a26196b986697e5a99e17b27434e8f9731593a4b50b696ac5b0a324f70d099a1d233a1a116ec597e3a43e56723431a5f942488684a11850a134ed0ae61857142fc614930cf5b5a116ec58126c59d2564b30608b3715672d44fcc938d1b)))
(br 185
(k 8 15 0xe91de8d9a70ef55c7981deab91a0e955cb534ebb838c1427197ec1815a5aace17eabaee0a1384b316f27e3065f9d25b83bcc116633cc2ab218261460d5b1174fc4f8ef0b333c2d47b87b9420b32fc9f9d219e718619debba220c13345bcab9a756432a7985848d9820f330427cef55da119505f97f334e90e360477ab61821e63e845ca307d15a5a99a2feb688db029fb060af13e7495709d1212dc2ece30e9334bf0bf11132cf70b69c63142dc719d21c6b2afe27e1423357f3cc5fc30d573bd77324166b78b0b3e16a69c4f9a51115fc16a3e98132477ab619256c2dd112fed786bd112fec287442d4709226551116d222648cfaea9f86bc8d16a28455c7b8ab85798a3a85f9421367199232a6ec2fccaaae18271a220c109b55cbf27e2aed796e121324c282d460b2a88afebb856cbf83e9825b821658c911466b98b16630511594222c28c2afe2fe614b319e1f7785a1564e7)
(k 7 12 0x192329830ad95960dd52da16d2b2d286b99228d9f08997f6345198b2760e928d5b27458434ab0ab63366ec7355b0cf58cc5a222b6bf9222263bcd78c90c15fc3255b5ec1476bcab0c1336c18d19972c6614d78c2afebd98b1894ed211af047b5e2ed630c29aecd97b18562c6157f2762c228c1d251aea19232a88b76222624ba96e0fa222488749c26a5a7058a22bfab61ae6bcbf98b4fcb5))))))
(br 173
(br 159
(k 8 15 0xc085b86b8a12da51aea16e28d8907496ab087488896d60dc31bb17533a5185fb4e34eb0b3e33ebf81d25a8e7067ce77351160c2dc8885b84e94673aa60a319567c38c604e92d5530629462da5a85fd1738c5d4bf9cec1992073b9a888cb33a5fd9b06699216ecf82ccd32d56b5cc1c65889516b1c61c61a138c6d244628af02446f16e719820de2dcb59f25f88885b4c10b72224897e0c5b9a888b68c54e58339c0e32fc7086151139d8305997e39a5b4d76b442d672d4444bf885ac2668b397f1622fc2fd611612fe7383e96d3bc38ccd325690b11d234a16aba96733eb599b27639c66ca385f9921b151c64aea17e5d56b45cfb)
(br 156
(br 180
(k 8 14 0x5f8cfb0a24638c6b4ef5b433eb68b33ec5b4694d0ac226cd197215e1dec58c196738462c7ccaf6543165c983314314c5ada6985c8b39de2fe59cc19c235ecaa3616567c070b9262b767059b3460b1242e68f1b82c481c6f1ada384b2b5a30a1ad2bc2bdc95b435e67d61765950e139a655a161c16260d85057b0a382688ad43ce681ae87b06b08889a10d795ea39c6062b3e5b4b12ce60cfb09097a2ce734569c2698b08b1172684bf0fb18e1865f8c135a2ca30ad38c58c2b82cd8bfb5a30ac49a14844ed673bc2b4584c539a1af60c6259f18365d6d062ac2734b6b0e0fb2c4899836146146158335a16e3062c5476957f39dbd)
(br 230
(br 115
(k 7 11 0x2fed79893322ca2cad7b0e35e508c51a513a7d8c28d6aee0c55dd7311161c246bb891aca4457f2fc54cb28d18b1624bf82c5231873124797f050b128885dd990bf61c13acfb125bb5e10f1e4508bf3140c767d892fe7daea19b5fcc28bf8fb624b982c5472c254d870b70b7222684a1061cb743cbf9660c12dcc55dd13)
(k 8 15 0x2fe2fe05ba26c597f69467d755ac13acfb122ea51da72761735d4d30bb0ef34d9b0b5a4205ba8e69ccd93b67cfb61c1225f89d1a62ea578a1047b0e614624cb999352baa8e18b5acc2a7617e34d5305d4d696e6842fcba90b624f916b4ec3bd5335c2fc5b8cb9875d46bc7459b51c9d9f60fa1a64a8c51720ee5884785b8d12c4b502b45ab122a65acbb8f96657528451c0f65bad61611e4cf0cf142bb8a397734d1338466c1a95d59b02d47d962bab1217a5b58751c62424d87316a98d78d7942bb8bb975444615a138d0f1a91895b49084496d5d4684b28d4ae608d62cdeb0a2d6c48c4857b4abf81b11f6d2afe3166256d6b4bf02ee5fada4e8c70bf11a60b3e1862da588bfa4250833e43d6d66459450b5204e8dd946b6942c4aea778508a303e8b55d408f27575284b138523))
(br 210
(br 145
(k 7 12 0x5b89d08f2bc4cc639832cc35cbf8b68e71f6ba8bb8ba98e584e128c35c598c291e2eeb084d8b69ae08f6a4b69836bc60cb339c2c2bf8cf93e7d9620fa9082446bcbf9366282bd6d2cc654c59851ce5fcc18c1ada6b85b59f1cf35ec18b0b4e39ebf9f65f84e8b5ada6b42f42543cb5210f5dccaac217728d6d5d4614c396d1fd18a5b4c29615d462dad2c43524885c8c4b523286a49161430435ac5ac20d362d852347047d484ef)
(k 8 16 0x5fcb717f51c615a11af1af5dc11a748cf97f39cb70ef5ad7311f30a5fcb68748615a747c18e898614b72c22fc639d2bf8d89de2ea18a5b44a93a05196e31c5f93a3049f67d6b18316b65c5d4d08baad6cf8e096130a23ec1b4e18ecd9862fe7393b0615135fc5ed750c398a2742757567d473ec6242bd771a95945fcbb8628ee08598abb857b06b98b68c52fde91751a92dcb0824d835b5c50b72265d45f8b098518508f77462c36b8ad485b9722c2ca8cb88f5b4e909f1872dcfb0c595e15e34c9f3bc5d42bc36b8211a628ba8f4b167758507d0af31423495584e15ac2e6615830e092a1c2c2aee1c258462862ce16156b68439cd482c4c52d6b0857b0a0af18a89ada352146b68a11ceba83687d1613141f6ba8e0b06c29c21872d4578a105aaee60daf0b53ece351d0f))
(k 8 14 0xba98b66443c2bc2dd0f275a11672fe0e3b424e8e3b76878246cd973274c70cdb165ccc3b3ee48244e91831873a49d0f5b926ed99312ca8e497231613a13a5d5c566c6f4e2b0e6bc724c39af2e637e6bd9b37acc848ce1b327a46edc96556d04ab2a4840e9655a15cc685877640579332557316d2fd951831c218e67c5cd950e12ee87b4233ec589186395eb68cfa66c28b697a0af3842bc999d21e49095ae08bf96b1a132a16eb6851cd49895b5750c59a61c234d850c4ada0b92eed0b0abab3687817215eb697e35eba8b696273828c58b0a2b4e148c68cd3815ec2adae083e827c87bc647ca12ca44595043d7538ce08e095ec48b6859d6d2bc0fafe9ad5d41f410f3a47d285956a415e70b42c383e9d52461d24cdc122205695eb0b620fa0e95ad6d6a4654654af1a71c267dc16142ee5088fb2a2e5a15ccb5))))
(br 157
(br 180
(k 7 12 0x1a71c667d610649de2fc578e333430a306b09c25a82d691869d23584ef1611113bcbf0bf38c7d8cf867d23192c19ce6083bc8893635e302cf9830b562c6bcb79663ec62ac21de4442fcb51f633eb096b2c4d30c2888b2ab3862cc167c30a88b060e1444cd18333eb5b320569851c6d18b144587)
(k 8 15 0x73b0655c166ab96a2ae059aeeb09831ecc9060cd323c2d4b362408f2d5612ae306649260cd6f4274890af2d460ce144460c334e10649127496e0e91cd3bd110af51c648a39111923124e864b32abb360bf23c2d4fb1ae0b52bce6b122dc23c2d4e94443a4c961c16f0bf5dcb712132467d4758462c3a48b0e927474470890b7ac184e8cd665570e10d716e7487497e08b2fc1ecaf08913e2c4d33bc3a47d873cd33bc6b8b717e47ad6d2a1e19a2d46182d4af2cc2d4334b3161694cf1852ce6b8584af0a30f21464686bd612bc274265a52fc2fca135cf918333e7d85f8314bf18123d9f058d892d42d5771a335e15e5fb066956139c2fc6156716235a5bc694668f7b4ebb86f4c9090b3a68c485a773d83584346b38c299569c274734d3352cf8c584eb025dcc9027d7734edd9836956b3bd23))
(br 163
(br 180
(k 8 14 0xc725419e5aa262da608b099d3342441fcb10608b567c6991e2fe34ccd0e127c31c38ccd0cd2dc58a1e1cd334589de2b8718b10c299d6ec59b0e33a1c6878c39926687187d8cd3bc674b68b330a7398246c25466c59a261de589a6368e083257f35c1c2c391b0c96f5af22616238c5fd132d4384778e3334af0c108dbce305830e11828998a0c3a1e2bc60c67d6134cbf9c61a63146b4af3420c51612bd0f1d518a648e685c98a698cdb0a685bd3bd21)
(br 135
(br 210
(k 7 11 0x37a34d83183664274448e0857b3a306c29c2b583bd830cb11247d6b1c666816a245cd15e329851130e33359d62407d6c4cd071b925a87087d062b3e5887199a48ac230632ebb97b08b15ec28b5b0e177584e34840fa47cce99a0fa0fa7783e99d1467182c23e9c207d2c424ccd1467196ae483247d12a28471b32332324508285991a6112659c21996bcce9ce4e85c8ce9c60fa3bda948575)
(br 230
(k 8 16 0x8f166c18bbb3a0669c560da10e28669c573d836746b4242ce83845ab9ee28d6b46c1b02b08cdaae22612266871a4238a2bc8983799a2c4909421af38c7d96ac48488dd983187674d1ac2c28615210698cf61c5a823d13614e15ac312664e31c92e231211270b324e8cd871b3a6a4cfa421bd61c7199b1bd18338434d992743526c59733a6646a587334791a919a37a718659f61de9099217716219e22c578cb0cd23c4b8cfac22c4e31f2385af23e0d3384fb2d575)
(k 8 13 0x1c6ba8658e333430e66d751616547d0cbaea1816bd61163051b0e1465796671ada1961bc6241d2c4b768883bd9b5ac1c65e85ad852741bccd6841bf6659b0c0b0ece86ec890745992256d024d6d6646695a37a32cb69c6d783324eb36c2aea30e68432a5783a58132a56b5e07b19661ccb9952b575011ed79c6ba8d08baac2624584d18cdb2ec08ca8c0b5ac39d2b68c48c496b2bcd0b82034ce966c3a4e32421c766d7568414261dbb36257b0a5abea33a0484af604605956bc60587584655570b70e31eccd2d60599c639e7785a9f63d8718334b365d5716e03e93a3d9960af2da778518b538c5b4cb0a319613a7db52cd8598b59de38d875d4c9)))
(br 145
(k 8 11 0x50b3e4eaea34abf8604c49421a92857f1a96952108d09b5fccd07342d4d75fc6382d57f2bd830d28b56146956135216a25451b9aba86959d39a0cf15e59ac215e5699a708b082d5af5d42eeab84d8dd8d79bb2c48f5d59f1772c2304578c1977175584a305ab0a33ed2830a5a91e2c24eaea58afe738458324b10c5166694a3754734a10a35fc0b1325d53621a933ad2af6ba8bd9b12fe2eac48d29cd0c73247357f26c5d4e68ddb4a0bab76d28ba9924db520795d45d4c92b4674c3851b0639abf8c9584cd185051b3ad4861cd0b4a0d361c6ed8332434ca15d404e942ba98373461cbfb0ac08d28ba942c48bf9851a761cc18d799d60561484ef)
(k 7 13 0x1de15e11ed796a3766746ed6170c3a451afe11e1612d451afecf85aaf60779463245aa3e5fc1866b8e716e27c64b3e17535230448a3e13a34e34ec19c73865185a9751822c24e962bf827c518c13622ea5a8c75fc8fa261ae6f4c3861c4eac2d08d309131447c4eaea1612fe898b12ea60b3ed2834a30428c23cc7275130cc93ac18d8aeabf81ae31cd2aea4786384f8c72757f09d1ae13e63ad6cf8ef66cfb))))
(k 6 11 0x64b5e021d7523cdd8c96bd0f01627497e35c21ce317531d0f66c1625bca335e5a4e719f05893a478584cd0c91cd192668cc8793023249d5d4ef1af1ce0e767dbb2421ce6497e33e7c85d4ef38523)))))
(br 143
(br 160
(br 194
(k 8 13 0x1f2c187c8d09c13a56b0e9584799755b4d8851c851830af316695c116b0f710a58b12b6859d6d6a4284c48bd8af2d66842ce79b16d485b9476543a451cb5b520e92ced48b332a7996a2aa721c10f91a71cd585831cd67cba854cc5b3e3dd897e56d1c10bab4ab58e0a8e63c3cd890c5ace2d679874a8ed4a721474e44fc3a5477e5950a3b2acc93a16b28c5acaf97e28e12616a2ad6b59c12e6184b962c19e63ec0cf62d6718e1e619eb59831674fc5ed872365182d655ace25caf0b3b1e5acb13bc91)
(br 182
(k 8 16 0x79b061423cd750b59833bc5ad670b08619a560c9c9d21d2cf96718f0ef624d0aea2ea2ea74ad631a5ecb58b52727b912bb8ba828d471623247782f4578d316e30d473a47b95f1392ea3cd675dc9707996b342ba8778baad6cf8c7857ad6b399e0c499a2c4f32d62fc34a4e8b5b1a17e6358305f946668b716a74813ab5b1a31ac19ee2d6b382d6c6989734c19731533066242fc77ad6c583c85fad65cc5a879922122c4b42cf8c19a32e6316cf8e6ad6685754fc6d4d499538a36ab59750dab1e69c2d5a102fcb507d285a55acce9751e42b457c51cf30c796e34aa3aea1a56a457cba8af2fc1422fdc55cc56ad64e8c39972e62b45f857cb9857b2e508b315a2be684bf46c17e308795d4b572471465c2857317357c5696163c57da917b1a560d47068cd4b9250850b6a5d42f432e32e4eb922fca16956b4e43163cc15e4fcc39aeb591b7245ada1244f9)
(br 176
(k 8 15 0x559de5ecb586942d6d299a16724434ccd3bc334778c5b4aba85b8ef0b762d950a31227d86c55316a5ec6ed6b3dd772243cc668254ef1ee33c1a61e46c4955dccd0b39a648912d08798a385a96e16e618ef1f6352316b39e62a62d4bd9ee19628e79922bb92e1833cc306b3af62ce34266ad65985dc334c931e33d730c59d25b8334caaee0cd6843dd8f5cc6557517719219ac79962eac58ba96ea98196c687b9566687b8cd2dc684cf99d316b3ad69f8ca8711320f72d4b90cd17219a428c20fa4e85685ada51f4caa7216b6944c83e9952d40ab5acc397b694ba8d2b3a668ad1e4f9)
(k 8 15 0x60c3ec166bd9e633da12be0bdb76d08c917b3125baee63c1962fc7daee2acaf84b8c93427987998f33d8b0779661222ac2d4ba9e61ded08bf33c1c967448b8a5d46845a85085096ad48916d45c8d499a7c812268b6a6243ec558cd6742e46697e9fad609f3e43628daee0b31f24f87b95612a36a6547d07b842861942ca8fa5a86191317e1e6b38f924434c31e2cc9f46c558488a10792ccf32ea66b4237827cab99a0c355cce92e0669e6ab9661a13340da668a36753f3240a363c669de12a7999e06349b46c4e45ec9b3e49f9ee55c1727caea3ec18f6a4f919a5dce92dc4fc2ac509e60bb9e659b523521a92acef33c2d42d42d4a116e9f8d4aee33c3429f9225c80fae29a131ad48b91a9674166214b501f4b515ed48b9234342dd8b90cfb3ae8922da9f20b56847b8cf0b51227c89f85596639a7caca5d4cd5ad73))))
(k 8 16 0x973cc639670f32d442d5756455c6196e0d30971965b9d20cb09d3bcba8cf5dd6b1771832d61a560cb5b0a15634a59af677a8e0cc84e86a49d5cd6b55d393e50f060c9d2cc2ead296b3045dcc2af60f930c25d850b718e0772dd7704e8c71867cada5fc60d856bce90c3b0a18f6145b5a516b5cd390bab0ebbab27d82fe5d5a516ac584e8a30a316a7b8694f927d6b28e02dce91e6488de1e62dc2447999ac785d8ab16e27c2acf70bb16e27d6b0f31ee608798f70da1562ed9f146669920cd1ee6485accd2ac6786896e5f8a98c90f70e6b626043025dac264866aea0cd1ee2bc509a6d09e633c17e6996e0b69762dcf75acb50f90b3ad616a649561eec79f6b9a7e01a7665a55657702d5a3332bb9c11776a4d7ada16a46c1f6c086389b5b4284c30c30bdb02c296a7c81367d8c30b5614f9192bfa8e748bb9ee54d5f))
(br 137
(br 156
(br 185
(k 7 12 0x17634ce11ce1a632a34cac9ee18e30c6984f8d33dc7187b98b2fc284749cebb91233e3ec39d8f1772a65acbf17738c39caf30415eb5830c698d70d72fd6b27c5ad53061aee2aec18abb6617f21e4ead618b43d532dc13e1ee5bad654c6bb1e7c84398f0e1063cba94634d8b0b91c2b385a9aea0ad61970bb0f75adbb62c685af05a9c2196d7b1e14627cd70e7315531a10d315632d8f58ccf)
(br 179
(k 7 13 0xfb0c30e333d0f05d4c35ac2d61f2c19892bcb70da8ad664b69752d2c78dab4218b1a108f63cb710f31eb59f2c285ac61a1e2dd7708f1f65ac878af2cc2dc15632ce11eec7977047b1ed58bbaf666c664385871855d4578d318f3dd6b33d41)
(k 8 17 0x74aee5ac62cbd8e71833ec21e7d8bf1a6b5b0e31e30ac1870ad618b63c694d498b43c39c879661665faee17b43c61d470e9316bb8cb8618f718e35d9f5ac51cb598b27c18562ce69c21c2da8b1b2a38a10aca8fac78c795e2fcf9063cb59633858b0c7ad66b99ea085999f070b16c78708679a6b58c198b0bf31eb58c596b61cd714707b98f5ad9f3ed691630d78d2b3ec19633ec60d0f06959f3ed6b05b8559ce28e7198b43d770cb16e032dab4cd770879d26bcc38af66c175724f90c7b5659b0633d470b75ec31e7c8b71476bd63062cc798735cf91a51a91a92bce48c33e463d853a435cb30f733d6b50418718acd85b857a360af6bc87b76c1a8eb48bd96910f62d575b41833367396b5a416e6945a8c70a316a35cf90c7274694b496608d2d22145093e60a8e58cfb15743d7f)))
(br 160
(br 176
(k 8 16 0xb39a61a62d4f71672bc2746845ac658bb16e74a1e19709d27c32d0f3a58f09121e7d8b590f59c3ecbf069b1661c2d4f75a42d25a8b38d70d33ec91614890ab1f60f261439cb523c34d69073aee1f6a3a1e31e5ec31687aae5ac9f14716339caf17e5983e85999d08f1ae2cd6d15a1662dc5590f1f47905ac8f17527c5ad0f18f2bce910f31eb385c8e362cb503c93a5f85cc9f15e62c63cd30b7316878d28d30568f26946ba1eb58c79561ae58cab9772d65f99a7c8b18ab09534cbb8c597b15e718c59ce16e2c61a65d4b1b16c78b398b5dc62d5328e1c235cc5ad65a85b8156c5acec786b8b70ab62d5319d51c61c7b9670ad3856b334cf)
(br 179
(k 7 12 0x19b2ee1f266428cccaee19ed8b1e16d66c5dc9d033ce35b4cd0b5615a15d431e57c19662d8f2f657ccf18b19ebbaea19a55d9d2dc5a42ea63cb71eebb8c598533d890c2abe1c2c7863cfb1850a12acd31ae16e2bc68d5f30c68cb30c7956639f218621e2dd8f5dc16d63c63c7d0932e4f718933a0dabb9751b1122c29c217522463d730b32b4cd33d6b)
(br 182
(k 8 16 0x30a16a19a274890e709d7c4ce83e49d28433ce3074942668f21f2342af83ecf951c34421ee79f26bd8f0d7a8e0cb2cd8f5dc2ec6598b2f667b92066966bb85087199a67b12ba816e63cf905aa8e1426258f33d630cb99ea986bcf718e27c2d47199ebb8ce867b8a0cf6bc7c8e916662cb557d1b06b9421120f25099a02fcc5b4a674d493a3c83c84785b8c32846886897335c15f27cd72fc9d7240a134c5b8d29867496a7c87cb0a0d1abe15ac79d2598658d31863dc598cf0fb2fd775ac27c579870a38c79472ee35eaf99d33ce346c9106bb1e33c368af31657c15e7195f24569)
(k 7 13 0x19d1cf1cf33d8f30a09f63c634c7abe31ebb82bc55b5e2fc2ec284ab63c2bcd733d1b0e90bb3e5570d79a1057b5e19eaf8fa8d8c18ca8f955d8b15f3067d854d1b35c74833d5f19a15f3e55715f2759d0dab661b53e58f19d684c2aea5b862cb49c235233a668ce8e1284cf0615a919a679ae2d27d8e90f70b914235c9f0d30af30c7b8d757c2d45b89f33a3346b99e122334bf3e56b))))
(k 8 17 0xd79752ac2acb4b360e766cd308f16946cab838cc49422cc7486b88f2363a5752ae5a838ccf30a58cd19962ae2d56b0479825a4e757c46c2bec48b53e427cc109b09b2d44ccb309b13a35cf90b51826383059b5dd751bb32eb58d785b98235d693ec2ee698598b530a0b331cad3ec2cccb0ab1992cce70cf38cb4a1e1770ca96a16a2d6684796156f0bbb62c78910d0ad663cc13ec1a11a167c2cd0f23c519f61560fb43d836ec3e46947d85b9d287ad6c3861d6b1ce34a698b30c796f2d46849998210f1b42d5a15acfb0b79f65acd75a5610d2816a60b36d785ab0aaf846c63cd2b365a81c6cd9ce55ad21f20c7142234f9099ac2d293a06d0c75d4af9f2166bb96a09f3146a5751a557c9985098e584c106b827cf74cc66d5f2d46381c46158f0c56956d16d2ccc15a4fb5fd47)))
(br 176
(br 160
(br 102
(k 8 16 0x11e59c674c59a661cef1ae1d215e9d96638c2eac58c59c63163a4ef071b16276779661565ad675dc316126bd9c66785f84ec9316e6b9f2011a5c95e33c4fae62ea19eb38f213e5896632a62cb399616b33c62daf35c5bc2bd670ba9121b12246117330e136c5844aea60c7935cf907d0694950b495ece8f2224b315a17532a3065d59d59c8f384044b12b38b3b3a5f8c18b9ad616a5d9ae7b8ba98318f0b62cc63cbb9961221e49b0bf09517e3c8ba8bab1e5ecb90792bc2bd871adbb1ab2665d42eac791e37613e9996618f6558362c11e9d8999661a716247857966bd826d751e6c586ed8b31e2cccb6bc196b993b0f7306b59ae19d28c5883295e38a2f6684e2b3a6549519d5d426633d9d2b5673bd23)
(br 90
(k 7 11 0x1661733dc59843cb910f1f4e932c4fc4b92319e14615a749661232745e85eb0a2b45b4e92fd8b0c296211e7b9830bba1e4fce90879d22fcb316d1752f58b38c62c48c31691962162c289197ec1832c2dd8b18b38d6d5d43169f8d09852cce916b3dcd70d9b0a5ac2e46c438d853858f0e31721231f5bd684615893520c28f23a48d035c718f25d458be23eb2a2b567)
(br 78
(k 8 15 0x694b10af0fb344f72ea16e74ada15e1d25f87b99608710f32ce90bf2cc27e3e4e93ed6d0614e91eeb683a444ada5183dd6d392ce89535c3a47cb52308c2835d951545d45d4fb0b132c0b2589ae0c1a467396b2fc67c999ee28e5dcb598310f63c5e86a4af214e95b5390b10bb8bbadad29a10856a53919d1a9214610b121e214214598c21627d9676547d012e4a841614b13522ea5cc33a658b35dc694ba84a8f767523724e108787105d4bbb2a5b8f96947d30a0cf9f61d2c5b7a1eee887d8b30f71d25b874a1e1ee5d435df13e5a11a1059ba2c18879c51f221ed0aea67d951332f60fb5ecf717b67c2dce96956d1a519f10f1d2ba8f90bf2f667cf75b59d1a53421d21f47b9673e5a909512331633e43cd71661cd43cbd9753ed853520b31f44ab2a38a21ebab3a708f22ee06bb0a2763edd50999f631ac597e91b0619d30a7093f59c91)
(br 72
(k 7 14 0x27e5882c58b34c28c5dcc59af1e135634c14647b3a1bb31e57b5e918699f6778738970712c69197e0bd33a15eea98748cd71872ee1a6c28af38d830c49b1342c28f0b3a0c3a46ce9b518705d123255a1615d105684abaa91b523062d20b91749719e32c57b1e24c33cb738c1d530ae88c39d56a5233cc1ab6c438ed899f356c5b0a6d4d4848cc1b0e6ac62c579a6ce9c222e1562ec578ad2c69182b52318b3858f07d9c248cb765567)
(k 8 16 0x62d9534a34aba831e59b0a5b478595174694ba92a0af3848d0c7b4a34a46be20f714738da517a1663bc48cbf1c61c65788d15a1125eada0b128c638589761af31638c63d672545895e16230ab389504aaf6ba9662b45e9c21ee1a159c60cfb0f71673bd8f48c1ee17e51a465e9723683ec9f04b96628e2ecfb09738ca307792e4d88795e1760fb28d232e459c7491a1e44c8ad0b907792e4c97a2a8c298d0b917ab685eb5265461077877ada3ddaf1751753bd8b0b118306d3dc685752e4fb0bd0b5947614b93a41232d66cde96f4ec874b621721f6d888f1967087b8e96856716d0b39462467b9723163a4b395e3281b4b1048cd0ace778999a10c7a46ba9f627e748778e92ce59972da831c559c22cc2fc48c2e9de5c92a1831625d4fb3161f674865ace26c5d4b31f485)))))
(br 157
(br 145
(br 119
(k 8 14 0xc196b1836ecbf1831a365460cb7b9a32a7358b4842646089d32a166578c559c6c4da822d8b2ee6d5cd16d654cd2340b3604c798b34cc68b38b384db5ece84db1e2d6c595e0c52bd9509507d95a35c4ab023141ae7bada4e8ce96d2f660863daf3621ae2665996765459c2bcc32dace99a6480c560cc168c32a5bcc6a4231ec1b161956ccc7860b46b383147db0634e674ca9895ac314c587b9f6bb87bb1e3125dcc7aceddad2312634c78bb97b04e9f6b59ee0c79a723cf71e62da73c99ad6c58d387baee2ee6698b6ec31ac58ce8d3932bb8d3af618d6bd6f485a5)
(k 8 13 0x9f84cc9d5bc654bb9a748432a39ab79a773c19daf60c05a9335dda573c0cebbb5e34e5dd3f05ab9e39e694a308f2c475d6b5bcf704f981734b48bbb4a7c89082d4f704c96ac7ad60f769c2d247b1e43cd7b060c799a0b563cf71cf69d6b62cd70af0af3162d4c799e15e19ed79e634619215e3156916ac785a85798b5a4cf057b1ed79ae06558b346b497716e7b97eb3828c4fb1e6bc0a35dd832d6091146c19a75bcbf0d759c4fc4fc16a26cbf62d772ce05aad61822d5bb316e6b1e04f9162ac2dca309b2fd8b5bc27430c5f96a2ddaf3dcfb))
(k 8 17 0x4b8f713f38c1ee4b8cd15677812e1b5213dc6687ba7e1ee608dd98b2ce578b59f235e7197e09735c38c3168896b3dc5797e5a80b738caf6bc628b79ae33e1822bd211eec59ce06d2fc11ec59c616a5983348f1af31e599671862ce579de18659c5f98a698fb5a411e2c4778cf15e05791a77966a381ae599d23bd110779663ed8f0c59f65b8274ef1f6648b58c916f0f95acb198535c0b73a5850d30e9275773ec51cb58579970fb2743ed8b5dc669ded282bcd716b1a635e16669b061bb2bc5999a77867c34d832c4fb5a50f))
(br 159
(br 180
(k 7 10 0xe2962a9b1617eb985fad61e615e658e31de2fc6b99a0ef1c6a98d1aee1ae3157f0fb3423142ec2bccb335736b417e324d705a9aeb58bb8c782fc8b68d232d67d891860b762d62463eb4a1c64e58f0d2a466686b85f99a648b587db7635c6596ac59ee19d07159d62d8918968462d9548c2ee3858b42d67)
(k 8 16 0x519c331a67d8b0f30e32dc22e2dd8f2ee31ea99961a53a46783a58d0bf2d4f75ac3a4b383cc748d718ac0865adacf8c10c09d25183e832cf71c6c08b90f733e5d56d2d43a4cd3241225d9ab16a2a65dc28c5bb1ec59ceb982eab9b1e2e6468196b9b1e5a8bb98f2fe51da50b50b562c608b9b02648c68b5192b1817e7bb4a5cd6b3ec6946489b1961ae488459de0ca8fb6b40fb5ddad694911ad634bf0b5a72334695b13dcba8674f082cd6d17f2e666b5a4683dd77032ce13345bd750652da7bb161f635c66ad6d28b698116d30466992518634c9312b382ccc599a3ec18b5d4a335c33c658d759c2ea658709f659cb10ba9ce5f85dc2fec79165d87d97e2ee22c2fcfb62c5ccbf96b3166b87d98b59cf72d523))
(br 163
(k 8 15 0x1af2d20c110f48d9d2d213a62b06044b5e878a9ad27183bc91866a1ec196618316687b2e0b348d7f0f70ef0ca9a3334baafe918d312354c2de99a1e0dd9c63a50f58ccb018f35cf332c4842422fb76242598cb0c333435e6591677a46d58674ef0878cd3bd690cd35d6b0f70e68f7342c1ad216e31e342b7b06306cf87b99f5a5872c62de00f6638cb16ef18b33a461b5eb1874ad603e93a7c8654ceb76bb825c23c498b32d4e905b8971667493a12e2ccb16bc30e51ad2c1a1e30e0d5847b465aade7b8d785a9eec786ec1b42dcc0a66d18ba85ba66d59eebf8dd94613e09b6bcbf96e16eb485a95606096eb4826c4f96e0f66b96a588c70f709993a7783049f3e470d7f28d8348cfb)
(k 7 11 0x18b48435d831230d71de38d0f18f10f17e3dda10e9635737340d72e6d79ce3165cc6ba1e1c29196a0d763c908c59216f4314c10c53166985c97e1de67cc79eeb483dcbf1de1deb48c58c906097eb4832cbd9de91b5e9983056917731e60c2dd731691972e68597b39c31e6949d16960c342bb85a58b60cd343c2fec18c787cb06274d718f59d234e557)))))
(br 160
(br 102
(k 8 14 0x5ccc597b0d0ae6332c1867b16e097555c68c78466d9712335666cbf1df376192cbaf62ee5ece36856d0678f96a41bb5dcc58b76a5652ea5b42f65f89192a0f93c2448bf5d5a15ac68cb582fd236ec24444b42342cb8bb86f1267183a56d12316b5b5bb32e38dc11a12464a8664a12b4254569953aaec85ddb11b148da96241961f248dcf346ab833c5ccc5a46e78cd8bd923685a35d417b30c678ef18b2f6718b71a12fc2dccb5d5771571232e6ba98e0c70c75cc684b9b461de3dcbf48c3bc43cbf5dd6b02ec4993f1833bc1e4cf48c48ccb2b4cb82ccaf1de33d733cd9d)
(br 72
(k 8 17 0x9d96b3122462345699633238ec48478cb6c46c56b62caf86786c585336754ab9953125ad230cb5dda91852d62d6659576d4246b59776746d4c28578bf34655c60d9d18e6b819d274bb06b2bc5b9ae16d18e68cd719e23ca318534631cbf5acf918f036b8a75461c33c3f9336ed850c7b5266c15eddb12b6a461a633a1990e3b42d8b0a68dd117715e37e60c99b0add8685855b417ed085799919ec28c7aca18e99b5291ad655cef18512655cc782c4872c655cb738c2de1769f8cf06995a28c60c3895e7782bd3312633cd748cf3)
(br 156
(k 8 15 0x1665788706d1e41b4b10b721e4e87c8e79aec783ccb51852c450b6a1d21c6bb850b6a30a589652b424c175b50951a96d42fc214956847f5891652b5230932d6146146428b51762bc2ee73cef1961ee7db1e2ee1767996691b0a18517463c8515a5b97205798b0b1215b51971c6d08c59c1595bd06f5c5284bb89d059bba428de83e58b5ac1f2da9c55cc2bd7b5946d470cdab0e5eda16a4ba8fa38a316de8ea92a08d665b512337aba9891b52ca5a42758970431e368c791a2d6598f393a356bd8468b319927435c518e308f2ec274b71771e63bcb31740da478e32acbdb1633621ecc98f5d5850d19661752f463d651b45d49d2b4e118512366cb589198563c1af48d8f1231232bd9b0af61c63c5799b6141bb7558f5dcafb5219b058b363cc7db761eed18cdb5e918cb9a35ac6fccb8cdb0a1a2e286ed9b346ea9c963c5ac1b43dd3348da96256d)
(k 8 13 0x5942e43dcd0b52385b50cab062d2c585a58b34269aae0e12b58905d0f7362b5862cc4b62708b59e6c283cdc906bb421ae578f91d23cd6b5b42d6cb8b90b31c670870b920fad0817462c718b3385b16141b16f5b51c2568de871838ccb8fa2f5e168435ec78bdb425ac918bd9f2e4adaba8ca8ab96b38432a68479aae5ada91c90e93923dc4fc48caf3cd9507cb9232ad48fa2ea392bb8c58af2ea919c218f6a4724714f91bf1bf715233859967472457ccd86bb1e1f63422dccb5dc19b2f67b97e91aea0bd90f6eccbb4262417b2fd230ceb927c87ba7ee29a95ac2bc568d13cd6d1ab2f6342b5821e62cafad67089190f5d5996149d))))
(br 157
(br 125
(k 4 6 0xbf1de63caf82755f3065b857c5a9ee60d6b)
(br 145
(k 8 13 0x678d186ed696d43359d2b4146234cf34415a2bcb56a42d58519d1423245a8334c291a2be5f8abad2122274362c296a254e16346a413a709a22fda30b52d2614b135c19ec58468c916a688468c916b2d5a90b508d16ac6b0a19e18d6ed6931668c5b8c5aee18b33cbbb360c5b3eb597735e316bd9b31a92d6d1abe5f9ee0930cf16a4b811a67b162d464946688c78cf6141dcaf05a95e23c6886899e0f631e4985799e25cad2ccf31a32ee46c236b48b693a324d10d308f04e8fe5698609d4cc274ad2cc1e63d86b2bc0ce6197e08f74cab6ec1e6ce96b16b0ad3cc8d09cb6a654a16a4484578910f318f2bc30dbb5a44cc9d614ef)
(k 7 15 0x2b446d853bc236779920ef324559e315e4cce31850cf11e324e32d446c304e321630c49855d8b33c5b86785995e316499591922dc3dd336340cf2da88b165643dd3315e3245b96205195e88aee1de6297e0d76ec699e61c22ee16b3dc4ccb7284284f92d25f8c69691c52d6b68d79776a43125b96b614b516b1d235cc90615111a64785fa362dc27e42c5998f18d33663d5946cb511b11b2dcc938d5f)))
(br 153
(k 6 11 0x6ecb99850d71e6173684d4942f08c29de31a62cc79855a42d2cb98d0a1664c28e343c306b48bbabe2d29197e17e60cc79692be7d85a4c798d2bc609ab2ea614b5)
(br 159
(br 180
(k 7 18 0x62c5f8b319e0bf2dc7daee18b336bf85da3632c2fe3858b0bbb1668d1b1f65986d42cc51a366744ab42176578c50ef2ac46d8b0bb9de658bb9f6dda4616e18b38d1b18b16665abe15e3766b88d966376659e61832b2e28f333a15eca87999a5b4c90599c216e19a5f95f38d0b)
(k 8 15 0x18d10b0669c23ccce8bd2cca30f31de2fc910da922698b28c68748e3245b557c6d4bb843ad657cfb15f0c198b28d235b42d6c68488748e31ee32cbf57c2fc6ed9d30a185274568af0f72fc2e63f99ac6833d8930a156b983f9962161224597ecfa461562de3dd233ec1ae24432c1bcbb97e5cc5693a0ad3bc798fb2cc85a46519420bf60cb5871956166678f30cd9ee0cd1222dcac9d25f8d711b10b24c62cb738d5f0f30e133c2e65d83d9c2162c28c29e66b828cd73443ccad0af32c1767b97e918c48386d0b1638ad5a3648c48d6b15f342d787192361d6d091aee17eaf9f65a860cc09775cc38d5f3621ee48c48d770c0b62afa222ee66d7f018ab2b36919870d0b8a31a62d9518ab987babeb586043cd231f6518b98345bf48cafb3e31628ccd0afb02342246cc99ac6b3a386246c395f5b4c9))
(k 8 15 0x19e63c79b16306b98d08d08c360cc796b43c3527c85cce16846245ad8f3cd230ab889664bb891b7a0cdaf660db518ad08754595236a457c5ed236d48d02bd0f10f18d2bccf85fb3691b0a2be6140cf43d8568448ccd9b56342bcafada46bea0a102cce148c30e87ae63eda11736ac342b9b3ec29a918d08795f60c2bd7b68433657b0ada88792330ab696a0c538a6ecbdb422f668457d836d468c2bd9b31eb686d58363418633d9b1c23cc19e3ccbfb36336dd98f2bd855a559))))))))))))))))))))))))
(vacT 129))⟩

theorem cube0 : ClosedP 4 [(129, true), (130, false), (131, false), (154, false), (122, true), (170, true), (156, false)] (rootF 4) := cubeAll.1
theorem cube1 : ClosedP 4 [(129, true), (130, false), (131, false), (154, false), (122, true), (170, false), (162, true)] (rootF 4) := cubeAll.2.1
theorem cube2 : ClosedP 4 [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, false)] (rootF 4) := cubeAll.2.2

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube1 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube2 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
