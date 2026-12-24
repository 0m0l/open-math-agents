import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @chelindos-eng
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H1.lean (lane-parallel Nat bitmask checker adapted from @bigdegenenergy / Michael Siebert)

/-!
Kernel-verified branching refutation certificate for Green14.W_3_17.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.

This slice assumes c 128 = true, c 129 = false, c 134 = false, c 144 = false, and
∀ j < 6, c (128 + j) ≠ c (150 - j) (forcing c 150 = false and c 149 = true), with no
3-term red or 17-term blue arithmetic progression in [0, 278]. Splitting on the four remaining
antipodal pairs (130, 148), (131, 147), (132, 146), (133, 145) yields 16 cubes; 10 close
immediately in a single 
eject3 check and the remaining 6 are closed by compact packed
refutation trees verified entirely by the Lean kernel.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2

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

def rootH2 : Nat × Nat :=
  (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 149),
   Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 134)) (Nat.shiftLeft 1 144)) (Nat.shiftLeft 1 150))

set_option maxHeartbeats 0 in
theorem cube0 : ClosedState 279 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 149)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 131)) (Nat.shiftLeft 1 132)) (Nat.shiftLeft 1 133), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 134)) (Nat.shiftLeft 1 144)) (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 148)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 146)) (Nat.shiftLeft 1 145)) :=
(k 0 0 0x0)

set_option maxHeartbeats 0 in
theorem cube1 : ClosedState 279 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 149)) (Nat.shiftLeft 1 148)) (Nat.shiftLeft 1 131)) (Nat.shiftLeft 1 132)) (Nat.shiftLeft 1 133), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 134)) (Nat.shiftLeft 1 144)) (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 146)) (Nat.shiftLeft 1 145)) :=
(k 0 0 0x0)

set_option maxHeartbeats 0 in
theorem cube2 : ClosedState 279 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 149)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 132)) (Nat.shiftLeft 1 133), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 134)) (Nat.shiftLeft 1 144)) (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 148)) (Nat.shiftLeft 1 131)) (Nat.shiftLeft 1 146)) (Nat.shiftLeft 1 145)) :=
(k 0 0 0x0)

set_option maxHeartbeats 0 in
theorem cube3 : ClosedState 279 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 149)) (Nat.shiftLeft 1 148)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 132)) (Nat.shiftLeft 1 133), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 134)) (Nat.shiftLeft 1 144)) (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 131)) (Nat.shiftLeft 1 146)) (Nat.shiftLeft 1 145)) :=
(k 0 0 0x0)

set_option maxHeartbeats 0 in
theorem cube4 : ClosedState 279 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 149)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 131)) (Nat.shiftLeft 1 146)) (Nat.shiftLeft 1 133), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 134)) (Nat.shiftLeft 1 144)) (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 148)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 132)) (Nat.shiftLeft 1 145)) :=
(br 142
(k 0 0 0x0)
(br 105
(br 121
(k 8 18 0x1eaa685355951cb89752de4d45a808f2d2c59527a96f0fe2fc2faa62bec5a8263cc685f10e30c9e8b73023025e45cab66cc57857cb78b9274e6823c954f5594e40c318ab7ab254c5499310e2d430cc72de20c5e8cb14e78c3f9ea998bf13d2725ccaf07a97d3562454727a5c59f051c8f67cbf9a7196314cd8bf604c3aba27232c1fcd115a314cf97f19e2a45785656f18a3545c96b31e5fd4729a59c5f99a2ba1ab574b598126aa39872d21b25a54d2fa0fe2fcbf97d54d6d)
(br 115
(k 7 20 0x2ae2ae5fc55cbd16669cbd9872be2a655c7316a7a8a99812b623cab95d3845781a24388d17a3544b9792ea534f51b251c17b3545e96d2fa2ac42aba2e468851c5c8de10c689b22d4c395e4e55918261c2787d1aa6dcba89116a3649c8ab2f65ccb894763c0d55746c8b9272579c254d33)
(br 124
(k 7 24 0x31e5fcb7ad24d4c094704f4c11264e86d0fa234578d1192ac85649ab0a134af95b0a989d564b298d4f4d682a657d8b2de2dcadb3a634c09572ca5a816ac591e33c5993d15324c5b97a9c94d0a695e28cf2a725bc4c89110a2dc5999917e126a9961274c68c919e1945e9b214d2a6244b18b71862ec5e9b24f4c68564f5304b88b51726a87a8c118a6d82fa634b116a504ce88f2de2ac5f8b31ea59423d812b29c8d929a7096d)
(br 109
(k 7 21 0x4f45b866274c2b165c8d91822f4568cd0afb163d4b195917cc985c8d91822f4568cd33c3f8274f511c18e54c5e9793d59d17e1570ab9792b6c795f2b49a9591594f4be9720349c2ab9690a60f4ba95b3024d4a09525744e854c5c9ea6c8b487f146574dc8c7342604bc96526a33cd397a3048f0c38cf3d4ac88f302598c5)
(br 108
(k 7 17 0x1592cc4a9aa2e4dc8852ea644c0862c2fe7a9866389711e67ca38bf05fca395e67c5f9635745d9aa69d4d13a2de5fca68e113a25d5316e008661495182ac9eac591e1eab195b09a69c385532c2ae82558b2fe5bc5a95f1722645984d152634a993a9c8bd)
(br 106
(k 6 14 0x5ad5d3d4ac98f2de15d3d55328e2fcbc97117218d2cc5e9570b22c4cd16f12e51c1e8bb19a5fcd39792f6608b5)
(k 9 29 0x2fe7a8cf2bea982be70b0e398872de6846197b07a99330ac5a7a27ab085c9ad366134b2ab62bc0f554ca099d5fc1ea1692ea664429eaa09b922ec59af05a4f3b16644d196f10a2649e91e38553162584adb1eb1858cb531a6142a8610d2664568cb1525cc57afa1726d4b78b7ab62a46098d2f64f4b7057d7927a2f43e96133a58d5b6042de5ccbd8c61345d88f12262cc0a6a1533162a4af8b30967a99a0bf8c74f5632c25d4b497b17b57c3e89d2e656cb7858d8f16656caf96f1c2ce8e197b30a56cb191732e57c3e969334be9355646280c113a47ac63253d1c2244689752de59c5f99f19a0ba96d2acb18c900dd690b48b21bd390c268c2793510a17cc691e12d8f19a1a26b4cb9a72d67bc4c9635bc709ea09cab24d4b498f5bccb17ea9a6601a25599a1b43b89313aac88b12a234258991c22f4548b53d4b899951c1726686f33e23c5f89d5341892d2b5afe23c5583d55f15f2de0ab2cccd1c245c62ab24d5392e269cbe87089d1224d45e9c518a1ef34e3245f58b39e5a4f54cc2f4678c9335530f51962f4c099b34e5f410eb798b23ccf9ab0f554c2585e93a2fd472b60a93125a4cbb165e42b9cf2b2194d387f19a54c5f8cb2e667c4789d18aa696157423c5489911a1fc708b117a574bf862ce123c359792de1f4ce85d594ae8a90e10e7aca634b963c13d3856558c0c715ef4b16604dc8cb30a594cc95d5f4588042b164a8530fe9e97d17d1f4e0972245590ac82d25430cac95a5e40c331d8b57434887152264c117a9c971064ad25642b45e8994e43998d033c478b109631d8b1963d4ac95d4e4e1030abe97f0be33cc389132a2a4e098d2ba7086b1822f5394f5530c8889172608bd02f58b575392e23253515d26aa394d070aa63245898b29a2bc6799a16a3345486917a2be23c5796f17a1f45aa722341354e4cc98d23c3f86f2644e55328e4e82e49530a57466ac231557)))))))
(br 99
(br 158
(k 0 0 0x0)
(br 154
(k 0 0 0x0)
(br 151
(k 0 0 0x0)
(br 160
(k 3 6 0x159614e095f2c67a8e1)
(br 166
(k 8 20 0x329d15e4ac8cb02bc9b92aac857afeb596318735658d852c6379873aa0cca91a269c4b8bf604d915973c2b22a42b24a9d104e6c8b72fa57963116ae8bcb1a04ab163788f18b27c198972a6b48ac9690c4b4a709372bcb49b730e5e45b8cd36416b574d92fc4b8bb11e6a89d02d2c396d3657f2b25dc6a86c98d2ba604ac8ab2bc5f9e62d654cb8963362694d095d16e204b6816ec39630cc238970ae2fc4ead210230c5b963564ef02e4f5196c08bf10a564ed)
(k 9 31 0xbd3bc68b3ab48a53666c4e39ab19255c5082ad693d44f8ed31a5fc708649ab1c225cababa16f3022944f985564d39772fe2f47a8f305eb3a754588cb2b276a7209b31625d5d2d261c5ccc288f1ea654529810624a9965574c08bb16e2e55914a6cd630cb9c20a994a22cb19b332a594e13345c8b761c2b266aea2e616c5655d17e23cc495e06d1665d4b18850caac8b7305390ae8de04a985674269810daac85a45797f16e27d59574ad9a737a05494ace95d54d392741ea2c22bcba9a1186574cd4e4c08b72d6d68529a11871eaae9792c2604b28458af3345bb1a1ad11e3d5532ae2ec6195916319625c6289f3342ec51b1a2e417266aea17520454862316254508b191e4e8c136cb68bd15f0408b911e2bdc112a584c284797509d19a2858b15eaeab22f417731633ca513227c2188b4e45eaa65b4bf9e66c8302bb8ef36e6bcab9bf1ea27c7987a9aa3b45dc7989f5d55931a2ee3845f9b131aa98529872ea2dc564ed4e401027999ab79b32fe2e457893186e08951822b6c287ab4a19d5bc1e65d460ade67c4f8931367a8bb57419a508c515d30c648a50e67b4f7ade334f49d33d4eb9bf2e62e44f8bf4cd5908b182b29ab2f645cc38634c39794e4cc818b4ccf55fd5d2c22fcaf965356a986bc6fd6f56418119a61b9e78430d6515954cc68274c357c5d8a54e557054c9f61cac99f14223cdb015e324dfade2fcc087908627c29ab254d5d3661f4c38334d69872bca9a7257c2a9ab2b6708bd36537))))))
(br 96
(k 7 38 0x2ae164b998317e4f8ba94a2dce78c31732ae46a6e0b711a9bade26e6a84b5645498d2c65b432d530cb5a413e4dc1c96f16eaca72778c58bb1664dc619392ce76811e15d55c9b91e56cb997b2c64e84eade5fc579bd4e452ab203d55725c9d57c2696b25e6b49d9863545c815730c9d3d58d0ac95d4e4b704e46d30cbb2ca584b68bd0f533c58cdb17e04dd33564af2a66045e89d2da2e4e73649a93d)
(br 93
(k 7 29 0x1573bcb98693c273c3f8d115e2fcd1a6e58c37e77ade215590ba9deb897f2ce02d64da6e58cd196936aac8f53bd4d2ee32cd38b92da2ac6a8ac84f859196a688505d46dab22e4de9ad31a24c529a7196504f54e4978bf2765842ba9d84dc59aee998b9136504ba98d30e5b4e73649a93d)
(br 171
(k 8 29 0x13e75c348bd1022945898d4dc9c94718d5bc14625cef057902b794d0e127c5e89d1793d4689962e41deb497731a22c3bce13544e4ed02ea77a6e4e4de9b32c62bd591595bcb88d12da5dc7085e9aa6180d51bca69752749d98d2c65b4c315326e284f29af2c62e4a6ab26fcb59172ca6349d9771aa15d5659930c073d37564b28de634c328e214bbade5fc0c692a11c9d30d5f3d418b196ac9654e4e18ac969354a399911e14d2baac96b1aa5d4bc8d12ca9b9b931a61c4d8b92765796116126e0f93543489530e644dc837a6e6044d8ae89b12a9c8b92bcaf88f38415e2e4e11f23f8ac828d3717264caf2c2784d58b7aee57ca98106c2902b18f917a67829aac95d0c0972bb9690aeab29c89b2c26345e93b2bce709d19e13730c970c33e4738bd36cd9)
(br 153
(br 158
(k 0 0 0x0)
(br 154
(k 0 0 0x0)
(br 90
(k 5 14 0x6c89f11e4dc5f8d516d33e6049b9de2947085789f11654ce71f21c239d390398a33bc7c8e158cbe8c3)
(br 156
(k 7 25 0x5dcb1b3ac293a1b4c32a62e55906599a7098d0037ade67c4d9ea619b21fccc95317e27d595745e8b7023c6f14666c4189713e7944dab27c80a12545bb3a4e9755bc239b30ee1b4bd8cd30c578b913e32ca99ad17a7982de5cd8b0da57439827d73186164518f317e2dd3713654d592fe77832cb795932e604bf9735d4ed00b35dcaf4dc5cab27397d)
(k 9 36 0x2f6a397356426e62d9d1d7254b9aee6b4c0826e79ab232c5f8531ceba97f306ae80af4dd590f214c599b232cef9b30fe2fc173614648173d27544d8d1186574af4dd593bc2b29b8d904e1a4e11da0cb0e12bc59ab22b2bc9562e45741e8ab354cd0344598b74dc799b31da2ac5c97b1aa384cd0668f566c564c08e751d5d22c2ee5788b13e1dcdfb12015ec09de668669e62347c8ed1ce51cca9890cd5e47a81de6686c95e39d595d5375ac1ce23c4f99b30aba9bd1aa3bc079b3a5797538eb798b1c23bccd8e7574b59815b4be80baa6e778f31aa57ab2324b98ed2dab8839cd96acc385641d71463cd375649510a354b697f574528533662e47c8f530e6b5990cd022d9d12a26c4b9752e66cceb89f30c1862059d2dc648b30ee32c674e732a2fc5c82ba5d56b4dcbd96f36a2046c97310a1646581de27cc34dc468a716632cf51562e4046a6ece9a1574ca9aa3b4cd56404a8f928c1e897674eb9b330c7389f2ea5cc5f8b9624be93a6343161a44a9b22b2664c898b1ceae97d2e2b396306053730e73cd59b12da2fcd9066a6e2e4e11da69cb18302ac9633649d1bd39e6acb698739c0e095eaca6e778cb0b1ab261c479ab2fe5b4d503bd371e6578810508a71023ccaf3522444497f3543bc9d19669cd5963026e51b3e2d6bf89730c5b89b97e32c1594dcc58c5b56644c09ed2bc4f8d116e1dc4789d39cd95740af3545c9875acb1b1a5f54d0d78e12fa5342dec8aba6589115919263c539b126e61cc694d3bc73aa6061ccd1ea2e53719670447b025c44e8b78b316e2fc648ab1965c42bce1574c4877ac659cbe99915d14e62c5998f1f22945c8ed32aa995205cd7730e2e4af2da1dc4b9b20334c3354af3d4558d11961fc478bf13e16d354ac9de5f41b2354cb035aee32cbf31658c31eb195918a62cb68a72de778f954c3165795339d69)))))
(k 8 29 0x5bc972b62fd6326ece93a4ecc69860c32fe5bc9d19a2e563564d393737a0f930d413564ec3f9533260b192eb79962cc4f819d6f33cc69ea09f1667ab0e0ac9413d4c686d5bcb095317a27c9d8b197e5ccaf8b330e4581f261ac6bd819ea99591661bcbd9612046d8c531627c6188f31a2e49b9c22a650404e92a3e4c3284598a50b35d4f08b9564f31ce2c20fe4dc3498b07c8f335e2544c8bf19e75470adece85bc4bb2e7bc708cf26e2fc6587f57473ab261c17ab1959504af))))))))

set_option maxHeartbeats 0 in
theorem cube5 : ClosedState 279 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 149)) (Nat.shiftLeft 1 148)) (Nat.shiftLeft 1 131)) (Nat.shiftLeft 1 146)) (Nat.shiftLeft 1 133), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 134)) (Nat.shiftLeft 1 144)) (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 132)) (Nat.shiftLeft 1 145)) :=
(br 126
(br 109
(k 9 32 0x34c02cd7d2fcad99359cc2979322334c594202c4df11e474a134d8f0c79a6b5869ac63d465a8a5843322748e99f12e619be2245d87f1662c4b88c117a3d4d7afa13938466b1e5ad5705fa8a3d5530042b2a70a8a54cd32fd7313e5fc356c58c58c35ccc096930e63c439630bc9732d22fcd319631c4e8a918a3344baa6294ad99f57c15d2ae254588a531e694658a9384d4abe3344d8f54f40bb2fc4785b0ce1fc428732ca1f44389b1961bc3c8014a137cc398f14617641ac603155f30cc39671be63d6334c4b82e6b181fc5389d106b199f35e21d5f31e04a971362b1abe28ccb9172ce478811625e8973325d43789f3d416314e2548e85f284c731e2b414e20d3910a5e8b19362cc15f1a69cac6618cb13e1393621e42289b14e184cc8ad0d2254d796714ab191d39232c0c72f465ac6d297e0bf58ca901bd635fc58d8f1961cc4f946057cbf9871b563316b28b10b22a4659be70834c6197e64ccb81532f24d9be628284bf34c4f87d1662dd8f0419be0df58cbf3561fccb0d331e27c5895b3d5455040861ccab9be0d32ae26ca9a72514659ea30418263c4d87f17e37d45474e702fcb987345cf78831965946186f2e223c518d311d37c30e5189317a1e44e85b1a64f47a9713161f58f5046684f5713b661c2e9751be30e4f4e118233452abe07f0aa3267a86b2e2a08cd54c31e5b4afad2584d48e13aa39ccaaae15733a3055f1ceae992018ec996d386649a52bea08a93d40c3b2629541325652e60a128cbd16e274b48504b297331cc30c920c628c105ccc93721a4568b10ca20c5ea825d8cd0419c131e23cb38c550466ab62fcc080f518a5089731c5d969504c79815152f05a4f504ba3a71cd99392bea988716639c1eab9976ab8ab9a628c1532e657cc799f10621c9f55c698a336e6acad99a574978bf03caae6049c86719f282698a338537013a4f88f39c9b953186ab81859134d35)
(br 122
(k 8 25 0x2de5f46495e13628cc899908a4f43696712a14a595994bc5193d2fa2c44a8bd3125098ea093b1526045593709b98e505390cc88b272508664e4939284c731e5b54526628257ccb02e23a8790ba29cc91262dcaf82dc3b88927a1fc5799f2be5a4b51866549518f22c1b128c489755bc5d95f2f54117956c16763cc593d0fe57d4154c0c931eb48e113257d3d2de5c4b389ea6aab85e82beb296d2d22c8c592a9e98526a9c9330c29720e159c59b1e67c5796b1262d2ba8cf8c34f44ca8a6985bc5796e2de57cc32ae32416e9c9332ae5e88b3341764d5571c22d4d593933263c2a64fa6601bd8f26a9e9372665d55718f15e56cb8877116a29532be5049c9a65fc1672ccb98bb15e34c999372ea1c326a59a7aab869aa656c5e941324e7)
(br 115
(k 8 20 0xab8df35a694e09411662596917e2dc998df17c1b9af1661cc4f9770cb13a1b45d8df1a6cf8ab85d3aa6145689d17634d75034d672ea64cad8ad5f4bb95321c2ce2c48f15e54cd28bb13e4a823cad8b71662bcab9a69e8bf2e4ae8ab95d2d233e5dc5d8af17e5c9820abb1e6293d17e644cf93615b26624caf1be28a4dc56caf95716657437a7a28a574999372facf89513d16657c25ace6985f99130659cbd10217a4cc5988113e2fccb01372bc6fb162b45a9775753d2662f42a9920599a6a298315e4f45f8b512a2f464a827086293d1833244389b1c25fca98057b6664a7a599930da384458bd12a314b399f55c19657c438c52ce2ad5315e22cdf4ec55c6297f19637c708bf2be2d45e8c930605d9573149510e37d3b2826451d)
(br 155
(k 6 13 0x5dc6998f1656053d57434d953161a6af91d0574c761cc7aa61a6b78b999f2be1fcb333224cca8950b131c479a61668eaae4cc9d941)
(br 105
(k 8 24 0x17258aae68c57afa17d2e58f3222242fa5891a24465a8a3229c95327a174558b499a3249981ab59d810f2509570b12342ced89720a12c45784334624cad1b12ae6440c8933c2664952babe8574bf3261ccab98f2deb585799a17ea9a8a19a9c8c927a0bf6b430a59cb68df62c62d634f4beabe19f36e62ce49bb2a659c5b56b31a254b08c92ca428732be02faa28da50b1e594659532be2d4649be16758ce089517a56c58c6f85f15e5845597963c5998b18f2e62b5c51925acb2ade05d0d62cc508292f4a2a72a09c22c654c2de588bf10a5e45e8df1966041ad5cd452fa32c5eab6191505532be5b4b08cd384b28334e15745f5574745b935)
(k 9 34 0x58cbe98e2c626c5598b13e294519b33425f4df15e0b198732466879325915a4708a52da594dd88715f27c2c6618bb13eb3aae6ccd19930b188f32443aa60c307e588cd60c61ca32f606f2ce19aaf9633255d1632b6574a9a7219230cab1166f9734ecba861cd78c32c67144596b3ca5b4b398e0b196963cae97e3340aba7659cafad254c9f3222d25489d352744de97518e2e418f2be5c569322549612a6574c5ac62c6709953245d4b6939294df1829e89ea5e0578cb5f4c331e54c558cd5141529d8812de594cc8bf0c90ea96530cc78a15c4dc82be61992298690fe56cc382845196218a2943b93d2ce6bcc910e1af63ccb16730c4795f4ed6315613b2c2cf85492f2be5b4528853325ccb296b31e34a57c579961ab276b396522e63c31e5fab614c1526c46f0ba3495f37c17ebe95b2be17ec79b33162fa2945e8cb12a174afb069cac618e69431e32d632be674b68452ca6f8ab36ec68196638a31beb1b260bf31c06d2fd652ce0df1ac499af27215429464ae65f4b398eb198b2762cd87187382057ae6618a32c21fcb28df1792b66585f4cb12a30cd292f2c2f496b0be9526b49789517ac7ac662d6f38414a5f4d9ace58c284c38de16cb68af2ea2fc15e5f93b2e602c62b9462bca12a44f9964bc598b38664a52fab9858d7d5bcb585f96756cc706f97d2deb38af2ac15a6597354c0e097e5793b1b56d385455049a933))))))
(br 153
(br 111
(k 7 24 0xaf63c659815bcbc8b188718660567167574b08509633561bc2388f16a3146aaa61aa8894d0af222c594d15a3144888f2ce214659a25143347702b5452a4a69c214d22267cb3afa61803858f59ca12ea32d7d514a994d3e46a9a6294bf8284b688506a1f4b39b537a669852ba648ff26a1c20629c15b4c8ab2ab94d2f64d45f9832a63fce7)
(br 115
(k 6 15 0x6fd592bc7a96932a4e46097155cbd81bd39260557564af534a289c98111a1b4588952bc6099f5647097b1395158f025d4510e214ae91eb3953)
(br 100
(k 6 24 0xa132a6bce39b935a17115575057aeac7ab22ea7a97b10a2f4d883d4c398b26d533bc2bc889772da584ae9e62ccb38564f52a6698cb02ae66a6eae9c24d4b19a5)
(br 119
(k 8 25 0xbd9fe579bd1023445e85ad873c2204f50d99fee78974dc0c5b0e73ccb9950f630cff5a5732fe6b4cf815eb9846b3a5cdcf63cb889f3662e6c08e0ad65e44b827d69304c182846089d2f20c5c135a345bd0a32d22fd754dd59026e579fe564b5a9a5d4b78bd2fe6acc5ac20609a337a60479ab2384ba9ab4dd5d1960d5186b58812ea1aa25cc08bb37a294b09755642bce118eab96d00b74dcaf63c15d4dcaf18268c588811a21dd7316f3d435a9b973604ba85ccc796f674ca98155cbd96d196ac9792c25fcc3a7226e55c658e11ea61cc5aa62e654c5656f18657545)
(k 9 30 0x5f6fd370ce5ad6f3ae5f45a4335392daab99f0de6249a9672c617d30a2a4b19ef34e5ad6f514c382d2669452bd4d0b3986499530688cd11a28caf14e15a2a42faa62d58f1452ae4dcce96330e54ca693215327227249ad267cc09732fa5349a97a0cd2d6b781722357d2d61dcac9ea31c668cb59c5155d1a2584c38b799730e59c65aa64d4a680b73344797d15a31c3fade54caeab2535373ccd305656f0b793a2deb6ad22b25da8a534ab87aa6e61c514b102bd693d41ea9bab259cd69712da58cb08254599ad30e7a8cb0721745ba8a14d3d57f2a66695d16a6a8023c931567a89716e1ea6186d5f4b9ace314ce8b15149b82deb49eaa99352c233ea685bd69354f9030cd7ab25acc08ac8a12948888d16a63caf2a6302c38c39e61811ea5b4b199931a24c872fa02342e95d5ccc090e5f5594e45f4b502bd732f22cd592c65ad450ac8cd3664446bd37356579cf1dcc385798e2ba514a706cccd21c26e57a72514c499b1395f4c387703595e638a70fc1375acb190e278066ac95d17a334f79612c662488ade6ccb594d018eac96b166df8af2226456f2c25e4d998929a5ed370be9112bd871fc2b23359b15cd38644588d5564a69871bc67c3d46599d5f4d098130eb3816634559162334b598931a6045a8f917a2a4bc9872ae0b7a72aca6e57b1e54cd33847f812a645452da6999b14261c688ad2fa30c2d8692da2bc498c712a2ccac99d19635466a8a1736fce59892d666d5d384888bd2fe58467c0bba226893a2bc69ad258cbea9a1111aa63c4d99aa993501875acc199f18a6b4ae99ac0866ab219a9c9990cd54ce111e0c5384c889317a23cd11aa2d5370ac8acaba73cdc9392bcff1765f8c1)))))
(br 100
(k 0 0 0x0)
(br 102
(k 9 23 0x3d5733962c8af2be12cb196922e2543495d1526798700be22c8712e2cc3b9ed5bcc7ab26cc6798715e558146468b268c1172556f3ccc30ac9a22a4b117a0f531661c5aade58cd693d0345693d55b01ea68c57b16acade54cd597b4dc5f82c8b930e29c568bf2ba4dcd6af22ccb71730ee2fcb1855c3c8ab1a2b795b033a2c8a2684a131615e21cb30a10f25944692a0ba1e4a9877166ae8dc9a2b9855c4a98f284f09b91e15ecb1abeac9c20bd3d41a45e9ed02b267ae6508652f228ce155c5b8c30be69c21d3730e0a326e2c4c899e25c5bb1e6d8a28564c1ade5fce99b32ce619532ca63c1dec796722e31cd506ac811521b4ba96330ca988313b2a663cb28812b62a64f4ae9d33163fd871566043fcad9812da315752d55f16753458c9d8cb38a1cc4087f186ab8db050ab20ab63d690c62bcb295714534657cab9535740cf916c794232d710e294266cae9b92a6368514ab8ab5a4709523441575a4b11c22ad871633ba21ca982d25b58b0325e41984d55cc79874e46a9b62ba06db1e604a1196a28a94f4a69a6444df)
(br 171
(k 9 32 0xa10a10b26e46191d0c33145886288736ca913a33e0b109a16d670d62bcba96d11a29cb507236c348cb3e4ac83845888b17236cd318716a2e44097118a574baaa6738ac81b66898d159644488a914219e9e8ad1692f25949a97a7a89e8ad1ea2c4429c92b22b2488b68f21633e654cbc9d357c57b0e16d564568932f25f45eae6708c50c51a215a549d309a2749e9351f2644df0b6ae62b4be89d2ba4f4588bd0bd6446d95f39cd333e0f4b166057d2da699873822f4ae88114a709911765dc9d96938a32c628d105f4b6962b1b3e4d44f49d99f39c36a9e9ea5ccb54e406195a1342d89110e31428436cad14e3142685b5145891d27a2d4659a6214889352766f8045afa63cd32a62c448a8a344df26a4ec498b32e6738d515e6082b2618b517a0b54f4e12f219e64cdb18a19f32e645632a66fa72638604ad99d32a31cb095d2b25e4e11f21c26d99106d8bd15a25461897146c599332e17cbd99118e61cb987f2de2bcac9ea9b8ef)
(br 177
(k 9 35 0x588bf3b23fc519934ec678c31b60b11b6bea7219f4e4af36231c2cea28332b3a8a56c97145234cb3143aa62aca28230ca99591fe3e41425b45f98a6d87d10a15e30d1d19e5349e9655a4c685145fa82564a98f92ca4f5751061af17e20c3f8ff5040b10a33e4d7a82c7831ea096229467a76a2831a31c5c8cf0aa28456a8aa0aa60c51062ec7f8b918e5954161c9e96a644c0862806f314cf85d2c4da86b2b215e4e82c49d36c5691d63d4527a534d30704c55b4be93d57c13b5145097e3fc618a28cb34c5798205298aa09532b26b45688331657c698cb344889be2f4b9828cba8a1025d8b142e499128a2356935e56c9e97330ec785a4c09792ca6d97557c5d56f0afa7aac9ea0b6a8208f5058b2c26bc2b53d2a6c797932e05fb1e1ad5fcc5a723e4658d117966441afa594b08704bc8c7a8a0e44297e70cb0ada2fa8e93d04e4a123a59cd79b13321bc658852c2c78beaca6980cf97ea2afa6258f2c2214408ff1b632da52226f834cc5979504069942589675f54523a5845e9533aa28a16d2f2a299f2fc7f8d127a9d8f5222c3835a3d4cfa829c98e5640a15f58f0a92da9d93d2b2c8830eb299f18a694a10bf32c9d8316be96d38261cec9cf18e65d3d28227a6d9a65655f0a0b1e4ecc2b1a6045657325e534e10284bf15e1bcf09b116a45c6d96d63cd500cb36ce157cac8b51fe4ecb98b74e55d)
(br 174
(k 7 19 0x2b256ce11b639c73a8a5648e99b2fa28cbf8c30ac94530d6f1fe59cc98167605452ca444c31ce61c8e95334c182564c32a634d5f01672d5815149dafa31462c5a8ff2b2af8853845d4518d3073b0674caf1b632cd10ac9ce5bce393b354df0708bf18254cafab236d37)
(k 9 29 0x3166d8bf2ea21c36cbd9b30bcabe5bd7518aad82bc678db17ec09750e65b405ab0eb481622f4b55f4ea8911263d4e131a5b58b57c43a7a2e6b08678c68f516a5a4488b957c398872de2fd530e727a57c5b4738893ba264af89513a644e687926e6b45089b95f4f4569ea27a0468a12146b11e2cc3093d3da154de95a5f4e11b6ac815ec9b1e45c5f857af60f554cc798b1c25a56f19d27a2b4c88e1564bea8a16f3d4be89326a14209557cb993733a7a8b1182315590acadea284f55f6acb081eaa09352b25f4b2ade798db30c0bc93d33a315873844e97f56cca9693225f4c58196af98756cd58db1822ec3197b1866ccb09fe28c63c6d9e938a58457cc32fe5f4c59b31fea08618e71a61cf33a26ce718634c70abe645590356a095957cdb97b156304c331e61c1872fea08c326aad9592f651a761872d221cdd95f1692fe5e456b221f53b1b65d49e95954c30c1e315245c3bafa36c2d87099664d6701c26ccdc942cf9c70eebe97b63c6a9c323a698af1696440d998b31ab3afa2bc8e96d34d8702ad8f33a3844bb2602cecf8b108a2f942569c22746286f38ec799d23a698c329a62c326ad8ff36620d873866dc31ecf95ea080ab1b42c4db59c569e739a3842b48b23a2bcd339c2825ec9e9b931a304db98664c73a762ce0e12e2628204b931e6744d8baab65c58739c04598a2747c8d51826356727ac3a7627665830e2f9ce72c4b83735e6748e87310e1bc659a65641ceb398f1424ec7784756761cda94d5a459c1aa34d8f342204528c761cb8975645535140d35f4031ec6bcebebc669ace205450c30a2afa32c579a63448e9911aa384e3ab26acb298314a584564ba97d32267c5a98f3066acc596557c7f80c99a6b38af17e70d453065d47fb1e5948ea8202fd4163d4554c889355bcdf))))))))

set_option maxHeartbeats 0 in
theorem cube6 : ClosedState 279 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 149)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 146)) (Nat.shiftLeft 1 133), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 134)) (Nat.shiftLeft 1 144)) (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 148)) (Nat.shiftLeft 1 131)) (Nat.shiftLeft 1 132)) (Nat.shiftLeft 1 145)) :=
(br 118
(br 160
(k 7 19 0x448fb146ba832d75564e296d35a16b13e70cbfaf2c690f33435aa6bc99f21e184118471f657c32d5906386b30ea982845caf66749dab2594878f5664698ccb620b91e444999362d285e55314a31c6996d2ca57cd497508e3ed8d335851d239c0e733a334c6853316ba96f31cac80e75d4c754d0f15216f2fe63ac63a539)
(br 102
(k 9 28 0xab2f6615471e631cbb9630a397ead95f21e1f64dc27c699b717e45c6389316531e5bc879af17227d7519613718e4f9af0f262b3215719628585182e48314bb8c110a32c50a1d3facc9791b41c220cbdb0a58c8796f6f46882b6ba8c1595c1564d0a8e5ccc396b2ce2eeab96316526ea995f13e06989d1e6a38c7675931476541d528cbd97f1a657ce1a8ed68cebfa7b48785d4c70c628cab8d32c65bc61ab6724d09855c430a6f44fab25e42fd5b39257d6d02f2c78bf6646396f51ca9985342d8827c5f96f1a265d9918e2ae43c5fa6ed289ba9e1376146096f2e2684bb95329e32ce087d4cc1f63444e9370ae56c73d6f2fe34c628f35653b0ccab65dd8d061cb99af54c9d9a13565ac5f822ca531c18ea9ac657c799651863ec69af22242f23145caa63ec9b99d13a60854cb293e0815bcbf13a2ca2fc6197b2fe5dcb189d2be638bca1e1562fc4e9a6ad8bb87d18a62c7a9732ca2242a65dcd78a9ade314b198e0cb30ea993e5fc594b98852f232cbf56c1965ec8793756d5f18230c2ac538bf2d6698f31f6ba8c5a9e0b2025d97176cc8a50d24f94f17e6281265598231caf8771727d87d56539)
(br 198
(k 7 21 0xccaae2a6ad9ce5cc4e8f533a2a5753166394f15334cc08fb4e40f2ad8a556ce71733842e6adad645cce98115355cbe8bfabe2a4bb98e2be69a72bc833a765c408795f17e674428a931c31cd32feada725c45d94f594c296d)
(br 156
(br 105
(k 8 25 0xe188f28d6f0245752f221458989134dc8bf31c18e2fc39312a989d2ae0c723c5393b1962b42a81224795315a156628479d2ac855063b5f049e922e6ac4e86313e5bcd0ab2c09794d412227442ab26042ab5209aaea5f4b2922d6813e4891e0b4208b10aa5d4214a719631429cc735a2c8748c518e29c559521225e8ba9b934a45cc098b2f211e54cbd08f14e548d20912fa5e4ad9bd55ce09ad17a2ac54826a5ad7f2de628852be2b45e8cb152638e61af54cd2841ab657c11e2b43484554c54d4f2c657c538a9372ba93d1533324f4ab8650aab29ea0ad56c539866085e9991ea844f285537a3cc4a8a937213556cc59332be1ed6bc7487d2be5cd535d426aa99a12bec8821d656249e82f4910aa6f454afa023c9f16e748871862ac3597d3a66bc7d9821f43b89556489)
(k 9 27 0x16f15665ce189b35a4f48f29e5ecaf863d6f2ae24cb993d2f2594af8bc95b2b2594af97354c2ae5bca9b32be93e658a78bc95f2e64ccabaa62a6b293d14f2f20b41c9815f4bd1160564a99652c65bcad946368c9a661fccb1165f820c99b325b85bcab95f29e4ccbe93e6182fcabb327d82ae4dd9335e25c2eac9aa65ec9e8fb67c1354cc5c982049b2652aa626cb297e322674bc9572e62f55f0a99366fcd7aee069d9367c8f0c09825f89b1ea594af80a51264787d1ea26d9f5d45d55f2ca65cbb8ab2e65ad5356c0ce95754daf336b788f07e2ace1ade54c738531261792b29aac66e4b29a556c30458823cc155c675630c15659109d16eb985bd5326658c5b8872b2594df9731fc1995656f2f2624a993509a9465cca995734aad96527c5e4c49650305792f5570c1684ad95957c093294c113a6741a83126a204998ad1622e4438194208b9305592fc06d3043c91e9e9962ae062aae5acba95f1ea5e493304559770c9b32adafe6384b8658532f2af8bf18a1bcbf93d31608647805eb5ea9af23a49e97b266564628b90afae628c9993e658cc9573ecb198230cbb0294b29562e44cc5e4b59652e622d532f65fc9e8bb95357c674ca9792ca62411ed795f54cef9c356cc71d215327a55c60aee5d88939d0f15209535a7543699b33a694664ea97733a0c45c9c15641b4d6b026240da32c4c8b934e27d992fe215651594f4179664d6b7abe8ac834ecc96f56d7922e2b6a99652fa4595f31ce1))
(br 78
(k 7 21 0x19d0fa15729e60b026a49b93b2a643c1751bce734629c9a8851264cc276c097e2b4b79732fa5ec4297751ca987f07493e54cbea9e2fa57d332ce1d29d89b32c27cc30196d7b02114568713822e44291e1962c8312ce63827c8f4dc3a4c9142ac989)
(k 9 33 0x3d4c72de54cc39732be53cc097d34cc493717ead9770f62945d8638cb342214b796732269c0c7675590c72a45085d47518a5c863ae2c098b034cc727c56834c7d8ad31c349772445386594a18c4d82de47996518651420c098ebaa6a2eab5839d5956c418326cc93e2945f8ad0b25c4658a10d26157d018a5193e23c2c8831a2658185564ad93e3457339c508f52e4c5a8e18e34cb79bb1065ece195b346af870d731a628c18eba90a2849a9b12ac0c74d4abb0a64ce397933a244519732ae5bcc198f6bc87ab23245d8d32fa5c45e8f530e57cc8aa61811d2ba85cc9f1a617e6396f1923a451cb79a243c6743497d1d2c8ab2302b3963185192af831d5954d3303142e456cc51064f84706213e6f45c9a90d2689ce22487ab20c29ce5ccce95312e5e43488913629d5955c5d85b8ab1127d8c317a2a42ece91ea325370b798b18aba8a91223d44495b1866447495326e3243026ac619960f4fe95b1af5f4c28345af54c1a2999574dd5953c33e55ce18bf1f639cbd98514a26c618311a22e4326644e08dabeab29d866418ad0aae5e47d98538243d592a661ca795f32262c1a27248796f17a1a46199114232cf299d10aab94f2ce5e58134a5c56d0ab2be2b2b786e44d9a22a4b902fcb7996c980ba9522b48f19629cc898e7a8851121944c96d05a564349870c095931d6f1560de518b7b3218a08f7b4e9ab2224af9b1244d31990a917abc97d2de62c7d9915cd470cb19133a62cbe98e6c4abaa615334cd987f53c2b25c45498e55c5d8831865dcc197b29e3ec64a6eb282448f033e659631ce638a52765b4488f523c4293215966431daf1e4026493244f4849564c71862942e6cc88f32c9d8f530eb38639f628431da73160d32e21246d5f45e9a90594c7664da9c926a55cbe84114a30c5e8a11623eca90d207a15427cb29472b6738bf2ce2ec619a90d232c4d4a12e41720c4399962a4e94f4c1))))))
(br 102
(br 125
(k 8 28 0x166508be06459d5bc810af61449817ecc8c32ccc28518931722fc618f330ab49390a510a28cb49cf09d2fc14a28d6f39e5798f5845a4c88af18628d63504504811522f4c58712bc4e9cf1721a4b198530eaf8d52ba18e2ec6a8bf38699977057c649664cc618711aa28c5783f12e63a6e02cc7932e25c3682697a30c548a53ccaf0355ad574618ab2d2324e1837eb4902ac97e9d81eca51aa2e44b8674c74cc9d97755c02ac529e61ec7f2cc5c8c51364ccaf8a32ee674c7019cb31465e8c90aa24cc287b1aa4ccac97ea39b229c5b84b9a604e5592ee4ccbf14e598102339664cc49865116a395718662ca08598a928255cc387b3269b83866b4672fcab1a630a5dc2b2408a910a634649872fc8b94a708c1)
(br 112
(k 9 27 0x830c6564b38f224c588c51464f832c688da314c715a2725f85acbf0a61fcaf8c91a24581612044531a28c688a7282578ab0d90509966ac9b88b2d6b781fc7957c2d410eac942344538a928e324af1466389d85857308e228830fa14c57c41aa64cca38d10409423141b80304e234a093309e558b127c126174a9ab256ca097914651cd58d91222ac648a92fcb305f96f1b42b88318a474b895722e3248794f58c59c59d6115e3322bc549661666a8aea6653ca09120cb54c2e66b45fb32b08d90bf58cd598f30615b54c63abe13e344548430f245c558a74ec5784e5532de56c878bc95f31d570a935a99859b220af664afa6e112a394f057963634cc8659d10c77a5850cb1662c4a91123454102b95f15e6382cc45b3a28c57c8793328e6590209cb42674db93b1063149bb3218eb18b228e504b09371b46884e48794126ecc863b7a2bc6896333aca8196148674e4688c92fca7ab252851827cb32c624cab9332826588929e324c30215730b58d55cd591593864090f1aaa9840ad65dccd8c7096b285acacae6ae96103556b09a294b7942ad820c638a72845690f2c23555705948154c6a95b2ba214692be05bca1204c797922c5296110ad582e6c9ab262cb09792b655cb5ac60ae90235463979284b58a53649ba720a307e15c2f8a773c179b518610f2042c2148da5746c9994e40be9c8c318a0ca4196355caf1ab2d658cad96731a5c4b2a9e0391b2639a526e0da2a4a5059599272614bc9371b559504cf09f1aa2d4ab98d0be4e432c5596653c8785648d2bc1aa55d3933cd3)
(br 105
(k 8 26 0x67ad6ad88b2fe43c0b356d653545399d2ba62c578a913a2ac4989f2be2d233cc2965156a084f84299e5942e44e8d55ac43c4f94124d5309330a164b595d16e16717a5b56904611c3e89d3924e54153c6482d23046493e31e539af54cc6859c3ba1e2bd6b4cc16e2bcd4991172e79b9346274a08d551c169274c28a92da594a097937232454cad95651c9f1aa9d81acb912e1532b22aca089359c5b98b27c5684715e1f412e2b45a89115e5c99e798c5)
(br 95
(k 0 0 0x0)
(br 104
(k 7 23 0x27c638b728e599770da0b396ea095933a54c2395f0fe1472d22c4178fe28cb395d1724ec644e195f2ea3d5412ba28c419022e49f2a6598c326e09b975564468a316a124665532ca2e4b3266c9829e5b8cb204338ab26e52851ca33565ec2d9872765a5770da06c9223c83c92632c428310aa28c5296926622c1691e4b32ee4dd5f13e639e616ead8c1)
(k 9 29 0x9f2c6664b2aa65b44e58f2ae45cb58af04e50f2be638598b295f31d5b31e18e43d570c75b48b8af3545a4c90cb8472ce4f8d54ec9b94f2e20cb1aa284428a7112aea8e14628e598890638dab496b50462cbc9af1165fcb187f13e2bcc798328215d365471ad1aa9d93716753cb70c716e3249b8ab04e4c754c9b93b354579760771e40ae99f4ece18f25989c98557c276e199936a0dc4f85f5a4bf97704ecb32bdd956427d670d54e4b487f3865fcb981b18627c459770b37655918759c448c60b797725d3b2d2cb8598d56b42e6664b098510e2dcb35ac4e4b694a05accbaee27c529395bcc29b21665bccb8670fa20c4d93b0cc9664f9871163d46287b57537050ade6146a80c75dcc293a6ca6e998322cc8b588a754c293716f15e9c9ab2cc5bccf85c8d6883644f08bd0af6acb358415e5ac3496673c16131659b425acb7b0eaf82b257c790c6408a92d63d44496532eb4a820cc92e28cd919d30e5c4bc8872b270cb5ade6fc3766c99763ccf8acafe06d5bc578bd30e3f830e3eac2664891992d636e20c7a97f1fc578c52dc998598472fe67ccbaba15d30a5982fe71c349b25c43f8b53b222cb32bc2cdaf57c0b35bc57ac23145097b29547051caf8be6a8a51af2be3f89b9852661846655909d30e3325a49c9665284e8ab31c9f54c13964428c628ab0f630c3f8af5a4d953cf31821ea15f3664585095e62ca789b071d9974cd78c12c657c2c6b28ab18257d5315e165392b598f3660cc5baae53c6f4578c15a4f54e403fade6d44b8f53161a4419610ca26c5c8d5366579672ba79851aae2aca995b29e1562dc2056d31a5a4eb9b33aa614ae9570d256c5054f22e3256308113e9b9b267975))))))
(br 121
(br 105
(br 103
(k 8 27 0x254628a75747c88930a584428b905ab1e4d48f1aa9c8c52b239c648d90ca2e47485c92e0d91d24793e0b9254628bd2a41729c8be2c456816a9c9ea2e4a7054b7a634ba86f0bd6740a95d13e09c589591a5533665c415d23d7d2b20b4b1e9c95d0aead2ea95915e39ce392a0e72d44f8a71622b4548a61b2c085acbd2c23643e9592ba348c68f537e6d4b09a12bab88518ae9592fa4885316a6a86c8ca5954f17133a0bd5aca915e75c2d55f0965942f56938a2dcd087cab26640b53d4c691e12a5c9b258406f56f62cb484b18a5e92a0e437853153674aca72a080b9192479ea29cda8b113e30c6a95915e11d6901ea4aad2488c9574568e93325840b5ae60fcf19c7092714d798f1466158b2fa584578b72b24a9c11d26cc31d9d4e53d)
(br 75
(k 8 21 0x8f3be71cb3a05122b785c8cb14e2b4588bd30eaf99313b1b2a98c902759d23a5f4559715a5590172c79ce29cb789f5a47ca662da3d4bc8bd4d4c08b09595d46b47c8fb0b797221c4f8e91621f47caa62826b449abe13aaca7209f26a2e4538f9192a99520b91862f4258931966d4588c915e3a49d09cb164283164ab1e6749157c09d2555f584b28ab5a53d05e91e5e4748fb266564a984a9f264c2bc99aeaa381969dade2dea395314e39cc383649e8e91624a9531961f43b93e08f32e9d9472bcef829c4f96f15e2c43ea7630aa982f464ad29e94757d5d)
(br 174
(k 0 0 0x0)
(br 99
(k 0 0 0x0)
(br 54
(k 8 22 0x17362cb795ea098f2fa5942b4cc91d302ac9cb0bead2d782b2628f553d3507256f5653b01624eabe665694f417d2d57136661c4aa8e0634b698a6c9f2244689755841b2628e90be2d4d505ead2254c69811d216d3643c98a21c6a84a962282ba8d168404ed6f2d46aab2b4815e5fcb2ada2748ea826c98d30251c54b260f559c74aa61413e4be9bf31e4d45a53327a61ca398d302684b095f29e17ca70f52fa5b4488d915e3a4589ce0f52d45e8770d232c4f8d91622a585)
(br 47
(k 8 25 0x17a04f4f91164e97227a5889f0be93ade88533a5b48e8cb13aa78af13e674bc8a7ace584b282eaa61722bdbd1392147d8cb2f41f29e89517a54ca7992345690f517229c658d509624cac94f1d232458b3e0ac9532e46a8cb13eb4b320af14e5c9391aa3458d0f907aad25bd4f2c25942f47caa629c3a9592da4743e8ad1923449aaea1392b2594b597526a3454f276c0827d5305c93aac8d12dac980b993b3e49d1aa39d692e405793a7cad2588cb13e0c7a9e0baa996123a2c5692f4275810224bd1626048e9352b24eaea2b58514f2be27415eb78fb3323549d9613e4ce99307c93a2e5590fa474d9)
(br 201
(k 7 19 0x3d674c9e9df0ae4d4c598118f4eccb89e94110eb38b097d2ca7bce78c7aa677cc393e6fcce8b527a6446498f2fa5c4b29735a4c39812eabf9af0314f9564a9ade1591725b4bf91e738b796b38e244bc98705bc9d27a5045597d2e67c89f5641392e65f4eb88732e73d5937e7c94e32c5495e0c08d92bc9d17a5843588d27a54d47)
(k 9 34 0xd893329e13d33aaf96f32e53c0bd23cbf95eafa7a5ccb7967057cb79f24797d4ec57d4113d5841c332e7cb1ea791d27409518a139f227c6891d1e44f4ac91d29e5b4855a414129e5e8b13e59f0a793a7549a93b61c18aac817235462ab257ad2764b396566413a628b11a22e4b386ec7a95ea7965634020d4f33a28c9d162578bd3147a8a7a6a2e46893b60431e7c9413325840af314f90cb18a5e9591721f53926aba813a62ab209f2f40254c51721a4af15614cf90d64eab25b48e8d15a416b2bc7a93ac69672cade82d6579f20c69f25b54f2be144e29a73325bc274b096d5ac5ca824cc29e4ea6a0b69f2b096f1729d84e49d0baac91d3640be99d1863d46a9f22f5691460e93e5592c232c7d80bab497a2c49f2742f45c8f5196474d961417aa79590047b1e578f52d63654f14f5049d85c4ac8d953c9d94157c2993a11c29e4797a1ac7d84e7c96a05acf92bc431562e4b783e4ce9ab30e5d4b78ab38a80ccc95ea09732ce07c886b4a660af1ea364434d49d95215f2de7c804796abe96f4e45c9353e55915a474b89651f616f3e53b02e22548f1d2af9731565856931a1f4c0a7a32daf05bcd91722f4ba93926a7c85bd6d15a474be98526a604ba9395643e4ac8b530a354558cb0d6b998704ecf9565672661595a53d152e5827559282594d98472da2345e8a912a61c3b9611aa6642745e8893ae20ccc9b2a384386f2b2a981382747c96b1a2364a091d5a4ba9612660f95bcb5a726055906cc299a52da5a8d91a2254b591e2e4b0a8e17a5b4d784d4c696923c5bd392d617a5b4d12c21af5a4b917136661c299d27ca9e5b82d58b16e3445e8912722c44f8d90a9b96b682d44f9391aa7a8d11563645bb3a2bc2445b94f3a4e70a9b9604ed7f31e65dcb274b69332d618aa08e5aa627ab091d5a451d8113b06e4ccb5b4205c9f2e589f06e0a99f2e596ac295f0a9ad2604a929e4e4a7))))))))
(br 186
(k 7 20 0x18a2b24798a5a49c8af35e57c2ba62b3a0ac8f262ae22acb30124b32444f88533c4b89c8b530a5b48e93528e5281b45597154cb689d28e58808caf86f2cc679892b43ae64d059662ac990290da6cc588ab0cb2647d8ad2f4274b68ad23a594b08bd1224e4d99472e42d4658f52da0790e6244b54d4af8432c25742f94714719ed085653731a6742d8cb2da585772660315645494a5a4d1)
(br 108
(br 103
(k 5 12 0xcbb564e4c691d16f5642f4c6ac2665412ee16d6f48e95d2c2a795e166a9937)
(br 174
(k 8 29 0xb796612a6656f30e604c89730bd93e28c3f85f274b31ce9db4209d8c76856f0865ecc38e76245bcc59a336669c8f13b66c4ed653060bd9225cd3b33a634bc98116f61cb68f530626d352d6059b42b785bd595cc5bd352c25e4cd9832ca5ad39023cb330e65da12bc998b782cd6f5e4d99592ca5ecb59870ee65cc0a8e04789732ed0ade59cc19731ec0a3adeefb4230e3b8ab33e4dcb3b7e1596aced97b27262c9d89f09d9476ace195e28ec286a93961c99abe54c30e354b099941e5cccb95e67c9b8b700b36748f0fe1ccea98e5acb28671a239cc09730d5966afa6eac8af9592dea983ed6f33e5ecc387732e605475dc356594a39851ea639c314728c5789f30e5ec9aafe53c5bc316316b785333266cd991e2deb38b70fe61c59d614ec4ec6495f54c2bea98af4cc594a9a9e5fd69)
(k 9 31 0x2a657c5c98d27cb329e4742accb04095f0e64f92e17f17aa396927227c5a45ea9e634ce91d2765b82be5e8c3694ea9cd0ded08b73661723d56b156594b994f18e6f453caf8f55a54126614f2f47c9ad4d4bb80b92ccca96d1f25e86f684b29693662dcdea762c20f9584d087f5b45b57939e5ec999bd3264d4a782f4c38b918e2aca312ec0a8e0f95bca395f29e4cc5c8c73422acbb96901a46d5bc4d30a1f2b09353c2ac8ac9812d24cc9a939674c682b2b7a82354529773025949da3a57818a32caf1b406d5bc7f156614bb97f33eac99d061d612f2604c29b9322a3aca4ccb39690c51664ec3f9b128ea9818a294c29692a6ac8d519c57a3acc8c691d3ea61c316ce8b923a5bcb5ad26ac1ce4cc658c73321447c83b9025ac8e93b2823256954c61c055996998b31925056954cc6ace33a9a8b70504a9a3a6349c8c58bd0b2c7ad24d54f28e6042cc6656f0b3604529691aa30a25d332a62d2a7807d39a5fd6f2dc4a8c316f266604c293e25c64a6e0952ccea98126a6149987b31c18676cb312e3a44db321335dc6056f51ca09692a62941392d259c8119126e638b35bcc28b49373066847c8b327cb983325dd372dc618b308651ccf9692a6c78c09695fc530b7a8e4dc738892d230cd5675591d131264c7c84a9851f21b44096b5043e4bd302061cf931447b1aa78d394f51cac9355849d14f0451616544096b29e6f4a9a825dcc084dc09f59c4793330a1b44db4a295992f22bcb28b51aa3155930e4ec2d6594c754c5a54f0ac9412ccd1474d687d26a51c79)))
(k 9 27 0x4785f2825eca3b3e314b88752721ec408ab0be598b49d530a5849e947294c48a112e08f166b49624e8ad13212610c9985b34e5ec4f8a50f64e4b902e6674b32755905cc9d4f4b7ad21ea2b23d56f27a12aafa72264489aa0a539cde9791692e4c0947132244bd0c52824e45c4599a130a604e4abe5bc5589f0fe65812a674b89666a8b93022b458857cb33142cd6f17a1ce315332824d42f2ae8f5172a384e55f28e5295e0d515ebe9612824f41aa4e9732caae9810ac96b5f4b094a13d354a087937259452ad23d416967cdf9472fe6049d2e4428ad66457c1aaacbae7c4b78cb2a60375653d26a284b30916240492cd596f4354b10ac9892ccb50b315e5bcb0b0a5e41fcbd10a3d55d326295ab051caf2cc4b8f53242840a11fc6d33a5bc4aa7259c2b26a8bd18a4d4b795e13917c2902d537575ab0b20314911ea63450a723691d2824f4bc8ad10a5a599172324cf1520e72cc518a71325dc4987f1562544285746491651cbb941133172b496a2a4d1))))
(br 124
(br 86
(k 0 0 0x0)
(br 122
(k 9 28 0x2aad26f53d35a4dcc29a529e54c2686d2fa5b4b882dd3d2664ec598b195f28ec584789954cb79e55045b53b2665940ab54d695f4d68a990a15729e12ccb8af19e5ac5bad2c696a08d2fa15f2ca9e9532766f4be972b49520b551d811530af2be33c5b85d5a457d413ba153635cd35a5953926a0ab94723d3502fa3793eb489316e51c9a93a5c4b2815f62c9d19e09f2757d156b4a7a60813a5943224eabe56d3d29e2e56909d16659418b55d6b36a624ad9b92c62ae57cdcaca9e9ad4e4b693b28e6a827ca796e51c2f89723c4987d3722ac6a8b20505cf1648f33cbe8a915e17d23c8309c9692da5f4b8a9e4f4a3b4654c139674b891e51cde96d3ca2a4dc93d2fa54c6a9122a659432e58c2f8933ca56c9d156346b794f2a65f4dead24a80592dc9d5a4b92f4d31620a993b2ae5b42ac54a7ab48d510a2e49a9a66486f46f0608bd29e664ad8af16eb49470b68de2f42c8b710aa093d34c9a9a21653029c9c216a33c3462ac5791e282304cf1b409f16e1a4499b500266455b1a316a08c1266b494726a54ce693a1412a6b48fa4dcd9)
(br 112
(k 6 19 0x5948f51c9d8b12f269cc59ad31a11ee599335e5a9bd1522acb08b104a1545986919e2b2468a996163415e165754be98d15656c9135454a7a9c8d9)
(br 104
(k 6 19 0x5bcdcada595412b655c5b54f33a3025b4aca8e4cc9a89b012ad28852d26997ab0848aa62049b82d4d3634cc8a5)
(br 108
(k 9 27 0xd31aab796130c4899919e14126656ca3b462cc4e5b915602cc890c2578c512ad2ac22141410f5a510a61c609631365945a9bd0ca2fc58cab1aa604a39333eca9857a6e08f0ae2cc57a7219426c59a6e324cf2f4504609350a09912f627c5a9875b4505bd36a594cc8d530255c9a93726651cfb0b6a824d4b28c528e294cc95b6b49c8b68a38b51225a4ac94f2824d462865152304bf10a54cd312a3685041aad1ada6e44a8a090a0852cc3682b64cb4aa39930995041585f1876c4ac9662f4a79690dab6ac209c99e59aa6194d31024dc2f49b1421615b4d6823c9f51cda99d1aa194409372664e4fb1f416a2ac489a66643149aaae18aa78b72a633c6ab1a0b79992545989f5a49b935312604b080c51866658d55c99857a9e214ad8c1156325691412cc9a9470b31aa10c8b8ab182244a0885564a982acaf95328225cc5166b09a626c272ac98d27653c9a9412a62644eca795f2a65056105ad8d504fb2fc28256cab93b10a5dd691364dca9947028e6995e30c9c85d1a438ac2294bd0d528e5642b2504c5967674c69661e45796e2849d)
(k 9 42 0x2aeb58aa6749d2bd39276104bc86049d5c42754128e4d40c25a8c928e4d42f96b182ac8126ba9591824e8851323246902de4f8b773cd189cb1a69ccc89328e4e92202449d2d46298d2821a49f16e4d4648ba1b40b54ec9f15e1143a83d0d225cad89973cd1893274548b72665acbc97134e504dc88528e4d47d08d6b43282766f5a12e2b4941312654a3a7a0d196a55d810a3166244609e515270c55c349852fe5cd6b2c615736e68c9d57c16a70da31821a4328735653926a09c9623049d1929eafa30257c4c87333269c4895b2ae5f49a8c135a4ec15e5fcaf97d182b4a7a5c9a602457d2c49d13d26a498c08ca4ec2749e8b115253cb9192284bf04ecc28553a21a45f45798527621464ab25d4565332e22e416f5cd8d5049d34c0bead24e49d34c52a7a5d831a5f926214c799d27623c4c8c954c5e8072cb54e46091ebe93d276699862049b81b916abeaae234b1857abe9c971332624a98bf2b6346ac86d35a6742b6ab95f09d2fc448b31922645ca7a51c9d9aa1726043686526a11a139674a79bd18a5e48f35a1945c96927a6097513d2d2674c08af1025046a97617d16e9c93d2f4cf))))))
(br 112
(br 108
(k 9 35 0x176ac932bb9c31aa9b9612cce71862a4518ab0264b310a738c3156354bf19608f19676c51a764f90f05dd9f23cbf9a53da57c6a8a331c0bf5dd994cc1792eecc97f2666f4b32b266caf991346a38665372bea995727201dcbf37a5bccf8710de5987f10a24c8b8ce5fc518cb0b7a765849f21e4dd8702de17f6cd7736ee79e93021fc7d8a32669b96668c6582cc4cb422d4658d54ec18ec597b2d6604c38b09961792ccc39613a6bb9a351cab95e13b26413b27c738af254ce91e2c2b59652b212a5595f04c91e638b09aa4cc2c24a8d54e4d313b58c01cd615cd992be2bc2f2c19732be54d772b258d3b27270c3e9911ec3d419f1e41b4af1469b8cf9370f26fcc5aa63d4b795f0cb2be34c379811465653b073b0e5acc08b5316342565a52de57ca9a8e59819f6645796f2be6f4b34ec7b2c6c294f051ccdaf25acc096534c558734d35fc34d6f04fa8e2fcc49832dec3865ae628e594c4aa643ca783863698e9b82646f34e594a9a721ec0d32fd3b58d5b0af854d6b2b257c4f8a934d3904a9421b4c59611aa32c7a95e2b24dd4f0ac92acc8c933d5d06743f9a531c5a973196a38658b52ac2ad892be59c5c95b30e3541a631d5d54c2a659a6e58c51d332ae15b4ec7b15d224a78ae99e0c2aa657c6796653cb1a828e8a5)
(br 105
(k 9 25 0x5f53b2c22cc4ed570ada76548c92b227a0be8b356d3b15b5ac64971574c9856d3d30a574499a310aac89eaae5a83025aab22c45c96115a634748c9152678be8c92b2a98598e90bc8b330ead8e92a65bca91125c4ac8511923542fe67d79302354d295917d30213d36ac09592a62b4beb0a30254c6a9912e2c38aeade0e71ea478bf15ec99665aa8e2baa79332822a6564d28ab91eaf9ad146594a980852b4512544693d64cac99e15a0c9fd02b4d694f2826749527a604cf2b2ec8ac88a05e5af634cf2b219e9e99735aea9c105695733cce9592facc80b5aae5958d2faec84b2824f4cf2a4584bc8a90f20944299935afa80ab91e2bca91aa2ac4f8b32b4cf2b21e49eb7a57412a2acf51d239c418bf33a0379aa2455f2765642e9992cc564b90b9215a10f515e254268bf15a11e2bca91d205491e4a8991622b45c8a997d0592762bd592d42d4b78a927a63966c280de4c88f1065bc684568b539a2cc5bc8315267ad616b2cac698716a60454abe2e661d5333a4ec4f43e93b196acab624d39)
(br 125
(k 0 0 0x0)
(br 90
(k 8 23 0x15930223d3d36670cbc89e8beaba5796f0fa4742ba57a66049b3eac85744d37a6bc3697b15d4ccaf23a5bd372a627a458ac8ac95e28ebf96723a1f4cfb2663406d5653d2ba6346aa72504614be9392844a8d118a2b4ab98d11a29cbc8b9192474af2c60479422c4489af156b18b3152324738af4f42bc63a8253ccf13919c18e33d390f228cde8e919230258cc885982687113214d851a2ac9472be2ad3d2f22726f4b194f322614bcb1a234a094a0c0ac651ce7885132354c49392de54cc726ead987)
(k 9 35 0x55937051983574be9b915a0a31066cc618a71966753955cb89792c257cc689cb0215d15a9b869214328ab1922e4cf16b2bea096317e4cca78ac832d9915eab96336a604fe98d2944a9611623540da354a114e2e412a3697d3d2244b083d29455a7a6b4ce833d3d57c27a614e09d533aac98d2cc5855b06857330a5999d0af4f4ab8598be973386cc9e93362c4910c21423d56308b0518c332e2ccd2b325bcbfad62d6c497716258d5b57418a284478c31326b4658a52fa36839d6b2de5999d07b11e3d4911f53908b0fe254b29b5039ede9163698b132184629c31225dcad9e12beae833d7d1f4ce82ae5946d2babeac6a99ab017d5dd39564af13e43cbf85dd3957cb79632ce5e4a98ccaae0acb32de93d3aa694ce98d17d54cd6b265c533018a9caca2cccf9810a355c7397f0baae8f51592ae52816b2cc519a32e6e7aba4ccc9828d3901b4954e4b31ce9e9811ea55c564628ab1428141583514e134488713aa6b4ce95f11e264a52bc2cdab0fa9b8314588a115628cad966a380d08732b2509162bd3926651d5d2148e94131cc3867912023426e4195e294a12fa0836f47d1aa2e4568bf146678cb30e9c8c303688b0a117267a724dca09ab31c1b44685510f32c428f20cf0528da3f87d1734f45f9612be675392e2504b31124ecbb0be8b78b956c56857c8b15a32c5799e30d3926e5c44493304dc6d574036afa52a72b191d04e56f54cb33560478852853933c2ba294aba7a33c4291d2bc2cccd95f322a394131ca9)))))
(br 125
(br 115
(k 9 26 0xb32ae9b86b0b215e9d84dcaf2c41d8ad1422645289522e26e5ecb493327c27d4712e23a5c8a393a2d250409d2ba9d8992cc4f8772be25cc3ac21665641f89b2ae1c5371420bba6e1264eaba5b45298218715eb689d1825c859826e359bb1cc2193b55c4f8304c3ac22e4b698f0865ccaf93351c2bcde96528ea097a6c8a398f0a38af2f6b09992d24e4369332b2574d92ac51c558af0866b4b8895051cda9cf2b2b0966067584631724ccd927a5f82fc911722acb700af13e9b8bf314c1564364bb8bf51c1822945e97313a5dcb493b2bd5727a5a85c9372ee3645a9691564cc5b818b4dd3310e5787f2feab8bd15d17a615350b331a294429392d26654113a4f4bb01663caba23a36426982ac89715f06d0ba1f4d92e605747d17225cb32e66cac22ba5a97151cab89c9573664cceb9892ee68c5f8972ec9e9aa27a5fca09352ca2d65fc5a959376a397b16e2bcd92d21f4628910e22149c97d2ee5749e8d502bd3d55cbf8ab96b4e45587b05646d5f45796d3145c9822be6ace78af8c14f4378bf88b2f6a39662dd7300c170d9f5acbf9692825f85fd6b23c5793934e2b2d78b72bef193d28e26cfb93555ce386f34e1fcb49c30e197e57cb337627c5ac8f3c62ddd326e0b314a6141183f57c3f9e32d227c530b302ba39982664ba9ab3e65ccbd88b0608c5244bf2cd47047aee9b8364ac9852cd411415a403982b51d7f2d6598bb1161fc5313ed985ac67c9b8d9564be96d35e594b32ae27d933462ae5ccd996d37609c982ac9692e22ecb68b32e65dcd38609ab17a9eabe62c21c5e8c52d2ae8608b32baa3811ecd9a357c9f17733266cb997e0336d7ae6aca724dc8e98b13e5b4b4b265ec5ba6625cc7)
(br 106
(k 6 14 0x2544b98d2e21a4a385f96603e89b2c6acaba6b423c324629b3102244bf2b29d8aca660b31822ac5189d574c68bd4dc598930e65bc5a8da174698598fa6bc5c81663e89b2be6398730a2e45bcc397eb0a8e6c8a7)
(br 105
(k 8 25 0x9102c49d574a0b0a30c4c8c535e4d4ac855c599594e4b916a2764d4a09472da5640a0ade5e98523c1749f15e2fc25922614de86f10a59c2a87d2742c24f8bf15e2540c9852b26ac990ea2e4d78c72ccd9023c63aba2f47d30e4ccc91571411666349c87d364be96b2ea5645a8c964c63caf9653662f4b58931126f413eaf9d22dc16e748e998d12e6dcd991e342b0aba0d92da9dab212a14c648648a912630ce9162584628a755c09d2dca909a6343287318a24c618b11722b227c5b89325cc3830cb093a574ac96b1262e4d94e499ad20aea764f81a4d6a765f4b59753ca4cca39a32b2214910be9b94ecc317203424e9615745a9bd326614dc88531e4fa76134b58bd2660e799d2e65fcc895927da151c648b9364c11472b25741f84d33255c328730b624c4288d34264c13ab4992264618b10ae9472749704988f17e1d4109711922149d3053d)
(k 9 22 0x2f48eaba6bca38bf14a13d4ec4f8bf10a62c5e8bb266b482dd6928e4e828cb18635841bd18a614b0b0658ca30c6b785f81315610cf18a316d0fa2cccc99269c5ccaf92626e9a98602cd7b39e7fd612d2644af2ca634b39390b0b1a0b094ac6ad66742c26199d18e5ccb5ad259c9d3326f46640732f4c72c2664ca98d0b257cb6ad263d63504998584548b92d6618584c34d49b861ae64ccc983055f0ca99d0ba45c3e98664c99a7225cb296d2c65dc302b695d4d4c755c30a5a410ab79e338a744b088130a9d957063aae9a9331b42e8644b9b9e624d4a1737a1f418e2ac33b225fcc30bb8b3366619825fc4d8c510a25cc71022ee558930c127c182368ab615370e78855bc4d9853469d85d26a26e30c9c985126d59630b48855bc30a609770ce2acf18b33a66cd370bbade9984dc55aee9ab32aeab22ba4cc519650be274302bb98513e6844bac209d35a504c0b425dcb5ade1825c85288f3462141566095f3223144b89f30aae85d1722ba2947d0519365e9af05989b30aae941274c751cd9))))
(br 116
(br 105
(br 106
(k 8 25 0x39d3912e25434839cafa726755d31a5cc678275a518a2344795e4740cf2d2aba728b8bf196048a7a55c27495172b491d1dc4e4b30bea726b43489c9572faae9b923a3c8574c29161595749c8591320b4d69665a815e2745d92a2cd5d35a6c86156937256420aa62ba12a22cd095925caf96b35a2baad8ae88d33c65a9e1b4122ae93d1861f46c88f04aa9e4f4c59872a659c971962fc09d5a4c4b526f4ca86923a364ac9669980b247ab22c42ccbe9853725b9170b72fc57a7615d2ccada8e16b2ce32c13a6598b1ce24c45abe56cb18b495b2b2aea7a55c5a54f28e33d71)
(br 92
(k 8 24 0x1a46493a234518910c68b126a5048d2b25f40bf939564b5b3269ca98691627393a2727397d56c9d8a32de59c9993512a504b728e2646496615e2543e85b0d2184cf08ead21a4429792e2604d693d18633c9a9820992757503798d2dc4a87d36409e9472344c9592fa5987d39c6496a13955c5b8bf18a0bf2dcc111e43c598cf16a27a264648b51824285b22c282b493509d364c093b27a16c578c113d3025f4cf08d4e42e22c93512a744c494124c619520c397d0c26cd8512a30c548b70fa9c8c29b25c45a839c5b93a3645a89115e2a4de8c902548d39ca09672de55cc384e962324975a477)
(br 169
(k 8 25 0x13a1392d25989717655c9113e43c2493b28e24d59013e228955649d244dc93504e93e1247309a04e49f275a326abe81224fb4628ce7935574235ad30413eac84795913eae836afa11227c9d35a63405f4e7624ac9732d6274b3182ae85991a4896a13a4d4d68516542ba6d4ca98d2be59cd693527cd90c4ab65c46095215957444941264274be8910d20b45a8c135a22406569cb4832ad66144eb5271cd584e99628cababa1b4b11470c12baac9af31a04986f27c65962b494f2e22761a5412668e80e43789739c5185b17e2ec428b10ba2a4b9858a9e26a6c94123a678b499216a2b2324ce90f32aad84f9522542c51d22e0a91764f8c925c3648e8c933c7d)
(k 9 27 0x36451d5d1814f4b893926a564618674c095d2ae2ae605390fa4e8c927a03524eb42ae99530a2a4dca765aca79712821229e8b12241912fe65c9993aae8972e21b5590a09572a4369d51225bc9d98516f634acb6ab48274aead25d4bc9892d65c49a9392b2cc85746c93927461b4e011acdab2ae9a909a68cc79bd35a6045a4ac9752e253d1d27c5489721e32c27c548c5055d8b474de8bf2e65fcb39812be675a14ed69028ec5957574875c4e88690d08692d6aea7209110e32c349930424fab22ae11e27c871222253d274648342b49594ec9c9350d2619820b795f15e614d9a765acb8aba4cc275411924d4504439b93ca4d4d7a8e64c09abcaceb265cc5b89919211eb8ab259855cc09ad5ac4f8189574d09812dcafb9e654c29ad2f221c4285b9812c42cccc9929d82749f0b61a4b58d91323246187d23aac94f2e213b574c69752ae5c4e89594d55b1570fa57cb885d3566045f88b1523145b8b31925048e99e0b7ab65fc5aad20305573cb069f15a4348ad95d39a7a58115e589912f2058895152609171122cc9d4e4ba971199382324b891d2baac81852d46d5a49cb720498e70d260897275a331a0b134663cc68a93024ea9e09f304598c09571625c45799f3c65bcc2959574ba9b951c2d5350c3166634488af26a10e0cb21c37ad2224d298d16a4e41825a49c90eac8c932a166578cc9224ea7a09f152b4839186152449e935a25456d5d0a925cba85749f12aa38e1a9e2ae9a868d5d1629c8fa0e7314648a933d7d))))
(br 97
(k 8 29 0x5a4a51b4f49ad3324d4b88b54f4a781b57d7244b8b52c67e4ba95f33a2aead99927a528552b2234c0a722be9d8af01b539302509220a94f4be8b529e4d4ba8952e45b933141026aa797714656d5d27655ca09330aa4798d23a1bd6f0f223a398af3326c8294be859162ab9b105189755c9515727c9a9731bd1fcba8a908314a5d49c95e0a528c9a97a12a1f4548a114a17a60999365371920af27645c5eaba6d4cc91d0aa674c68aea6e1e4999aa12a4dc18c3793d14a6089b93e26c304b91aa2a4bb)
(br 103
(k 9 27 0xe4ad61975acbbae6674d995e9c85189b16620caf1ce32c4696f142674429751729cab259cb88b995757c10a2ea5e9571425bc4a9991aa2e53954c0d52445c85930aac9892be5f4369712ce9e95b0a997a2bcaca8219cb182a62e45718a57c8b1962bab18af2a40ceaf25a53923aa998d34a244c09591532be62d5d26a13926a734a797a634b915d3542cc3798d1572b24744f8ae91d13e18cc1981272634529932ae518564ab9065d8ac9669b807a9c94f2f4c69720aeac660c37a725cc238cb31a4745987b29e6a95e1414745505e94a1745d9592ba6cc5b9351222fc5782bd5d31a244d519c1372a658c911363555d664d902855d2345887510a0c95649f0ac922be8af08b2946c855c489c31b228c57aba4a8508af2a40a4bd05094a254548691ab19155c51aba2b2ce828d5915232c628451360c556434aba4680dc4586310a528e49362dcbd4e46bc6289b09b9832c654c4dab2ae9bd039ca9a725c48f5f42fa5d41ba725ea6a0369227f4149bd3021a4e4aba1d42a65dd3711e26c8d02926a5e9ad2d2328ac8d389f60428d390479465ccb188934e4e4249a55f53d02a53919627c16a7a09f4f4ba9632a653d1d2e4c1)
(br 100
(k 5 15 0x1f4ca8693120b44d8b913e2c45e8a516a56c42a7a0a527a4d4b895d0921fc9f21e17ab78731662bcc1)
(br 106
(k 8 25 0x16933a2f4c382b2afa7a1bc369662540adb12658af1666455d15b196ac98d1725a8912a615e5f93715b1a91a4c684092258c2bc5fb8a9d86a55d4e42a9571122545c89129e6344743eb720b532c5f8b317258c3913b144ca81962455d17a19c2a9952ee254eaa72d0ad213b5742a95b29e634b1b124dca38ae82cc6907ad995b32a1ce2ee2eeae95b3465bd470c66942cd372c6ce813a579532762e4b3255593640bba1eaeb662540b343c5f9cea985dc4aa72ab91d04aad26e4bba7613a0b3275591722d23c89117e9e9372ec03eaee57d332ce58d3d0f2724d28bf2a62d43499531a56cab9d11724dd71)
(br 108
(k 8 24 0x5056929e58d8d2ee264c09332b24ed6f2748e94708eab2cc93507d07d5dcc28c11661a55d0a09592e63049d3321e417987016c4b9872746095d136664a793b26ae18165692b225ca39391825749a9462d24e4bc9ad31ac993ea980b75753b28e634bc8c6abe4e87d17a60cbc93b37a1ccb99ab32651d4162c13ac595716e4cdb50a3abacc9352b209f5745e98313a1592bd7732656c13e0c567481062254369350935755917256cc6966505370505692749a9590912b23045a8bd35661cafaba28421e488a65ad5339c15e27cbfab214c5b9af2ae2d4c68a52821ce4755311e0ba58ca986510a5c96f15317258c9b8a51f4504a99870ee26cbd2ec05a4c5204479470ea598930fe2ec32810224cb99c736e57d592825995e13a27c9b22e1ece705b1065b8b905995e61c5c97a5bcbf)
(br 93
(k 7 28 0x609855f4b4ae67449d10223c5185a4d7a1e27c13e2e53932cc488f54c32d712c6027d7d2ba21ce7274268af0ca23cb78274cb2941ca7222c1e89516e608b5564054caf93e9c9962cc478b13044085d2fcc591d0ac93a54cab85a4be9d1172474d899954cae9631662bc1975f4b795318a4fab2658b74ec1361cc578b932d3504fab20c113e6e4428b55650f2d63462d4bb97357cd39632ba9e86755f2a6a085789d13e2fd37)
(k 9 28 0xccafa5045995e2dcae9532662faa795b00b14dd5d272c09591b415d2cc9991e13e21cb58e64884dcb49bd5749514a0be95e254cd9330923687a25c1b411eae9221d44383d0762949997e09b8e6488550765b8aeb5a67408ac082cd812b22dc99aba2944a91a0910b29b826eac92255c99aba2946856947409f2cc370468931142c98b3a22ee3492221c5293a0b31164782348f5744b83b0458b32ee20c9121e25c9d05648f67c7335a2955302cc9d5f4d697260827a5cb320b9afa9c95e19cc38b32ce2f4b89632be05cd3955c519672c6674c495b0d2be971274ac95d2ea16b28d4f10a4cc22e674cca72b78b4a820c9a7a55ca7a1e4781f07625c3f8870872f49309eab653ca39572d678c9a91e5281a32751723cbd16214ca3014f23ca568c9d9352ae574ac91d162184a370c03146d45c8f0ce1fc936cc2eeab93b27a51cbd8b15ccb1808317edc8da274a535257429458a3a5485196605649f22e9c9572ba53c9d87f12e2fca32e658c998a909f2cd6f15e2de53c9989b0fe2bc298e6025da327c9d07a154328a10f227a6b48d26a0541c86649d2944285c49f0725484eade5c98219f28e5bc4f94f2ae4d45297b1574f42ae9e9724cc87982634a0b4e0be9821e4a511a5744c8b104d8e723c272504a543c3e97a0a5304b794110e14c9993569c23c578a103225c3f857132154b302bd7d0f2274589874e42c6275774f4a08ee2c65482be56cb79672cd0f15218c9a8992e4b505f411e9c97a5295d28e8b9a923a17a5189b0a523a4b81464790e598b905f4a54e45c9472a40da2749a9592945897e3260a45c95d3c653c9a94708312e4d43c6149472b2314a7897294274b928c9f54ccb))))))))
(br 97
(k 0 0 0x0)
(br 108
(br 103
(k 8 29 0xb9b321b4638a11025ac9aac6615411727a83d54134c5785a4d08813d46996b57c4a96507aad258c7d0c59531a61f4738955054f182564b095b0ba6041a6a097a2da26c7aaae2ee634c489b1ea5e4c0aba3540b315612c953d43d4b50d25645f81a653c7d16a2acf52bcb08a90b913e2bc528bf2f43d46d04f99d1422dd049ea1a4ac8d52c22f4c10aa16b644ad9732beb187a8d316e2a44285d635390ae97326a1b4af9413d456416b55c519ea54c34935192564ce967574bc9613042e86097a2cd37)
(br 101
(k 9 35 0x5dc8786505a0f48b9bd16a2a5793226245dd85574b294115d5a413e9d93921ead858d792945b8890b99c3574c99652ee4cce088f06ed5d5e5472825983c65ecc4aba58d3b29e504b2aceb78182ae8a551c9c8b72ce664a098e6d4182b795f1991352f23242089b2be51c16aba4f851c9a9412723698e05298f5a4ab59d5315d3545c80ad9e35e4d0aba5a4af8a52aeb7a7606d27c63aa653c6a84c8b52a66ccb58930f6814d58c71aa9c8b9634d799d15b16654cd896702d4479852ee9d94f28eb784faa6354c898118eae85bca7aba31d650a9b12714d08590da354648b50cfa762d55d15353d691472a65a4638c91aa5959d2822e85a5412ca56cae863a8e4cca78b51920cc8b95a4b293e31c5594f28258ca3aa628e6aa3a14a70c2a66cd8d23cae95f0c495d5a53329e204b5981029aa657cd08b72d66cc578b504705b8ee47aba605390b32ce9a947047ad2674af9ab34a684c897b29e4d4a39632dea093a04ecb719258c4c9772d668c9994f28eb7893574a091d034c3c8512824e88105a2ec9f0fe2644d9770a51a663aa616729e6455d02dc4993a59d5d5a4ce9473547d)
(br 105
(br 95
(k 0 0 0x0)
(br 96
(k 8 22 0xc93d43d431d4730253c688ab2c2d086918a714051c5323cc527c498d11566444a8d504786848f5a4c0932b48d21cc2f8890e209cab27c688d502ba2891e4f8b31aa639cd3d427cb51b40f5266053722d4d29610c71565fc648e729e1ea9c9531aa314b0abad681a4ae85127c639a10f23445a83912a355bd33a09f21e23cb30de2721470de28ccc95326a4f9dd1aa08f12e24c5131d5d12a7a93a2ba5a427651c8f0821ac168ab584ce89d1392d2a98951aa31cbd062d47574d798f2be07323c2447aaca638692b65bc1ea478ab3725fcad8d535e45c5e8c55a499823c9f2d61ac6aaa653c0c513acc95d30a0d45a8850d21c441a8eaca3a15329e6b48b8d1474b9)
(br 194
(k 8 28 0xb2478990f26349d94126a39c419610e25649d2cc1ea06f18e1e4a09ea1145593a5992a2ec09d27cf51aa564d896a0a09ea5ac9a93a55cac94f1262ec5f0692a413b574af96526a59ab616b16e4eca39411526e4f526a594b095903a4483ba6241b84b0be6c55d2cc5a812aae9aa11e5b89f1261e4c726a2e809f18e3554729e5a49d9eaae96126a504ac8da6b40559532645785f1b4b085d2cc63ada1351a4bd03c8e79330e25649d13b28e6a96618e54c9989f2a45e94f47407516a43c5d1062a4b300ba479662a43a96e4e9171126b44a84188f2f4b9)
(k 9 25 0xae89d254b684e9720b72f46387739c5644198a04eb422ad8b2e639c5b9b32c22bc16d5a413a2eb1a6648e9ce5bc559675045a47a8d0aba9c82de7aaba9a816eb79eade93309c91e04a8f209523cc91a21149f3d463847ad6a98cc9b52c254c8eab211e2dc2397f30e0fa2746a9912827a87751cb31413324749d93305b97a664e72b208f5bc17a7cc8799930e2bce5a827381cec796b50464abe1c46a87ab7a31e57d591464ccb317c3d4638a917a24c0a08de5ad8b23c5584b18e354ac8aca6a4cc1ea4f8c717f2acb58bd1aaa39610558693624cd8f2d661d532cc6d0739352c2a393909529e4cca98b32b26746885997ab4b5e03eaba648649eaae96b2c2264488af31e2dc1e55915d51ca086ab5a4d411e488690fa5acbd2cc5481565a4bfaba28ca98d52cc3d5ad16a2f495016e2e8ab5a4369ea2a4de8b512a0d25aca79572a66f4bd34416d34a4ed692f49c9ad0fa274b902ac5bb42ae90f28253cd69b92ca5b49aace0b70da1f4ac93b5a4d6b5e44811ea0ad661c8780cfa82b596d2765649a96647876c8f2ac1f85993ea98930c793523c9700c923c3993527cb313a3545c96b0d631c49aa62bc4b9ea13b39cb5893192ab811e6bcbfb02739a52dea3b262de6bce19a72da5e4498b52be20cb29531723542de57cb30b75aca98931729c8187336c4ade09f16eb7af25fcb3aba2deb695735e9a8c0a8e53c1f45a8ab0b709231c168550d257c11ebfad62accc9532b25b4584cc89d17f574aca8e4d4b30479662ac23cbd3441641f9532143b85138a354488c70c65e8ab0de2dcbf9f921e6346f4ac93a24c43c892e451d1d39d5b))))
(br 95
(br 92
(k 4 13 0x478c112a6accc8852b661c5089d1761742a98d)
(br 77
(k 7 19 0xac94128e2f88909659844851cae93928211c9d95f2bcb30fe54c5598323c1992ba2290a558d511e1bc5d89d2cc3544f9372241d4428be1aa1bc2304dcb0afe264b32be60c6a95339e5644e8c63382759d0fc16cb7064c691565788512a2d46387f1ec1ec83)
(k 9 37 0x584e098908a31cf289caa666c6a8932455d2820bbaba53c91604ca9790910244b331c244930ce137245e52a65e55d5641566046d16a15e408b70b4255bd019614d78a9b260599734ed5d15d54c15e99a9e6bcbc9415a44dca9987332122b48b530ace81cf244c08ceae9416341266386702648111eac84c9b50268ce22922598304479224193a0d113a338a10e20f45d89517409d6445a89f30aac98715957c4ecc898730a64c318930ea2d4d795f5944dd792da0b31261dc32883664b996b2be594c397951ca79410cca76505694741021b43895e5e82ccab1aa1992c24ecaf9664e4a087f0812ac5095e53c2bc430b310624caf89f12a31c9a97927253cd39b52c2608f607b2bc5b83049135ed885792644839e254608ab05e339660fc378d88810ca418931121fc2d8bb0dc04e89909a3588f244328950af20c5d9820c15757917a0936748e84513a44882040ab251c07a578c70ba2543791e61cb31822dc3f826e4ed592825994734631819cb354c2d8488890b61bc308b516e27c5086a8ce1fc4a8f615e30436953072418960c10fe54c6d26a6041e812257cb326a505592d24e4a98891064e9610b329ec680b3665770da60caf96d33e344ff81b59930ac0969564a09a729e61d1d1540bb86f2cd3718e6f4f099912a4d41f8b710a166b48470f66bc9d9612daac82ee5ccbd8851a21bd9937aac96151c2cd4111205d8af4dc9dab25b42ccc988923aa39a728218c499425e4a78be0af30ece808f64c2197b584e18aca6e578bb10a5985ec9c9bd2cc498891563d8354d898118a6bc6d0d65e4b08ae93a6f4c10224358852f223d594dcb493b34e51ca0a3a3484ed992e60c987b31cc124c14713a6095d6049c9172f676cc693b26a5dcb330e54d5b)))
(br 93
(k 7 21 0x59ad24d55312e23a6ac3e9a1504b293727209b9395749d9415fc5fc7f14143c5dc7d35e1668e95f17a1774dcc689f332a095d3ae6bcbb9332764e4b312e0bd2ba598f62ac5c8599572d22ae9d84735426e4189b0fe27cc296e5782dab0a822acbb953266c382ac911aa19426e54d5926a4a8a517226e5a4ab8aca668e8bd304e7)
(br 91
(k 8 29 0x6b2bdaf39cad96718a1bc3b861c9f3863989dab2574bb80faae9c31cd472b604c51cad8560bc504c72e676cf19ab11ebf8bda1e0de6accc90f2827a96607321e78cb30a09667a8a61660564a0ae67395728e6ac735fc0e67389d3e62995b31e53ced9e326c2d8c697b2d21396755913e61c6089daba0cc878314c3956a7843cbfa724ed5b18726e53ccc8c114d831391590795cca505789f62c5091253c4b95b04fa3a53c47860c5f3622acb497a608879664182d6bd93a13e43cae88f2fe53ce715e26c31cd587f15e3e9db0e735e1fc199ab3e643cb38772b6398bd12e16c930bd9724dc03588a5c856c6b1f4488d128e1dc7aaf61ced59261825744799d2b66658301fdaf2e49bb86d1816627cbc97b156c78c726a332b687d5645e9392d2574878b696953d3315b2ae518c695b23a57563)
(br 81
(k 5 11 0x26a0de4dc26e5293e1ed53027c9d4e48e95356c47457b3a2aca51722cc4a9a112e59541)
(br 89
(br 195
(k 6 18 0x34e63c5f21e2bd079932d63382d6b6ac2a08b92660c0ad6afa8e54cfb870ca9abe4d4998ab21e1473556b1723b804326a33ab6e19a12825a49d85e96d64c276504a38ceb9afe0b9afea395b21e54cb5993266299af)
(br 87
(k 7 20 0x674efb4a6cc388c12fe2844a8d52721c33664089f1261bcf1933575370f64ecb6961564e705dcb998f30223d592f21bb6656d2be62cbf96b39c62cbf873aee5ad5d26a3ae64d612dea38584cc99d12a6340c1afed596b332b08c733a3d8b599d21e4781ccd5b8660d5f04eb32a39ce5bd41)
(k 9 26 0x18f3ee6dcae8ce2ba1f4dc97917a5b4b2aa677cb485acc98bd4dd3515d039aa6cf9836ccf39cd0f645c9a96b3024ea7217731660cacaa69d82745eaa65648e96d2caa0877ca9aee62c574b0ad678cfb94151c1f437ab61693eea9959282d782758d2f66644dcc1939276ac85dd375746f4ccab60ae8deb08b931678cbd99351c178665412723046a95d17b386a395b6ec35afe1c339c559af09e5cc9c86ace7504b393326e06ac532d65a4ad9db3261393223e93a12260b3e7380791f45c89339c52b3e378c92664798e19d37651c9d9ce54cad807317c9126e20c6a8b939c498c92a64ec137274a392262c6a93b2a6339820b08e62f85e0c139c6482ba9bad6ac98b13956c4cd47030260ad660c3c96531254ce71cca093b23c33a60ca99ce56c770c114a37870cc72a65051701ce54d5d2729991e03048f39d7776cdf83b9c71ecbf869c4f0bc39ca097b17ad785fce72828b9e337628237b56af8378c91026accc935282294558575bc2745a4479832ce0c988f39d995b4d88bd2de324d695d011eb49591425846a97339c9d4e553039dbd39e23c9d56cb28332b696117a575534d4047ad24e95f17a5fcbd9ce5b54126e8788e8490f62ac448850da2844a8574b086f19cac9691992663d80e6c1afe1f43789323c1f4c895963caf84795f13c08f5a4b9aa6564ad87b43c0e62948f0f624cb5073086564ad9724e8274b687d2e47915f2d209d08e23c7b27254c9b8511a12b6d39e315d2649115343c474b93049f0b4917272595532f65046653b12619931a5b4b2aa6c78c9a8e0a39aa2049989b2b6478de27251ca093b126af8398812a61f49f18f28254cb49910ccaa687887ab627c23aa395b2d24d49c95321e608a618151ca09ea4b8a389d28225c9c8cc8792ac7f)))
(k 9 28 0x23c4a94a27c1560f4398f60f6b08d512a11c9b9171692c22ac8e93726a1844a94a5798a05589312223c9f3144285f14a5b44b9532c213e4e8d512a60820442b323543189f0cc9370be224812bc6083d8fa1544a89d2e40ab20c4787d26e0408911ec4484a2741e84926e5c8950e22646a95e56ca99871825e823cb094a124ce8b90e22240d657862831a3594a4c96912a3387f2fe14c16d4cc9b9472762e4ae98247428e9995e5fc8f2ac31a55818a2ac52ab2609412b68e86095b574ce8478ba25493051c9a9825a4409562944985d27c429a201b47923c4f9873145a8d50a52f41fc9d03db061ac6888f12675c53cd590618c4a8972bc9b026a498e724c3e8330de16924c533862448f08f1369993a5b4a50930560fc379af2de1744f92e17c398990e204e91d36a4cc4a87d2e4298970ee3264d9260b493aa99572ca51cae95f3d44c8f60399361263d49d1536f415f24ce7604a56ac0a13d49f0664c539c5090f2d2584a512a14a3d44b8710ea14c5096108a2549d1721932da5ece72ca5a4a9a3a1472be4dca99b91b42689504d46d28eb694a4e44e93613929499304294409520de9ce499332ba564cc80d6739262844a84d3044c83d43691e08e3d4c11321f43f895294bb95e0c12ba2a56928e2bcb293726a64857c3f98d2dea98b4a82604b295b2725756305641c8c913226cb496124cc13542bcbd02a67a9af0e62f5930be4dd0f0a99471a2c98775bc24c99afe19343cad86f0fe5fd6315e1532fe504d791d15e51cf518a5bc7b2acc7)))))))))
(br 106
(br 96
(br 103
(k 7 20 0x4e4698b90f62ac5d98301a660cb9b1659cb8aba47459d5b36a2bc5755f5a462c5086d09534c4db16284bb8a330658d008693a2ae837abe2baada725f4f50bd1ea2545caa617a3d4b798b12aa782444a8ab3064748b1762bc2986855d3d44f4b93622dd37)
(k 9 23 0x17a13a154649b95a4d28a98da2e427ab59672c6594be9b92da644d194f2dc275710b893b73ca7aba2724b94717f0ab0af2cc698c50b330668ca995f5dd592b62c4245610bf88f2665ed6b5acd797b17b5dc5597d5642cd652c22c25ccdb8b13462ad5b2ee24c5896645c458bd2c234424caf57c08943cb304491e5589716a57c398b954c16e2e5cf34cb984315e1a457d612ee2c53d55c1ccc505f1a6234c58591122745a8ab17216d16a3688d3445e8689592dd4f02bd7f346ac8b130e5dcb095d2ae54ccf9bf2be9dad227a6b4d488d2ba2f427a57446ab257cb095e0891325e89d03a7742a9a533264430a5fcb3574f50b309a2345b83d4b31565e9420a799f22c2bcb35742698a07516a9e9729c9ce09d5a45e9570721b46481cc3791e5b89702d29e86d5fcd796121e0b49729e8d357c1c85ca6e54c9d966738d12ec12a9e89d1561b4a794729c4d85648b11e2540a8890f624c558126d1977564b493b2442ccbb0912760925f45a985024a7ab493b564b095e0a118a2ccbbab22d4ada193964c82b254daf1b4469d318a08d564328750aa45cde86293a224b08b116a2855d35a0478da2243285f11a2848b245391725f89b8b98b3284b280910e4f4165e909d1226459d2a658423cb595f1663aa82420aba594b095b3521349e9ad17a9c80cf8b3704e9ad6aeb422caad9d12c657ca99b93d4674e087923a75469ae2324d887a8732d65bccb98b2e207a92ad087a9d32f643c59024da13d4b691d13a804379913eaaf9dd07aaf6be8b50574390aa7aaca1ea2d44a879352b8a7a0b54f45583913a31448ab202be5955d7b43d05a2c4952a62bc4d84d34a154c90382694afb162ba598aeade56cdab427a8628b3564589b93ba5f5395a4c7))
(br 103
(k 7 21 0x1625e85b8ab14e634af8ae92a29dcf31a234568bd4e4be9ea1b4ac9a6284911660a11462acb18c51669c95e1a615e2c406858b34d6b2de5dd573122acad8adabe5cc3162856b54c18a23cd3156284e7245390aa6389c8d331a2448e8b90b31a62445595e5a8244bd1ea614aca9e057902244d5a722725a8691122e537)
(br 95
(k 5 7 0xce8925989100af5ac9d2cd3d5a42446d166ad96939e2bd39)
(br 72
(k 7 22 0x4e5692a66ac2727a81eacc9631e49726e51c4c98e2d40e74e50f33e5fcb79372764f4a3b2633258d392ae744d39532da5f4b08992b25bcaf88f16a4dca398ead9871ab33253c890ad8f56942a817a254f55a49d31a1b425c02dd6b684be93ab489715628c8914e5655d16a51cd3)
(k 9 28 0x2e4972ee11cc99572e6272658564e705fcb9a7a7395d31670d5f0da6e46486f2ccb19370f505791d3aa664b895f2a6324f518a45c658a75a4023da305222cf55a4891325e94704e9ea05f5693d4892f4b08c91623155d09d11e14f39c97043c893d4bd28ead843cc995d33e625a123a5f45a47391e19cb295d2e62f465a7aaf8af19227257cd598f33e584c9ab207aa7a564ce93ab58b4ace5bc18f39d0f2be574c898734e56cb98bd2de32cb5aa64ec27257c5e8392e212cb696539c578c91392a6ac873a7624831e47ad2574cf95f2de59c5e8b48b5aba654cc8b923a9e8b4ae23245b96d0b4b1e57cce96d356574cfab29987aa8e59809d98f2d634b7a474e75a41eac49126644c9d13425c41122c56953cad94707055d73cd18ad564b08da69809d54cad9662f45c8c92760b25b8af12e69946053ad225cac9a61691666982ba59b926ccb58c515616b43d530c555ce74e40878b75a4cc9126998d1621a44c83789312e184d79632ae32c5ba720b72757702be7a8815a44c9992b25848e96626c1af2fe598ad12a878fa15f3065ecd99772cc43d8730a594b595d15655d3939d3d0e716e264588931925bd3b26e5d82485593256c588598f23d417d23c4e8fa34c2cc3e9cf07934c9b9575fcaf86287d1a62080a6ac93d2be2acb32ee3981f4af89d23c9b15e0792be2bcb327a1a12cc9d2ae6245e86109d2ca1f44d8b705657c579422ca4b9ea9c8574cca7a0511661b4f523a694628f20cb0e25ecb31640fa5749d0a62ac168b131a6545e816623d6b684b28933727a9634e468ad2324c71592e26c41662be3c8390b255d3d5a415e2acb34e45a55b0b32be0bc4989915331e5cc6f0792bcab94729e02cc7d274c485523c4c89329e51d5b16206f132599722b4d313925c2cc5c89b2ae5d85c5332ae56ca786397730e15f2ccbb89713a2c47d1592bc208ac95a2853909cb52c68b943cb5)))))
(br 104
(br 84
(k 5 18 0x1472ae2e4de99d604c69892a653c9993b1123249a88e953302ae96913e16e27c8d)
(br 105
(k 8 24 0xa9b12073a8e54c9e96653c9a93256402f4f5684891669d93d29e234348791535656906843695b2659921e57ce494f604e72e24cc9a810a4c8ab13e3d5994f4ce8478ab26632c488c72b4161172a394f1eac0b5213d31c5686911a166234b92da1756bcfb94f26a314b69e5276685612a6ac88917a0f551cb89652664d49d95329e2fcaf99137a564b7aba023d3354ce72d62f45b96f06d31cb08b0a7a16d2baa996f53c16e2ad3d2a653cde972b49820e72e4ac8591122f46481533d45586f224de959192ce81ea55aa64ecacada4f40ab39c64b1628c578cb2de5c89e98eb482d6738ab5a58d15f604112564a785a3255d0f51926349d9592d259cb78c529e4f4c0ab60288bd3d4c08af2de2c463ad256ca391d0a996656d591b404795a4f4adb02738a98c71535b4468b92deb495d23a2444746755327a57559304b5)
(k 9 30 0x132b0855ca3ae21a93ca48a1d1961fcab95b264c89bd5749a807f1a41c91e195370b9aa6b684dc8f4744493533a1331665ccbfa6e54c32aba0b318a56ac2ac85748d1ea294ad8ad37a5c4b693d02b44c88e94a2144691e2ac2c9e526a595591574f4266478731565cd5d048ab24f4498ab2665ec249662f53705534a5d44295d09127a43c3295718aacac269c1592657767455ccf9332ba43d8b0559220744986517a23c3f9a705baba9b94f1774cc87b52c0837a4cc0e95e0dc3f95a32c13362d572b2594ad8cb4f415a2948f474294350b20af2b24ccaf937126c09665c82b2b695d66415914a99ada1a4ae96536a2f4248acae2a9899aae15d54d4f1594f415d38a9d89322e5ada137254ca7ac215b26655c15f1cc57b421a4b8b161d5685614f4a99c129e5cad26098931a3225cc0482d07a674a99bd575590ea166b09c90af9325989f3045f86b15e204ad8ab1365c51d26a1749e8564c12547a84f95a15a4d5b9051c36a3a4c8ac85537a62d3d26a2b4a994a034259932a39532b66f46588f5748e9356a4304cf03a8a5062184168bf0f269cb289f1969e9530ca25456972634a0989011e154e18ab56459316024148cc8ea584a99b908a60ad26382b4b918a19cae8c0941023a9b94738654c9e96d31cb3564ae8f232e2e4890594ad27a0d45995f2b6164d4b024744f4678c509e96b24cbb96530622c678c98ad2665986951d3145fa6e6a4ce96d0ad54d5911208f1668eb221d15dd5d30453c2da169b50922f4f497154c9e84697205796656c658b714a164564c58b709a774b28b33053d2ea13d2cc52859504c75a4b5)))
(br 100
(k 8 24 0x225690b55bcbeaba474569821242a8be8c25b41895756f214539b90c105995d5a408f14e4758b17ab485f304c72b608f09555cad8ab2d4129b9196bea7a27a5c85a4c114e6e55302d57d32a5b4d28690aa2bc2faa9aba0c8aa660aae25c5cad2998304538b95a54f0254c716a1d49986937a6086151c17d4f44d37a2ac3e94f17209d9662bc6394f27ab486857d09d8de68c4286518e15f6853d5a4c157416a19569704d68f24d417d27aae9630c755c0fa4788519643d532b6304328ae8b518e5e85a8850caa7ad20f4e68ad2a415d10a5c4c784b2ca475690aa6083d2f25ac5c8b4aa603051d54d694cc9a9890ba2b59906384b9526642e8b95a42f45685c9572faad99110a68431d932da16c99a8e33d75)
(br 103
(br 84
(k 0 0 0x0)
(br 160
(k 6 15 0x112b48bd32631cc28b59725e42ea5c8698c72f22e55326e594a793539c6397a2bcc197316a14c558911566e43793510a6f4f534c6b48d0738b71025e8ab26ecea7209534d992b263415a6743d8b50fa9c9990b232cc5)
(br 155
(k 6 15 0x39e4e4c59062727a89122d530f6ab82b0419422e4ba93908e2fcbb34635ec9983089172d88ab014c52aa6458af0f62fcb5023c55a721224e4b50b2628b923a2a65688515e06d22cce8872be2e4c127a2f4c7)
(k 9 25 0xd323cad304b939cae98d17a28cb185e95b35a15cc68ad0d215f2f4418290d22144f8ad304538569122345980695e4952b4cc9890ba2f49a97216a55855cb915631c13e25cad02f4911125689f10e4785e86331a5ccaf97d16a3146088d2e4559a60488871ea4785e8c116a21c5897322e2bcb91566986d1025dd9302e4833058309a96b2be6985acd32d4b339d3902b4c71729c95d2f25b4658ab2c22fa134af8951161b44d4c7156474c156463459816a6f4f684936a475e93821b4489d531a215693327455726a06bc952e41724a98212c099b505a2bd6957c1e95a4c9963372634ea9c13026b58b33256c55a7202c98e29cc103716a1f4bd0522249aaba031ae66ccd19832bc062c952e4559ea5a96115a6999902844197610cb90af8da25c128b92ee56c8f18e1ea08f2545693517617c8b8831124e4b91566998273a7a00da4797a2e53931c4182f5390aa2e4bb0ce32c0569f32ae169244f523cbd31a2345589a85d0910d25e97d2e5390244368852be478650e22fcbd3d25e55d2e226a589a6664ac823c23cd31569c8698530aa164b513943c6598a191159574d797d1626c45e9ce11a2145a8bb6d44b8b12ba18c698cb1ea21ce715a0da574628d313e675171352d21353d4d312e294af97a25418a2f4e715a28439cab12a29c3d8a331c4d80695e4d79ce254ad2e53923a60aa62ea0bab82314be9af12e47a7262c4888912e5a425cb931a47917316254ae81225e8b911a2b5390fa7a86d1626985748f013e9c88934cc58b923c658bf0f67396a0f51893029a86d2b2698832ca284659560c12ba32cd39a91727385cb021fcb798d68c1727a8c52bc3169c86d31a5c4b4ac62fa584d58b960c1822b45e9354e4a30ae0ae9ce608ca2054f))))
(br 95
(k 9 29 0x4cc9d22c5984f38611cbd88d2ba16609f2448b0d65ec5cca7a669c87b06924c22c3b05f4911263483911a2c4da834ac25c4ccad206d2cd7915927651c49a3a08f114498a11060ec0e9322545a4d084788a0c44a892126558a50459792cabe845a72092b09370de91e5ecb312a5783586515660ab218a2acb5ab260a660913155326a5049e85f0ea1264386d1324d49e8751566084c88f2cc2e8712742cc852f262427a60ad20c21ec388a12fa2ac059872488991b41594ccadaba5f49d3049ea720931562641484ca7a10c9a9825a417b2fe5f55d27aaca725044e95e2722744c86107e4d84982649d04e93d33a2840c9e1132499829c94a10e27c0244b32f223c393045090e2944099b15e021d590e452982205330929c9891325682d2459224f4559bd09214727a6093227a578a52c4c704dcb097126aac95312a184338af14a13e5584889d15a6398a5d89c8952e20952449e82ba3586d11e60821cc113a59808730439565330929c98e5e409331cae9828e989024440ab256ca098e70d6902b2409662489b9473861d4b497d3045895e2662043049530a1b45793208711a1d458899304ad87f02616d64c930b6a9813a9c9471b41894a0ba54c308a10da4d84597618cb5056d8123c4cd3d02e1ecd696d23a0744a9792e44482949f10624c5584f0fe2e40af8f6479790b951cae9534cc06d0e4238850aa4780ea4793a474bc972674439266399609993a2bca52b608cbd)
(br 101
(br 87
(k 1 0 0xb3)
(br 105
(k 9 34 0xb710e4e8a31262ac1124795f21e27c1332ccb91ea18416847274bd04d49d3d4b08c72640613d48e981274b09795741ead984722e474308da16e13a2ac478ab85b2dc0b90f03e92e24c8788f31c9a9cd2f4599521e407d166ad9850da5e95a0b313a9c9620479322ec8e87d15a24ce715645c538b72de0d79ea44a9e15b2826d4f534e878599722c4b5047aba09c258933d45e93d2fa2242488d27c5a8ad16204493e7a8932ac17a51cf52740f527c9a96f1562ec5188d16a47b3a74cb09af05593e23c97055d351264f4af91e878a997d15a274a701b44e89923c558890ea2144b93e29c259af2a421c2f8750518a917a7a9472b22648f14e2b4c722e0f507225c8f2be33e5a416ade09a93e7a9562c4b084d49f29c8b87398e5648796618e0ab23c5693b14e4996b26ab3823c2f89316245ca79ce2a45596f14e39809f5a5533d49e947162264b09590e71cc5587a9af53d1d02748e93b23c1f84f27a4e451d8f26a2ac27a47a1e2be31887a2e5e45694f39cb93042ccad82e4b88692664d4398871565991e2f45890f29e45c4f820c3387911a1a49a91e43ca789f09a2b4c10498bb096154568b111a6643491712e53c7908f29e27cc11b4c5)
(k 9 22 0x14127253c274bd15656c1669e93b2f210f56cab2d653ca384d4328ab5f4870c51564d42664fa9e51d532c205f46d24c1988313247837006d24c41a2e478875f49d10f2acb094a04193a4f9ad0b34f4569720418c219c3a98a2847a8ad95f28e0d21645a8c513a5c8872cc971592ba2a6644acad628ec99612761612a65997d276af94f1cc3f804e9ea5b4309790da25ad24e57d15613e53c8788f0e62d53528e106529a7052a725749923a08f2ae4f4d793529e4394714ab097a608d585b2ae5d4ed8f5010d6b56cab8f50499b364d530b62ba39a721322e4e99772ae9e8274b6aa651caca822f42f66099f2ae5dccd95b4cd3373c3c9c70266342d95b2f614da32e60932ba73cc12e256c2d98d54c575472821336bce388f34656ca096134e54d7513d28251dab57c0164c12e59f1361f44b97b24c0a991ecf982398bd0c15ccdf84b8b14cc10dbb10e3f86657518227468c59860abe5742985b356584bba7a5ac5e8304d5abe9987326a0a54f45989933a5b4568ab5642cd4143c2aeac96527a4d4a094717b57c57ccb99326a6fc119472ae99865c9995f0be21cc138e298182275930b6cf93354c9f31c2cc31cbd04e9665c8a095726a4eca99773142e407b0becf97213a5288727c3f9350af9770b25c8f50da2f43f96b2ae879820be9ea87969276564629532d4bb)))
(br 122
(br 88
(k 5 10 0x54cab8bd3045b95b28213d3045288126a1c4791420de5c8ad)
(br 96
(k 9 29 0x14726a28434257c5eab623cda847aae54c2ba288bd74454db94e426a9c854d3926a5f4b69376e4e895a2542497102be4792655cad815f4cc952e21c96670c148491562f53d2f21449cad20b32be70c399332729e9472f24d4ab95315a5c8ab9991566e4a986e4ccb7a5695f0aa16f55c5986f157275059bf15675423c59a764cc4993d2a630eafaba02dc8f62d6b13e4cd570499af1cec5abed089e9720f4abe5e9872c62a57d33233ab78ab059a7a5cc4999956c5f42c8791726641c8ab23c5995b2be11e498a72fad08112478ab0f2164f28930a2275a12153b0be93ea981268e95d2d6e796d17a0e291ea9b465f4690c790f17a67d5316e4e5b95a46e42be5acb30ad35a2f44395d0c791e5bd6b54d392aeba86bc87aea11e11e1ac5eafa0ab17a99b1e12c4aad266cd08488293a62a45c9af57c5b96b2caa78126478a72b6d09b92a631c6855f08f65cbeace033aded0a6a05f48f152b48992de27a5c8ad55c11eb28a715a27c4e9e333a4d5392be2ac1665ad3d2de57c8e95715aad89c8d0ad2574b296753c2ca2e54f6e5810ae8bd23cad8574693d26e4cc89954c2baa994e17a5755f18f5d4b59651534d4569810950ae9bd34a4a8b51522ac348b32f4da8a703788518ea99352c657cab96b33256a721565caf219956c1ce43c539670d627c378290ceb4abe2baab85ca9e5e4ba9535c41816e4289a12e21a4448992da11e5c8d7a3a53cb79a9122b289d0a92e25accf95b4f40afafa5bcd08b3132479530ca2ac53af25fcb882cc9f56ca78895754734c1bc23cdd95716f132b5aa65c417d23c9f15654c498bd4ec0bd2da5f55723c5591d2e25b86649caae5e4b19534d41712d6478a71665f49a9992745c8ab4f4bb)
(k 9 29 0x2eaa396914a4f4a09371e45b816b54cb31362dcbf95f5d4a08a12ae4f42ccaf4e45d49e93304ccab93a9e847aa65b56916e2ea6b5392e415e51c5589d11e598973122e4ad02044e8591425296915e9c8b916b56cbd010f56d3d2dca993329e2242ccad87536a63c3b9532fa31c5ac54887ae26f4a087529e5b893274b6ad214f2b657c2d6a98a315e63ce995f2cd8d15b2be9ea7202e2b4912479810921b8448d20a42ba2745d05591e254b72445a46102e4b75a4c72f26e40b8a7a53c8f5a4999932d64ec259470d2548112b491e338478e20be27c479461a32749926a1722a4bc95356c18b2bee592217da135254cd897f2fa4ccde9855742b69cb0210f4e57528e5c4a09790ae8ba2dd6915e6e4b32f409d5a44b93523c13556c91264389b9049ad25497918e36812e9c98d26a548ab10a244b384713a5f4b896d2822ccad0575475e4c09692ce5bc13e43c5918e21c4684e94118e2ac1472ac8f15adc8f20bb39c5389d2e423c4a8ab10a64c0792fe37939614ad93e2bc87932132518a916b28e43cdc97a598b70478ab15a7383794e51c54823c9e94f5f4b789515e5b8024c731222ac592dc578472a6b491e5e90f13215e58cab88714e43d9313d28e2de5d4419a70e65b94f56c892d4d3)))
(br 105
(br 98
(k 8 25 0x2b20af91e4895915eae85848f19c3884921e199564a99793825c4b595f2ca1341a4598ab13ebe9ad2da0d7b32a3a3a6f44a848853c914e4bc95923aae9822b4122a39821f4188870ab332244b90d255c4c860a76694a098d09d15a1f4a09653aa704de96b31a9c8bd12a4784a8d6043a725b4c584898b2da6097154cab9812fe5cd0f1592c257b262ba4d4bc93915654c588388532da2b48e98e13a5c8950c728e17d23d3b09e54c5889cabe27c348304c095d23c9121e59ab617a13c2723048f31c4f8488ee15f2a656c9c91e27c3b9870de274b306091ec98af2664b815b11a6342a95d15e5a8911e48f09a8d22da254468ad2baac8493044b9411b423c4f95f03043687911a0e46f37225c558b517d3266055917a47a762bc1562e4c117aa784ba820be96130e6f4c15745c8714e569)
(k 9 22 0x5a45795f4ec999225049e9473720b097f23c3988710a1ac5d9221224e9333029c97903429c98b3126bd613265d42288524454d0f15e4cc990b5ad2264264c72c25e95d3ca1b43a8558b71324287309d31c2b6575392b29a847a6606d564ae9812d62dc5ea8e23443c2585304e4d4a38d61e4910be91e43cac86f12e26417f4d49991e27c3397d2ac6382ad0f0de358bb21cc105d1120ad95d2248f13e9a9b915e12ca397902149154c9901bc6b21c2589d09a2249a89c9692b22b29a9226096a05e8ce14d352d6264a386f16e27263827c879824e8488fa588478971320c53d2be4d4b59472a65982ca725f4ba9c10478ea4e4ac851132194ea88508f2fe3324c98b2fa54caf9664e82745a8ab2c29e9754740e1ab651d7f23caf93318c10f564a99668b89a9695e4a785995f15e0be2cc1583f13a57c5796b30a9c9790488af2cc4b98509727463842a6a4785998518e1a44493d2641c9472f4c69720910e6b484916a23cbc899057cad98f4742fa9eab2224a99331222dd690ac90e4c97930411e57c879c36bc4f4b2b16244b086945aa7a4693317d53ca99790478ba5e9726349502448f2be27c1f8ab2a643d5b26631c5797d30a0d62f45d86513a31c288b10962344986f3162e44f982634ad))
(br 96
(br 93
(k 5 15 0x5995d12a5fc9ca6e244b495e2e44e95315343c54c9f09f21e298ab)
(br 99
(k 9 26 0x2b2999a127a45ca39712ca584b48bd1320962645282b06611c298c511e25456814a9b9a7284bab0a78c23da32b65a55f15f2d68799f06f010f1ac39564ad2ba9c96911e1d45c81c95b2be6ad3d006f11ec08e62e5472668e823a1c84d51c9b86d3225e49c86f1d49913a2725c49a97928e5884749e8de43c9996e5980d7a72be8bd33a2544c87330a284b695d2d25c48f10e06d0ea288872cd9f056d9f4e4d796926615923cb343c294d496d166af8b954c1a33149b9db09d4e4ae93d5fc3469c9472fe0ac9e9a92a64cd5f13943c0d798a27abe3982fe9ca1e4383691d08a0a4af0da5093927a0341e9a909a1c4cc8ac93a27c5b8b110a17d18a369352ea274d69852c2474b694a0b51e41495e4798b01e42c97d27214cc516d2ea6b4a510a36af218a134ba89d15e4c8ae82d0aa604b68a5332124b891d5a410e2bd5935256cb48a52540d64f97b0ea2d4b493914a08ad0835e47a6674c2997309d2849ca7a07408508a27d59316479651335a44a81d1423151d2f25c843caf93311e9e8ac969474a98ac86f2ca05c9c8d797f4f42191d21c5ac5b96d23a4d49994705e488bf8d7a6e2e4b49390750de74d3d2bcb324c0af565332fe14cb089321e5a4ad887aa621e5fcad1320aca72ad9532ccab)
(k 8 28 0x8f2c213c2c94a27c399731265fc20c1595f43c8b133a2488d23a0f2ae8aea729b9773165a4558588ad23caf099a9e63c8789f05a0ec22c9914a13e2c82bc832ac1165fc7314a5c45593a5b82b29b9220992b24e42788b5844e8670d20b42188a2c49a8ad0da4891e04787311a5fc34969276094d6ac22b256d352441b4b112e4f870cd39b12f608f57539244998b52e24d43685e2d2378ab04dd592d22641b53b23c12c9f15625c4590e04691e274d4aa65fc4c86f16e5c50f02b4be91d2ba57cb997538e4e434a6e5b4b0ab211ea395e5985a96903987b1065993a474b90a996b4e49d86f1392765591d14a55ca7855cc58ab23caf1728b80b316e9b9535dd592b615ebc855caeb42564a99331265c4a78b15a495)))
(k 8 29 0xa7afa5844a9995a4558ad2ee26c598302369592ae4cc3089f08f21ebf89d15e0b1126ad95f15615b665612ca5e4b49816341265cd931562ccb28972c210f664ba97354caf9695f42bc4fab20fc8788f0ba5ec3897d0a555c8b9412d254c4b95f1322849d6745d40fa218ad9222acafaa614a4e8af0af9169997a9c84e4e69bd26a2648e93a0e65e9ab15a5c98e30608123a1644aab24cc675352da5049c98b31a2b25049caa657c141272ba9732ca6f4b8aa687966087aa651cd39375d4c3ab62da6748e97d2b655c5b9772726f42cad22722bcba9692f4b50478864cc4a8ab2e62dc3d84e49a97154cab81ec33262cbc8a24e44591e5993337e2dc1ab67c4e9994dca3afe11e8795713e11e43ccc859a8e55c9b89f2a6ad8a99572b625cccad26394f03429b9472fa5a5592ccab84e569166878a10d25798aae83e8950f65a40cfae66cc7b2cc4f854d770a094ab4a1e629760e642889)))))))))))))))))))

set_option maxHeartbeats 0 in
theorem cube7 : ClosedState 279 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 149)) (Nat.shiftLeft 1 148)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 146)) (Nat.shiftLeft 1 133), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 134)) (Nat.shiftLeft 1 144)) (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 131)) (Nat.shiftLeft 1 132)) (Nat.shiftLeft 1 145)) :=
(k 0 0 0x0)

set_option maxHeartbeats 0 in
theorem cube8 : ClosedState 279 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 149)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 131)) (Nat.shiftLeft 1 132)) (Nat.shiftLeft 1 145), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 134)) (Nat.shiftLeft 1 144)) (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 148)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 146)) (Nat.shiftLeft 1 133)) :=
(k 0 0 0x0)

set_option maxHeartbeats 0 in
theorem cube9 : ClosedState 279 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 149)) (Nat.shiftLeft 1 148)) (Nat.shiftLeft 1 131)) (Nat.shiftLeft 1 132)) (Nat.shiftLeft 1 145), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 134)) (Nat.shiftLeft 1 144)) (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 146)) (Nat.shiftLeft 1 133)) :=
(br 180
(br 126
(br 112
(k 8 22 0xbd51ccc95b35428e6a9ad6d4408ad06aac2c99810bd0ee29c6d88169450c56aa6648b51ee31c618bf08533456861112354c786933a56cd28756546582c4bd0f22d4fe9ad32aa0836d3b2c22cc15630a8231cc4819a624f08c96746d87551c5990f2e654cc58c4875504658a16540c69e16743895ea095704a95ea384a8f74ec6584a99d10a62ca997921e4ec5796709231c1a97a6aaba38a2843996732a664c193b35a5057d06590a354618af2ba5ec7b8b716a57ca98bf18e5bd85)
(br 109
(k 9 21 0x30c43c4796710e30c63d876145fd6517e5d99321e176c78cb07aace33e5fd9334ab682ecbd634ad93b05d90f31eb19c534a20459d7532abe85f95b594b78c599d0c997aba95b2fa4ed6150443cc38b7ae6594c58b99951962044f8a159c61cc59612e664d3b5742ca8797d0bb574d69671ea6c4658a72c262cb1abe0bf34a354b699f31a2de4ed5d504afa622be5f433ac88f75955716f0989675bc63b266ecd88cb2c21aa6d4caaae5742624d9671fc3dc9f30e2baaf90f18f5d4b2aa60c55b44d8bf092654218a12f264c9d82f4f52f2be90899940a5f4ca9792e2ba831eb69812f43c8ca9423d4cb9b105e942504388a71561e4e09710f517a629610ce942b395b5f43266ad9f2aeba9a61620c991e4d85f2f45b9c7192304ca93b0bd5742f4a112a0a6ba9ee0bab1e56c4296d2ba604da9a523cbf9c714e5cc9d89f28d470ceade604ab84d9c7186a986f2ca2ae4f8e19812caaf9dd0698f7422669b934a16c3b99336e5ccb2aea4ed43)
(k 9 33 0x3344a99930a57cad8bd2a64c4a09630348531565c48f0fe087224d59a331e714c99372f25b4ad85d2ae5dd47282be850b1a324c2965054ca112e5946a8c3334579410871857515a11e47c378af28cbd050c989372a66a95728247c508ad16a08711e1fc22963156668b39872ae63cad93728262c972f575254d302de69aa6594ba89513ea18b7a825980952be5e8c3116a39870ae2ccb29bb34cb18baa6e28c2de69a825b854cd36449d80ba97a6999a2544596750cb18b72b65f49d98532228c9b97660c588a191f047a8e47c378a3ade4dca082fab7a8e4b8a19765e9850a397a558a396e4c417e17c278610d21cc3b8f51a624cd59730d32c2b7a8e05dd472c25bcc4b4a3259d3165e4b3973262ae86755d634b183483d18227c4a99355c19f224608790face9793169b85bcd32ba43c63aa6037ade24cd313e2bd4301a6ce86f36e74cb09732f259dad332a396318f54ca19575d4b28aea76012aa09123059d2625bcb38c7574ba85b48f58cb297916f30e59ccfa865d84c553176c29aa7b85bd411aa57c6695727627ccb)))
(br 127
(k 0 0 0x0)
(br 178
(k 7 21 0x18a57c6a97955cbd8f723e04b97b5d4459f70e28f8d51e61aa33ad699a635953622c4c09892ee30c6d9830e2b78ceabea182be47d873666f4bb2ae2d4519a556c0f761d7b18a624ab95f57457c3dcc19ad2be36c2b98d3621c4c4a866145ecafaba5d4bea621a656c0f71a65dcb9aea2346aac60699bd16627ce7aee7ba865bcf55040d319a634d513162457d753d553)
(br 182
(k 9 32 0x709a62744b8af55cad983156304382cf97f336bd89309b33e0bf68ccd8af55c5b8d32ce7b8db0674d32fc668694bcb3a304ee9532ce71cdd9ee60c6d97a2b2334f10f722632a684c198967dab0e197a5ec55824d9f3445986f13e069b7ecf9863cc6d9170df8bd7b5089e710a25cd58793b6604c99ff1e627c6d8d155c2ae5ccc59c32f6ac9890bd3c4ff8933068f83446db3eb7816f2bc1122dd9d335ad0c20da67c2f9e26783112e06756f19a644ba8f23c44984515a6a9860cd17214c58b5a7983c4d555c6b4c0b66234168af0ee814488c93826f4f698134ace97506d2de5d5891751aabb8788bdb027b4d2baa1df2ee6256f1e2ab81e4cb99af49a60ab0c230cd50bd8691225bcbeb3a50c3dc789db30256859d9f2ae5ec56aea6983d2f43c4d29432ce5ec588b516e3dc668f31592ce624b78c495e699a233a0b31e4588b91a22f41757d3dc33acd8c317a6ac489431722acba98916e59cd336d4705d4a18932fa2b59f34c6a8773066248b8792262c44f81a62c47950cbe89d32e6acdb0bd33c346ce870cdb3fe664d58d13162b543306b797f02b4b3a866ccd35643345aa010ba97a29cd33322c43f8cb94336c6797d376ab8cb57c3543aa63d9d1e27dc8f8ad55cba9bb31218634d7b1e6ad81fca18db3167b83f8368d52ce57d433760f13dc6d981624ba815a24cf71b6335df2f4689a666433c6696737e2dc619436cc5582ad6f64c3beab94656d532c67a9850708711965f8db0658f344c649bb1b63dc30a7b8f13ce5e8ba33a59c878d30ce95e7b8db1e41b4175326d68da174649a63ccc382ea624d317625c7b85c8bb2744487843690a649a5162d69b60b26a9e903c4c99631462b4d3059d6325cdb1761b57530e1561845d987354bd33a30ead8559132ce5d4d98b7ab65fcc3b0a7a8815041eea996717e334d699d1b63cd31)
(br 106
(br 194
(k 6 17 0x7956cc58b31926949b96b2fece834a4ab3660cbd1373162cd73504af833a5eb7e654c6ab230e56cde99d28259cc6aea4c41875ecac93734a624af1b625c5d8b721e57d3b)
(k 9 32 0xd2ade33c7b89333ec58c707dcda956c9ae6654bf9c218337e43cc385f2d62dd7b01d96e154e689562417719e274c39567b88b3842f260cf726c598c50674b59595ecaf116624c34ec6595b03ddc1336584b399319e5653b2fe6541c117537166254ed86f625570b396b2fe61c6389d35664c2d8b326ece8b3a265bcc18b78b35cc9d85dc708c9674b39891a67ba82173384b798919655d5302ce6996f5dcca85d2b26659d2fe5e4b098930644c0e116e5dcd299b5fcca88f2c2624899671a65e468b3a7b833e57b3a60cbc92633e0d69796757b16e624b09832ce7b95b4ec19d5fcbc9613aa64cca9c26255751c19d5ed3b2a634d3100e0ace578f22545f8f726e5fd9d5040c72dea088534a334e15cc12ac48cf3b65e5572622fe5dc314bcaae56c599bb1772fe4ddab306a38578689c23144ba760cface9d977136e09ff2de254988910ee2159d41656c2a8c10de56408d674cf30eb98d32d65fc63af679826ed28cd32a2b4bc95b1964c59d2a651c5dd572e643c9d97f13b21e5dcd596f2fe54ca38d317f55cb3983196c481765682ed9f26c598c508a3cc67833caf7fcb5a760af4ed472b631d7b3c41594dd9d2f25dcc59672620cd43c5d8c5ab259c3c89516e25c5fa7632ca9abe062a76c48c716e694276d297a214659732be6d8714ea9b933a66c9887b99d162a08644cf2bea982ac4a224bd37a07e57b3347899751c36677c33aea98f59cbca8e698bb0cb99d51d5f2c617934d5330ed69993d433a10f62cb388b2ae584c48b32f2694489c225c5d8db1772ce61cb71e219d2f2789671b6afa76069957674798f74dcb39b55647a9630af8f757553017ecfad644c2e8cb1b6ce9532de2c29d9735058d14733a5cc6d9ed37a6348b9672ae19acc98706ad876b4d09b9306624c69e52ee564d986d33212eab9a557d43))
(k 9 27 0x51ca9941314c495f19e5e5ad34a5acc49c51160cd33d5333e57cad9592ae4dca18c303348f2be3c4ac9a50aa754c90d21bc5791f254085254c96640d99776859d2625e4a999138a1e22e571154fe8282ea8aa0e8334392a650436b5a0dade83c4a09420aa348b91221e2244648b90da43843976628316e699d504de8cd694bd34c658324d291e2bc679e619f50c19766d4734cbf9b317657cc395b0989c533557047d43335532c60d363cc19a113651ca191f2a6a098936c19f59c5b9a52fe56d6333a1ee0cd674ba95f2f255cd599315668cb88bdab6699171e66240d2504d334a1d43c87d13a3dcc487136d47015a6696765ce096f34cbc85e9b65fc34c6d9ee2c43665e971326b19893325acafa6218958cab82b6c4ac655cdb0a3af636c5b9a53dc2ae788c31722dc4e9961571ee5ed9d334798ad4ec19d51cb1b5a6fcc48ad8cd0ba5045c9752f42359919d1e5375f417657cb88f12f45889f16a0ab2f4d699a2bcca8cea6e4c465862c50a6e5e498afac6833cc50e259c57c7b9672f665c578d316a2acbca8e62c28e2bc1d9831763ccc52be34d5b14709d1c4bb8b11866d451ab218a62d3734409d2ec7ba762ea6987b37e66c6598937a1b4a098d26213734caf8db54d85))))))
(br 163
(br 118
(k 8 28 0xae99a3f8b697e714b785fb124c4c89712ea3d46a80d49817156d67d9b0a362479961166644069314a366cbcada744b09732e25ecaf9b31e62ccf7aea0b69895d49b54c5284d8b33549d82e2b699a7a99e2fe644bd9751cc7e81e2334bd046134ca8668d21dc338f53223223c4334bd3521644081dcb519acc8c95d46aada1753346a9fa3123f4336324da8cf13673ca319a5847e98a5ecaf833ca31fa57cc49f512a325750ce3555d26208b15d2849d8fd1ea668d51ccc303755d2c262818a3aadaba99319a2ea5e4dd8a93265093b262294db06d95f5d41ec518691fa314548c113a18a2640e89d13e0cc5f8b31825f47a8a936d6d0cd4c418a5f4db0db57cb688d1e2ae8478c1146648b695d1e26a81b64d9aa2a4f325d57)
(br 122
(br 160
(k 6 13 0x50c599ee588d50d31a4312698feb3862d67342ba8dc88ab689515333662cfa98316d262ba9912f4d89711c13125ccb69832e2be9a5)
(k 9 35 0x15707f18b2fe5f4caace2c4cd95f0d338263c8f9a650c5cb9233ced8704fe8633362e4d33dc5881911b45eade5f4c49a66d81eee0ade4e850c6d88b05e29ccd89d704dd05f3c4428be8b31e2124a199a03d15a5ebd23923422f4db19a3c46e9522fa6442f997345570d69a636c312d69aa2a4f68ab33a344af85e8d11e2ab8d6b2a48ada0ceb3e50c8f959034d131ee2cc678af13ae095b41217c8f9432b27882f5a93222b4cd0c4b923c46e8d119a548625db6f56d754312b395f0799a230c6487f1a656c6e91f19aab96a0ad37a714386c48d51c32acc59c55bcceadabc9b70564dd8f71623cc754ca9aa0d133440b3aab86b4cab3ab38152e4b223155b5b42deabaf26257b059d5333e57cbdada0d99a636ce4866a3e2cc42a151c9366a1adaab81eee4aae2c589030c4f97a2c4c4aae2aeac862d6d59c55d7b356ce867ab61a636cceaf2254cab0202b46d5b4668b516d2c46f4c8aa6654e8b8a1862c4678b537a3747b8549b6c48e89773126559d2deb8833aac9ab31673ce28c33022d42d54332a5c4bb98934c7bb4a6c434c6d99b2fe2a45883165e98f312654be9a636d672be2e26045c85e9ee314548a73762c42c45f4cd12227411e4b97a57c448b79db314538dd08f14e699bb36d5706da1532a1156f17a6a859d6f1ee274429e13aa5c45498114e27c3d88311626c558b12b6bd9a53f41a65ecb8aae69593038672d8b32a5fcd481a6efbe26f59b6b4f5a1132209b1865dcd315669cbf99154c316d6ab20ceb56d6abeb689536233a0a12a622c5a9912f26c4d497d34c324c897d36c6a97a3cd570bd32a342644bc8f331217d571e25eca9065d432a6ab9a52f65f571326ba815232467cbd2e26241972f6d99431b667d9b1922f66ad772f2624d31aa0d31aa254bd1ee2a4f155cbe86a8d359d7535a54d31))
(br 186
(k 7 22 0x35680c3159514e07767cd5bae0a12f250ccb93176c2b65fd9b3123542788f0a627cbeb3eab9730604ceaba4c4a10c955cb984d97a17cca99d0eeb09531b655c3489305e9fa324ab9892f6ae9aa2b4f71662ba17e0ec3b89f09eab8509412fa6ecd297a5fcb985f30c16723d9f13e518cf23e0d315a2cc678cd12aab8ab059cd292a2f45ecb334d1f1ee788bd8910de734a08f717b55cf3)
(br 190
(k 6 18 0x334c313b36c9baba2c4c1856d5717a36cb78cd384c52c2604988ab9ee344ac86995b2ce2f4609e205bc669b6cfaae59c519a55b40d3186709bb55cb394112e56c558a32625a8f3)
(br 82
(k 0 0 0x0)
(br 90
(k 5 15 0xdd2bc7b8a917e57c6086984d89134c499c25e88115227c2c46e9865c4dd8a712eab8a3)
(br 192
(k 6 18 0xbb9a630c55cc317e6eafe33c598ab9b6ce91f05ec9570ccdab60d33f5670fd2f63a81673f4f72ae6e8cf2fe2cc8f9dd584329c11e63c55d)
(br 183
(k 8 23 0x332ab96128259cce8ab8af2826a8bd02f4d51526756169415767cb39b62bcb99833142bc1fad289d10a1841687f35a7d59d2bcdd19e3444b87e9b61c23246d99f3dc788f302bd9d3067e87d2ce25c6d8cf0bd026da52f4fd2ce7b8491e60acb3a578db2440cd9a533e6e88d674f71e619d694cd306324ac9675ec789aa0708ad374e1af60e113230c953f43f4d79c319a67cc92b23cc48b2a06547e861959254169ba1b4488bf1e657b3a5082da5e4f10c322636c6999f1ee7f4b09ba33e7e9c97147d4cd8f11b63dc4780af5fd59226708f71b634cdd0dd1c23dcfa88f3f466ce0b5e5859555d5d)
(k 9 22 0x6e4cd6643257138a76ce08bd1521e467cc50fd1e65dcad8a132a3c4cd979057aee6bca996719e5e5930dd1aac48cf862cbbb3e59c3f9ba5846da3e186619461f46d9531526e9c273478844d7f33636ce48a16242fe36da333eaf9613261c133ab695b23e654d787f2c2bb8798cf12e2fcaf8e137636d7906e9c23c4af993334b88ca97f13625c459893265e433e2f4c90ca9793124b942374db3767eaae12a16c2553b05f9c24ec6d8c11a67e836ccf97f1422fcd58d33f4b699a0fd36c709771e63a8650c5aee5fcc187d1665e86d19d38223cb68b355c2da60cc5937192ce8db067cbf326324d59671b6ce9fa2ee6997908b132344d285b6240e616cd5913674698db71c38459cbb9fa9d82bd771b633cc98b68e11fa2fd7f1cd33a5b57955cd53dd5d06a99a34260cf285fcaf02e2d295e6e97931259d9f06a9c2af8cd98933e679830dd0bf936579ba5b4bb99f34a2dc694d31926a8374cf1662fccfb2a7b8e79e6ce80628f76a4c48951a60b44e99f2bcdd674a10c499b19ecf9cf37e19d66c609d759c6242f2ce95e244788c119a56415e66d9f37ec99aa0d51e65fb4e1ee7e95f4ec2fece8b31e5142254c98cd2e2ac8618a36ec33a61ab65e4afaae0cd354cf32a59caf9570be28cf28ad09a624c18c912a204f11368faba4c57b)))))))))
(br 161
(br 186
(k 9 33 0x2da619771aa4065dd5312a698f72ce5ac579711530b50422857715e1cd2ee65c2ba625b419a28dab32e15cf130c3c8e28a92a60bab68bd3241a66698d2da2f47b88b0f26a8b155c0b13ae57ca99771532be16cbbade694bd08a15c0952f48b85734cac9aa2cc538ab03148734cc301bcd32f4f717617a5a8c914a0af31c7d3c5350b797a332624d687d19a2e4ca9711ee0ac93e668bd31e30cf395f2de59cb687923eab9ea62cdb016f2b5352da564d52ee2c44f8b69b61b627c5a99aab9e61a6a081a647c578f77345a84b8bb0c598d326d49812ee4c46ad9d34d6f2f42f4d53322de9a97b077cd36bc2ae6c45c9bd2f4448a35c4c998d18d6b4bd8d51b1694ac99933416f34c6a97b332669353cd652c20812a61844b95f2ca67436ade08912eb799a5e861a3e0875bc5706697a1bc179cf32a1cc4b98b33e558334e6ade6a821cbd0ae1cc5a8710aa1dc568791666489334c04dbde4395f2eeb788f23e17a558931fc4f88b152064aae47c6a8931566989f282254af2f62ec5885e89723e26c12eb79aa29ceb8b31262944f8af3dc639170c32a60c336e55cd7aa65849897339660d6f22e63cc59b333e2deafa030f733eeb9b628cfd1fe0c3334608a114e13555c1925e9a51e61a4dd8b311f7546ad71334c728205bda919a2199326c619b60db2e28f98f26a624a30f5172284ca97676840862d532ee21c578972ca30cbd8ec95f092774bc98106a59cc696d2d430da52825e99903d5532be2ece58c30f5594b69e53ea694a09912f4db0ea97b3fa694a09652f436999314608b122e31c2b25e82eeaf96710e25ca08c32f4f52f62bcf11e60e697a5a98d3aa5ec5c8791e61a4d08f72b22f67899f3343e8ff2c21ab12664cb98a92ec26c668f10f22d4a99730b52a459871126638c526a3ccea97b3b539)
(br 178
(k 9 29 0x1bf396358930de1fccb85506a5ad5ed1f34a564c68971865e9ab2be7a9a61773d40cd3d4af2be1ea8f99726a6ac2b98629c4989b1672cc4b85dd1f35e604cb85719b346324c09972ce64cbd9a65e55955c30d9100b96bd049a332a54da931e6c46e9cd34a699ea02bc6197131285da933a6996d3d4f79412e663d6719d4d4c8ade08b22e2ec559393345198e60c0c72eeb786716a75c519b52ec4d89f2ae1bc3f989021cbb9812e225c668c11fa5e8715bc2b8930abaee1eab789719a21d392ce6986e4dd17b0d36342789712218c5dc7b06e31c578830e622c59ade27c4d96e4d4f71620cd272618873b66bcd199347d5731e6cc9d98b2e64d4af86198215f55c9734a6dcc18bb15731c3b62e4c48dd0cd2da68cd784b3662443c8519933741ba0347cb38d355cf703d58d2825e8d1192864308c519a1cb2a6e39f72e66a4fd0fd3963d4b3aae10e6e8698fe31c5d831a439c73d4ab98f1221bf3eeef9f533a5ccb89fa31d950ab9ea5c83f5951ba31ccb95316e2e4c318f172c5ade6d80d318e4dade16c5d9b73164ecdb017ac99a636d1f3124d457831ad293135236c36a071222d8cab167bc2e636c4b8b67e8b52ae1ad3749a931352664b69671c4bb86d992b79ee1671eecc8bd28208d0cc92aca9772a67b8d496d59c5584a9b96b58d03dd6f2b264c8d1ba33464aae7a87b8f516630c5ccd28b130605517a5ccf514e3445c8c71fa7b86bcbb9733dcb39bab798f5ecd50f71ea1ee6ac6087f162644ac9a631c2725bd672b26287a9b608d15636cfa8c9356734d29a655cdd9593066682ce55cf518eb785ecabade6689f354f3007eeb98e6ac18e6c4c886b654d587f10e26d6f374ff)
(br 172
(k 8 31 0xab8bb67c5389710e54c368ad0c307a9867891ecf9e71762ac4b88714e65c589a60f136e2cdbf32e29c4e8bd3241572f62acc36fcc199a2dc55cc7057b3e7b8f319f1a60c8b3ebb9b918a5cd570af5ece107114a65cbc81eedfa6a578f33541573846a9711a65dcaf32e5acbdb5e0668d5634c5ada6d866cfdaae25cd29c32f63781393d48bb7e67caf2a62ae6d9971fc1aa9a8bb1866fcc985b55730665cdb27c31a774459c355cb59793061a6bda3e057986bd8f71b613915a2f4f38732ce3c4bd986354c987f1ee36cb8aae6e855c5398332e7087f1ee324528b7176272638f31823c46d89f6040b99e23846d98132e7353507a9a62946888b19a384638db6346eaaeaf8ff)
(br 176
(k 6 18 0x5bdad3aa7e9571ee3fcb88b78af31c518bb10a34c368dd152668f72ae5c4b51e605e9fa31c8f9b63fc708f32e22e2ab96b3140d297a7b9c91b63b4ab98d1ba1b56f2d66a8d1)
(br 160
(k 3 6 0x17a5dcf52e6634638ed)
(br 184
(k 7 26 0x1355dcd33362bcf732a29c528c713e6248b834c578f51e29a9e60689e29a9860d31ee789c9312c882da789d32de9a98a36c3dcb39ba2da64c4b8950744c917a30c6099b4d4c79b61866e9fa0c99ba6d96726a7681ea6d8af1e663c5aa6a3b5310f31b6654fd87f2ee3dccd55c1ea7b8ed2be6ecc896754cd296b)
(br 181
(k 2 2 0x33a708f7)
(br 175
(k 8 23 0x27c9d8ed10e6246a80bd6b4c0ade7a8e11aa16d5bcdb0b79fa5096d1e26fd3516a3348f8d52c4c496734c5bc1ad3d56d16259cd32dc16f4d4d305d9ea2a4b993b23e604c4847d6d1b4db0e60f51fac387e9ab5bc3499a03b97624ce486d1222dccb9533a64ecc6b0eb39861355bc8b0b3ada0bb3a660d8733e85cf589b0d23b8613161ed6f19a6d95306d86926a2c56d1163448f9c9306644d531209d8ee184c489b406304669b654cd5b020b39a6754c1ada788b525c7f835a3b8d53665dc4d8ff1e23b4668b92a6374bd06aade2d4c19793aa664698b147c0cd47d6d6ac5bca118224c5a8791363fc5c8ed15a6ac78a6a694668dd16f29581312638950db1e26947a895392625310698186699ea0b79ea1fcc49a64d8430b61ec418931161a6334e11ba3b44f8708cd13663b3e0b91a22b53519a3b5910c519f3d4c891f1da3843b4618fd31cdb5b557)
(k 9 36 0x16742e655811a26acc797339a3dc6a8c8aee3b56f0384bd32a27c638ed4d434c3d87f12631c4d82bd9f3847986f13517a3856f23e27c04fb36cf96f4d4d51ba0bd34cfd3dc34c3d88313e3741a67a8731e23745398628c798ed18e33e6456f3341e2cf8d32de6044f9e71663f4668f53723ccb103f8478d53dd9b1865bcdb0c318e2cc1ee6ab221ea6d8dd1c23b589034cb133a75cdc9773366fc278c130e1ec5189311e3744fb3e29c1e3336709891e6374d3644d98ed01eacf91e699b31466db1e1a603c8c97256f36c688e11e206d9ee384429ab2e6e4a6a2de6e8ed0f51b6334b99e717ad680d555dc91563b5352ee7542ae3f56f655910b31865dc4b93e06d98d3567a9352ae0f5724f75bcc8917604dd8036c9b6b4fd16a634aba031825dd6f322698a326a6ecc59b31da6ad8f54c0af4d4c31623dc649e265479b7e27c6d9fb0578c36fcd5126384c98dd1da79ce789719a60433ec48c35bc7e8c9aa60d304d47a95e21cf4b8623cca9932a6b789f1b63b4d99e7126abb1e5ec0f518adf9a2644598c715a6d45a8d33f638430cdd19a3b4f38932de73c2bc769e73de6cc49b1e3f5392ee2ed67306b682de34c4997313a674d58bb32a5dcc39832f628c588f313e2d56d1ee2b4c7a6a07b8f155c5e98f1dab69aa334076aae2f4b398154d6f0f74d44f99b3064ec55d8f15e7e8f535e988ff)))))))))
(br 152
(br 160
(k 8 29 0x1132ea59c5cd6d0c72fe5dc4f97335658cce93b3dc21e8f9b633a5cc9d9e605daea879b11062fcbd0e631cae8bfae6b182b88733643cc79675bce29a532a6e417f314cf9733ea28cb895d58d3b33a3dc17aba9892766940bf2ec638af5ccce8674cd97a6daba6a8b79a516321eae831d5d35428ca532c1755bcb39b6698ad2d67e8ff16a1912de5c4cc85b4cb694fd0b696ac68cf12a324568d50bf97628c6397717a754b596723e614314c291f6949d99d574226aeb0e7685f463c8f1061e4b997665c308730de0fd2ed6f1ee694648cb86db3e69834d7d15a28c4299e17a5f45a9e20d33f4f697f19e2b4d51da7a80d99b65eb627a8f359419336cb3876ac634cc68f75b42fe6d8c735a58cc39a71e244cb5aba3d553)
(br 157
(k 8 31 0xcf4d4e799f37e7698f2feb39912f2ab8bb366694cb9932fa43c7b8db16e624157574ed57cc28c297b58cc3855cc533a66844c668bf10f3dcc28db2ce3ccab8bc96b30a694bb96315a60ccaaf62ee26cd388b1b659cb70ceaf22f4c398b30a2545cccd2ce36d5f574d50574db55cc3836cb39b5316ae99a5ec574f715e0b93dc658db2d655cb39aa624fd02f5971926d8cf3d40325db17226cb98953dc6d8bcb4aae9911126a8bd19a58c19e7b9ea2d4be9811fe57d65)
(k 9 36 0x234cf336b3991030c8733c64aea63c3d97a1865a87514a31c1464f8fa3cc3688d03124399e6fd6d59c3c8950b7ace0e8aea5e99e6fc4a9775744e9e22fc2eaae85d45f97b574c89e6624b690f3266e45a9aa2c4067ace64c6aaae574568795b4bc9ad12aa98628c95c4574c998915d3545298d36cb1807f644db5bc0c331232e324c89930d631c3cadab397713667c398458b33221cc639aa9a816d17a9ab22638a136c17a684c89711aa658db44c032db95b5673226dc7885b35664c304db0e6285352262958d0664789d532d131b6634c0af225459c6788b3c254c6dabaab819b54cc30678c33122e43a9773269ab2244ccf8db0c08cf4d45a87312a2944d4c51351366245ab26235710cf1b66457906d9e12a65c4bba6a44d5d55ca315761c28caf99b3121fce38732ee254b8af618e1131022f4b530a3c4468c318e6446a86a9b61e56d58c5d9da15734c5b82da789532ee294b79bd12a27458819e4d8a71a631ca99770cd8d25fada6aaae02fc69b362b4a99aa65557574c29712f20a75b4ae9b69a9633dc1a9192ab9da31c55d9116a5c4c09ed15a3dc529b11a6634cd02f4609426d836cc497721e2c45cb22b888d3722d458cab8c532a4d4ae8c28a5166304d698d12a6545093501fcc72fe50aba36ab18a336cc3aa60cf8c1312508b36ac4d97f32a1e57505992e055c9736d6d54c4290f11a574d28b535455c3c8cc96a634c085aade57446895142294cd15e2ec1ab32ac8aea304dc9710f2191302b69352ba16f574b3995162334a154cd29a65ec15d3122c4699911522bc6395331e5dc598b555c5ba6a654b196d15a6145c97119a7b9fa033ad4981574cb99155c0c89ee6aaaeb68b535a294c68bd2be9aaca3fc26a2d4e48f71925acd31623b41fa2b4bd1923cc2887d0c93b43226991aab9631aa028d572ce25c488af16a4c97a2ae6a834dbd31abd86258d58c54d5f176694d6aca60c668f12ea7a97d)))
(br 157
(br 160
(k 8 26 0x33c4d8b71b63f55d2fe63c16730a4dc649762ce43cdb2e6aeb0e3fc79804a95e6a9c22843287519e214788b919202c95e6a97a0614b75dcd39894027244698343c4d99f26ed28bb2e6264d52ce2844b8a31521bc3f88f1b62f4709a514e43cfd5745a9ee6cc17a33e59ce98b71364e4c517f29c272734c5274ca8bb199284db1ee3846e82c26290f4027b4568d53b47b9e532a3c43c5890c4946634d79ba0db1c23dd6721e584599372e6374659faaeac665c0b1afe65cfb9d33165cc6a9af2c259c7b89f36c6e97115e7e80d52bcf71b643cc58cb2c67eaba3fc79aca06dafe02ba0731e79ccfafe2ce479bb3266d85d99ebe8679e2355631da614f5)
(br 122
(k 8 22 0x2f62feb28b8a113c27544597b1ee0f11ee36d8d39a2144b8322c99372ce5182ce644e285d33ca310a788ad5c41e25188b5f5350f12a41e2468ad1b6c48bf9fa5e409714ec99895fccc8c33b617cdb86f11e3dc23c2b8c50fe2d4db99eb2aae1ee594cc99518a32c798db1355657f1e66bc6e99f31e2fec38a91eeab9a52ee2aeb1837567624c28fd2f23b5390bb1b60db5649c82fe669b6b285957933a70ccb55c6e98557c3c4548ad1fa3cc7688b09f19eb297902ae509b91ba6dd7f2be47cbc9a53063cd651e23b5390db614ac8b28b29fa67cc78a958d5b)
(br 172
(k 9 30 0x9c9732fe2ccbd85d1fe6d442828cab8b64dc7b96b16616726eae97f0c155c9f087942344478990d622c578b31765ecc316267821c7b8d133cc915d2ae658ae85ed3926e2c4af3260c32f6df83f12615caf8a519eab807f28d5d1625f9391565ac4e8cf3dce105f8d11ec658c113e33cf30c336c31a7888b3261e21cc5f90f2be78459ad631a2cc6089d15a794ccaf673434ebd90f2ae0bda6a5e4f139ac69795ecb599d12a324d69eb39e704e698326c5eda51966642cebd90f2dc067b165e59d43cab89557c6d8634bd97939a6944b9734d4f306744a91a579c2ae82344d9571e6bdb2a6a8bd8e10578f7385352bec282fe789bd1aa36c7095f2ba9a832a354bc98359c8f95f5757b34a614d68ff176628b395f1b63856304daf657c6d8f31572ce7099a07bb3e254c69c23c432a724692e22ac6093912a64c4d8e15ec2dd0f10f57c2f6605672beab82ce69cce97e518ab32632cff37418ab18af32655c878651eebe82ad7b04d9ba59c498a333a2ec6d85bb4a2ac3f8879832f662c9c9cd30a5e5353dc13559d5d0fe2dcbe8cd3cd65)
(br 178
(k 8 29 0x59d7b1026ec87aba58cc315d60cb09910b399130d571aa19d2b6325872fe64cb19972c2644664356ce92e6a4ad8912ceab9bb36c5eda909a1d4388c13aa634c296e59cc39811a90e27e9391361fa6d8d49a262467827cfd2f634489aae05197a304aeaae62cc1a6a5e45a8bc84d4bc9855dcb395710f32655cfd035e5dacece99330e55c668c15ec1351fa49aee3444d9672aecc8d79bb0d15e45c98b30a734d2b12ae9aa0fd2f6624688cf1b6ae97958c3f4bd8bf584f71633fc05f4b53446a8af59c63591302ab828d570f714e2cc5f9cd1925dc6282bce695b23464aae25cd51feae8b72c2334f3)
(br 154
(k 9 27 0xe143c6789735e624d38d11fe33a579831fa3c419d66d7b0b5b4a324cd97939a6a82fca31522747e9ab04f95680cd59aa21e5daee067af69b9e27b8679e60799ab3da6545196e284789370bc96b354bb3dc2bcc31fec38db06a9a13023247099b32a7bcef8a733e3f4c39ee061b222c4be8352fe5e99e2cc4a8f33c45687d18a2fc768cb1fa1ab1ee7e8c51da604c49b65757155c33e2bc5f9836bc3cd9b16b1c36843c4508f71b6c498d1bb5f4eb815e798cb1425f58917a30c648ed1c2cdaae05510a634c48731ee2d4f1078991192619da3f41da518f736d7103b4c36fccb8db12e17a7b9d716e63cbf8ff61c0d53c47e8db2e675c5b8ed1fec39760d09e2ce8ad0e2274be8993923427683259d384608619fa0cf634d50679832ee6559d1fa69d8107991a28c6183c59d33cc58fd0ca284beb12bd80cf5f4c38c917ecf8cfb3660cf72e6244e18354f71421fc649831fe67cd38bb1dabdaf2b381c2bd9c12f22dd6722643cc99af34e0be97e709ee6247e8f31da0508c5172cf8bf59cdb0beb426b4c48ad1da678cb0b39c23dc7e8ed0519c265aee0c49a13c4d787912a824fa8bf31a32c33cbf831e688af0d62fd8912679afa6447b8ad1fa342634be9d731e5fce10dfb3e5fcdb59c385771daab833ef198959d814e4176768fd34e22cb59370db59c788ff033ced18a1ec7e8ff19225468976bd9ab17e1b6354768bf116384aeaaeaf83223b59d39a1b45a8953c47e830e618db36e6ecf08cb17e33d672e2734bbaba0db1e23459f2ec1e236caeaaebe8ff1672ee5f4e12f21571b66ecdb9c319669c5f97759c899832e65e4af8ff2fe33cc8a72ad985)
(br 106
(k 9 27 0xbd95e2ecc359c5ccb39ab32660c4f8792c255cdb43c2f9cb38a654d68a730669ccc8bf2c622c6d9793a626c6781362e43b88b0925d8af1e45585d99205db1a22c7923434a3c88a65409269cbb58c568785d135a66d791a52f260af611f13e61c6497b33e23c3257730659c30ab5967192e59632ec0dd0f2c38b61c4648452f67044589f26e558b197311659d9910f36cfd06e9362ac5d846b0e43cd78db02bc8f9ba609fa2dc234d79371b6688711722c6585cd16b2f62ddc530a2ee4dcd39872f222c61cceaf658c6db4ac49ee17916659c2d9830af983694db1925d9571961b659cfd3b40c4af25cd0f10f2bcad9ab1368982ecdaa2669cb589b356bd9930ba03126295e61a26ab8cf30658c4b8950569d53ae5dc4f8cf32a344349760af19ebd96323e1b49b2ae664f73c42f27d4e68bf09517ebd95e19f5ac2342bda519258460af67b8db12e7982f655c30d67374d28cf16e734c195e0bb9565f8f306a6ac3b8cf1a27b9132be7083dc46ac272c618584539ee7e8cb1632ce6d8469e62b40c3234d58f30f259c9516622cab9c21a56755f0e591a27c228db0cae08f13355d)
(k 9 31 0x16158c3b4e08af059ccd30d710669965e8e11621b56acf39712ce56cca99736ce2aae2dc7b81ecc50c558c4f88b2be64c4d987196058495234cd38a3044d8a919266c28c12a66af60c528ca90ce22c4889d18221e5d9372ae59c4b9860c343cbd9372ce55ccf1960c53345f9632ae5e4428cf1961bab3abe7683125f8cd36e61cc50a73343899f17e4a97943c2d8670ee2cc3f88519633c19e519160b3946bd98721e5dcb09792be625570c524412a6193a0bf2b61dc3a88b30c30d6716e214508cf30632caf1527088789714e6acad963182584509672ae11e2fcaf8cf0fe7088513e6d828cab8ad87b30e1425e97115660c768a91823fcdd16609f30c7685d15a668c902bca3192bd88f31232c3896334a304cf12a629e20d48a32dd773366fc9b99f17e1528f9891b67b8d1011ebd99a7691f1523fcb0818a619673526744e87f12e7686748d2bcab9611765f8324ed2266647f99e32c2bc7f85b21e2a467961624688b71b62f65846d98915e26cf70684b891a6957b30e2a4fa8693362448795719627cbb8d10ce96719258d7b2c27b8db21595059cbf2bc17b14e33cc39ba2a4c31fe32c4b9da05f946cf9db0b66dcbd8732be7b4c39ab0fe33c9b9671fe2ce43c658cf3264dcc395e7085d8ab1360a332abb9672dc2b812a1d46b142bb967384e098919e7b858cb09da214c98f713e6db0a14214e23c3287914259cab92a32414655cc532cc281764a8990de22caf8b70ea29cdd8c910e1a547d6304a95e57d570b092a878255632f632432861614c31526e98302ee5db2a429ee1872ecd59bb33a13c4d86712e55c879610de0bb3a6b393e62cc197302c6c29732ec878ee694c584b2ae6ad5f018ab397643d873260be92e62aae3dc18a5d8f72ae60b126d8bb86199f2ce1fc9b95f0879866d8b3254ab9c27e83157b3cd5d)))))))
(br 160
(br 122
(br 169
(k 7 20 0x21c61ade2d4d995b23e2c61fcf71fa59c6197f0fe58c6591f3ceb79b62c4f49712260db07eb2268c8f9a6b788516d3c4da9710b78bd34cb51daba833d937541c13163dd6d1fa5fd930cf3c4398dd0fe519870d33123b53902ea69ada61c768dd13a754cc8a370d85)
(k 9 25 0x7e9c32f56d2ca654cc9a627c27cdb14265c799891dac381622f4fd31247cd29775f459c6da112fa685128af16a67c2ce578c922e73462b0a6956d12ab786847889b16a5e8b398b3120bd326c5851734f29a61a6c8820c9135462c1fc59cbf94665c3c8b5314c89da0ea8fed88665b12d4dd96b32662c1a65a89d2ea1c16c4f298f2eacc8d499967c19e67d997558908116e4dc788d32b65c4eab4a0bb36c698b70c21cc6e9931e2d9afa0771ab36a59d752f43c8c51460b12ec7b86f1a6694308ba8bb0c211e5f4d998764cdd97f2f4b89b61b659c588790e65fc518b53246580fe5d8d331e6d8a3326754dd06bd9131659c8f0be5fcd510a4e4fd018a5c4db12a2b5cd0953545a9fa0c536c0b39b630d993aa7e9ba3c4694cf5f5951c901325eb1e698db8146e97d36af68c799133e8946d98336a9c828c6d96f12ee486d36a2c5891aae084e4f68d569cb58a331e625fd06a97a4e5e9044cb396a36dc965419e3681fcca93a19e2f4fa98716e60cf99951865a84687f18636a728546286e8f11a6146368f71b61b623c6293a2c5896b41a65e8b514667cbf8dd3f41c1225390128b4d0a1b3f22d4209c91aa0d31923548f16630cbf8413f4628449f51fa215ad0725c131672c209a116a4786f386fb82f45c9ed36c8169428c6982f4d363c6a9cb0efade80cf59dd4226ec5db7264c78a0b32e31e654d399332e845c9366685ad322b38b39b97dd750d68851925d4c993906ac971fa1a65d9972f44988d1622d464b1e3b463c2c98932e654ba8ed3548f18f07f1aa1a47695b162b385a86d22e354b305ea726299eea80daea8b51da374398f1624428fd34ab8ada02ec399fa478b78de25cdb2261391767e94630c7b8cb06298b36c7f05eb624e4c5afe1761b5af19e0c39b62c4ad97f3f44b8953541766bc7b9fa6e834cf730625c618b134a5d4b559563))
(br 178
(k 8 23 0x2ccc58d69a52ea629ed32a2de61cb89bb3262ea1a4b89bb62c326c59e51666ed6d0bd146bfac666461cb89f52fe32c3b8c3326c790f3766c47b9af2fe171204138c32fe5185098e2fc3fac66485d5633066447b8a13264e4eb98b1461632ed7f5ccce89c8c31ee5bd671872fe314b996f0b25b4c58530f75843c8bf2ee674b39aa09b2f56b05fcbb32234cc59930d228c7b83f97e5b4ea9713f467814a4e4c598d112b79fa5b46296b584dd060d636a4c396d2c25c4c8ab60c5b0e67436c5596b6a421e6d9a65bc29d7716f5c45fc3dc34ace62ce89ab2c656cc385fdad2ceb78ceae26e9fa6155d16d32e4e4b395b2ba7f8f3)
(br 126
(br 186
(k 8 27 0x28c5bced58c5bc65ac6724d9afe27c4799132617f58daf3a662c36d0f196b18c53a22fc5a9d337a654c589f21e6cd6116161cbb85bcdb54c9bb5616f36cb399526e64cc398b14654cbfae60db32643d63036c772ec4b9952ce65cc59735bc9b9872d654d8f011e6d97622c5f90f58cc3858cbd18a639370b783f8cb21e294588c958c639b6b395d16a5aca10ae9b6ce8930574ce8471660c42c9b62fc5d9963245886d12a0a9a1e4b89b33a63c5d8c32f45a9aa058d6d30e585ab14654cb397a17a6485989b3542ba5eb3a698af01a532e47b1e5bcbfac6166a98b1ace674b697a1f40de5e98f5cc574b79632e659ca98a7354f7)
(k 9 29 0x1ab0eef29a341262c579e91ba5cc654c880db6956f2f4c89831ba17ac386d2e675440ada18aceab664c7b89c8a12c2b39370509b6645992e25ac59c4290f3121ccb89ad36cc99b72de2ec5a8933143262ecdb324176ea9a612645c6496f3747b8e106d8b39c2375d5294cc8a107097e3143a61c42dacfb1e2dcc498a6e43ca5e90a6d8f7322d282cccb10a23c87870b1e3dc1462dc228bf112244708c70c5294cb1ee2ecdb1a60b999f314db1c230cc8942ca8950c995b1b63aac397f2e65e9aab183843e98b3325c417ada9b634c6e865b2a285630c3ac66a93933a2558d0b190f5bc498f72e662d5306e8c9382ca81763256b3dc2ec4aace244ad8b398631c598a73546285f9831b65bcec9a12b631c2fcc18ce8b336c4c8bb1ee6a8550ca1d436c639da04dcd51667b9835ac768c71b623c9b14e2b464833eb39712fa2a4b79632a66d98a5e82fe6e88904a705950ce9b65e8650ea50833eb3b3a2cc21e6d8ed35634cc50ca1676745f9633543a9960bb12e28cdb06eace674cb15a3162b4b699d2c2709371661742fc58cdb0db17a29cf735418b2a450999352708c31761615bcbf99d1666d830caf1762fc5e8a73162ccd525431cb39da0c31aa324dd0f21fc65858cb09ad1aab796736a62c268a30b19957057f195754ce9b664cc55cd5d))
(br 186
(k 8 28 0x1362541672f56d312284d78b68bd2c20ccc98a134a65cc526e31c17ab3819ebf99f1fe31e03314cb06797f3167dc338b363cd787f18631c9b936b1832265b1265c3c8cf9c331a2a4638795b418a6597318e59d5d23e0bf32c63ac254c4aade17a5bcdb96b2722c6788c70a347cce808e8f97f314a99632de2855d1762dab0a1e61c33a628675a15b46797306398a0cb3156311f5744296105acc747c89b4a2d418e2fd5d2a643c5cd6331a2d56d3b4cb9aa0629972f4970f22fcc48b913618ae692e1f41e84f00a054128612ba0d42296714a214a10c514a64c3e9a5166658730ae9533144d85eac6878d52de18a65cc486ac8faded299d31c17a2fcc50f25f45290f17262458ca11aa5d9b623e44c6599d19e744cc9a60b787f3d64dcbe9673aa6255d19236cd898a34c4d8a916a28c509b93cc5b85dc638af1361b4f39d52a68f99d1925ccf7)
(br 106
(k 8 27 0x59937674c710f18e16c4d8b332689b3a4dcc49e254cb18ce8e121e6996f19e0c727418e6286fcaf34c679e20cf2bcb359c05eb3e44cd31161ccc18b3674b197f19e13cb797e02f4bf14e16d9d34c8518317617e60c4e8c9176ce9ba1720bf3843c8c918e2dc419cf1121f447895312694384d30cf9a510a24cd7b0e7acc99364dc53b3a7b8b38c98f717e638d30b3b3ead9e636c76864c274d29893763244f8b316e34d0f10f56c769ab674b78db17e658244878b33aa69cbf9832ee62c4aace6945e98d02fd0f5acb79670ee2f4229cb0be36c6386d33e16d30ab797730e674b39a606393ab583110a2f44c8b93aa34c9b3dc17e54cb796731ced47c274c58c92c62cc2ce6398d2da44c2da578cb2fcb18850cf2da29cf738416711664c898cf3844c98e58c4b8ed1b62ec7898a11331c31c578c914e2e4f717e36cb75cd5d)
(k 9 28 0x4596a43c6db5ab0b4a60d6f33a5cc3a836d5b61cc88b09890ea68c6297f3165ccc1b0a64cb398d0db54c8996b36a19659c5e91318a274c6a2906596ac4a150c7bcab08658c50e2705a558c47c0f2244db2d65bc4e5671166650f0db31c3da3e58c4b8f117662818a87a3e648194788b315622c5688d17e878c73323fc4b8b90f6c4831cd697147c4b9b52a62ecb192a0b386312e8798a508750c72de70816f7147b96b32685436a011a60e263a3e4e4569615b408fade3ddc1794c38ed614508950f71da3fcb58872de31c16761dd57f58931a0952c2c29ad2fa634569c26e85fcc519f1b6b79d50519532d62a4578b747cb18e122e5dc898bf31c6998d21e658b396d18a31c8f85f9fe2ecc6828ccc922878ab22622c5f8c90c7384d59932ee5ac4b8f11ba4dc5d8a1196629da16d33eb396b3dc0b39373847f98e2fcaf2fe634768bb1e63c46d8284e134c1ee6ea3e5ac1c25eb4a4ab3a067d9d2c2429c52da62c2c91f19f2dac28f11766e819367d632fe47c368751162bd6d31430a5fcc58fe3dd6f00f471314b38891522742c87d39a674168492723b45e87509c8ed25425476b321e585032a6a471374b199d1665dcc29fd3156d31c58c910b0939374ce8ad17ac680af314dd19e3fc5f98e19f3f22bce49673156f139132765630ca18aca8f731ae0ae6ae8a5))))))
(br 155
(br 172
(k 9 29 0xbd0f21f4910dade9a518e3825fce13320e08b109e174c72fe654e12759d033a639c270c9d6b433e25ce48f12f4679ee2b47986987f3d41aa6459d030c638d319e2359d5bcb8b7a65456aae0385913262cd731a6ce9bd2beea86786a86a8c333c589ea304342ce9933c27881ee6ab3a6bcc19cb33e6b4bcafe345019951e6067b463445986b33e7b4c999b3963cccaade25c1a678abe0679e23cd9d3362cd712feabb1a0af1462dcc98c70a21e4bb9a5674d6855c578a31ee64c4f9852a65e9e203845e9866444298d1e26559d37aab8a30d25dca98f334d810ab97317a6a833cbd2ae754c08c91e634cd69e23fcc2828ccf05199e75cca87f35a698b70b7b3a5fcc28c51d155c5babe3dc28da53d575033a4697a30c51832ed998664d571e6344d35f45dc2fe9a8c732a57c31cbb97f3844299f05ea6a57c4ab1ab785e99e75cd512679cea9ad33627c648c715a44ccf8e114616f67cdfaee5fd930baa6a26abf8ce8d5384bc97d55c15e9a85fcc59714d4cf3d61fc5695f17717a62cbc88534a64c6a9c2b9870ac606349b3c46499f3d6754428930f155d9d354518e11a254d353ba15718e6ab820324d51669a8e117e6b450b3a699850c733e1fc608a31262147089d694b99ee05f8b3116ab9a51429a8ab8d53845b8d32ee7982f4e088515ece9731e63845b99a0674c955c7b9533265dc288c73842ae618c72e63dc3487b3365dc4a9533c43c9c16047faba15735428c7b87f062a72354b598e0a35ccbb8a12d65fd9d0ae70c58ce0b0239e382bf96f1aa1f4d09932d6604f58d32faab9c2634788634bf9817142c6c09736155f1fe03b98a254af98e6347b885146067593354ca97714630cc71ee62c42ae63fda519d0618bd34d573d4dd)
(k 9 31 0x3b4c506296b384af97b3522cd5719e344698ab97317a57cf10b896135234d571d41a6708af17e2f4768d144c1c2ceb020ed55c851fe2ae798649ee2e6d29ad1a92be58ccf9130f63cc4b9973124e57501039362357b1a675cf7b526fd9d2e63ae5ec5f9d50899e25fcc69c1654fa9cd2de5e4de9c94022fe56cfa9d52f2cf97562419a788c92fe22c6e8e157d5d354c298f02c59f19a34ce11da03d9c10d2234588d33dce10375a93540ce9ee6e9aa2858917a3246295f1665f55d1da162dd82cce164426c4396315ebaaae7e817ecfaba2d4c897515f2fe604d098f0d21ec4faea3dce39b30c3142cf8c92f44a98918a78c0c09a12f4ca895744c4aeaae89d37e7899b0599ee67cae87d12a34cdf8c317e314589a23f40578c726c6988f6a4b797b3427b8c51666ec1ee4d9d51623f45f97f17229c678af05fc6795d2b64db527882f4f12cc62aea30cd99aa2ea0c71662145f86918a33d75354dd9b33b4146df8ce9ee75cdd86497d30c6a9c29a833a5199e1ee6997d1e63b43e8c50cf3363cc5199f4e4b18dd1aa62cf51390af98e28c4b8d30d33f433c4a9eeae82aeaf9e23f5750ae8a732e1ccdd8cf3224e47eaae0b1aeaab9ab31cc79da0d333caf9ea0c09573dd5d055c6995b356d499518a5dcc98f7316614f12f22b47eaea2ae768f54d553))
(br 169
(br 143
(k 0 0 0x0)
(br 110
(k 6 15 0x59ccb03f96f35e784da8a3312698b3aae21e5bc63ace58d851566b48b8cd3f40cf59cc789f15661cbfb163f4f759478843cb78f71fab998917f55c3f5652beae8ed)
(br 178
(k 7 21 0x8718e644cb9572de0aeb1644d0f19e65cc79672ae5bcd54d404d794fe8670ca74c6189b16735e57d5721e57cc93ca6bcad9f52ae6246a87957430d6f1b16140c330e58ca12fe5cdb93c29c96d36cfd16a372628cd0302c89852dab795f09e624629a6344388a30b197a5bc37abc9132b2714ca9992beab818661cc797a234b79af41a69985634c487d0b78b916a2ccc78a31026d4d30bd3dc6688b3f53916f354f5)
(br 122
(k 7 22 0xcf2b4da8db63c644568952ceaf98934c3e8a30698a3284fd1a23b4ab856cd30c68bd3ea56cbb9a6b78b122635476a6a0c69812ee7b8569cb186b7877c518cf3926cd8d55d355641ee36c6191363434d672b61fc628ed17a0f4619891aa26cd31b62e46885309e2c4518d9b261893dcf10c91e2628ed1b31861ccb78f759d57316b6971)
(br 154
(br 118
(k 7 21 0x13eba8c31262ccf09c30c7aea4d99e5197743cc38971aa32c2feba833c6a89732e61ace1ccd78e1272ab95d2de05bd5731d7525402faea5e98b07a194972721e45595d15707a4e42cd75316574a919621e608c597f1866ac2cc6196755ca30659bb17a16c87b22639b60ad14e2cc3e89b17257c60b02244409cd0618ab70c489f335631eb69e338e5cd6f33c399871aa25c182b79b60e12855d43d13)
(k 9 29 0x879931fa508d118a2cc6d8c736a785673c66ac43d73196709cd11a644ad861cf6995136c081a73ca509911565ccfd604658c536ce69775bc31a1f5634ee97f2f4ad9e131e32c62a72215131aa1872ae5fcad9fa1e4b789d1aa3140b7ae69c9428988d5742b46d85dc7f12aab9910a21e4644288c931c5bc679771aa574644c68c932a68c6795d55cd3564366d586450692e624548c72e674cd18879675e460ade5746a98b2b6142295955d4354358872265cc4e8c71572a45195d30236d6d05bcb398b36ce58c73126d44a8ad0bd2de66cb597730e2de6cc609fa29c4a9a627c284cf16ac096d0c3b025bd5d02f58b10ec096f19e6257502bac397732221c6789514e7258143c9318d2da36c7e9753a659c5aaae0439a633d6f2aec7834cad1b65745581913a2d4538bb96755cd53dc19155d8d35a5ccca8c5042ade794469ed376754d69a932a5acbf830cbbacec699932616755c7b93a2ae5a97310f31e7b4c5316b6859cc8aae2ae62973316c487b967312c282f4c321e76cd399306e12caf8f70be1cc5389b322564d68a53162544eb02055d6f2eec69852e65ea7261c08733c3498a5dc7b98b16f2be28cc68a118e5dcd79cb0be30cc5810f615b321c14cc32e6044639cb0be10e3f8c12b626ccf0d321e31c7b8c3354bd18b6b40c51368796f05f3dccf09b31cbb831c9b2ee658faba8b7816d55d59316609f53026a45595b33c33c8d0c11566882ea5e9a64a89d08b12e34cc59ab1966a9c10c099b2f4f7574f1))
(k 6 23 0xc52c66d8c29ee6b4f0aba5088d1da7e8f1162294c798116a59cdc91332206dabe5e89318f2be6586ecb1abe638a308799e36d895d468959))))))
(br 172
(br 154
(br 122
(k 8 21 0x16d4e4c3192214598df9f531a2bccf2ee3cc5688b070ccf2da2c4bb8cb2bcd517319e6d81cc78b1a6dc2f53912e2141936fd6d17a6357734d5734a2ec0d533cf1033cf12f4538b334c13a588bd36c2f40bd17678b7e679651562dcbb82356734ccc8ad4e4d29ee0af1a6f69951e20b5aae5789707baae6887f0cf70c798db0e597a2ceab8d11e6699952f2c6814a5e8ad0fec69760618d533222d9d12a3dd571b62ece48f30fe4e8b69d915a724f68b69c9654dc979214d2ade14617a788b2a723242e87110a2b404caae6199b2ee704d28c92f42e85734c79b0231a2ec31a1b4bd18a694429a63cc7544e8bd11a764c89a53446482bc6992a724d996d18a3dc679aa794bcaf60f3345ad)
(br 127
(k 4 8 0xceade384569d53025ecb28f3)
(br 86
(k 7 19 0x634aeb3a7243889d19213a1f5192c09867245bd77372354142578d33760d43e8c513a1e86585bd9d5dc19d604a10ca5b4b796233c7f05cd8131afa8c91aaae8648653ae7b4bf8b325430c274cfb3aea9ed0e1aceae98d38e302ab833c58b3ab9831ab796710aceb7221e3dc59a133265ed85195784e68ab2be33aad9429c9c20bf8de1ee1ac4a82775cd514221c1a25bccfb363d917059b3a678628a127cf3)
(k 9 28 0x19d34a7b4eb8a30674b13722944fba2694ad99e28419d2bd9f3145b57b06b08624c5388f07a314118570d21c42685797a214c89ff0ac2f97118265c3c8ba8b12e21c46094615c49815e304bd146e887130cfa99eab830ccf31c23c638c92ba10e61b022ae0bd2c4578570f20870ca5e9867d4d699e2746399625409d2bd57050aee638cf0275576743896d372764e684d30cd68b102ce2fcada7251942194d28c910a5e9c2061adaab86456f30266d0c9712ee5d4349852b61572f65dcf12cc28caf96f16cd29791925e82dee197a2da674bb9cd3326341199155c2b88b2b6469a6059b8664c6087107a6789721e1a415e24c4d8c50be29c9d18213a4886d13e1dc4b8c717a6182ccb385d17ab68ceb22634ba9a60d2658f68932ee5d4cb9732fe4a80b36756f196754428d33923c8652ba709aa162051a72508851926943297a6b4db2ca16f7441652856f3a2644df83d13a31ccf8b136c5f80f621cf1674d102cc58b3a5958b22621cd198536664cd32ee19d284e134a08538469828c538d321c598c936c678599d11b65896513e03c59d26c47871744b68bf19259c689aa0e897a2bc1484526c538bf192204b38d11462c45991a14229c5788b1a22ccbb89f11a2fc06b26d911926a87d1e24e83d8690d13c4bb8e1067d9d274b39aa234a555cf715d0d315e134bd8c734e2ae519d716f3263c57f078aae4fb3617f2eaabaca0788651f4af0af1672fc6d88b18e3049d18d1c4b686cc4b8bf2bcb31926a87445988b0ca16716732627cd530222d9d274509dd39aab94a6b4f3))))
(k 9 41 0xb9b2e58cab98d1363d46d9610f569408d664cd5ec02a94629cdd0a22ac1e9a21fc8d0ee1145984906458d2b6374892f418d2f48918417a55ccd0c2154518d20cd2345e8510d23685187f19655c750dd214157344bd91a26c9d15a0d115a6e8e218d23430c0c8ad3d20944e8851a632c5b8bd37428932035abd99af091a40819a368ab93a7a45d8cb1a66e98d3aa3c817ae58bb2b61443a8a32244e87116f1ee4c85eaae2041b4408991e4db3d423e57cf56956d05bcad9a66682de36c891a255cc899ab689913a694bf8a515aca8234d33721e45098a17b033c618b7196b39ba2f4d298d2e6b68812c67a8c721ec28b19a55f40fe5d8f714615f2eedc8b1946699a55d48b82bc63af6634d28bdac664cff1620d366c4f97715a30cda97b06685f234348d315e0641a8511022640da1448d0ce9a5092469ba11a4c8ad0cc91a6298609937433c6297b2de3746d2f56d0bd97a0c318ab39952fe32cb9ada6358514a78819ab297734cc28a515e798e101867095f5ccb691f71446977173306704c98852f66d4be96d6947f8f7067cdd98b3266bce59c30fe60d632f41fcdf9c338efa8ab33a27cb69c52fa66d8517b5955d))
(br 176
(k 6 18 0x1b6ab88d39a69455d91172c295732259cc587d2ca6e9fa036ca52a4fd17a254f716e33c688ff1e62da6d4d296712a7685a97b5d4d681ba6291f30ac196f35655c7b97d2ce5d55d)
(br 174
(br 106
(k 7 19 0xad86b12657ace274e39e23f415ec48bf0c48ba804ba9c95b4e99652ce5dcf7066cd095eb389b0621c4ddb5267ce39771ee57cf13923c8db16d17518e2fc4a9733265b44d9992f61e23b47b8bf5ac61cbf9751dadeb521eebb8ba8db57c3b6d4aca648e1)
(br 110
(k 7 22 0x8f9b62fed291333e44cdb87b17e69ccd8cb2fe234b198ac19f52ce1bf04a8db2da8fb1266cc539aea97310a19d2e6d29633560c72c6074198453147f88d60c3a8a140a0bd0ea1fcd5b3e34c339d310a285133ea334b3aee0bd66c2f418e7094247c7f9675dccc9891fa312e2b0a1773f45e8cf37a794e691321eb285f4bbae65fcb396d3121a93f56536a1892fa7093aab98b)
(br 126
(k 8 27 0x17f594c498737e629f533e4d4b7838275cd595b1529a9b60d59952fe6285e99f4d4db5f45c818e26cbd32a2ce43c348c31526296d1826dbc22bd570c50bc9422a59f3143989121e795570c56d4ba8511825b4c59812c6615cd0cf99d36c3d9770a22e5a502f4428da5944db5243c18edfb026547697715e648be9652fe56cb18652da704285cd334284e898914e2ccca858cb798b32a724af9425f4d6a72694c09a62dc4682f234cfa85b0e271cdd8cb3566553538a60cb19890bbbea625852842f5a51952342e621cbf8a936a1f4598285a933e7d4548c9302b39774d46681ecfa9774d4cf92a234b6979312ab9c2087afe9a8325353846697711a5cc498d32f25b4f7)
(k 9 35 0xbb98e709891865ecdd9422346898a17e05798a34464ace698cb3ce2cc4d9db00c3745a9272f0ace0b3992c09a12b4af89cafa0c92fa518d35dce12eaab855cbb98959cb69131723045f88d16e694649812741e623c6085d18e2cd5719608d166ab8cb33c6489515662ce397302e8c13123cc4a8c955cd135a60cf11fe1820a9314b695f13223c2f8a70ee26c60a6aab9e221402f89b1021e4f117285ce39774d55732c5f81796259f33d7d3c269418928ccb58c32cbb04888128c5695f0fe26c4c8a91860ead28553c25f45f98e0bf27cb787f2be6fc3d9c70a333cbb8c73244a82fc4590f13a824d09a92727855734a70878b066b4899da010ee68e1376274769f52be50aae9a83266ecad8e122662aaebe8c934a028d9f55c6190f19e25c6a4ed4d4d2963176b991f19d604d69b601e23245f99e9aace26a3a84f90a5dc31c0f1192ceba2679870ca734beaea44d571fe6b4c1833a5b4b5aaeb39a22541a9302b396d16657cb8aae6946498b34c30e5ecbf81a94e59b4025b4b598159ce2aae324429a53069a9c2066cbf98d4e4e134e734bc9832fa9a9a51925c4d69b65e817acf9c73125dcd31666bcbf90f15e2fc2f4b89950460dce384b10e26c228571a65b4c499e19259cb69a9332684be8510f2708bf96d36cf7055da93cce39773163fd6511f2be714be9b51c232cba88517a66985))))
(br 175
(k 9 33 0x19f02fa1d4dfbaa2f43c9b65dc698cc99a2c41645e9c23447898a7056d32218a3226998f1961fcbb9893d44a97f07e97f18a6d834d913c434c619bb18e2e4568d10fa3d43147a90f12e2a44f8ed182354db0698c3196788f51b66a4458a91da165910c79e32ee478c519636cbe81d0be5fada25535033ebe9b6384789c53147a9915e48982c4709770619ea60d0c8b12ee3f56d1fe0a15e47898e0c34325e45a8b15b5c503d4c33a26db4a63d870674dca6a3f46e8bf19a47c5a9992e611a2d49a8c53d4c7adab78ceaf60ed314d2a1e0db33e6296f1e261c3966d9eac483b46eb8a1e30da619893aa7a8b16055b0e8aae5b409779c8727231cc4977226254649da37666816d05e43aae254b397a6983869c98e3045d90f3126d8788bf1822d4458b69a636cd50b12ee25c669873fc36c6a9c92ee6a4c097f3f436c6996f3321ecc48ed0d31965bc78aee7a9ad5d41e26785888f34c4a8d11fa3d43ea6190f13e724628ed36d7105e8cd35619a5fd573b6374d6a72644ba82f4cd0da694ecaf65e4f69cd2da79c4d9ab0e632c7e89730636c4395735a9c8b12ea7a89aade354898bd9fe62d6505e4fbb3e6ec668b15b478c8f9ea2144a8a52cab1985)
(br 177
(k 8 26 0x2b6ad87f33c6599522660c2ccf71fa7a8644f518b374db1c22dc7f8374c53926ec3a8811ea654c186e9b61b6c88190c5304ed5b44a8a534ac483156d2c4bb86d59f37634cc397b40e36c0fd3150097375589392204898bd06d8b5754b13223dcbb97f1e219f2f6769771a636c899911ee3c5951a2be9d108997a6bcc39a5067a266e9850f2254498a515b30c55cd796f36c374c29fa32665c6797f17e2c4c79ee17f36d8316e3fd65067995062b322a4c88db3b450b1239a3d4c28a51febb965162ba9ad)
(br 178
(k 9 29 0xfb90e59c648334128950ba624d314260c4f828d9312e11e3442e8b930225cc48732b66982264794228c4d82112e1a4438af11a226668336df85719ab38a710e44cc316d33a6249a97939a3dc3c99e04d48f2f4cc989284db4e557019e6955b0f2144daa72635e13120ab99a694c68954e4c31565f4648f735abd8336699352fa604caace6acd19130c69a6c8ade2f6ba9ea5cc30eb381866697926a265390f2ab8931563242725fd5713955cc39a6b38a310f64ced85fd5771c18159ded372648bb0be6944d98b36c5ec9aade0c93aa6246198136ce996f2ee2e59130618125cb7aea6b4396204da97a09f30229d933da76cb38c72de17a3353932a6d8af17e7b9733f41a6b386d37a1995ec5a99a32cc18db036c6b34c6586d1a22345197f22616733ab689511a6c4bd14a65c0af44c6d9a6618284d783d14e3dc6d9ea295890c319ebd844cf53fa63ce9936ab91718a1b62944686d9d72f643c459a556c43d832e65bc7b9fa6b4dd0af1ee63cb7ad62dc19e7a8b31915bcbb82bd933ca1bd079db2ce5dcf735418759cd31b61a62bc659e51b617d272604c79931ea2bc51ace6345f57518d6453555c12aab9b92f65ccd699a0b3b1a1bc4d885234b6864464b3ab79db166314ba9aa7982ce31d7b374ff)
(br 110
(k 8 29 0x2e6cc98a6d44697f157099021d9f3b4bb9527248998331417d3125498ada89d021e8f95236c659dad2818a548bb3ca644c19da1a4da88d08a42816499182ce8750c3b3663c5d8c32ee18aab9813225e866cc5186b786d1a22f6336ab8b52e63f45481322746daae368a91a22d5890dc87130c7e8b51522dc768cb1eebb9833d40db19e34c57aae61cc996f3727a8e11fa33256c9930e1d44e8bb1960ad91a619a236c348b71da2a4f5624d39e50d15f4bd9832ee061baa625571fa274c559cc5ada3321893926cc7698139a5ccf51c947cc88344c3196bb9e50fab68a1634d6830cc88457142cebb8b3b1266cc19eac2895)
(br 106
(k 8 18 0x19d11e224b99e513a2bc659e203c47934c3c45699631caf186b380c92c4f134c4f8c367c6081f8ad37230c309c219b30ced1e60cf21e32c619775bc698bf8cf0e231c5a9c26ecbf05c98f32e6ac8799f2fe4b96b2ee19b2e6b39eb2d643cbbade2f45fccf98f2de5dcfd1621620be27c4b8730d63cccf89b1f45e8ed0b31365fcc797717a34c2f8a721e4a9e2ba8b384d9e23f4bb817a2d48f192698bf19e033d8f64c9b17e43cc104e1927987888d19e19e31c9b1a23e833d9f1623044f8bf15e76d675b4f70d30b631c87887b923dcd489b09233e304699db38e6cc87b266dc3921941e9b73263d591624db)
(br 126
(k 9 22 0x16f2f4648f759cc098919f16f2ce5fcc085b66cc482f4cfafa624e88795c42fa4b8d33d4ca8b99f50b61dc1ea1e46587d25c4c84b90a3dc608a918e5cd7117a6fcc936c17e4b8c70f20b38b33564387925d6f3262141b913667ca125c228c70a21e4b89b61422ccc911a6fcbb9da38430a4d41d4336cfa6a204c710e26a5b4e299510e69445986708614e159c5c991059d355fcbc88d3da31ce10e1654e2afa384e159c2289f45a2e4589c517a224b55b44d59155c2fcbb18a25434a6599116d2f4618a126a06ac53967314972fe274332628e165459cb799533e6ed3516f17e27c5e98ebe817f194ca9522645889d18e0a42a4793156d55cdb0b696a5ccc88850b556c6d8beace0ca2e659c5c97f5f4c198a254cd16d2ce624d296f30a2da4d42da629675f455d8936c4a8b935a6981b69a9732f227cbb9c518e135385951a66245cafa5b4f7061999372694c78690f26b47bada2de5fcab9b629416f2f4d34d4c18b73d539)
(br 102
(k 7 25 0x33e62aae34cc88af23e3dcc39132f606299155cf530e0f5664d4b6a46866cf55fcb983d5c55bc1c155c8965419b3c62a5573d45a8788ed1522d4c50fa2cc8f93e62c6443b465a1b4122a43f8bd23e0c31e66991f1daab9ea3dcc5aee15aba854862ada3d4658af142c18ab90f30264cb798736a1eaf487a90f5dcf2975306685671626b43d434c8f8ed5dcca8db1c2c68664a90b2674df99b38a604229a917a6457d)
(br 122
(k 9 32 0x635672da1c44285d0b39910ce96259d6d0e25f58d19d38a6c4c48da15414626d6d214cf05781e97a678a70a33245087d152274f712a11a11a518cfade5dcc08df95b1521bc4b85719b5bc538a135e6186285c4be9e2604bd1422e40f159cbd21ce898933c5b4352ce8ad3622de5ecc359cc097732417ac688525405f5b4b387323c33ab697715a1841f84b0c62a4598a12ce5e87f0ad166679813127b9a61460cf37e1a5671a2284d312a1e4c09e604b8ca518b918a7841e8511ee17a0a42886d19e6984e97f19e3dc698850da2e479033c6d5b4c91426d8186b3867c9f31230ccf2ee518db35e254509da0146ab91a2ae6796f18a2d4569933c45b8cb0f2b6816f26a28c67a262e56d1a247cc30579a715733c5dccdade47d6d2f4798b734c17ab69da17634c0f25d8d334a7541723caaeb69b66b419e5dc4e8ad0bd226344bb9a647c6dada7b89519114266cb780deaae1eb12094288850ca698ed1b61e408d0baab8bb3265bc7b8af13a32c4c8ad6245e9e204a5a81a62b5bd16a755896e4bdada0665895b56f2f6d381462d4e19a644c8d55c34d871961a4dc99f1261ec4f8bb1ee18a2ec5789916a7886986d3728b4f497a19655c5a8a9316314ed1b6b6b1e0e0b365ed6d6346cda12ee6b5670336ab9b62cc5b8bb19e30c798513ea6945a8d331269cd6adac098305ed77336624d316732cc18f316723e2f4db2f2c281b6b68d31dab79872f61a6bb9835d539)
(br 186
(k 8 28 0x6045e9833b430c4d85117f31e5bcc08793c409e6187b3765a8c118e0cd90ebf8bf35e31db320b05e146788438bf3422a5d13b4578c71468b4408a530cbe862824454baa6dc5f96f3020f4ed624cf12aab80492d617448ba2064be97a625572c400875bc5f98155d9b32d353b40baab8608f12ce1acd490f1860a41e8bf32231c9c91f3b4c2b12062b12ab962b6828d575dc5b821e7688333c4b87b1862bc589773243b45e9832ee61cff0ed0788b50f62fc872ce31c3b428c428f118e4f99eab8af1625dc649e60bd744b69ee06955c0b10588af67d913525b4ad8cfade2dabb97a1142baae0c79422455733c55cc31e6324c49e243c5a9a63120b939a5bc18627ca10f2548c1019f284c528c6392a305f52e21cd352604d7942c49da295570a933ac68055cb7b725e479172cda6a624ed18263cd2ada010e178c328463b36ab97a3241ecf71626d9ad)
(br 194
(k 5 10 0x1966296731e33a6c5bf35259cc79c2bc99117217a274f1)
(br 156
(br 179
(k 8 27 0x33a7544e87d087186b68cdb1a67cf102fd7f0865ec418d30cabe9c13842fa70b02744172cd99312665c679811c22f43858f2f67681ee2c469afa75c518a13827088d3a2624ad4d43440c36a57d0d9ada5fd9b38431e6cce88b133c1626799630c639e2336624ed3b203b99e549993925edb52d41e15f4e11a636c5e88536a814ea9bd1da9ab520b6b369ab3a37e6d4679d32de78db138264c6a44e8f13aad081e25799f3b6384d08ed4d58f3a207988a674f11a632c5f4db15a0cb326b69da74470b121522d45f8a36648998a189322eaaf200f17f5574d48799b624c38e12f203b470b7a7b433cf155c6f56f0d31fec3a6a43c6db1e69c67d773065ec7051f5b40ed182b68af17a0bd1e630ca31623b4658c72f6788a11e12da6f4e14d59d302ad895)
(k 9 27 0xb69c20bf3a66bc799c2ab8bb21e304468d335a6447b8f11b602d48f90f37a274d28972f631d9f2fc5d8775b411f102b6aae658750cb60cd68db0a95f4ed0d2af2674644c19e25fc4d45f9da36c784a123e43cc08744c787d031e6798d13ac8ada31c509a12ee344f10b697f14e2bc639e227c679ee03dd9d5f432ada284ad9b63b53555cbd00d1754de9b93c470b3a5e9791e6604078a6aab9835b45d813533d571763056d2340cb55c5dadabb9da07698b5b4bf1e22c4899b51a65a9ad21432c678ad1625ec5a9e51e636cbc9a536a6f4a50ab9e26245682ae5f535384c884d557176678d11e634cbf023c599dab68ceafa62cdb0b69c233cc08db1e6624f72260664e498f372ce98b5b4d89a13029a90a15a56c798b538262c899bd294d6983055d1f3b4e099d1723ccf698d5b44e8d114a2846d97d67c26a5dcc49c114a5f4ed644899831e23dcd69816556f12a019b55cbd91625d6d06643cd28bb05aada638a167c7997e2b6688f119603ee3696a116789790661d56d15acf8cb1a25889504d47934a27c66cc33262dc589891e6b68a113a6d8d30bb15e34d130cca01372725d507a2d42e67086399f12e6d97f3769a8f11a65eccb9135f4c5))
(k 9 36 0x15a32c4a8b318e1cc2fab3818acfade2b44b8a308d64d6d1926dc509a6604314478851126bc3b8c330219c418c71420b69867442f8650fa604bd70cc696f0ba2141d8570ee2244988f33c58828c438933120e26199e62811a5799e798628d131c14a678c716a604ca8c3324508678bd0d210e619961e62d49d59c186ce9c51e44a83156d0314cf3a64385f0e60cf21c649865bc578674df96f2f66e4d0ada654c090a186c6ace2ce4a9a67882da4c8da634e29973ca31c648ce8ba32c5b4c6ace3444aa0513a19d5b4853b26c4344d89812b45c8a117ec88e88daaee294798c70608af5b4e88b699f2f4cf01772cd9d1323044a8a718e5e89d1e67899217ac08b113628433c638732b45f8648471365f411e1fc678a919b2ccbb8b15b4b39e22d4509a67b8588b30f6324548a12ce17d192b69e630cdb02e26245498118651b226bc6299e1f450828c5fa170b58c25fccf2f61466498631c7985f87f0c31e6284428cb0fe678c76cc1dcc48a112610e6ecc30c931c3fb3eb3895025cc159c2a4ec9b1302c899d1711723c8b31426d9da0569ee6ed9d3da76c5a8eb9bb1b61c4b318a59cc982b4428510643c8b518a664b10628c70f23b451b3a8041b44eb8a2d42cec08e236cc302f459b225f4629a9675771672a4e1)))))))))))))))))))))))

set_option maxHeartbeats 0 in
theorem cube10 : ClosedState 279 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 149)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 132)) (Nat.shiftLeft 1 145), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 134)) (Nat.shiftLeft 1 144)) (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 148)) (Nat.shiftLeft 1 131)) (Nat.shiftLeft 1 146)) (Nat.shiftLeft 1 133)) :=
(k 0 0 0x0)

set_option maxHeartbeats 0 in
theorem cube11 : ClosedState 279 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 149)) (Nat.shiftLeft 1 148)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 132)) (Nat.shiftLeft 1 145), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 134)) (Nat.shiftLeft 1 144)) (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 131)) (Nat.shiftLeft 1 146)) (Nat.shiftLeft 1 133)) :=
(k 0 0 0x0)

set_option maxHeartbeats 0 in
theorem cube12 : ClosedState 279 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 149)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 131)) (Nat.shiftLeft 1 146)) (Nat.shiftLeft 1 145), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 134)) (Nat.shiftLeft 1 144)) (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 148)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 132)) (Nat.shiftLeft 1 133)) :=
(br 135
(br 158
(br 118
(k 5 19 0xa130ccf2965488f2c218c3887f2f63bc3c89958c7ab024e4c48c9)
(br 119
(k 7 33 0x34cf55bd5d30e64cd98a91e227c518b715660c8f0d6534a99612ca078986574f55dcca9393022d2604a68f158c73c559b92c21a62aca98972226aab22fc1aa2d5111392f4568a91e2638b196d0f55a44b8a910a2747899207ab3a574c31561ea564b1aa65849b0f51e26594b0ae97d122b18aeaee654b0959030cc1564b0b0210e9c8f129a52daf0a594d312264d518e5845dd592725b4e095e1526d8a5)
(k 9 35 0x17259aee4bcce8cf2ca65d632ce56ca58d30b904e9ad16e2a4aeb16af96725e2b259cc0ade594a6854aa62545a89b0e62bc539866246c8630302574c32c647ade5e8771522cc49816f254c08bd3045487d0e6618b55f4078450873ae24cb19bf31e5fcbd8b3abe2dc6c8a917a29cb907dcd1ade65cc797f15e5ec539865f4dc89b1665594d2b609535a61cd495f1260c4229951529c8af95b30eae9630c60cc654c398b2c65e8d954c54cb38770b7967574ad9565f423cd78770222141185d2e45705e93a624ca86110a4d43689115258cb896516a5b4a698d234d305949796e2a4a696656c2d45e8912fa3044a8a91b258c4685cab6534d33dc588156ae95b0dfaa658cad9672de10c5e96a214a69590c3304574b19b269881324a586c89101b9362d4588365812cc46826dcd2dacb8bb05989315e69ace2944f8ae97a16e174a12e44e459c599532e4368c9182558af9026782a4b916e6044d99d0b39565bcb18b908e699967a81a6624bdade64cdc95b3d45782d2cb97b3d5632c2534a99b1033c53843392254bd9a32de6995b2ee7a8af2c631cb0aba0a712e32c3b89f2ee1e438aba2f4408cf0d32455f2960bd3d4ae91a0cc9e912e1c4f515e234a595f3822f569222584c1016e4eaba5f45889529a6b407125569304469eac685d9c11827944698d5b45a9aa0b39b2ac95b1422a4ae9892965b4db0b12de52cdf92f0b49ea0b33d4b92ce2ece48a90f5364d08a157c27caeaee30e6b4ca9ab4e45782c6a695f1762bc3c8b530c7baf62969a9610b499937254cc30d671c5389b3161635c44f969102704f535232430c608a931e6fc6495eb685a4ae91a20463991354f1)))
(br 151
(k 8 30 0xcd57c478d112628c558a93c45998934a5eccb8bb5a4b096d0b08c9334789773b49a8312a9935172678cb1aa234548ab1e27a833581196030263b164d99a6c9771ea2a4e152cb88788b3102254d497d30a5c5630f227c538af2e661cb29671665f4a988f0d93dc518ab2e24d4bd8b73d44e9a5052b126e4268370d69b53c4399b22dcbd89d166254b298605b8a92be30d63364649c1102614d09713340a919a678851ea325633b46a8136624ce9b2b1831cb0979365811567096d06a8f11865c5635a54d)
(br 177
(k 9 31 0x1d930267b125dc6a9e22746c8db1de7740ef5ddb93344446c89d1de334be866ace6bd610314b3b12294d296b2a46398934a548c50ba2145888d2e4624f519a6746499133c778d51ab1de5ccc6ac27891135235e2e4b0833ca93c4c19ad1c20b895267b126758113231a1f45c8b30c53c43847a859cc398332e644a5196084319ad3c4ce8708f514a65d8562431ab0a22172644cb86d31a1cc1f4c298733a6b4f130616660cc3ac2c09b20cb96b30c6487b11a7b4c38b12e2334f11de34c6d8811aa2542a46a9715f4b0ad2a686c8b49773342f27795e53461aca1893c46988139227423c548c498e244409c214b38ec498130e3c4628953325c85c99a29a0c6324b58f118ac489d16a24466973222664296e39112e4d511129a6a4b991a0a93843c4cf1de7b48898634e59c2b89b19631cee86b2fa1fd771835c419e584be96d1a4778c71b63c47b8bf8fe6bcbb99d302bc8a5aca5bd5d01ea78ace675891b65f466836ce39cf5dc1c23d46f0a6354bbafe5b55d2ca5840e11ea6c89d2fac4818a59cb933c6388f1ee674518ed1aa788cd2ca19e31c5497d604888c788112a7a4ae8d4b0eb0a9a5bd5b0d52d25c4b098111a6241bc42aba5f429a65c52975302344cc8bd3645bc2b44799915e2ccd533430662dc338e6ecd49af2ee5f4d3aba0cd3bd6552c2ee354ef3055900572fe614c899e3246e4ed13a619521dc469e236c709591aa5955718705757f33a679912d6254c28cd2e25858d0c7b1ab485a58d6d42c25b4c896963dab02d46088b3d4548c533c6699917a444769612b2384e3993026cf51bd7f35e28cbb83658939e6ccba9692b25b4da97f0de2f4db1de5954b1595bd53)
(br 166
(k 8 32 0x7b935192384578795744f8951024444297111e5ec5497d1de6d415b2f2549c2189574b08af3644f96515a2c5811da0cf624c099731e684c88792e66acaf9870cf3dcbd8d51de5acb89e218d342b39812be584e396512261836454b025c4e48e136a354b099a0459e27a8cd15e3bc7b9656cc2beae95b2d66c42f2ae9612b6c0870afa314da8ed6a41eda502a4ae99d2e233caf9e22ba2a57d12acfad209f18633c9a9e234c70aae2741eec095f2ae1a4469891863bc7a834ccd9df364ab94b2e65fc559d119a2d6578db1ee2747786a9cf2e657cb3b06ae97d0648b97044a9712ba214488f51b2b4ab254c2e41aade8852ae5c4bd98119a314c38ed18e15e619613c46985f4a91aa324428db1023340e49ab34cf52a478aa6585692b23856d)
(br 154
(k 8 27 0xb6ade7a8bd2ee58430d6d33cdf889162264ce8c916d574c397702e58132a5dc649867697513a54cb0aae2fc638ef1ee0d111a284368c90fa2a4589e2304bc8ed13aa5867a720c31922349c8ae8cf1226ace39b337a6549c8d12aea99ea5d4d315736c16a33c63891574b39ab3425bcaf8b1065afa57c769994e4167604bf98531a6457d2c2244ce96d1923d47685dd6f31a6f45bd395755702b53907930c3b8b11a2324678bf2a4638ed1260c73c2574b799d296bc9b12ae428574c38c72965bc699a9126bc97d2ae5a8913225b4574cc9575855338452c19927442981182324688ad3d4b59bd2da6240e6624648d115a6d4b69eaa982f5393dcbc9a636c0c7376509572a634c1e4b91925e55d38559)
(br 169
(k 8 23 0x5e8ed1aa33c788a11b205e5115746c8cf11631cb3b326acb79c22da26caf8c12d2764e18a50275772226bc2bb7e1fcb79653bc07f21c4dada57cb33d45ccbf9b930a59cce97d31e1a4ad9852d27a4c48a92f230c4c8bc95b2d25c8d91b90956ac599891167ec5eb16698a50312d6b161825c9a62944099e08b33c5289d0f22b4519691822acf1061975334ed09d3125ccb49d91022a4bc8991e22be6242b9cf2fe0b2b7e5a8ad2fe5586317ac589f1da77857c1a656b2a675792ce3b4e13d416f0feba95d2c226cb99de17a55ced1b21461426187717e31c6c8ab3840e16acb7a032ce624ec8a51b2619eabba721de0f52de698bf05e99a6387abb270c5c95b09a27c678a53129c8699b236c1a63645f8c336a31d392da73cdd97938559)
(br 181
(k 0 0 0x0)
(br 171
(k 7 18 0x1e22bd695b4bb8c52ca2a432cd92f6176364f71b64447696102e4658af665772c257ce11792ca614cc82f25ccbf99d16abe81ee47aba654beac217eb78c3384384b09da1da78813ebc99621c478af19a5ec769692ca3dcf55dc3322ce5857d19a7085dcb29672f6b79eac0a725c40d33d5392be5e4ee9bd2da5f4b08d10668c12ba469aa0cd52cb28d52ee294db0675392dab797d15e5846a97938559)
(br 172
(k 8 24 0xaeaf667467a964d8d31265ccb3826ca593a774cc85289f1865e4b3972316574bd9862b43488d372334cd88559cda9652b609d62c4288d15a3356f34cf52c25f4b68d1033ab6979312274f719657c8d3545dc2cab6a9667c699672e66d8302c58bf2fe34c6599a5841aa1a4e98c93046587310e4e44d862cbd30232cdb2c22441963d98e5e40da359a23244e8bd2ac669610862ee7b8c714e26c4597919667c3f95ea59730ba98b30627c6d99a0b79865e8cd34cb08d11aa5e55f3bc2ac4e4439732225ecb78888cb694388c91a6668285392222bc4297734ac0862d392b42bd7d111196b6819a558c72fea58c91ea2e4b995f2fa5bd5d0bf14e284172a5aba5bc45989186354699b25e4e1)
(k 9 33 0x1967a8c71ee28c558733326046d96510e05999711e20c5dad27b95f1462ac658b49de6143256518b2ceae91118b1066e4c297f192b4864aba7795b2ce24cba95f2722cc6c8778d11aa658cf3d41967a8c112621cc58cf1b6cf8574669de1de658bb0fe364678db6054b0ad34c17e5cd392223d46797d2f276803dcc73658b5a43f8a11ea2ac628bb196444cd19e3b40cf3d4779e236c63abe1da06ca72304c08b11922ac5497b2ee789eaad8d301de32488a9663c7aaee668cf1a6b297d26c0bd16e669b21ea768af9b634c17752cc4b7ab497d15f13a2f4b988d1aa3145b8d31b6ae9112e4b09710cf152234be8ad1321567787895d1961c4d50774fb9ee5d4af8779ea32c354f49815bd691b96648899a3b4304668c9312b2866511196b0ada0f71da2fc6d9990af99e2dcf5316585391963447797d2e25283246888b3bc4d8a916667cba8d91960bd8ab176b49d119644577334678312324c1ad2444bcaee2cc166b499a70ccf8cf19631c3557d302b68629752da24c679b331631cd097d59c1695dccd19e9c819a7796d5dcbc93919e31c3f89b31236462aca584af15f0ab17231c7688516a1731e55d1b2bb88f0ed15ac082f2674ab146c581ee55b16354d398d3021222d4bcacec48344c08db17269cab222364664cb1aa31d770cb1ee9c9ab039e6955d1ea32c5aaee6246788b6655b32e2b6b78658c09832f26855d17756c6a9ab2debe95f52c316059d1162d5d1dac497d2bea58d35846642b6cc9a13165e46a8ad922c48bc98160c335612be5f56d2e2708c3))))))))))
(br 120
(br 165
(br 102
(k 8 19 0x57cb69991a63bc3d4659dd2f6314b186a84f9a223432c689812fe7796f5dc3d45fcb795d5dc45b362ee3bd2f1a61572ce2cc628ef3ba364cf1963449796f54c196b69812ce62c7a869b0a7a55f07797f19233a634ae9b255d772b660c9786cb161b2c0b42b484d857d8b2f660c289811620bb1a2e09972ce5ecc18d52a6b69635a45082d2b187f57c629b233a6483446598110ab4b42a686e56d35e59c7780af2e5b95b477b025ecaf957192365610205c13aaceaee664c29b95d46999f1de5fc18e4fb1633c2d259d772bcab82ea65d53306679ea58539)
(br 121
(k 0 0 0x0)
(br 118
(k 4 7 0x54b02de97533e5e49c89d)
(br 82
(k 5 16 0x2a54d604ba9791424e46247790a1b4349bd33c3e9992f219e648d92722d46097515a274f5)
(br 122
(k 9 30 0x35633cd30649a6b38bfab62ba33d5f1de60c15f5758531a12cd398703499e3bc578ce896614675e1362bf8678af096b3ac630a1672b6ef987156ae9c133abe8adaf62b6615b3033abfb062a4698d1574a999715d57cb397b392c596f0d919659caf87f30e56d770ae8c967ccb9831ee5ecd9867ab654cbb86d13a614b78cb4d40fe2acc399d2b62e454aba31a468ad3720d11b46aa9ab685b5ab3162acadaea0af9b35f4d518b66c6c98329a32ea98a914d1525f56d0f4afab1814e2e4548d2a69a21a26796621c354a70e21fd0080d2478a734c9d0d132c518ef08d2d4579c106aaba65ca69c11a22d4d915a366254ad9852e454b121b23045c9851a215a6a867aa62a5b90bb15e2cd77077aee354624bd8b396f2b66d49e8ca69883182422b186f4ad614ba9920c599759c4d99e3bc316c4ade60cbf9a31922de4182bcd11ee2ecbaaee558778c918232ce08a92c56906a833c648f72ccd79bf2ee2ac77afe74c6758b3b2614adaba0cf6ad7515d152344354f18688d5162bb99b2a634db941216a754de85d27a19e3546d715696a426c659f93625b43f8d915234cb38ab30e2ce5fcc399d63419ecf9632eead85dc6aada1523e84987f12a26c69833c6995b2ea6f5008ba5c89d152364bb85dc6596f2f65b4779122bcd5624624ae96f12a2a4c19c5325690678d36e53d0cf1921f4ad8a11ee32cbba6a2059903bd89354648a316a1fc78cd915219254cb19472fa6ac6a9a60cf2cca39633c645c548ef57c132c4879156ce834d5f55c62d7b06a9a621c166afb162e4558b107d192214588590da2044699e0fe28ca98b119e778f7534354ce95703a26a9322a46d5745aada1892be5b5530f6ba8324a913a5b44697716233c3695d332b4af21a22b45a8c125e2ba534174b91560af972a6a5e5b49e8c133c2545c962c081692be4696a4f45c8c12ea679352ee26539)
(k 6 18 0x35a2c8af12a534468ad10a1895b4a911ab49852725342e8a127a5744d85743492f2d2c489b10a2c49eb026784bc469526889919204a95b6255d25e4f4d9))))))
(br 156
(k 8 22 0x28ccb2e63d4b09ab12ea989f0ad97932659ccf97d2c67f89b10e4f4568c318a55c9d8bd9ad2be6d42c628c7f996ba99a768f7031cabac61fcba95b57c518af0574c328c638f71622bcc503ce624b79ea16a61ac6a98c71ee77935032e778c518eb1aa6c5806718610c608950c6b198b32a77aa62b658cdf9b92c230c499932ec4d8af18e7f99e0cf574c68f717231ca997503d44bb0e5d855cad92e27cc312a2c6678c3963116254c71e6af827c639361fc5784d0c63cd7b05d4813344a84eccb1ee31d5d31654c4984596f15e61963314d903655d11ab1aa6598a7146634be8af0b914e3bcc30d92742a67a8cb30430c5798a2b6568d697537a624ad962185382214cc88d2c25746187932ea99573343344793d2ac13d2f2b198754cbe9611622bd8b1e64d4d3)
(k 9 32 0x1b4c516a1f5b92a45c95d09a674e082da234cf664f5162199574c94d40cc9867256d2ba284ce98d4d5811da3646a8ccaee1a635464a8e09f33c698d54f4a981866c8d31a22ba648cb2ce02b44488d5c5a507a644c30da59c4299d5b5575341a645cb68136afaae5ecb698d0deae9531de7a814d55cb693e2c4618ef1a67ab026a4c596f2ee6547697526ebc85d8cf1de2cc9ab12192344f2ac20cc9723645b4418f755d470b0a8ea981b910a1a44499d302b8ada764698d11b2aba9a3bccd25e17b1dacc8cb36657cb697d12a2f25b4e897d322344549810d92f2bd99f02eccb182bcabeae9970a92ba754d09a52da334768ae9023454d0c095d30e68a6a18a234578132bc8b51123447a8c1574b69611226a8cd27a1bc3f84f87b0fe334c096b3ea6bc54893102264d915651c1790fa3157734e67c7a9911a224c9b9aa334ef31e7b8b34ec30a674bd98f3b22bcc310a2947a8cd302634181694c37d430d910d119e674c92be33a344d911a35435e618cb584635532ea5e42a662a6e14d3d4b98cd0cf9769d98157497ac609f59c6a9810d31ee2c46a8cf2be0c31ee5ccc38f5362644be868464b66b39a2204694f687f2fa2e4e48a9704bcada1a1162382b6b867b4c6b02ab81a2578b509e1643687722e19c4d8cb5b45499f0953643f81c32bdbf2edb30c38c12ec08f2ecc11b26187f57c15e164dc9aa17c479892da21c498b91523cc3787f1b22ac334ef16263cf71669d831eb695f30c658cb82ce6197378cc50d15b4af99d1023554d2f22bebbac65bc1aa28c6c9b31ee1fcbfaaead87056d2d65ccb889d30e5e43f89f54c4ecb89812da5dc5c8c71b234d3d25eb48ff)))
(br 118
(k 0 0 0x0)
(br 127
(k 0 0 0x0)
(br 171
(br 124
(k 7 20 0x54c9d0fa224ea82534a5e98d3322d4b19ea08e8b93142e4d315a2349b8a926a6084eccf98a2b4698a95a49c9ee172584bf9a22fc09d96d314499951225797b1722d4bb1a66a8c91392c25e4272c096315e3d4329a651ca58b90d33446286346d1a66d8d5186708cb0628a93026187f13936c0c3274c6a7269815334c5498636c9b93a7a8e10aca6e34cb493b4744754b17632cd9)
(br 112
(k 8 24 0x9bb025ac698d13823d43e96708d3022fd790bc97e5780da214ae9465f88d1262c43c8911592c663cbc95d15e9b96105697e2bc468792e45385f4c69771b43e85b11a674ae8793142ee5c88d31a674b386d2c208f172bb88d3143d9b6054af2254b3aa61791f459d81336564c2afa13423d8d11a574ce9a69c8604ec9850b62bccd8b15f4c695d0bcaba59c6288119e1e46a94b1612f2354c796b2e2698574678d3665353dc6496a0b895b2de135029a1474b696b574bb8cca6a244ac833cb79772be1b458cb531abe8bb8d32a6aea72638bea9a2b257c5482b4db31a604548d11165b4a68bb91d162534c7159354b789c8d534cf719266865d5336a2949ba721b4cc93b2ee51c30a7ba9625461ab26c4c88ae9390da59d812222de4dce195f302bc83549cabab089c93b1aa5e58d04d9c312a6a9815340bca6ec0aba654ce96731a52cda96f474d9)
(br 106
(k 8 20 0x23c2b9762fc638179305995b4beaba13b26cb528e5349b8aeb1a15d5e4d90be9365dcb397905e8c11a25fa765356907056970c9b9d31c42ba5dac204ecbb29665c4f9a50b21bd690e21590ae5d8f22844c93a2b22349f2ec6786f3fa284bc8aca6e1a46896304c8690f25d98f0969d94730415d4ec9b97e534a59b26284ec5f98f26cb18110d251ca68712c24989d95d2fe344538bb2962b4b094d18e1bc1692b265d3b29a51cb6b3e5fc284b91b21bc5398f314db067c8f574268cd0960bb19ab49792baa680916fcbf99e4d9c752cd3)
(k 9 33 0x5c8bd0d26784d95f17933cc0a725bc1f467b8e17933a19eac96754d6333e1594e4b89814d40cf474b290e15c37a0309671c4e9b311aa385c88f15209b16aa9a724c87329a08f54cac97f1761ccb38a9ac671cc082fab4a3a73cc799533e58c4e4cd06fc8f2fe09c2b936274e386f31e58c3999f34c60ab2604549cf10a284568a517a0bc972ae9ea5c4bb96519aa38ae84f97714a5957d19a56c4e4c998d36a1a4fa88d37e5dc66b1e9d85f44e93676cd98cd2ca6bc9d96333e63cb8b2e0a5afa234429822f47a8a519a302c799d2ce1815f4669bf4ed6d0bf9672f2ac96331a5748e8a508e98d6645e95d0fe9d8ae94b2762f56d58427d4d0ae94d2ca584ca9b3272197564c695d34a5849c99a2feb18bc95931e3353b315370bb8f55f4ba86f2fe33cb0a6a7b8bc97f57cdb0d197f17665d6f2ca614af9953666f4c697b2f22a4c08b50af91eb18ae88f15a734b930c1a33266acbd8bb2f4548cf5bcaf011eb68d32e45294b29a204b093708f4d46797f0b499a6299d36c5a8af344648bf1960bba7227c8e8388790fe5dccd2966294d10a1065356d09c91d29a679a64d4c715315357c3995d34a5ec578a99a636c5d8cf0d32e417658d5f1529b82f53b23a51c5494d2ba3342f4c71375acb78b91a21e45299710608e93e1776647908e58c27c6f314db12633c0a693e4d9372bcb7826d3b1722a4a68c713b2c2bb96307949b2c62753b264bf5ec172534b38a31122545f99e63cbf9390d25844c8f52de1ccd33dcd9))))
(br 165
(br 136
(k 0 0 0x0)
(br 108
(k 9 28 0x5dcc73846d8cf0d25ec698679ab30e30457899594b0867ad26141536b5612b62d45499b0d261c57cbd8cb3d46299a1b634c6097533e33d8d058cd88fe62c4b8cb36cb78af2744f8bd09e8e15dc4984736e5845a4c094d30e584bc8e1126978b0b4e04098914e2545aafe4f45fc9eade12c7b0ba15c5852f1720638c530a3449e8a92bc3b8f60e1584c49791ea674baa5e214a50e118a5744e8a912e2d4688f51824c85785731651c2792f182344930579611726298b34e0fcd98b51265e829423a5657f3165c9af2ca5e4c517f35e3356127cb332e03124bd633841bbb66fc458ba25e4088504a9a55fcec8210565788b19a51cd518e69c5998117a2a4428a526c10a244b918ecb8c133c05cab25e4b498a624ce9650e2604638d52c21424d85f27cb1810a474e132e27cb918e2f46099e6d85c849862cb90fa1349b0ae2a4318c08632cc6399e05c8a925c398f51c20e65385f1bc2cc2f99e3456f34cf717601aace95e534ae86f2ca31cf7070cf79ee57ade67caf8664c59870fa22cb093e5bc3c8b51466692f314334bc9611fcc08cf0f715e698b495f0fe5bcc09cd172614ae8c92a432e11c359675a45295b142302ae8664548bd32e36ca6ad2594ae8bf8a5366575590fe56cc502ca37ade33d8b36669a3a0a55bc668cf0d32e4b29ea79834c9d13e3545e84eab21692ea2856f27a194dc965474f9)
(br 101
(k 5 12 0x172b78c719a634e1156189384af16315e7c82c6b79991f27a9de3142ca3e56f3cc2b6b79972d261559)
(br 112
(k 8 24 0x34c4a88127a4e46788f15e16a7c83f22e2ccd30d315e1f4329520f92d4519c333e0fcbd8792e41525687d1a415e5989b16c3688e8a937a16cbd8910da674b68a32b242811d2549c84526a2a4f72bccf92f2be5643698e3bc5dcc73165f43126396a15453a7a5e4398853565fc4f4558852f25c92f1de564a11a236d8129a02ee474b512a114c72bc0c747457952678ef0cf33a5dcbfa110e256ccc94236d812b2ae8272c08c0ab2354698893dccd06790e6cc4d96315e5dc3d8698604d35e4c199f2ee9c8812b23bc34cdb29a3443bc578cf2b2ae8b1192354f5)
(br 124
(k 7 25 0x16f2d26ccd496305a184af8655944e9532f4c688d27a18b57ca987f2c6194bd87315624c9a982564f505ea3a165474db27224c9789b2c62bcf702bec59593d4bf9dd2f44c88911a1f418b594bd6b42f56301bcbd132c5982584be93d1623153934cef14a3446a8c9)
(br 119
(k 8 25 0x5dd691a65fcbd99f2ea324c08d107b33229c4f8732a65dc639590acb3a6a8274874e5532ca2bd592da12c6a9a60ac9ee4d96f33e2d4cf13e5dc688a718e1521ac2c8971ecbd10631631c3f92f386508c519205dcf75a4a987d2f4568a1192314ac99f36c2a623c8722e33ca30bd3cccd0b516f2ca234a980738e5a409d2f2c59352b219539047a72ba95d0b78690ca5e5396b42ad812f4316b295f27a1cce39352b27985696d33e26c538ab28e5fcac9792fa194ae99e6982cab798734c3525a4ac9a65bc439561cc4e99918b2d25bc9e95954c97977304588594ac91a578574ac9820590fabf94d2ca5742ad775a445989169244d51a2023c4b9c32cab48d13dca98a31322844099f1aa5e9b63240cdb1647ade61cbf82b963274c08468af16218b5a45786335a74cd78a111e70c6789131a6a85e8cf5bcf7334f505a99e3346394d2c2624b78c51a22bca5)
(k 9 32 0x19a165312b781c15bc579b3634e78bd1725ecb4953594bf8a909517a2a4d88594a9bd2b497b57c5a4ea8ad2f66b4bfb124d417b2e4b49bd3621ccc6893594da8a90b298517ab78af12a56cab13a664bf9a726ac085bcaf9892ca1fd9d2f6774ad985564f505a4c999e5fd5314661cd896f33269cac89934a172c487313ab18b10594bd5bc3f87730e59c398474690c590ec48512b226421c5cb8e17c39837ac613c0d2b799911a5b4b911215c9c8450d21c45695d0dac494d26a5642e4aca8e1822cc348890aebe8650b311e254ab33cbd9ea16310e474f52b2584548c724c4d88e94734e0f533d8b0cf58ce3afe7b99f34c5084d46685a5772c258c564be99e6bc378a518e5e833ccd2c65644d969594f7034c548a735a65c5097229466935102634a98bb1fc1652e4cd2a64d4c68a13122046891728e6782f56931a2a456abe1815fca33d4cf9b63241365bd9d2b2023cbb33257569674568d117259cb2ada6ac03d4bd26cc15b5790b497926c7102bd775a4bc8cf31c5b5611e636c2d45085798e3cc6db120b4ade7a8b936624c5a9a730e6bc5bca699a51cae89b18b2c6bf9a605c95e6082d2ce95e4e98d314d5)))))))
(br 105
(br 177
(k 8 23 0xbe885162364639af1652e470857d9719e1ac5d831dd378c2c92a2f56f18a3164788baca02f4c331cef1b2e8828cf52ca5a4b7885234274568b92fac489e8214d95bcf95643e4be8cb0d2235610c48792ca7bc5d8855bc2bec598734a614c89992b29e9612faae9790ce9b959cf5624708c498e65435863af223c5e8c51623127c98f2ca5855b4e46a81fdab33a63c31664cb098530eae9d932e6c88f0e7aba2b49e8cb9361dcdc81bcc796965caf97a0ceb9ec78d599733a5bc2b95f2d45bca330c6d8598ae9792ca12adc85715a2f4b513619d65cb29792beb48c59af28c6c99e7a816a65c8f22e1f4bd0a32de3341a4bc8590925e85e9b67a85717e32c5885e8b115a2fc658911945a5590e631415f62ccb91e26c518cf19d17a4987707a8bd79d7918a5bcc318e77859d9718b19659c599ea36c2697d13d2fa709f2a991d0ef0b91aa189365612fabf8c4ace5654d)
(br 142
(k 6 16 0x16ac597d3627a87058b604b283c9dd6dce79ab2b618b3bd7b2c2a39870c0b165856b02d48f3d4d58d935a5856f)
(br 182
(k 5 14 0x1a26b4c39713d4f295b18a5e4469670f5674b587a94719ac0935)
(br 180
(k 8 27 0x3d433e21d5907a8c75ac54b122ece2ade56c0f7b9ec598d3367aace2341e621d6f2ce1594f426c9d62cbd2ea6e4ca83e559364c28a931e2b2c48152c59b5234b916f5945a8ad31a6f416517a644d098913aac9b15bcde86258b59c4d987574f506245c99b21cf51b2ada7202ad8b19e2345e97b10a68d6f2fa2b4638ef564af05bc4d93aac9651562e4569dd37a6345bcec8bb5741596745c98f32a57cbc9eaad83024e98d1567c9856d46397d065d6f3b2ac9de36cc301ea6047bba619c678cb9e62cc4297b5bc5bd5f2b62b4c29b5564cd0ce832847322134338b535661455b160558bd2a58b6e4c498f61c674bcade5740f51b2c8879196594beade26cad8b91b6acaa65843d54d)
(k 9 26 0x312594f52f62158b5bcc381b26a9eacf8594cd8853d5670b3b16c095b16f2b64387a93658446816b62cd9302c49592e22a4469c21ea3026bcd29b917e21ccc99d15e3d4618cd2fa0f331270c618852c251830cef1723dc7098e03cc3a9f24e8e174c5c8bd1761ccd90388f5166384c485e9b2c58af10e67818e365cd32270c469fb16665cc4b1621c675bc3d46c8ad17a69c6398b2fa3cccb8302df99b4f4594cd2fa2756f5ec0d91ad8b2ea334be87f11a21c2b47787918e3cc708cd2fa6257b57d590618951e6c48795bcf515e594c291711a0c58c370c28c8f176b7ab21595bc6c84d31ccc8b7b4e61c11e7a81eac4b162bc6199911aac8ac98719a30d650c3b16aface584beaba1b234e584e103027089d5bc5d9a73645e986334334f317f59404ab86618875bc6795d2f266cc79652be13d59cb298738e26caf9a72b26a4b93d55b4e467405e89d3d47785eb0238456ade518312ae9eabdab2634be98f30e4f5350cf0595ad386bf867aba69ccb8594ae8ab1b6674dc985049b1aba8a337e31abfb1671cc78d90be70d872b659c2f2ed9852ca364e3ade7a85bc4d9971b662ca30e131c2decb9b2acaa60f5302e097b0c596f2e4478ef36273d653326943d4478f316a6a8ac99a5c4b081d1364b96047a8d519a2d4e111aa382e49a97b2ce708316b39ea6058918a67462cd516b5644e8cd11a5954d)))))
(br 93
(k 8 24 0x9b1865bc5484f8af2de15f58c5b99e2a4c99870a136d37196187574e193715d08f574ac9374ec5e94d3149a9972dacf8d995932e1f813eaea7631c9bb7e13c04794631d5d2a45f018a4d55b67d395d4062afaaea7656ca6ad2276564a6a0732e5b5630cd2c25cc9bafe2da21c9b99726a6784dc2f64f89d1261cc279a70ae2fc668b926c2d48f2ce17e5845a9875b4564cc96939e23c2b2578811323c8b92da624c54ec5b8ac9892ee744d49632c26bc5c8b3ada2765a8c74f44ec564af2fe2d266a9a6a92f3dc364f9)
(br 99
(k 9 35 0x1c258cb79aa334b88c10fe5945c89f0314db33cc38bf2de2cc604af062ab2cb8711520509b665cc5152574cd030a204268a5364bbab266819d58dad2b26c8792e6ae97d384afa720e14e4668c11a2294ef00de6295d364c48cb2fa0c596e1fc508b314a1ec1025a4b2b82574c5364cd4e4548b79650e21fcaf1a2354779e619a69460a3a5b45ec26cb38c113e4dd592b62a42ba9cade2fcd915256c4d99722e05b15c4d8ab0661fc47aee0d95bd8735605bcb39eeae92a294ad89b1ec5a85747b24c0c0b124c96a2a4af04e45f9b226cb388f0ee2bd7716ab191116270858c5999b5bc579963242d656cd916a594609ab2c66a858c709ee2fcd591738261ccb9b65b42c2bb98957c0450ae27c529b25b95f3cc1c25955d19e7782b25748b2eeb795f181312578672f66191d4f41814743d9655ac1793651d56cb39731733026acb2ac6302624519cf2f658d595342de6256306753d58d5d2c215f58d792e663433a5cc7f316c3aa609eaba56ca68b1384798db17a9a92f)
(br 102
(k 8 22 0x2c29d8b926e0559c2ac98d2ca0d933eacb2e2a47786c99933a59416e36c70b4a9d9c11ea0b56646c96160433a1a4d90fe2ac9b8b72caac82ad3b1b25649ba721773029d95930622cc397f28e2d4ef0d495933a2ad4732661cc6adaae81a4ad8e13641c94ecd93d2b08ab0e1156d49711de0d91de3558b0fe2fc558e12eeacaf67b835633eb68b52f615926cef51c1772e4b09373023d55b1de9c96b3dd7516736e62cc08d133e36c62c6a9de0af62d870779ee604e199730e56d390d0a7636c599c134a77c62d67356a695f5a40c51663853915d4ecb398f30e7b8aca6e1fcb398f2fe33cb699730e7b9b606da727bab622c6195f05ec709b2b09b133e6a4b88ef152594c0a9a32d6303847aab23ccbda721c26896d1aa152474b69611ea365472be3bd6f2a632e61c398b913a5849d89f17e2bc6297b065d595bcf31b65192f)
(br 96
(k 8 27 0xac9810bf04798a5b4db1a29d8a39ea5bc35451c6883d35a164bc9725bce89613644ec2e4db17e2ccb296f1b29e8364b7ab25acb097119e3453709f16e6b43c84dcc096127cb917f33e61c1e5472de4dcd51a2bd86d8b905c9594ecc536cbf8bf1662449e89317a2bda513b2a4678f532e2c5390adb3e9a9ee16e6195f2a632c04eac6634a986d17a1cc538de27cc30ad9b67b8af1967c8ae96516a2549a97d1561144f8b105bd694f4d525e5e4a38ad14e09b2b25a4cf831a5a59314267cb1aee51cdb10eaea76314688564b48bd28e2d413223c4b8951ac9b1a22849a939574af122294ef)
(br 109
(k 9 23 0x15b30633c5298f060cad98f1bc3f9ea4ec9717a047a766289a83bca30fe6c4a11026944497a0c4b3e4797f13d6043797215d1ea67cbea764dc598ad062b3ead9b126e2eeb386f2c263cd993a214b919e1371722b4b0ab64f4e1051a6e5dcb093d2fa574e19672ca64c9dab218a2dcbf8ef25d3909baf230e047a765c98b2e63440b923d3b31459b3e3bc6797f13b2ee6353d5741fc628a32da3ccdb84d97d2ee21479b023443d57151c2e47786d19e3154d2a41594f45e9724ec1892e46293e69c6885cd9f4dc5e9615740d226cb0aba29ce11aa1bc0b33855d2ce2dc5e99e63ccb9b20c54e45c9b123a4ecc7827663c9b1666e44291e3bc4e45187f564b896d19ecf98d18902f4b691e6046896735e2dd3b19e5fc9eaba62c7c9522fe3548e9972766c84ed8719e364bf9ab2caa6ac60549de5e8c52da33c6c98935a1b2624d78a515a314c786d1de5f53931a4d57502e46cab29c8a92b66646a9612da3bc8e83127646659f3023446caee59cb6aba5653b167534cb98f5a4f7)
(br 156
(k 9 26 0x362634cf9a72fa2a5772fc2fd3711e2ac3f87d674569b92fa1b4cb8b73864ed5930263c734b096532e5bc05096ec09f2c486d27638402fda55dd613169daba2a4d902e5632de65cb702deac98915e59cb70b0aee5f9b22acc09c2234568a905cab25e98f2fa9e808b172574a131a584bf05cade4dce199f31e5846298d3643b9c20e12c273c4e9c32ce5fa760a12765f93717255ab60a15bc0deb792e2e4539bf31e06757f65d6354ccf80e15bd812c25e46294654c5e97b2fcaf98d2ba27c0399c2c08c5564af30c0812745bcb73e4c286d37268c4f81708667cbd89b30c3f8b90618b92ca27c26b5a70cac93b2f6ae8a900dec497739e5ec4aade6189b0fe27d5b2be54cd93d40b75bccf97b5640b75656f33e5796130e26c15eaea762a4ad98f2be7982e58917e27cb098d0605890a333e3645cab25f406cb127ab5aae9613dc2b22146c9eeb19c22c45e8c50e154c9a809eb02574458ab3dd5b2a65f4e12a4384c30ec9812c27b89f2ca2c46195e06b55d3856333e604c68bd2ea2e4b51e657ccf0bb8c30ca22cdc88509a26cba98d13a519b334a5846295f2761631529e9f23cc1ad5bd3d3024ec7c95e65831428c5f86d1ea4ec5bab2584e10ac9465e9652d22c4ef)
(br 78
(k 7 22 0xc59d951cb996b3361fce89a731256c5f85bade5842b28e87913624d370ea96e5ed3d0e896e4dcc4ac617e0bf2f49b05c98b6bc4d96b2dd3b13b3565bc478490d251cbd8ab2e6579e622c5b93d11a58c4982d6ac9b22d651c279df39e2dd3b3a223c9b35415e27cad9470fe69cbe96f13d2f44793b2dcf51690490c25a4ccad651c1562dca3a765cc7a8f21872dc5e91e77935)
(k 9 33 0x1772c667c4d95222cb384a88f4ece083d0c22bc474cf0ea62c9a94d27a1f4a906795222c168b70a95dc578450fa5cb020a1316c4885332264d4b8e1345347042f69d8af2acbf5ac23c2fcbb87326a5f4a688f15e548b930e59825440a7633dad04299908a1f4c596123a14639b02234d6b5609b8ab3325dd812a4bc9ad5cc31267ca39634dc40b3a1e41729d98a709651693d42a47a97a0469720a35343697311a4ec5796f2a4e134411e5f9e65641734dd7933a59cad87b2fe58ca69d1033d9b3422cd370c0a6ea39832ee5acac87b3842553d06ada551cc385d39e6049e96e5a419e58c688bf2b62645a8c523a3cc4fa6e59c5b813e9b97e59cc38b74eca6b122764750396331227c7a86f5ec02f658c5726d372fc628a73845dc5f96e26e3787b1e609b4dc3129ba7a172a39671a25ac3288133da70c51522049e83d49f2cc137724ce8bd12a4da072e673cb38d10ca204a399e11d14c7097719e6249d96ec5829a0f6b599b5fcb39733842ccc59675dc2fd5b09eb126781a4b32c69b8bba8e2f47989f016e5ed773ccaf0384a36b4b58d113e2dc4188b126604a38b92fcb395b4ed610316c4859aee204e89c25a42dd5917758c2e4bd1529e8c51a20b75647a8a91c2254b0a8e23a79ade6c89d9591426c4a385791a4dc4b834a624bd9b222ce79372bc0b5a765a97a254459472fc33a9d9473bc4f858d7f11656ca399e09d98a6c9791de33ca39591ea3686fcc3a764f4ce93711626e678c61694ec5512e30e4dca38af23c9b0509473144685a49e963364458952765b815ecea76778f526e3c84d8b92e65a44487935a25c5e956344d5)))))))))))))))

set_option maxHeartbeats 0 in
theorem cube13 : ClosedState 279 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 149)) (Nat.shiftLeft 1 148)) (Nat.shiftLeft 1 131)) (Nat.shiftLeft 1 146)) (Nat.shiftLeft 1 145), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 134)) (Nat.shiftLeft 1 144)) (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 132)) (Nat.shiftLeft 1 133)) :=
(br 135
(br 160
(k 7 21 0xb4806288d1aa678d158ccb3c45e8fd2c25942a67e9b628476859d5339cc330e56c9c85e4b69673065f4a935a0ad2a4c99b10c21643aa5486132cb39c71425e9ed30e25415eb38a717e3dc3e8a163c398c719e65c4598715636c69833abcb3e625990aa5fcb0ab662c585531ee634bea7209cada5e8f72d659c15a30cbd58cc59b134a664c69610bc8a13f413967cb188534a6657956c628b1ace65ade534e1)
(br 177
(k 8 28 0x30e654ed9532c257c618770db18619e57cb08813a25b419e4d97aa681995b511334678a130a584d88a929a2747eaa6624ed0bd96d30d571972be1dcc79a63146a9590644b4a9a284349a52da1eccd02f4d3334d51825dc549892ea3f4f716a2bc19a6589b1da1aa6043022c4cf3340a918a678cd30ced30ea684d9ee27aae8b98cb56c0ed33cc31aaab831a61aaea99e211e294578d312a6142c8c72c26945c8bf09b1ad0db18e26ccb8a92f6c895b2fec09f71921a76055d284c483224d95250986564ea9b532a6b4639530a96c43e8285912f4d495b2da152d28d511a324408142c0afeaeb820b9b22574cd2a67c4ff959122624649bd2ae63d6718a708d1)
(br 166
(k 8 22 0xcd30ccf15f3bc5f8db1572e67b8b38db39d691da2941a62bd571cec0839c62881152b48ed2e4334698b92f65cc5b8669b6604ae9813b665cdcad65ec8897339e2bcd79791b677855ccd214488ab855d5d32e6957b0176648d573c9d5ccc098339c5295b564c686d8f70fa61cea8509a539a60cbf8f0a1118e34ccd05e8950c315e1eccd18e624a1604beaba1863dc348b135ac68b982bcc39421e55d306624589520f70fa36cc3b02ca8e0ada314e1)
(br 158
(k 8 34 0xbb8c13626e44e9a533e5a4bd334548ab2c216d272669da24cc78fd1a60bd694cb316654508cf0d52a678833a5eaee7b8669b62fe73830cc79112cab685bd6d3b47b96159c5a4c58cf31e61c7e84d9b65745c5112ca34c05e8cb1225743c98713eceaee60c538db1a61accd12663c889deaf82be2f4cd2725f47e9613b4b28d50bb99a778f729416d334548c11fa584ed0b8aba739d332a6bc508f72e41753b478ada2dcbd9651a6ad8788e726a3f4698b91de5782ca3c55b2ee3bccd6045943526045f89d2f42c9110d61dd6f19d57c334a515e16959c1b959d6934c5b8ef26a1392cab3af613a4e599139694061982b38b92f44a9992eec085ecbb1a633c9aaba54ce715d2d234c388a51de6e46d8b93dd59)
(br 169
(k 7 23 0x5bcbd3bc7682e66d97717e6ed5d2ce6544e5611ce644b78644c355ce12225c4b28933c44b9bd0e631c648791a63546d8bf2ba3bc0d183f55c875d46d9ce1e25d56f0aeaea5e8e10ababa3b4b932663cb2ada0b2a6ab78932fe36c88834cbaa72184399992d25b44b8db136324ae8b71de5dcad8d539c5dc3f8d31b61acdd99a2944e4bb96f2e655c21c6999a644bc8c938559)
(br 172
(k 9 30 0x16d0604cd34cab9650b617c52ace5fc3899f306694b98b726a9c8688cf3725a4d29c92fa584234b90c61fcc19829c817a61982c08619775d46482e53557409a88559cbd4e4e186b16262c6497713a0c155cd12bc0cb98629c5daae9aaf60af2f4cd97b26c4e4ba95d2f213933c5d8af1923456719313ad382ec458b312aabaf61672c59733e62cd316e2f634d5b39c2bc7b9aa5acb795f0618326abbce7b879d572b632cceb7a73c2a88b1a60f72ba5bdcd244638dc99506a1844899d39a57c6397d0aa1acc587d6ed3907048f35e62d3969413517a154368af284d297d4e58119111a31cbe92a08d10e114588cb2bc4888b29431c6d8b111a32c7919b15e674bbb323540a16e5672da31cbd9731365bc2a97739a19628c5f8c30d633c4395e0bd604bd96f196698f7334649793840e6618bf2f616c18b3225e85b5bcdd9b33266e4bd9a608730ce8aca17b2ba1a4e799930d7309b2dc0d323c7b9735bcd135e17333664c5b9bb334cb0ee384498db1ce2bcef)
(k 9 32 0x314be8d232cc32ca63cad9830518b31262ce669872eaab98115660c3c89518e788b116e444648d517201e4be88d2a436c78a6a61cba8b38bf19a6747e8c534a36cc32ee63cc3a725d4bd1923542daae2142fcba926062a725d5575856d18e1dc509113b412e628d319e77cb98be80f2d999b4e565182324ca9711962e45e8b359c68825ccaa6a2cc4c9652e226cb399736ce71ee0c359c3145a832ec097f30e634bd99b59d7d039cb6b662bd6733a724d497b2de26d8f3422841eeb6af25dc78418ac78d9861ce795733e32db963c16adc9e566d6718e36d6d3420aa2d45f9991cec185e4dc9bb3023c8b730616cbd85d0d621c4a8b135661c738555dd5b4e432c568b517a33cc38db1a639c4581ee59d9b15e6849c8d51ce9a9772b624557574102658851a25bc6397b30e36c5e8d317355c6187baba60c63cabb02668ab8c51816b4e49912ce624c696d5845dcc8ad61ad2c41ecd29832e6b68552c21bb4e4c8aae272bb95d57c02e9ad5e48d1a274cd799d14a314c68db0ca2844a98130a734dc8794f718a7257d157306b0a7264415eb6957142604cd2d659d953847798b)))))))
(br 126
(br 163
(k 9 27 0x2f42f4cc917152136cd8351792c43e9c23140a922cc33b478839d9917a2a5750694a99a12e2654be9990beb3ec083259d7249730c3f9bb36c2a4e48af0d336ccc9a50fa7b8795991522bc699710a9b322f4d09d115e604b8b3a6ec36cf73356d1421a66ad8b1925e4dd97d3265e9833322dcc49530af0ca704bc93d126778970cd989384f707b2a664cdb16f2ce36ccb1e20d310a1bc3f89f1823bce79af4f40d0af657adab38bf30636cdb96119664ce7030cdb5fc5fcbab36734af8f13ea66557019f1a4b395f28410e5e59f30c2289e9ce699830285f567d5705fb122ac579e108a7b85ed8b17e57cad9675f4e11e23bd8157416f26cbf9dd2bc65832c4a97d5bc67cbd2ce708584c597926e5f45cadec98f130218a5f4e7011cc3366334e11625bc659732e258478aae02f450b3a6ac1cc4a97b55cbf2e6708c13dc76aee1de5c45b8f11722f4608c53062ac1367799f1563c4cd16d116ab8a32c204daae62c518971424f4b996716e6245e9b619a708b51727ba760e130c6589d0d60a930254ccd9d723c2797f13e6d9bb3ee5d47b86499a7a941)
(br 160
(k 9 34 0xaeb397e548b395e1dc2bd790fa6945999717a16136a284c59c29c96b63c9b93d0e167c399712ca698c1b5e5fd63023ce126e26cc596732e29cd798358cdf8a52ca5fc4fb260b99ab5e4d79cf0fa65cb3ac62c6c988f33a54c9e98e027a47ac659c8bb1e62cd335e60c2c634ce167c4f97f61c4b8b19762e6025bb6b987b34a2f43596667c9b97f42629c3789b58cbf0c7ac66996b08f3d4ce8bb2ca7b80fe2da584b2971324a313a2dcef87358c0f53256317a56c2a98934cd798d19625c162b1976030eeb91e1368b8373d4438568b130e4e58f2e632d6367c63863c22ecfae632cc19af2feb197e27cdb18a3c473817314e24cd588f26e2ccc72fcc789158c31d873165fced1de059cbf3160b136a77c659a5146bc8b327a73cc59672bc33e9c91e0a96adaf18e708db2ca2ec788d358cc302f4bc9a669c7f3ca71cc3870ab62542f223c69b3e644d78b312a5f9713921ea9e96b3060d317ab188110e2545b4b127a5f4b8ace02c45f8fe6989530eb197727a71cb898d54c2b6b198327ab08bb12e2f2154449d335e1f4478b31864f44a98e16712a4e4c699f3165e4c3ac62f2ad96d30654d730578792e62ac3e85b14e19ce49522cc5e82d4569b11ea32c2dab3a727086c5633165c4b097a698584e12e26489763cb282ce26c950bd12a5845b9a61875ccc72ca2ecb8ac67b8f118a1ea7781911bca331a79443ac62c6bb93d30659cc598713a26c7789717663ced5bc12a5e8c932a0bb11e75c5b9ea1bcc79b604d86f34cbd3dc638f11522fc2ec639daba87a856cc18b316d1da29ccb9861fce99c21766bc5e8c911e75c0b6a7264c5d31247b1e6dac63c47382f5633dc4f8ef4ec18621c17a7a9893323257f07a91e21c3e8cb63c5fac6067cbd0de1fd6316e30cf517e2c4629a631cb782f4f53dc3d4f11de0bd3d49d9ce5dd69)
(br 154
(k 8 29 0x5e42b6698a934a6accc8cc95f35e6d86d9ee4e41a6b38f71b657cbf971595570dab227245c8a73a63dd610604bd0b08f715a67cceb02708c119259478aaeb78ef1da179031c61966b087d37632d571925ace10708cb55cd69ce60cb38ef5dc1b63844a9c916a3c4608bf3a6674cf8b96053705c4ca99d2ee694b2999196604be89539c2c2b388f2be324cf9c22ce75c2fe72454a2b3327dcb395b3c6b8b3e0c88ee7259d57cd79b66ec13e6d9eeaba7662c1a65dd7918e55cb289717ea993d06d967172cf8b895e2444598314657c7b81ee34d9b33e5ccc38e72ce2bc7057d35a57d813064e42bc7ba7656ce12de54c0c330e708b918e2fcadaf62ac3f8933a65fcc995e32d3d13d5bcab8bd1822ec3856730616b604ab93b3dd7702bd3d324f11deae975)
(br 171
(br 155
(k 7 22 0x2be09c9627057d32a724de99919a6944696b2a6574e11e23b42bce719f2be669b310e684c79872fa5744d86f15f13eb28e736c768931166ec708063ccd27dbf5a4b29970de384539632c26d9ee3c53b0479ab0e62ecb195b2e60a12cab4afe1bc1dd5f19917ad79b622c788634d19952b66756512a11e5ecad87f39ca99a6056942b287911a694c68a91722bc738a516a1f478a72384f5)
(k 9 31 0x4ec08f4ecc313e6685d0cb2343786b05c4cb11e6fcbb8a75b47912a6ecbc8a10cb1522ec629772fc6386699213b04b8bd0d22853b744cd13a0c1142794418ad32a19c4ea76df8370324ccb227f4e8a766ed650791ec19a59cad92e6543d99f13a43878d3b2ca4d83cb362fc0bead25fd3b3661dcb88672ecd59973365945382849f6bc18a584339792e65d8a757c4ecd595b2ce378d597e6189d8bfaca1ecca831a3248f67cbf9862fd6315b31cdb06f0668c917a5c457d652fa9d89b0f266d8709b10230c4a8451522ca6486f14acc830cf19bf0fe4e53b33627c6593a2be15c8bac67a833266866a762a56d2f2254f115e0d656cc317222caf12e5e427856cc3902649d332e1fc478bd93e02bc710aedf9d34ecb30be9a532665ccd98d4ec49b3e17630cbd98732eca82ed3b5dc5b4cab2260459ccf8bb3d432e2ecb69773266ec179e714e6fd3b32cc782f4e18ed0ce1541783f09e1cc3e8870de314cc8a716627c65827d8713a5da7663c608218a7176619b615e2d4399992ba5f9ce09330c658a122e1864595f06a39e61cd08f52c60af30c3f8b34ed67058d772fc619d73922ccaf98e0a113b2c6b38c730c4d8e72540c32bd390bc97d17a2d4c0a72548951660f21445a8bf166639c12c464812c4d95f2c663d3930231cca99a276b08599670770961856d1ce285911b67082f4cd17e6bc3f8618ad36a708b901644d99a5e8e132a17a6d9ea0b3186b38db39c78858d673223d4e48f1254ae9a60b9aee6fccd82cc409735dc5898e2444598f0653a26fc6399a4ed3902766acb1b1e5c4cd2fa274608bb3c631cb291e16d19f304538388a12c53b0ca8b13c61743285b4ec539ea31e5989d1761bc6393e050aca668e1176bf9b60bd2b4358db3326d4ae9a67b8698ed2c25dc4b8b91ce384ae9c92cea9975))
(br 169
(k 7 20 0xc38ef36e2fc61a725b431a57412647b1e5d48b96734c5f97f01794e4b698d32ed5abe63cd32fe74cdb18f3b478ac656c0f5312b18ef22e5a4ae9a65dc5f8b19da1632f22d4649e5392ae8f532a70870563312594b3ada5cd6f19132a709792e25d46d8b52d26cc778f113e5b4cb18616336d652e6638c88db2d23d45f8e71165d41c2d58f513622c788ed1465fd632b69b897)
(br 157
(k 7 23 0xb39df356674558cd14e578f702e628d8726e64ce199a4f8c336c77ccb1e204d8a114e2e426e3596664a7abd95e176628670fe22c4b97305d8b32bc4a88f0fe22c4b9bb59cc98cb10e36ce70d4a7a3349b8f71b67782fe61c186b19a313eae9b6274488a517230e7a88b1e232cbd976af85282cebf98663c3f88f0608bd1bcb083b0be3245d8b491e7dce993708f63cdb1ea11e768f158c7381b659c3f9871162ec78ac639d9f5755b)
(k 9 34 0x62c61d671da61418f4f4c48c52ce5ccbf83857730659cc08f11a6bcac6036c8f3847a9a6c799f2fe66ccaa7260caf97702c4228791025cce14e4c718231464b0e057cb99c2c08bc9ea615390e15dc62833a708d32f2314b3a72b6983192bd89e8b534a3c4af97322e3245e8f51b62c44699b17f30c2ce674e12e63c4508f55ec4e4d33355b0ed18f33eadae25f406dac69eabe13d58d7f07a9b6b397b1926644f8bf15e5dc61ce72e663565058dad3064f4d79673169cac231ab580c374ccb1ea5955f2ce5857532600a1734c30d33d4e8a72c495f604c79730a932ce10c7967384bd0f2234d29171923155b0e15e4c19712d65f4ba89e9e2078ada15f58cb399d3029e91732cb98bd3b44f5612cab782ce4f4b198666cc4a721b4c89750ae594458b31920bfab631c5f99f312655630ad8c732ab297333e66cc4b0e27cc99b65844f4f10f539cbbad23bc7b817eb1a7a27c16f18e9eaee57c5998d39260cd79790a134a61cbd8c930609e95e69464ade59ccc9872d6bb95f2dace97d02bc65b56bb97a2eeb98c38d30b32eeb397f0d7b5ab19830bfb9ab5845604e10bb8bb96b30e11466b0236c6999b384b29ee27a78802fd7b2bc63975122ce9af3ba3dcafaee669de1835ec0bb98634cc097f2bd7b56c15e9eb0e2ec659731b664ce757402bc699634e4c72c2ad83d98110a66caf8bd574b997d384769652d2018ecf95f4e55b31e7089f36c189604e13dc7780af5753d16215c539e732e644c1af6738b1833aadaca624d322e384788e73825f47b8ef3d537)))))))
(br 123
(br 156
(br 160
(k 6 16 0x385770fa59d3b2de34cca89d2da1a21fc4d8791f22da5e8a10c3b3e5b4e198f12a19f2fc6d8c72e617e36c63afa584bd0234a31225e45eada7a9c231e2f44e83d4bd1ad6d12e624d896512a5f44eade31c5f9a63c563)
(k 9 41 0x13b26a33cc38a52de0e198e28cb305f4bb8bd5e43c85b1a275ce69a531660cb9b3e6dc5b9462ac798dd99a64d5d1229d9971cd34a33d610af61cbf8ce8c72e628d6f38428cf518215616926c508c717e1a416518e669c90a61a49b33c558519c2b787a83d4cf15ecf9af1563857f30e7780f52762cc7f5640f567cc88b11a260cae8c75653515938454870b122b2b0ace02fb86c599f2cabf89b1de6d98f033c438991622bc9b5bc688ab0cd15a304e98b136cd78146e09cf156ce8c70f25f40f234466962b99c29b833e584cb9d518e0fe334b11b35dd59384385892de63cb296d58c19d3845c8469ea804cc9650bd1e6b48c7182b79b32c6698f11f20a302a57d1262143c9c933a2545088b28cbf0bf1365787d16219b2ee568770b6744498af0f2598a70b32e4489a5059ddf33a7245088f06e29ca319b2a44a89107e24c63cd29162c45dc589665e8be9731021143e8bd1422c46788334a6382a4ad0c25744287b18e1525e8653a26943c9b67096517627467c1a84f97d2ca5c8b309f2845e9a5304152df9d12ca2f40b32f24699e2f4e131a5dcf50b28ba2c45499b32a5845b4b099514233c6e4b10b3234e11766682fa694b08b31425f9c23043e89113a2ecf904a98719a6348d0ad17a2fc4a8c726abe8650f52fa33cb289f36cb49a20589462a45c8c71ea334cf34a2f47c8a765c0c7b365e8e1172154aeada5e4be9593020e59425a4cf31e1cc439b53c22643caca58c5f4709ab16d2cac79792ce58c399b60429c2334ad13a588f934c0f534458ada34c31e6556d334ae9633c55702de469a52ba614e105a5c1234cb9651e6274528ad17277ce499b4dc608690bd2ca64c7097d15e778668cf8a319e3d4e116e5957f1b62ca2fccf96f3921a460ac627d59033e31cbd57431d8132a5f4b08ef384c696d2d23e4609651eabb98931e3c53d))
(br 160
(k 0 0 0x0)
(br 177
(k 7 17 0xcd634b997f2fa594d296d2f6059b66c89c217f36c70b020d5584d89813125955d068aae78833c5f9a677c5797f2f638537067d370a65c43f9ad2ce3d4d305899a708b72eeac96f028c67b3eae96d16d63cb896516e17b575af0b6b1e594ae99f12e2dcdb16d3d4ac83558f5a409b354b6aba2c4b49e29d85989b1e25b4b88db2fe34c1875dcbd8d36bcb6b025953d)
(br 180
(k 8 22 0x6ed9d2ca6aaee16d2f62fcd5b7ebb9b71772dc458791e23345f93674cdb8933567785ed7767cd50f31aa2dc779a2604678db0cf96d3125dc499bb354548ab16e36d874ec698704ef1a62e4d28b31b65b45ed3b564069b3ac599a2e4c089f1a25cc33e1dec49aa5e45480ef26d9319adf97333c688a31e69d8db2fe9b817f354af3bc6997b2cea68df86785359f2f26a96733621cb2836c6aa6eac833c6d8d5564cfb8e2cac089b9622fcd315e05e9a627c589ea36c0bd67ccd1a26a9e10d5336ac9735b47c97702f24daba7dcc78ad30e6a8d10fe2a47c9671460548cd6fc7cb1e574db4ed57)
(br 183
(k 8 23 0x1ab02eeceaf6668b53846787082f6d299ace8f35b45c97d1e20d30d3354bb8bf146b696126e0ce86907a669e11425f4bc8b551c7a98d3847caae1de3cc5b8d31c231cf097d1725ec1c234c5d8b3334608b932e5ec348532e22c5572ca3d4142668c12ee294558b116e3cd750e1605590bcb4a734c198b2f66bc458ab3547097d1a62d55d3023c4354f516e3e4799754d408d3357703846a99ad48652f4cc9353626b46787710a284b8826c6399b1a66689d1e635442ab25b4c485ed591de6c4518b55953d)
(br 186
(k 5 16 0x5e99aa39732ca2bc788f51b66945787b2e6a39972ca5ed572ce624bb85e9774f47c935)
(br 120
(k 7 21 0xd52da7aa9a6a4bc8c72fa2bc528b1102664c08952e24dc1b307a1a43b97b2fe5d9aa254408a130207d11a6798d13a5899b4d4bb8a90e897d2340c099b0fa4d96707e28c9f33c0bb16a2bcfb8d6679a22c4a38ad5b4d7a76013e4dd9f2da5d8cf1564d8ad0ab19e779aa344c0815e4da7628463947147276679371de344cd29a34d5d)
(br 96
(k 8 33 0x1473553b10a2356d1a64dc67c0af67cbf89f24c3c9b1234378971424d8bf1062545a8ab16e3bc64cc7354688b314632660c519b6036c9b55ccf93d16a3445bada31cb287f26e2a4b909baae69851c9bb52284548bf1762cc558d316e66aba04d5571b66bc5ba764f4518b518eae99731e5fc698ef2c2c38067c9b695a917e1a46684937a1365a8a14ecab84ecef17e1c56d08a0e2ac9aa0d7b522fc6699d39e6f53b2da5fccf8452b25d9e515a31c688a31665f41aa669a6664528b15ec7c84ecef2da0be99d2ba5853518f2ca5f56d4ecacaae13755cb28f91464d49e9a631c4897b16a5dc57b02037ee5976b6826d6d5745587d12e2542da59cbeaae6d85749b11a668d115204199e63ccf9b6cb86796e5843523355d2e62acb29b92c26acc7af606a5a539a2849b0d2334c196d354569732fa3446d9de9d83526a9a52f69d9811b659c5aa7a34d8d)
(br 90
(k 8 27 0x31d771aa284b385dd793a622ce4833ebc946b380fa5782bc30af65c96d17a38453b0e2ac5b8bf354046946b39c22ec7999e1873844e8af34443a760e12f6ae96d2c25c44399a63c0519873845598b2d673c669d335e2f25d8f318b17668aba9da6e34c1762bc7984dce12fc6c4cc99a2ce67a760ab1361c53b594b8a7a028c8d1421ac4d9c224c459ab2da2dc6697e2bc4c8ab0e79c2678bd4ec3d89f0798771a22fd3b35469811e2f45097e2bc1383d0a63446797b32634ce48d538557575470059b82b69f233c509790faa385519a2b43d98726e5acbb82ce3f85330e2c56d4d417a2549d86b2ce6bc458b32f205728cd5aee5f8af0a62e413d5ecd58f6638ab1a633cc3aba70b0219e384f5)
(k 9 29 0x6395e7786953b5ed592ae13b2ae50b7a0bd97e2dd3b2ae2f44485ed3b4f4638695b4d51a22e4c08ab9a60a72349e9810a396b674b395e604b99373cc2b88719e2b4688bd1b6cf8bf88d3064f4b59872ee29c284bf3bc5b862cc0b3e698d29735b40d7b42ce9815dcac9651de34cb698b34a1c11022f4ee99f0c2675a5142604b88385a561c675671a29d8362ce9c735634cac9711562ccdfb4aa38c09a92c2234b89654dd7b0684795dcc08d28c393e69c6888b0f367c2fcef4ec6d89d8e116636c5b8d3302594c9ace33c5ad7f26ec680c0aee7096513e50a7a5cc778c0b9a2dcb685131c02d64695e70b16ce98d15959c2bdab18e584164bd0d2194b29815341c2478790fa20c384a114e31c534b0ba613666cc08dfaee634588bd17732a31c589b931a509663447a834ace91a33ce98b935e59c638bd26e2c4bb07f33e5fc288b32ce5345b4c097328e6945e959332574bf9c2284db04dd651c266d81165664ae8acac259cb68b698135e2c4509ef0e667cb8a8e69aae66819d2f657957564b6869354698db4d4059d8f5b4db4ec9b9cd1420142e493d1a455d876043be5ccab9c902a5fa765b40ab26abc8b32fc9eaee13b2840a8b71662e4418db30e34d8910a6944eca385d27a624c3999234e112a3444e8790bb97a1992bc5e8ef2341c2468f26041c25c46da7628eab8c727a34cbd94266aba01b15cc8d62c3c957574c49c2a68f90698a136cf52a41475b4e133226cac9612761ecbb9cd176594408709622944f85b53b28e534d50e12f491))))))))))
(br 174
(k 8 22 0xcb17a55ce12f63cc778cd0e157c30a5bcbeb265ecab95f5640235cf2ce2d53d57ce1169564578b90e136cbe8f33121695bcbd97d35e54c6dacac58be98958c5bcbd9632e63fc4a8cd0342cdace56cbb8b519e57d351773346a9792e261adaab8314bd867da1336354b49792fa6656755c0c91aab3976c383fd672beb18f31de9d8334bb1965bc519171e6c1818aceada58c778d5316a9815e6199a33c638d32c69e9e203326056d164bbbca74cd799aa394d)
(br 177
(k 9 24 0x2ca63d3d2ae2eaa9806b73c592342546914e244cd1362e4da98528212a568af959026ccd16aaf86905a55c26d59594fb8b496530a5e4c3aa618f5d4bc96d2ca69c1f9b950435a5e40095b2ae594bd96d2be284469225697a62473c3789b2ae1a21dcbc86f57c62caf0b531269cfd9532be392e7ade6182c58b32e2f628c639c9564564b69c1396654b097956c3029e96132ae88690ad55c1b36047aab23165e4ababe6186b5792be61cab98f19a66553070d8f2fa584bcace65463a820c7ace255412a65e4dd8f530257d893842a6ab8f50ab99ab2959282624618a994119e2daaf93d186b48b383846695a3042a8b934a624b0b1e2c46187f28c639b631416d1acc495363c57cc7a7a604659570aa214282b39911a27eca99e537255cd78ba9911864a8852be01ad6d2ea6e4548c32f55f2b65953d3d457c5f9b6314f9023c6299a59d6d18d1462ce57cc79cb5b428c3399918a6689516d16d2c4c695e6785fccf2be2cced0b699a2c46889535419f7043023d5c133cf48cb19261831ccf3342d2e09e934a56c811da1ec11a314cd1e334a72ca32b6688c8969162344d553457d7717f18a6bcdb9ab362a99750b9986324588d5382153644ba99f634bfa6e0971466189dace6156d12a3b4608bb13655ca995f2ea6449e99e31cbd80cf5b4aba7654cb9ace5ec638cb12a57cc19a234c18a34caf91714a31c429835b49e97716254c54cad8af2e6ba99a0234b533c69ada0d32b65dcc32a6668334cf5d4529852f22b4f54e40589762bc51ada5f4c49412ee5ec8d3fcf1)
(br 127
(k 5 20 0xcf32d5f3122c4bb8a730626a5799712eb7861d6d34473868af65f433aad98e2de3444aa823bcc98a3)
(br 120
(k 9 34 0x15e678d315aad819eb6ade34c6889f27a684c318e27aca9832fa0b3adab7a8261cc995301ad6d674348593a615c5486191e5e4f50d20bca98931322443787f38e2bc8b9a62ec638cb1660af1a67a99e19e768a107aa6a5ecaf8ad16a294548c518e3042a49a9a635430d532724dca396209a94726e58b3ed4813a7a8ad34454979196284598bb18e2943d4cf30e3b59512a18d2e673cbf8e0af265cbda9a0c931a2c48d2fab88cf8a32f2c389d0e719e2d666c6998632c66ddb5b40c35b4ca8a930e699cf2e6b48619db14a304c39b154ccc863c34c2c44b8a318e32d0299b38a13a69afa73cad986b6a72b3807b28c4b8bb18e2c44d4d306842107e1ed3539cc35b57555c10a438af18635410a32de52f634cc517182433654c618c91a6ccaea68c5885b4c69957041a6634c33454d0d12ea33d37031eb79962bc2bccf186ad857d6f30e5ecc19ea0f514a2144b9b322e2bc3d8b31a234c31469986b699b12a6d4d082bc69adaca8c7162ab9534e4cd0658ef1426697b15e59c739852fa5e4c99172822be7a8739992a63b4c38c12be31416673aea2944a8c70658693b4c38af162668d5175152324e09791ea3545887f1cea3aaebb80c34d45799b33c738d318eb68952d24dc1a62b4c39623b54d0a399e45c7694d334bbb020a99ea698af62c0af05b49d16d2bc569690be86f274c5152519af30c2e25b4c33b4af9a21e42da13e57c4389718a2bcda98d344c09861fc6499a02bd9912e1143199a31468ada4d4d512a2c45b40c328cd987f59c0d6b398a5a44d9826ac669910c50b3b86b68b5061b86be98d34a1c3314599b13349b95e57ccf30e0b397651cd59662845a8c10fe2442ccc505ec59ace5798626c658cf167356439bb062ae25e4d989132a604b49a567c688b497d2b625cc08ed3566ecc899934a65cbd92a73aae5053b)
(br 172
(k 8 25 0xcb9e52f4569650aa1e4429951a205eb7e29ccb96f2b604d92aaf96f32e619ea6e4cd91717e2c4b297d5ec6749e8bd19a5b58b095604f52ca56cba97d0316df9eab78bf5ec17b3d4438b15bd9722e1eaa9817a22c4a93659458b169b9460605c330c469425ec9118e0871560f562ccf26e71c8b815c58b362bd6905e9651a26198e1916fcd397d18abdade1bf30265d690704c3162d697d27abd8cf57ca99de06b43c9cb08a349991a27445899a4f4be89d5bc5bd5b02d2c599ab2a6e384f31b61bf59ce70e70b4ace6bccf34e72c518c707e25cdf8ef02bd9d5a4e899b2ea5f4658c717270cbd833a5ead2594ba97b1e67a8234f53856f19d32a384f09bd2ea72c5d4d78e154c799612fa6053764c6740cd3d4de9612ce36cc32be1a5812ca5b437e2fd6d2cabd97d01e8852f4be81adbf0e64dce787919e2ccaf39d57)
(k 9 27 0x4e96221d5719d2da5e4688b78c39b13427949a97b36e578873366cd67057887336b698d59c4db1e30c4a8c68953cab29c7342654d4aae7a83d55736c1872f657ace5d46d87f19e674689e62fc2f6c7833a5e8f3152b69b3142604f29d33d4568c3072cbd5b4ca9b515a19e59cc3392ab85955736cba99a00ad5ed8f312b6b5aad8db26e5f40af11a764c69852b58f10e30cda85516d624d08155b33ea1847c87911a66cc6afab38c097b05a8ad0aa5ec4ab02c49a533a9e9c22da4dcb293d58417a30cbd9af1667a8734508955bc2eace9793d46396937659c6b57b056b5ad9ab62da3d4629b32ae7c8ab9691f26b4c48c72ce76c619b60f912e624f519a30cb28c72ce79465a7aaf8669de019d61caf36630d6735636d5b3225d4c9adaa08342585ab33a2b4bd169312634da8972ce5ec2f6b4986184f51262f65a4c483d0aa61d6510a030c9d5a4b097d3aa5e98d162304429653e4a08b29b62bc779751e6604c9b160c3b3a6698d27a2a4568b91576bce09851ad5e47082eab49891f23841753ae5ead2c393d2f259c5e55f3d46198f62d53)))))))))

set_option maxHeartbeats 0 in
theorem cube14 : ClosedState 279 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 149)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 146)) (Nat.shiftLeft 1 145), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 134)) (Nat.shiftLeft 1 144)) (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 148)) (Nat.shiftLeft 1 131)) (Nat.shiftLeft 1 132)) (Nat.shiftLeft 1 133)) :=
(k 0 0 0x0)

set_option maxHeartbeats 0 in
theorem cube15 : ClosedState 279 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 149)) (Nat.shiftLeft 1 148)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 146)) (Nat.shiftLeft 1 145), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 134)) (Nat.shiftLeft 1 144)) (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 131)) (Nat.shiftLeft 1 132)) (Nat.shiftLeft 1 133)) :=
(k 0 0 0x0)

theorem closedH2 : ClosedP 6 [] rootH2 :=
(pb 2
(pb 3
(pb 4
(pb 5
(up cube0)
(up cube8))
(pb 5
(up cube4)
(up cube12)))
(pb 4
(pb 5
(up cube2)
(up cube10))
(pb 5
(up cube6)
(up cube14))))
(pb 3
(pb 4
(pb 5
(up cube1)
(up cube9))
(pb 5
(up cube5)
(up cube13)))
(pb 4
(pb 5
(up cube3)
(up cube11))
(pb 5
(up cube7)
(up cube15)))))

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro c h134 h144 h128 h129 hne hav
  have h150 : c 150 = false := by
    have h := hne 0 (by decide)
    simp only [Nat.add_zero, Nat.sub_zero, h128] at h
    cases hr : c 150 <;> simp_all
  have h149 : c 149 = true := by
    have h := hne 1 (by decide)
    simp only [show 128 + 1 = 129 by decide, show 150 - 1 = 149 by decide, h129] at h
    cases hr : c 149 <;> simp_all
  have f1 : Fact 279 c true 0 rootH2.1 := by
    dsimp only [rootH2]
    exact fact_bit (fact_bit fact_zero h128) h149
  have f2 : Fact 279 c false 0 rootH2.2 := by
    dsimp only [rootH2]
    exact fact_bit (fact_bit (fact_bit (fact_bit fact_zero h129) h134) h144) h150
  exact closedH2 c (not_goal hav) (by simp) hne f1 f2
