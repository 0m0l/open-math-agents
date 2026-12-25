import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Lane-parallel unit propagation branching certificate (`reject3`) for
`Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H3.R1.H4.R1.H2.R1.H4` (i=4, w=3, extras=[(128, False), (129, False), (130, False), (131, False), (132, False), (133, False)]).
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells below `e` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ e ≤ 119 ∧ ∀ x, x < e → c x = c (237 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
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
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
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
        exfalso; apply hn; left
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
        exfalso; apply hn; left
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
      exfalso; apply hn; left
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
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (15 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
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
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let st16 := shR1 M (15 * d) M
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
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : Masked N g st16 := masked_shR1 hN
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
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let r := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u m8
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
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 256 ∧ k ≤ 128 ∧ ∀ y, y < 256 → p.testBit y = true →
    y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 256)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp560 : p < 2 ^ 560 := lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hsmall : ∀ y, Bit p y → y < 256 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 560 * j + x - k = 560 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp560 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) by omega] at ht
        have hpx := (tile_bit g hp560 (by omega) (by omega)).mp ht
        have := hsmall _ hpx
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp560 hj (by omega)).mp ht
    rw [(hq x hx hpx).1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 256 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
    (swp (tiles g pat2) 2
    (swp (tiles g pat4) 4
    (swp (tiles g pat8) 8
    (swp (tiles g pat16) 16
    (swp (tiles g pat32) 32
    (swp (tiles g pat64) 64
    (swp (tiles g pat128) 128
    m))))))))
lemma xor_all : ∀ x, x < 256 → (((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128 = 255 - x := by
  decide +kernel
lemma xor256 {x k : Nat} (hx : x < 256) (hk : k < 256) : x ^^^ k < 256 :=
  Nat.xor_lt_two_pow (n := 8) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 256) (h : AtBit j (rev g m) x) :
    AtBit j m (255 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor256 hx (by decide : 1 < 256)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor256 b0 (by decide : 2 < 256)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor256 b1 (by decide : 4 < 256)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor256 b2 (by decide : 8 < 256)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor256 b3 (by decide : 16 < 256)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor256 b4 (by decide : 32 < 256)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor256 b5 (by decide : 64 < 256)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor256 b6 (by decide : 128 < 256)
  rwa [xor_all x hx] at h7
/-- The cells below `e` and their mirrors. -/
def maskE (e : Nat) : Nat :=
  Nat.lor (Nat.land (low e) (low 238)) (Nat.land (Nat.shiftLeft (low e) (238 - e)) (low 238))
lemma maskE_lt : maskE e < 2 ^ 560 :=
  Nat.or_lt_two_pow (lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide)))
    (lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide)))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : x < e ∨ (238 - e ≤ x ∧ x < 238) := by
  rcases bit_or.mp h with h | h
  · exact Or.inl (bit_low.mp (bit_and.mp h).1)
  · obtain ⟨h1, h2⟩ := bit_and.mp h
    exact Or.inr ⟨(bit_up.mp h1).1, bit_low.mp h2⟩
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, he, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    rcases maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF) with h2 | ⟨h2, _⟩
    · rw [hs x h2]
      exact hc
    · have h3 := hs (237 - x) (by omega)
      rw [show 237 - (237 - x) = x by omega] at h3
      rw [← h3]
      exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance e g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step e g (tiles g (low N)) s) (step_sound hN hj hn hs)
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
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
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
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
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
def reject3 (e N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance e g M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance e (Nat.add g 1) M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance e (Nat.add g 2) M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance e (Nat.add g 3) M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 560 z.size))
    let off0 := Nat.shiftLeft 560 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 560 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 560 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 279) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 e N g r0 r1 r2 r3 height code s = true) :
    ClosedState e N s := by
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
  let s0 := advance e g M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance e (g + 1) (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance e (g + 2) (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance e (g + 3) (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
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
    (h1 : ClosedState e N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e N s := by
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
    (hk : reject3 e 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState e 238 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2



/-- Bit mask of the cells of `F` with colour `v`. -/
def maskOf (v : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | q :: F => if q.2 = v then Nat.lor (Nat.shiftLeft 1 q.1) (maskOf v F) else maskOf v F

private lemma mask_fact {f : Nat → Bool} (v : Bool) : ∀ F : List (Nat × Bool),
    (∀ q ∈ F, f q.1 = q.2) → Fact 238 f v 0 (maskOf v F)
  | [], _ => by
    intro x _ h
    simp [maskOf, AtBit, Bit] at h
  | q :: F, hF => by
    have ih := mask_fact v F (fun r hr => hF r (List.mem_cons_of_mem _ hr))
    unfold maskOf
    split
    · rename_i hv
      refine fact_or ?_ ih
      intro x _ h
      have h' : Bit (Nat.shiftLeft 1 q.1) x := by simpa [AtBit] using h
      obtain ⟨hle, hb1⟩ := bit_up.mp h'
      have hx : x - q.1 = 0 := by
        cases hd : x - q.1 with
        | zero => rfl
        | succ m =>
          have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
          simp [Nat.testBit_succ] at hb1'
      rw [show x = q.1 by omega]
      exact (hF q List.mem_cons_self).trans hv
    · exact ih



private lemma bool_ne_eq_not {x y : Bool} (h : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp_all

private theorem use_word {c : Nat → Bool} {R B : Nat} (F : List (Nat × Bool))
    (hcl : ClosedState 0 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (havoid : ∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val + (if b then 2 else 15) * d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 0 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · have ha : a < 238 := by
        cases b <;> simp only [if_true, Bool.false_eq_true, if_false] at hbd <;> omega
      have hd238 : d < 238 := by
        cases b <;> simp only [if_true, Bool.false_eq_true, if_false] at hbd <;> omega
      exact havoid b ⟨a, ha⟩ ⟨d, hd238⟩ hd hbd fun t ht =>
        hap ⟨t, by cases b <;> simp only [if_true, Bool.false_eq_true, if_false] at ht <;> omega⟩ ht
    · exact hns ⟨rfl, by decide, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  subst hR hB
  exact hcl c hn (mask_fact true F hF) (mask_fact false F hF)

private lemma k_H4_0 : ClosedState 0 238 (0x9000403000c000000000000000000000000000, 0x3fc8070000000000000000000000000000) := k 8 13 0x13a1392956100eeaea5a4e57105d8bd0b4a7e43d8f295611c44082dc9b038abab084b44b5692a5415dc06894913d5d1b2578b497217619f5a42744f0ba6885d9552bc6ba5a00b35a58563ca5068ada5a95e9ca9e04f9a63549b05d90f34c6cb420b6976274a90d31aaae857a723656104e4252d42d4429760b54b47393a10e2bcd93452708796a1272d58d0bb0b5852d536ecad97613a79a7e29287aba98893832d3321e548698a90dc9a5344b54e51d
private lemma k_H4_1 : ClosedState 0 238 (0x1000403000c000000000000000000000000000, 0x80003fc8070000000000000000000000000000) := k 9 16 0x9b90f12b05cabe51d3321eb185c8b705a8d94d43449f05a912274b757c4dce713313939c39d5b09ca6e1356056157c4d56b544224184b91422a214a68ada1362956151c51cb082745d9a25c89b50c26c544544b51b2b0a929384ccaaaa210f12721ed2aa25a8143294cb2a432c6d4d12d53947413f4ac87ada26e16a9982a457a6643d3947414aa199313515150ca696e1b226a544a496e06a9a2ad93327d5f49d67056d4d1514e456d491612922da25ab4a861635855b019942bda8e28e29251d6112d1475454348c08150ca4aca2d4e749c6b834458ccf2bc9f80bb35d5307997225a448d958d4f25687856cbb0ab09c9a2adabe93ace4384b427c1a65ba6e29aa3a6643d770d70af96a21e57d5d1b29993f4c40bd3642748957c34c094275511434b4890d71365d96e39d2701a2d696aa8827ca909b2d4bb09ba6643c934741ae5785da7e13a1ae2a298a7e15135d2d4dc14a798355515dc044abe5b816eb09a679a9e5785c45dcb8a6e57d5d2a298829e698544a92f4930b527244a3a9984d91d0133594932a49c96e6ba1e2620bd36444abe18e34c1aeb59472ec1c4a892d224b704d98e2f4e749c7902d4ae8d94cc136a8a1e9882742bcd957c15f1dcd71a613a2a42c24e8a95749691217a0bd08632ad65d96e0bd2e4579ce93824e544a910f4e4bb0bd26e43c93474a304f9612d41a24f84c906638d314705b8e72d44eaa22fe969122b639ca397617f1631767393e51cd914905da9213ea3ac22621b29aa9a4e50f0a8a7e4e52b21d4b
private lemma k_H4_2 : ClosedState 0 238 (0x403000c080200000000000000000000000, 0x10003fc8070000000000000000000000000000) := k 8 14 0xca3b9261bca919221e28402087e1ce389b21261d49d11b2a46aaea4a8079274b704456d1dce75bca3a5e9883652f051c5108e548d52544bc9d15721e46c01d9264488f2a42a49b087a864fa8e10f25654aca8e90e23a02854f4d52d0a9475750ac899ace0a8ae6a293155c4b4e754c25a2ce4a88753d834ac0cdb26ad9334b4958a98549e24cc06b5bd730d34cd2d1534ad4501dd3f49495a620d6152255390a94cd1d4bc5140ba3b8475452665ba9e32e1351dc5baee02e73a5e8d95e0a89475148ea56046a8a2a251c9b13e95ab229e1362363f8418ce11113411a3190a43a8e0a119c2b827c670ae35ade05751413eb3857175334bcb9
private lemma k_H4_3 : ClosedState 0 238 (0x403000d000200000000000000000000000, 0x10003fc8070080000000000000000000000000) := k 9 16 0x1524381ce3c8852d45484a8720f207e134359422547527c23644424871254549920f148c26a51d2b0548e23c48da4613e0ec5ea224a84ad471cea5826ab596d46c2ae9291b4fc2725494326aad8075534c91a24d8a95bc10f272ba8aa4fd474bc4fc9c888a5e06893e2f413e2f5751552f43c91ab2488564a3020ab24a814559224112518a9262028c7110468ab212aa597a0711125193ea382a82c220aa2a2898820844a8a5259b0d15fc29c51cb28c660561020ca311a6387755d5948c2245cca313f2ae9184484aa623455b08926209517c5397a27d474bc2240f82248739c2b248c8311223cab00b455ab6ac8a2a462b2988a2aa25e846d4514d5e4998272ad94756497a6224ac89921315340c92344fa9a146254ab56c155332841460f2a392f27c17aa29566892203193151c8708708756451c99a5e4f812aac92f21c2240ca4a8a35e42442554d51cc90792ca508124ac93e5a9ce4da4e15711b5e42229aa6697825ab2a567384d4870a127e5242f5752544d52f48c0de5085490e1521523882463894d154912f448c46c95a5e46812308aa88e23bcbd11b08d2aca12554506c5511c41455447111b1de26cc91a24883789f0952aca10ab0712f4a94c42ae12ab18b190617a59ab20e60e6bc80531dd9b2724f8ab4cd2f0aeaf229ead8a294f0955e40a95fc67594a8ab291a4e5782549792324c0e222248c95a7e4cc48d272544395615621ca70498a74bc25a9190f21c021d3f1e291851a4ea292d22407e1c92a23cab2a4d7
private lemma k_H4_4 : ClosedState 0 238 (0x20000403000c000200000000000000000000000, 0x10003fc8071080000000000000000000000000) := k 9 17 0x510cc474929315dc0a13449b031d4721e4d8d75dcb71e604d84e3f823a69aae23a35d4724c55c17aaba3a0889a63b8930544bd4754f21e49d7711d1ae295472dc17a224a508911d34c6495e798f214f1cc25a6b92611d53c1922254501fd9746d4f2aea996e14a35d4705791d46cf309892732469855c54a4613e07993e2ac572f4698cb47417a3552349c9104d43393e5089d03c912244bd196578558a704895629cbd0b704c493144469565485593a6baea272554ab82951d222a384d93e13155c8781312f54f2ae8e8a7a5a49d7709885f26c52a8e5b813153cbd47434c354a54b4f352c951310d147429a0f222404a42842912b98c62f82382448549c9f0528d535c93044496aea989e6a3835d471572c29384e8559522b65542745c4650c71aa44aa224e4c55d24427cb95d52328c2ce3389688d94719c4f09f1222366488d9a62f4af04985296e8889aa461692a40928f23194a2acf102dd6734c2ad354b57735c25a558144b72742c25484494e5e82a44f0ba0931569a8b746c2dc9aa5a48caf12d13a12d34c5c4bd1e62e891834c893c434ca09524a94a09e28434d490d34b4b9514494204aba6a0b734c65850c2f455aaa4d491172ba96a1ae3442c29283aa6a534d30a3a6a5551b3c42eaa99470d11a635d4f14719630ac6ac29c80a3aeabcac25e823634c93027952244af05497a65af2183584a7b1ab9a8a8e813e3b99234c32427264b22508a78a69455a453cada72688a2835d751541a64488304497a6b89b1ac0b760d8d1e56149d2f
private lemma k_H4_5 : ClosedState 0 238 (0x8000000403000c000200000000000000000000000, 0x210003fc8071080000000000000000000000000) := k 9 16 0x2a20e255d452f48706b8c60928a52dd6f59d2d0b990e20d3f02f2ba8aab988e88e9112f46b8cb52c2e698819273b0653414a6b8f20793246747539153054cc9196a28d749495a7e09a3540ef0f12a4bd514a50b88bd24c274888529e2a99ae96a5e021d732444da622e42b618ea294a1592626a972968648544a590e294bd021ca699249a7213617a344794bc19249a6a8ea1e015ca331ce712d026cc74b4b705449b0852a24898e738c609132412a26cb713e4285c84894f27c5b84899273a9a0b55144c52d0318b327c152958891422b20ae95a627392235cbd013a5b8a528cc70433540a35449100305d5ab674b98c60f25196a28a08351461145544989525e8518418689465e8ac89a0a8b06638988d12f4634b48749c0518952f51d21c5c852895aa225e2a8262a892604ad1d21d752f450ae659545017a78952a2817a44b3609596ebab0e1592a56335c18e27c872e52d085063a5a0c739c968c604d31c3448521d83145044aeaa885181d906045b3a332b2a8a1655d4b0aa210a968c606758428d51124870a935c4b4a52f527021d271ae5182c254a8a49d2f0938d72f4294f35653f48c2f4648968b0ace52c8712a0c75341265e92217a52824cc90890418892dca50c929c2cab09512a4bd06532c8747417aa88438b752c2cd2f49c0c952c8709d1aa3452f2e51b
private lemma k_H4_6 : ClosedState 0 238 (0x100000000403000c000200000000000000000000000, 0x80210003fc8071080000000000000000000000000) := k 8 15 0x18ea594f2d410a17a34d753cd310f32969aa3a13a2b2d786a8a18f12724389690f2dd5701222baae13f29e6b92a55813a04e92aa29396bd0f1594b4d72dd6b15727e73a5623a122ba89f94f065a8a28a5c865a3ab390e0bd39c16e878ef4c45ac21cf353d4b46c17a4881d43106f214a308504e9a60632a44e9466b8a182f51d08515929ac18bd34c2a48321c131124d32bd772dc05a872c190e1832a421cb928c23a4b58352c244448a2a3a0418e24381790e49516a988a1a3a51491564bd39d27026ab090e7882c2aba8a15b1dd350a298e1a28ea8693817acd83295d2fa5149aab6336a1a4e1ae2e693a7eba80428a25595227e09f8ee0f22457366d270578e27897a1226a89f996ba92a26a06e19641aae09ab06286c390e25418e5b89889895e5e82044d2ad573c44d45154317502e655d9b244d1aea9884c59b17513166c9150cbd050c89254ab49c2e4a798d0bd4ad3f56523
private lemma k_H4_7 : ClosedState 0 238 (0x403000c000200000000000000000000000, 0x1080210003fc8071080000000000000000000000000) := k 9 15 0x6b531292aca9e0c90488af5c5310a535d390d7033648aea5a9394c53f0abb360d1564b90444711b43b83bada0f11b4a581cc3755d4f14b1a6bb9ae96829454828cb7152ac852c775b4d70d2b1a574788698a924414aae8f135c5ca628786b832cf12ba9f92d4952f12d12d16e5784b4b393f2bc23443972a284d4910ef14a29e4fcf31cea58ae8f10a90788eebb8a72443c4b9078939244af4bd3146c021c69906bfaee5b8639ce02ab065182140666990ebb96e0b928c1424e8a7922648bd39d4d0244a117a5185280b60185a92d20c871452bd772dc1724394d0b494a16a4884195e5e848843952649ceac82ad3109fa6ab482940922dc87146648d71a2ae93a05b90a698d10d103f93e2ac39068b36634870392e5750a492566d692d45cca4834c912845cc19d492bc20ce74e42f40a313acd90e2bcd14b52f49c0cb1464aaae17528c0ee6b8525875654f0b694f55d2f4b44b42ea31cd695d4c49aa9e0244bd18eba96a2ea58c204204555cd2d5240912f57507717a13e6342fec0b36ac90e01290e4e8438c193515496aea564a3515271270aea6249d2f46d23
private lemma k_H4_8 : ClosedState 0 238 (0xc03000c0c0000000000000000000000000, 0x10003fc8070000200000000000000000000000) := k 7 11 0x25e474932dc5c824cc9097926214b709313325e4ac9d2cd61009586a9a9925485484994e5a84e966b08c2096aa64289a85bca3a8a978a2a56b09021720e649877050d7505d5156f031ac2565470b9aeaada5e25e05b94e2cda91335cd490c7a3aa1a362ae50c4bd454ac1750b7166b295926d474b531
private lemma k_H4_9 : ClosedState 0 238 (0x40403000c0c0000000000000000000000000, 0x1000bfc8070000200000000000000000000000) := k 8 11 0x4442cebd9435bc5eca98b3898af654d6f4bc262af93704bd49272bd84bd7b16c16e988a1aea2229c96ab789c87389a8c24456151c26a9582e6baa621b52d53953c1ce9584aa72a3aa28d80995f4a3a86a88538b71752a25c89559413757c1745baa24d5571dc0b70f464a9e51c2a40f20ba548ca5b8c95944d40ca5baa234d5724c1d457cab8224770aeb0854a623081324a8851e4152b0809557545551c4af09a93951c2f29a93953c12a2ea5a8f22e55144533
private lemma k_H4_10 : ClosedState 0 238 (0x20403000c0c0000000000000000000000000, 0x1040bfc8070000200000000000000000000000) := k 9 14 0x14e4da8656c2d53903aa869984da6a28e28e28ea1a6a2aa998889971412a273a56af80ea4d8be12b5447b1e62ca5241e6a89114d40f309c9b51c1bd35e4da66a0b5a9b82aaada722ea07526d2d0369722cc5aa561369ca8e1612829a838a729f87993904aa824456f03d8b71b45aa8e0ea5bcbc8b31352d4d94bc0b6a0935079a822ca888c0a6ac181b5414bd375b45242e2594b71391c51104dc3331d4103a90e0512d4aaa7216e99821c9b4ad9f12d04c92a2e41729989c8ea3249b04aa7238a220e2a9aea2ea1b213688a724b4a0a5ea78888a48a49362be67d5315d5056513f1656053505a8505a716e538e757c2dd4f25e9580a496e2e5112a6b2a667981d51112f0888a2da96a9ca6208929c2ca428e72e42ca4296e2bc4d49585989351c670b726a2eeaf9470d3a821315dd5f1330b5166968e751d9f030a8eba839d474bcf314113557ca38a985789893354c9aabe0d92a439c8b126a3b3e28e9784e8448ca2557532545
private lemma k_H4_11 : ClosedState 0 238 (0x403000c0c0000000000000000000000000, 0x1060bfc8070000200000000000000000000000) := k 9 15 0x272067d415949b09f8511810515d56526c5babe0852745a9a69989a93f0a496d1751d49d0a3ada132ba92a0f2264b54e52f04d8ab2a4214215112e45041451c55909b26229ea8a22b296f2bc28e989112d4154554beac23021061676d4c28aa4fd514445942aaa78a9aae9a89ba82b1854409642b0211128e2588892a265ad59453c0a9254d9222a3aea98859826a2596a1612a4c93644fc9b95ea2a660a08820cba5e57d732ae3895e2e2132989b216a8881c49d07b2a4264075255570dc10638931364af03b91155cb70255590954d4512225aaa20baa9e306645611c42bc6caa613155c5449a828abea7a22505334e52b04c4a1ac653d4714f06154326aa386ec9b4fc55d4f58caa90608955c53cb5054c770c6a796e798448538a395120c9704caa2558318a90b290a2d49701f08120c22c7526c08b1d565045aaea89565c81314cc9b51c5440ae29ade0a69983cd1155d4f2dc09b1e46c8306a8a6a2544582229e55c414442a2888c257820c4449d15322d570cf8be53d472cd2b04d96634c2dc698699334ac591110a3aa250c7f08895e4cc9b08134c7507315323c49853c4d54560cac96e292599e69b851c9ca8215951d114bd2d
private lemma k_H4_12 : ClosedState 0 238 (0x403000c080100000000000000000000000, 0x10003fc8070040200000000000000000000000) := k 8 12 0x8e80f63fa5a4fc16ea889f8f151d4523a95855d2d12d27e03db2e28e318d13c42d4ba9454fc55d0f54428a4285a46d1572a52d5952b5640dc0f69b9a21114fd5902ea36a78134850b32a4136bca6a13625ae1ada0832d25750f27ebd812ea7aa612d28a4755326c23a4284f2cd1b51c46c27e51d2d56413678825c579e2b8a8a24a0f149495a8a98823aa184b9e64d87984487556425c4da3a12e26d3134c3d8d6b7855d550a3a5a07319c2bae65254508d93525a2a54f09685ba92788a15145d4cd2f
private lemma k_H4_13 : ClosedState 0 238 (0x403000c080000000000000000000000000, 0x10003fc8070040300000000000000000000000) := k 9 16 0x9aa862869ba1e4ac0a68792b0410f11dd672541ec3c8b496d46c14e1dc34d9f3162f81e4b51cd6f0b095546c2a4d34cd2f098a9e16a4c48da1e0a297a78a562e61532dc54a7202aaae5152f0934e42c25a8b74d50f0bd4ac54c17a32d752551b51c1e24d50f256b290e043d2b222598f225618e4395216e0252742565484e96e64825a39c471d44f966ba92a043d472de6c9520ee4e48d96610f51cb74bc12604aaca544f309659843c8731ca903c93268a3a4d854d2f02a45aaaea89e226a26e16aa69494bd1b15505b96a2f56705349aaea5a9394bd33060d3926e17a2d55112d5952b12d02644996a2a51d2364b5334bc2a225ab2a562da0a96a5331b2978ba0548f28e84cca89060a120cab4ac0b51523ca3a0ab2ae99833aa22a6b7a5606d2665b8a992e8daea23a16a1833cc4e5535bc02bb2e508bd4b5654ad5911b0b725a46d5b05c5111e5334bc95055d5b4b44b45c433e4f8975644aaa295812eba92a8d90ea7859d2d2a246c2668e8aa9354ac4741ce9aa5616e26aaf93f46d7511d0e70a14b44dd6f0715452b5649511b13e1e24b49587883c51d25ab992b1ac2e2508d98b4ab22dcf11756f02be9292d59c4f0ba99a5ea289691d012e29aa2594794ac4b48e85a9510a925ab2a5605a8a91e51d25a2222662eea7abe2229fa360ab57c5445155727ecda56ba92a15227c1928d88d86996a5153909b1a69fade1391e68d92556d2f4c4af
private lemma k_H4_14 : ClosedState 0 238 (0x403000d040000000000000000000000000, 0x10003fc8070080200000000000000000000000) := k 9 16 0x578ea5a81dca309513f2aa4182a55b4e4af18e4381ac9304192f24c77020c411123a9460459334b4d701d47108ead82223a9aebc86ba669789684987b35c95a462561535442384ad1126c7539caf18e4c80711451b20c13620c710d29a81c40511547158c8348c21449c20c3fad69a80820bd6316135c8314e919321360d406a9aa4e13f46d1109a90629d2324407f0d53501a4354d4ac9065482187315122c1275952b272338830288e220449c46c93aca4cd2b1510ad8ea26a388a21a5392742723382888120ca912b0751352753309aabe4dc53a3609a923544bc8c6939225986880394453118421c6b82a6cd8a608614c9b1d439c451c43492a14f0161261ecd109323c7109a8da2549b2640094614d43520c23c4a9320e4a92bc2369a888abe48c1d52f05152313304a902345832e2b19061312223a8204994d52b0478511d44ca72a884184dc97a5a26a9383fa229cab608d92758c835e4b50b09ae13225565035c28aa2388b094526254a660b1abe4fd232a615297a3601c495152b98a63452d0af898aa6545351391fd1132cab0448f608114406a288651024183294e1331043484ad3111b0d626d111c44092a0bd93526d1b24e2ea07c2a64bc9b0e28d89a93a9983fab6489560246b2ac232a8a1020e204e95628c830711024d8aab0a6a0da25458412b26c511c49c8b08256418a238899a72e59560e731c51814471272558558de21d5f4c4a90988620da04e90626cab5840ad97920c3bac29a8aa548892bcc9
private lemma k_H4_15 : ClosedState 0 238 (0x403000d800000000000000000000000000, 0x10003fc80700c0200000000000000000000000) := k 8 14 0x2220f6918ee4c80e2218ca25e2c2146255330518a678a464b4a92ac06a1541462e89d1449f00931956151c11a91abe518c624643c87097a222464ac26a9185846549579097a22ada7e24a514278979232564a85153528d3304493a11e51829ac09222b29892a9395601a8d6af82d1262b628cab04fabe14529e919114bc13e92a969984941569faf24cd2f49c444928a9a665bd392bcc903193227c0e2ba88708732426a939470a348c9f2a41065481b8192afa4e10a10499a46b0849c9b84b5455d4aca4644848ca932ca32acc70938f60ae2223bd330a99de96926256256468888ef1069981e5470418f225cef4b429a48d5f020803b0fc07105591e54705947915e358112134071e5471ed2727c1112ce23471053d2325e8892b4fc25c544458e29684c48513112f5149149c9504aa5e4395613f48c222514634ac4bc4bc4a8ca7783d88349ca708790e08924d2f2a4bd
private lemma k_H4_16 : ClosedState 0 238 (0x403000d000008000000000000000000000, 0x10003fc80708c0200000000000000000000000) := k 8 13 0x5652b2464882443c89e4e93e14f28a3889b2641271e424e3e84d843a4e3c87203da6a2a84da6210e938ea4f821c751125596a04d5114cc1d51b4bc2463a90e08707757c0eaaf9363bd2511b4d5310488594a10c2b09314d41d44d49f1a94bc73a4a93813ea692f1ac4384f81eca109f245271522e81490fd3313c2be1f946048c1b6055b21c8d099a5e050ab62a90e4ea8a648255230919de0871c4a94b412b5d48d534a480ba92a9189592d565511c409346d5308709128d233bc2461ac5847d11e2a952a282fe5d49556457c5d5233bc06b0d5252a5310c19461463062ce2a88d27c55abe2a256c21c9f0b30ab0e4595570bf93e3248739d5914525a0ce8e2bf821d45262b0ab29192f49cbd0acab626a3882ad732a42669783d89f0b52ac4ca4613e96925514cb
private lemma k_H4_17 : ClosedState 0 238 (0x403000d000000000000000000000000000, 0x10003fc80708c0208000000000000000000000) := k 9 14 0x860f90a1d4214a113a06b1472663c8850851a44bc9590f1d49f0752acb5046da70a713eaf8ab2a4c914b1466383488d95b2665583a8919112ac3bcb32f414ccb12b05f1450a95cd3348ca3021eba97a28e64a5648c88ab202d21c56c53c31a8daf26495610f344b30950951c4778a92f52f02363188357cc904f82749f4ac8d9a231cb30928a18e23bc9f0a88e25984f8c72a4bd52c910429ce13513c5187927c55829d5f04a93e1121125183892abc89189193a99956648256a292a10f4bc035a8a4a8ce12a3c8f64f8262a684f92b514952ac04fa56a68aa1e4a32f4166564790548b339c2be379562d650c4d58348ca331c0ea0711d442ab65085193a0a392327c2c6ad9ce2a8a2925214a902a906038ac22a87b31c518a71231250a79065cd5f246ad89a923594ab3242461cc9f14e02a9524f8a720c2b248d630218fa28a6883a8caa384699251856491ac62b6594c92acbd040809ea392360c8327c08e48c8311e5580f2a8820ab6ac852c3d93e053a4601946a397a5a90e00e5471f43a823d47272c18564794ac9f1461ce0b5a964bc7927c559660870a390e4f95229c39cab31c09f57c02551c7d12a4395212f5e44bd332acc926d27
private lemma k_H4_18 : ClosedState 0 238 (0x20000403000c000000800000000000000000000, 0x10003fc8071080200000000000000000000000) := k 9 13 0x17725628646c2bd2b5142565e8c909332d1d13549c5442dc5ea560b34ac3b9220b7152648b526c0732f4f32bd7509285d044a464acd70ef24657a8a0aa9323252301e47d1725e9e68e83195f13707d15eb0a469382e42445c8c615e49a460af172648bd16a7982a44e8289110dc224b935c3249b2dd7502647928a24eaf96e24a16e26e5ea3a79ace5185a8b3015e1c8ea5289954c0fe9b84da7e0a8a3623626a1f52b58c0021f4510fe98a2232d5f2ac35ccf8369570994b493a8e50449c4c410aa2a3649d6504dd5151451ca9a62968a21912ea14acb8d34c42e41264d8228ea225b89b81349d09d16a3c8a95840c24c8b705baa2085264528c2245830b70c951dad2252333429abc89291158419734d2d2242224b4b715e4d8bc85357958454caa92513914d494534a9aaacb84e55314d5e4d0ac23b86b8cd17a44816a2d29a93954d1126d1d03ba7251c26c0d5b065dc7d274baac2a48bd15e938af82ad7919423a5e5611e25e828217ac19a359d4717154d2d0c91e20aaae2d49122e21024e9a1585495152f
private lemma k_H4_19 : ClosedState 0 238 (0x403000c000000800000000000000000000, 0x210003fc8071080200000000000000000000000) := k 9 16 0x10e8d92f0295412e2d089d5b429466a6e0c71842dc5a93a0a318c4f84e96e2a25ebb22c85352f10f33435c9789699aad83c49394692814678a6e19a8d90f59d7905f2ce02dd8b0b70dd7548cd705ea3a43c1aa5b85d5272f4a321c46c2957906496e4ea5e0512dc1664e8b51e457ca9335610514aca5a918969e612d21c6b816e9690e15121d27164222968234d190e9f82f4b93c45f05b9ae2446b28c16e6685a8b901f1e61e6c58468868d82e4a94fc870bd19a9390616e1725e8d52cc16f1e2918c60cc192334870318f65b86b83c8f1564bd22c264318428544ab8f335d2d2dc21c3e97a2d4a305e8b749cb302c0a92f4610bd05e9463356109393f5d53154424e334b71924e85986b84e8b315266aea0a30a567594650b9028c4596e2f52d27e6b85ac3c814485334b749c2f4ac2362368e9ce0671063c84283c99a274d708d111274c91aa5b896820d2d5641d421a4e03689118c279320ba214b733446c4e8cd324b903a84f13e5c8938312a4294cd2d458cc726c07f11612654893977274649ae27212a12a26485544cd04286d49cd52dc1114b559008e919064384c89f9aa519ae3241d4cd2e425a43c9397223a2dc5299a5a808e514431e69684395214a5a835c52a5e07b16e5a90e41821c87a3a10a5292612d1e48b2f417a50c63066906132518264649463347b13f27d2331c89
private lemma k_H4_20 : ClosedState 0 238 (0x10000403000c000000002000000000000000000, 0x10003fc8071080200800000000000000000000) := k 8 15 0xa88ab17c2dcd70712bc3246980944e96e2f4d703c97a34caf25455cad8166a3a5a14f3bd2309f82cc856357b4456511d0c216eda834da529435ca193729e03293a29e4a96e2bcf30598ab1942aca5079255710af0852dc9959428e9688da46a2b3e0f359412a264545772dd1d05a8b34b48ea8e0a915e6b8a78951665ba46ba81e6cb8ee16e4db22668a985e8b715754c2a6a894d51d1d03ba6e1532f65ba8e92851c31a2689d65cb701fb4a0a68f255d534dcd34454b
private lemma k_H4_21 : ClosedState 0 238 (0x40403000c000000002000000000000000000, 0x110003fc8071080200800000000000000000000) := k 9 16 0xbd087aee5b8584550d75454706d487aa25a8a905e8b534c2a4c6aae43d530488f12f41a6345d72d4f309b1ae17a16635d7b26acc835cbd545471e43c40891e242a8a5e8a3996324554554152b29515dcb70bd3cc5454752c0892f4649ae0b52f46995eba92a24a2f29a8698cb0bd1a62f20ab5c55529a4889b5d4b514d16e2aa8d8793c42ea5c5532ae1a2a78a386589e0cb5d58d5853901ad612f45c4344236488af09428eb08192b094765caa84a358950babc832e27ac253d8d5cd454bc0c650d6118129e15e6856110f10f54ca3af2ba851d615a40855956107514f28ebc8abae2ba81a6bcac2b4aaa0ef5d42a655581087ace5ecc2ac21125ccc0ae28d8579a6a285285d4c69a125c3b8ea16e2bc894e4077aae5793216755c1555d49915c18c652dc2dc16a254811530c454caf55cab544cd0ab07d25c3b8156c19ae3085857b2864482a4d702147d1222f97a0d11322f96a19a579e61375bc5455748c0bd16ec5aa20992dcd751ca3
private lemma k_H4_22 : ClosedState 0 238 (0x403000c000000002000000000000000000, 0x110403fc8071080200800000000000000000000) := k 9 15 0x4445a8bd0ae2dc2dc444c917a34c790b71752f04452d2f495027428aea9a8a385f5112e69c8bd9515251b0ab04c8c62a2aa8689352227990f2dc1065b8ab2cc3ccaf4b41352ac578ae0a48a62c22fb062aa3cc831925ba466682dc5799a0cd4452f0b7066acaa8a5a0632dc54866a2225e26a2a63cc952bc19a3549515200983e669325b805711e698712244c90a2a4bd4b41564b4aea5e0a88e2558a91532dccd48c2043c81284eaf625a358578ba97a4abb9ae12332418c0ce9189192532cab2a41122548782aa5a09548d652a46496e0b0a5e35821e20912264851225e85b8a317b4bc1a63447103cd51214bd16a2cd2d0a30911495852f49402f6279922f56719c09e5589d2dd2f46caf0bd1662461526483097a2d4a30598f12a4952943cc1475855160c2bd2f0558af35c1c4b75d4302aa9470605652925b8b53cc292294b51664880da388812dcc946c0892dc59a8e0ab15c1527796e2bcf303586a1e64a856d410991c4b71566ba5a0b993ab08388a3ac22a6c0a364b50f33545
private lemma k_H4_23 : ClosedState 0 238 (0x403000c000000000000000000000000000, 0x10003fc8071080200802000000000000000000) := k 9 16 0x20c0f61343246326c6996e055c7735cb713e798548b30af222af849cc70c729412731c6b936288992dc152418959252dc5a9e63c89681a22884ab9816e339493244c95e17225acb8a093f5dcd70b749c29206ea795e09f09a1ba4e055136a7825abaa9e5c831a4e688d305784944d14c249920f1134b735c4f050834a72698d103ccc91a2a795e15e2dcd71e52f0971520a90263d95e07b0299ae1640963882248311e3d8731dcf32bc0c63d8348831310f61bc7548cb329429e49c830a795720c3fb0657c1062684190205f18e889222a4b308307d1066881f471264af2ac0ee25cf312b222144530222188fa3b89718c009c234ac4b18c0af2152b0378f22052d131444f326c4b46b809a0989585e4c82a9023e95632202f1311e4548c68796604b4a485e31a1e3d96e0ee05dc37584612bc2ac164af095a6a4e54f0559362dd31444c933408a324af0c72ac0ab21457a464accd14b2a225616ac183e98312b5d4b704895e4fa9a1571dc3342ae5347d4e46495e1a250a5e0ee56c2dc6385847d5cd4948c16618e5b90aa3a4e0c719224aaf96e0ca222529e606b8a2085544995942ba648eaba857d1128e3660050e23094a16e2ac184c094a03d9f00e94ac8aca0512142ac755d4cd4c42844dc93aca08a9682246890a0b318c77294078a681dc0902a9a809cd11ae4c803caf234034c5565573284515d42dc5982aca55cc2ac7995e09908918cb71663b99aa294609585126c2463584092319c4ac918b3b021b95602ca8a4287706b9361ec7903daca448a9334b700dc6f0a619c69024e3d8d2668d72dc549921222cc2561446b03d8d20e23b99a2bcb734c95
private lemma k_H4_24 : ClosedState 0 238 (0x1803000c800000000000000000000000000, 0x7fc8070000000000000000000000000000) := k 8 13 0x47828cb917aa89621366c80cd57c6331c3c447832c631a6a896218e0c729d530a66c8f608d29c4dca505eaa20968c917aa8b6e3b8ef2c4036a7a8e92d33414e34d2d2425e89689086aa5aa7976a992604d9e213624c6f10e5281a63c89124c684a312d1374f424d3333410203d5f0a98e611a614f121c2a6439265d8c92c41b2468499a65e814629c91266588439765ca5e1534dc19a9592f2a69989788e826c635dc4dc26453a3a4bd534cc930610f128c3c89a8334d31fc2726688e9e251825625abb95f594651e53307f17b0668f21b55325e9ba7a58829414a3ca5a6a82723c82a8795dc8ea5e484f12ecb7
private lemma k_H4_25 : ClosedState 0 238 (0x1803000c000100000000000000000000000, 0x7fc8070800000000000000000000000000) := k 9 18 0x334a996e0f628c484b72244bc25e968f12dc4f8f304d55526e8e85251d15526ea883251d4d52f0cd13b22416e3d89f4dc10a17a23912aaa5a16a16eb985a8cd26d3151c21c19aa996e0f12f4f347ca715f099abe3f821c4c94e28e4cc9b34c3343347888e5b80ba2493625c10a1a63d8b3074389322764841a69690a136264cd20412ec284d48f99a12e909ea25e4d922098b5a29942bc84b84d897214214389422040875649b12e19a4c42e69686223e9090216a0e27894219a1029781fd7519a26a909ea48af21c851c9f02aa8e4cd350cd09b8e6b793326c137134b595529c554b334c750bd93610a5b84dca5a4212e5aab20aaa6e909ea04594e69a764481cc69a7609b2445a9ea12f2445a89591f03893e25c4ac9b65c52d6b5648e86e14b4bc4d52d013cb34bc74a7611f1355e41d5952442043f96a7aaaaa899e06f05f0ea6388726c21c51c6798e3449f05648729c1fca335427c1025a9a616a6a94a23a14f54491324bb15516e4d433c2f51f4840d356ccf23e03a8e69d9590f50aa2762b21f8f51d40313d4371945547d33c1551d4ef2f44d4c95449109111b2ea23ea69213d412d1fc4c52f51c8fa6a66823e8e95933cf12c44ec0b15d466a5ea486384399e05133c13b324910d23a8855d418e2494a9883a8ae9512d42c4698c72952d0cf0c919e1a431c8d93133619c9690a19e5aaeaa68a388f93358c25696a760cd1a2968574cd07f2c51f53c0c466cb50cd2ea8fa629a81363357501699e4cd5d4bc5b52b09592f33c46cc7544575353d49d
private lemma k_H4_26 : ClosedState 0 238 (0x1803000c040010000000000000000000000, 0x7fc8070800100000000000000000000000) := k 8 14 0x27a5289e9ea14629c478fe0e2079a624dc0da1da8e4cc9308f90e518fa08d1643e84f49d03d07d12e4e825926b28ca294b30194790872d51b29cb709908e95d58411a9bb0a3284b43886b28c599a209d4c48d851c9d93a2ca4ca5a0931325a87553418b1fd37475330244a502494e24d531cc4ea7a05253146ca70912cccf34c0cf2dc7d11e16e59836415c43a8e498b719e13854c9316103ea9ea995f2dc2cccf1fc12d4dc9ea3a27a98a5e9a84b49d0d328e9b86995f3cc34c9310e2b219ea48365354dc069a76a98e60933d49893a9e92b4bc9b
private lemma k_H4_27 : ClosedState 0 238 (0x1803000c040000000000000000000000000, 0x7fc8070800110000000000000000000000) := k 9 17 0x13626426c4748d4ec7b0c704189312c4daca07d1b43f80feb293d1341347d1153506d27a12628d1f19e7a849801ecb97b1942ba6e08e1492146109b04c8c26781e4c929d6546c9506303c8c6698a304c8c606914d12d24c7918c650298c60319263c851b2e228554d44d4409ea3e8194630cb95318c0f21c4631029892d14c5ed2f26c02d53d331690348222729a93d324748c61690ee4d826c6309b4c413308c14c215cd4f24c792549d029cc91d2cb81f53512a3c8d123407946ca706303b8f22049b274a52dc23e5185383c92613612669aba0d2292488ba9611d414e1d479102b28d94d4256615354b4a501531dcd34cc931b24c81264a8538c61fd3508d8ee13146c791326999e09b92a1f446c1363c8ca2053324c2544c99e09896346c7929cb72d44d44d4d913a07f3641e44c4d903aada4e82669693a29d3b1ec27451c29e9a8fe11b51c9b364f31370258998f2365351364e86c91e4994a1a611b4bc9b1261490c75ec1455f26c1d42563c881594262b09ea6980d4710f52041ec7a87524403a2283507b0de268771263ca6a4e81e446c630fe9a80ea9b88e4d92a1a61024a8409265a99e12629c11b1947901b8c24092a0b9a9e4c53303747c11f14ea68c61356b4cf0631475cc0a2bd93558c5ed314cc574c6819e4da3631d9757c79058c4ac63594653a49d00794f46718c9d09529ca52dcb3
private lemma k_H4_28 : ClosedState 0 238 (0x1803400c000000000000000000000000000, 0x7fc8070840100000000000000000000000) := k 9 17 0x33c0ea19e08e698f207306ca14f434c67a925985189f13533cb14bc15b4eca599e2be5c42cc58a5e1aaa78598b14ed3d0cf27629eafa669881253d0a30b115c54d330538f228c834d51f0388959125d8588630bb1c45b818cb107b2dc59a560792cd2f33c053a5e46c792cc5d9a607b19e2dd1f31d510294c72cc5e433c79a6246cbb16213e09f024c7712a6a8c747c8d97618e5993a08f25603e9a667a5e4f8b32f41244ac8fa6e236658bd2c55124427c5086984d8ea19e3e86394a1964a8992cc3540c71854b0d30943cc15c638469aa32c295d446d5d29431c53834d3123eda82d284bb0a305189e26629c7914209f3541ed3323e6886888f9471e4cf03c8f6639661a61e68f92b14b46cbb02544f0d62ec370c70d519e34d8b22434c992dc9d04f8630d512b33c6993a18e33ca109f04990e3cc610a3574a52ec18ed0863b6a14e32c6394a19e4e96648a7217610a27cc70c733c29c27c6d02f9760895641cd3d1b4a10146a8a3e0e64acbb234698f207133c0e61f92b2ec912f4023ca3544791c426e4ec0de5187f1e42369793b245511766589b99e58831c5749593729c58a7a044a7663a3e52a42097a6e25e4e99e09f2741474c57509f4e4d1196af88f84a9760439264e83da6e6782568f8bb46cbd0284834e49b98e5b85188e87925e4984f84384fa5ea394e1554bc9084bc730a754490a6e05ba922b6988278795d52f274cf0732425d9a615f4cc1b4275331212ecd313313e2dcc726cb5
private lemma k_H4_29 : ClosedState 0 238 (0x41803000c000000000000000000000000000, 0x7fcc070840100000000000000000000000) := k 9 16 0x46c11f25ec29e26782925d56151c26a5b89a93b55451d1b33c20c4c89f31cb502c53b5cc25eba831d55262968f151c0b12542c48f0aba8e539e29e80b161c29c5892a9e9e28f97a0f214f095564bb23e33cb53442c49a814e2f53b2969ea426484c83f89f3245985387904bd1b1e4cf0cf3446596a0f14cc16e968f133c1511e4648ee5385b8b52424497a067b0e4f84f85382a926c384e0da077104f125413e24cf10c213e254cf0498f2648d11fc25a3c84d46d0c2658484552f4a3079065242369a624211f604c6a9a52413123ec8ab2585b514723eaa83f8890a6a724b5471374cc8f8722662726884999610e67a6a07f32c5e82055534d512d4b11f413e2647902663c96e5d98e16616a2ed2f04b46d0f2398368262baa5e3ca3629603a8955bc0f4f4aa9e26796213313e5a84e47916a00e61f96a4aa9e2729ba664f4b109d8588954e47933cd102547910a9e8194794e4c926c24c1e25d8cf27c32c484789765183f878849a369a878895057d3d3c49b8fe1213c43ea6a6789c89ea426984688f88f236a89212f4b107f0a599e0cb4d52f1dc0c667829853447aea9894934c34cef5cc32d4f0599a64d96a03e9624a811e9eaea1629a8254bb2155104aa7a90992488a792d0a30fc2d4489a616a658c912f25a3c407c2dd8b4dc2e658d9926a98818e24a72a494e0b54bc9685e865a724d54f07916aa49312ec18e2a651d854e49682dc7997624d4f079165079146ba96a4b5314cc17531c790478c75d4b505398e78a3e11a1766982ec5398e3c8166309262a64dca714f2ed214f4a5
private lemma k_H4_30 : ClosedState 0 238 (0x10001803000c000000000000000000000000000, 0x407fcc070840100000000000000000000000) := k 9 16 0x2ea0856940f663aea1e6cc9de0b71a64e8d94e431c14b51c1260ccef47d752d412b63446d753bcd95542c4638648af8afa9e2ae5ccada5e0b316277a769e869a660f33bd1f2742dc14b17a31811abe5b93b4cc2dd1f2d42763ccef3655d13d0b8ac6a38f30134b12742e2a396a69853c9baee1aa13d2b2ba96d6642ed7151cb74b42c652d470b194b51c2c23553d5749d0639662d42ec933653504e47913715d524a593ab78b28b293a0afadeba8d32d40b169d75063b2a1492941fc855d40b133d4d29eb293a2b20f6688d32d55d0c7042a9a69a5a9989a8d316f31c31c4a95915929ecc82742d450ab207b0c4a331d8f4b453c5945949d0d32d54d4e547003d7531c2eab783398e06496eb782be5b8ce63aba4e82c45b93a09c8baac64ed47266b898e96a7a1714f43583c83c83c93a254cf0a509933cc72cc13e6881ec9d07346ccf2c410e46ca50770924a97604793e6896a6c93608fa964bc7511b2c411f52c27d4f1d419e8d96215d08218e24c24c1d6d4750cf11e58aaa1a6a69355d4162698c71474d40419aa9e89f0d3136284cf1e65d8678c72cc31c27c27cd519ea5867a5e5a827c23ca33240ee3d99e58aba4e83f84aa7a14b5b431d3d4d42c4598598bb00799e3cd5f2da4d831cef1369e86391b4d45c419e4ada92e230aaaba82c49d13b19e63aba067a364a814a6497626e46cb117aa5b026c88f8664b114928d7525e09d09b31d750bb3553d07702c4d333c6cade25e5f4c4a7a47d5508f0aa99e3cc2d57b1555b49b0b534d4d4e491
private lemma k_H4_31 : ClosedState 0 238 (0x1803000c000000000000000000000000000, 0x100407fcc070840100000000000000000000000) := k 7 12 0x4dc9686883444842644e88e1ddbd4dccf099242639661a62426396a0ea3244dcd32be04e9b20fccf09f344952c44840139b29e8f213d1e52d0570e6908f6096a6e9a84e8a709d1b28f92131c23e4e9a226603319c3194e6996628e04b4255d41ed35274d108b0f22564f8a33244844dcd304b43d4dd3532cb1090aba13334d2d028db3075c3d28c908c63bd1f2669a96a017754c73095754f40731e53d02a6398f231d3d079564d94b4958d32f4a5
private lemma k_H4_32 : ClosedState 0 238 (0x40803000c000000000008000000000000000, 0x17fc8070000000000000000000000000000) := k 9 19 0x968730850f25b821481039a7a4cc91028e54c631668da723c97609553c26d2904f8b71e427c912ec3cc0e64089127c10e4096e5396a0131635472645b90e5397207993e1f4488ee1360a31f44d96a2dc932c44b41325185284a87955c2667994728c54c28c3b0d63d83c9665ba3e02b4950ec8703ca923d49f2ec0fa3b83e85507989f174329ea9681dd2d1b428c5d8136b0aa22a209f2543caea2e9ea12927c772d4b13440b326ca915a0bb07d194a915a4283e854ca5b162621669eac64289355c069244d11622c22c23454518b4e4b552450c4cc2c54326c2cc5c84d4770162368a951c4712e5c8239762a659936d98588588fa2e40952a65b8da1e4d130ab1a5a12f286568908a196a2dd3708304faa25b52d26a4cc54c5352d26a04da8e2e8b14cd551334dc25e4d551524b93d4cf13d02dd334b45b05baa64bc29a4088f51c34c146d9a5a9992616e2d41624da6e25e4cc133555531e69b9451cc292428a1a5a25aa39332e42b99e10e26e79854ca51265980f3194b31269b8419725ba3e1620b951c8709b8ca5b94e66826c5d99e14a2a20f2a396209b51d330a933c9305d90a24d570a7050d392a2488852ec5344f4678ee58842972a48438a696e8f992053897a6e4846d13512a7882ca328c6549620788a92c44a8c6598b504dc514651e2a393e0ca05f5147891b62c3999e0f612c4cc675b31cd2f24420433c2a4b10cf2d5372367a84bcb1334cb17b2660a52544a4810a70f12ecad54c35ea8ad61625441e45484f5430b3aaa53d3313d292a5962065077204b10b292d194ad2dc25a11e9e962668588b73255324cd7
private lemma k_H4_33 : ClosedState 0 238 (0xc0803000c000000000100000000000000000, 0x17fc8070000000000008000000000000000) := k 8 14 0x93204b8832d553c431c27a678c73c40f2c099abd81bc3291e162538788b933c658c70a915a1721222a4bb126678a31963883d4a91e246aa20530530ce319751e419e7888120c09c9e2ba8aa5d87891625a20418eb884092a438a5831d4b4a4408fa094b3a1e972a886389c8630832666386e0d11f41ed370948765c896cb8b98dd8a36cc3c43359d0f40e2548f15c5892dc58c31d5109999a19aa493d294334ac93d0cd26e3c4950912158505b8bb3442dcbd09d90e2dcc75d45443c4a5031d2d272a393b21c2f23448116266aca7781dd63026453ac64181e81e8b651a8e18e06931c64a763d85c80ae1e9466885397a7982f6b195918c58c4b0458bb3445e9e6063b321ed375ac5343d86690628d472dd27
private lemma k_H4_34 : ClosedState 0 238 (0x80000040803000c000000000100000000000000000, 0x817fc8070000000000008000000000000000) := k 8 11 0x1510971c412e308ae204b713e0e22a49d9960932f46881ecb509992626ccd08b324b7017d4724c50c4993e6582dc930969264f4cd0669264b9ae588bc93914d2ea2a63cd391e23c81955313e3322f4f31264580ee24cd70532ee4d96e2f225a689e699850c5cd772be5b848825abb93e26cd13cd5104d8c620c0d2a182f54310c27a5e9064382993e05452d2f48724d472ec28e4381f56b29a4f84b5212dc4cc2f49d90e0c654c9996e12d266318438b91324193e6380ca154bb1165b8638b94ecd7026c872d4789a209f2a43e8d732d29
private lemma k_H4_35 : ClosedState 0 238 (0x80040803000c000000000100000000000000000, 0x800000817fc8070000000000008000000000000000) := k 7 11 0x16e3c48d840a5a0f12b44b82dc61081122c08f151c05f24c4fa8e3cd3329c0a33345e9e654c302668172bc93950d2d07d3c547049af64ec5947ab320c94e47891658d3d2c431c10a638d15946581d25baaa1d2a6a5a2aa54d2112d1969ca521620c624c1f44d8f30ad24d892a422c58c9b11b0458c718d6362405e3249b5ecb707993b26c3983993b24c2723e89d9363d56504d8c624d471a32fe66c0464da8e60d3350ccf
private lemma k_H4_36 : ClosedState 0 238 (0x400040803000c000000000100000000000000000, 0x800800817fc8070000000000008000000000000000) := k 8 16 0x2dd750bd16ea886384d8992dc31ca90498c71ccad33c18421c214bd192a882a45ba8a07319e3d89f31c2dc569e23385e86798e3c42a4254bd1942f44b22c09f1ec6798e2425e85b85bb0e16eaf8c9194668f2538244d114a0d9a8649d990688a93d423c934e4788f22a615215f2a6cf9b34840e6abe61c655ccaba8a3c54304db326ac14accb9aa5879a4e458788c7065a8617a49aea28606b23c0cf24e459522f4655cca4a8a12213e548bd3d5512ec4bc3b84d99e0bb136499ae12e12e132a18c65381e85eae235c3241e810ea1b0e5d80e6538bb24cd754c19a484791552a56123c15324c15228c932dcd70630a8a5e6b996789622ca5144849c94a09d952678d126c0f23bd5335d29
private lemma k_H4_37 : ClosedState 0 238 (0x40803000c000000000100000000000000000, 0x804800817fc8070000000000008000000000000000) := k 9 16 0xb71962f4b512214b24e9c92d1454bcbb09305b19651830a30b1a11e46d390814b40bd644b125ea894e24e05f245391534b4bb51c51c19aa39514bc2a2b984b18e9c8215510f34bc2542547919a9c92d26c19a3c91a678634b29452d429a979674b5290544bd51c28a5aa9214957c33aa2a521e23125ba8e060cb176c60da352c24c62c1625b8cb1a2d1946b5aa29785e84a58f0cd54c5c494854996a294757c0a9a36c099a1262e2c09a53c57b0b705699e122658d724c302ce862d67584a917525e15f252bf91b25ecc8594685612a44dace5c5d90a719e0ad33c658d724dbd5453312905a90a28a3c4a90cd2355f094ad604f0a360c2f52f2a4366658bd24d8f08d525514ec11b266266a694765cb709f0bd1e43084ecad067a8e4ed892a425e589212dc2762d6c8981674c4936a8a5aaa85b8f30f34b43cd270cb0732f52f0204a91e25d8b90a72de1529682e4734bc9397a25a2d4d10930f14bccb079324b10668c92dc19a4994632c106668bd04ecb117c46ccd19211e5e92619a2f4b713e5384f871c938c617a4990e12f0bd71c8724e21831c5e90e24c5f2ed4705c86ba5a4d8a319612727c5b8f32ec18c4f8f329c17a26c5f02ed6716118354465102a28f14bc79926998564b50acb0eba81225a926be82ae79aa246c09371c8716726ddb09b2aedfaca0568bb1cc7892618e7aade09305f0ec24a360793d4c751c48460d710a2a4216268aa62ce3063cd71181322a9aa204a90e688b15940b28ca0ec631268d8c751d2d007324d875d495242126116ab8c75bcb29474ec14ec384dace13605517c16f6242929c5bb0e0a98e63c493192b3aa20832e5474bc26c5442d44d8538ca3c54517203663ace11b24c4184b51b18e4d818e3190632d6351d3333d43
private lemma k_H4_38 : ClosedState 0 238 (0x40803000c080000002000000000000000000, 0x17fc8070000000000108000000000000000) := k 8 13 0x14b01bb2eaa848a6ebb82b5471655cc8714b17318c136548bd2ec54cb084389b59c4ed5732ea182d4bb5244bca894b053a8e65d4312f30e51d4946c1d21d4598cb12c70434c7712e9d813c8504f0863b8a726d370a90b521c3ea523280763e8a727c24442846c9132c244cd03899a6495a042aa2538a18d318c0ba07717446c6734ca70cd25479061264b505685693627c772ec730264052dc27c7d12227a0452dc4a90e01f0988eeb99764d952152076194912d4f1
private lemma k_H4_39 : ClosedState 0 238 (0x40803000c020000002000000000000000000, 0x17fc8070080000000108000000000000000) := k 8 12 0xa68c63c452d1b2c40b89aea8ace2e6a58195451e2a1a661732663282c4d73c42c5374f41622f5550a48ca1cca508d1f52906bac21e24dd3d08114308f5cd3d29c1a69b8568b135c1c47d4a40589455ccd35dd3312947d3b0598b519c2cc5e92e0c923410a4a8e92f49486e2f646c2c45a866952234a712e0408712643b02d4634d4570cebb8be04aa6647c670428cd5ec458ae0e94cc8f92ea78294a919a0ca4880aa34c3d15c28adb95729c99878a3e9a894b1e2a24e5494ed47
private lemma k_H4_40 : ClosedState 0 238 (0x40803000c000000002000000000000000000, 0x17fc80700a0000000108000000000000000) := k 9 17 0x2523c84a4790948ca54aa61524cc7892915104bd9950c1e223d7303b9e2b2a7a32850d5155d532c40e25d88505392907c1d899829d7118c59529194252ca9025483e87703c93327a554f12525d829e3288d1dc4a9525896e011ae6a38a789eaa611e0a5254bb12f28d8321c04292a2449b2ec588ad534146244b1085031ad2122409451945448f2a53b32423c9981de2353b0e6b98ca09f146778b71dc08f0ee3c8b15dc0f2948b127c16a2b81d2118571e4214994a48f96ea783885695223e152bb8588a94f494aa60732b52f01e4853bc01167cf111e5494e2ca1431c454a764bca30429523245142daa9828d770cd291942ca02806cad12abb802b8e7896e4382a4588ca099aa2485530054eca71290969620e229e32952a99760a7a8a0a959529194b735c0760aa5697627c3c4b324405704cbb147176262998c612928e4ecf10792d42623ca5a77812e27c6520c479525282cd1b02dc710ec13d2ec518e2478478655a4a905b8c604f8b718d4d544b5023c8d96229d51484f52f42a44f84c91e1dc09e548a34cc54c1547d0388e64a962054c8114746c7d06526d510870ba09b27c1023e8288ba58a8e5381362a2bd93551c6719729c54c774cc1941948702aa5e0672647311e4da525a81332a47726c0ee3889500fc8717c35c770650e6129102328730fc12d5dc771749b2c44cc15c8313652aa601955317cd7018c652948313697814a4188f21d472ec1461e4d70518ca4380dcb10b153c1dc0812c494aa251c6521c7a96a00c6a9a7a4bc6535c1344188d8ee439521332640d7194832a4bd2dcd31530734ec14a5a81858124498a8e0ae03b9a6a98e60ca0b35d45523c29c6981e43d94e14e23d9d0f42052f51cb10d313d4bc16a2c4d351c16e29d1b0538ca1e65a81944b06e5b9a6b285e430902079194409624c52d1751de098aee5a9a69da660790309022c5810ad4c5370b11662dd5347ccd
private lemma k_H4_41 : ClosedState 0 238 (0x40803200c000000800000000000000000000, 0x17fc8070000000002108000000000000000) := k 7 11 0x50caa890899922204a505da420f2528b12dc54494972137286999292d423e5c8b51660f52d426647d552e4598720a99623984d97210a3d42a4b10a92cc5aafa2e8458338d305d22d631570b1aaea191b21c2149b2dc1722680fa5496e3ba6a6780961c8b71dc2a4f50258722dcb903c53327a3c8b9294bd
private lemma k_H4_42 : ClosedState 0 238 (0x40803000c000000800002000000000000000, 0x17fca070000000002108000000000000000) := k 8 16 0x54814a638b94ecb290a14d4bc33d3b0bd05886a2dc7d19a998ee1512c42a254863a5aa38548a8a5e999ea09a0752c53304b4132e4cf033d2d514c70b12766b93623658c0c6c195359431c4b85b96d55454d4d4a44ecb180823e8969ea26d63146318584652f259a8e4cd370b119219a3c5631210a916c2dc4ecc72141462a48714a5e85e9ea3c803c94a35dbb0c9196b9a422153b0974dc0c6438a551c8b18315f09b5bd3309dac2b182cc398f15157319d3d031e4d59751c51c94a6e46d6314d1632ae17a32d990b363d470794bc8dae62de19727c5babe03bc6931c948f24b58f139137554a6ae299a621632a65e84e4a89522d53b0588b32544685995267858cb5a8e54c54ccf1925ba3e16a33c9e84585a99e236668cb2cc4f4a30a896a0639ea195474b4162a393d335630b513916a16aa88c205e96a28e6688b18c334b32c431c8154d49
private lemma k_H4_43 : ClosedState 0 238 (0x40803000c000000800000000000000000000, 0x17fca07000000000210a000000000000000) := k 9 17 0x7902e91602e8e64896658846c9111620d43031831aa245845859996cf84181224188b6f45d0f132c162458589962f83758c22c4d43b9669d91a0a299a13b1a4c931c03c2782343489e114c71165c801cc6317497122baa5e0488c63b92a589360ce0f24d81f48b1363182c4770ce5995213208d1d4cd0850da1644dc24490aaa3a82e91a5c82d87705b0ee2e84ec5b0ee4c9622d4d303392a214124334b90bd3c42308511a0852641848d20c2f40baa391f5ec8d91609e90a1f4990b11d24583c57b2356312c104788610a1a924f49b9a60ca2e4cd09511664a4e0a917a5d89789b88354d3d042abe54d3304688b2952935c2142ec4280bc790792ec4294a2c4d70a50791945c99a3249b2dc13623c7d0512144082c49b0bb2f43a4c71960f8418214b31765e82a45893620ccf09b3247904889b2ec18c2721d4912cc5b94a09b0823c851cf514a408479225a809933c99a62205370814a4b134c11e1ccb504881d4811225a9a61a6679660770b34f44aac665831daf26c670bd0b734c17227a5bd5f306a1817a2488513c33a8e0e69d99e0a534c2722c9f006b18c39892588b922c418428124812942043c825290a36262409525b851c9490202590aa392927c0e620c79152678a52d412d214488aa99e2dc214a551c262cda525c84ec5b0ee589a604295a12f12967d5318c398f2286548568328368920da568c61cc8b05b8432ec5a90612d51c03a0da1d4ad51c270bb0a918cb728cbd02e4b714a2183199e1732ca6793d34c0b62154727a4d8588b728ccd0a389c98b28ea98c61cc27a90832847c491a45e8c60a2a7a4c44915a3991616e0c69d93608d16c13d5148b194a332410a0c621aa217b15754d512529785c847a7a4a53b35c87
private lemma k_H4_44 : ClosedState 0 238 (0x40803000c800010000000000000000000000, 0x17fc8070000000802108000000000000000) := k 6 9 0x1922e44312e1ac33478851aa2196948f60bb1924d86484d89928c4b8f60e612e0ee2f4bb0d6a892921d2f021d531340874b5291e23b85193d3d4b7
private lemma k_H4_45 : ClosedState 0 238 (0x40803000c000010000000000000000000000, 0x17fc8070800000802108000000000000000) := k 9 18 0x1671dc16a6880e2bb91e12cbd133334f30c19535f425c565512beb382644bac6ab99e12e16a6882d9a60ee6696e08f2ec0ef10cbd1e608f34423d472ec8702865daa27980fa5e8cb28d4727c2a44584593e6782d83344d11c0cf4b4ab9a22b4771ea5bb0e13e11613e04d2ec5b89f11c872b427c518b71f421c4a49f23c1cc13e3a8da3c4b90cf00fa388b64d84f91e05f3cc4f8ac99e2386784f9a63bc574dc19e8f86f14a4384b45b1ea5bae20886583247d0e2a7812e3cc7b16ea785e25a0e23c823d7508f5e5430a89355d4b2a620f15945cc2e543021c3369d2d5d54f09497201f86632c5b0f24889701eccb4b48f6141962dac23282a24f8a323c5984b99e122659ea0c23bc23819a388f223c970cd264459a203c8ba038aaa2a8f5564334a53cc21c23e52a6e55d3b0d30f5564cf03c9a20654b45b1ea5bae21a21460f511c11ccb27c1a29696e3e81c48b0b70528ca3d44721c28c5f2e424421ca3043851a8e4a4bd1924f83d99647b0e1e85848d8b951c1ea3c854c79a36204b55442d52914b026b263d416959d351dc65cb74cc19a26855d2d1e29a8cb9a6a384b4909a62deafa521360b5585d916b5a451ca4ade11b1e45aa5a09b2d42f4f52a5515540fa192908b502f56f2be598f346c244b95442054706996a94a6202a45aac24080c4912e432cf15440bd34cb905697a78a8e0cd2e42f4f14cd430870b38ee59833c7726c2f4659e2079295294f4286aa84d9ea0d14b45e8f551c13627c679a60ee5ba521522763d89113b1e53d4dd2f0bd1921a232404887613d4bca78ee4397609d93333c7726c598e623d53069a720678ee4d86584f8b71f44d96a07a54a5a1161169ea429b85995529207d34c6496e0bb3cc344b74cc12e3788716ea382d41491b45493621d2d1963b8245472f4cf46c0de0872722aa3e1e6ab8ee0820c62a49132c1d43e80d4911bcbd3c495
private lemma k_H4_46 : ClosedState 0 238 (0x40803000c000200000000000000000000000, 0x17fc8070000010802108000000000000000) := k 9 18 0x8d0c628cad0ad254122568b994625439096a3823ca915a01cc871665691a28d2f1bc16a3c8d100e5771dc939227982f52914f0951065e8c751c2524f5450998be12921cd70830b31ccbd08316665a5e378458870458b31dcbd3cca50a28b928c0b928c4daa204daa63182145eae650ca351c873241161062342f48b1dc0c63c465254a908b2b40aa4185e91f2b415a549160610da6882a8690238861b4409a235cad1524a8102688ee20ca321c25a94933018c790650ee458852b41e428c650a190e28cf120c1e23c92a5e81bc10abb8c622c8334c11621c7931ca503c8855240a18d2568b531c6ba5a4d83b89b11a08331ca93d4b702723b90e3c821c59a5e488244870e610601c93518c5b9a24396a2cc95012a3195a2e4872a40ee48810e54aca4281211e543262568a90379525ca5a1220f2568999727a9366780b95cd2d26aa381ac9b05e8ee39a6612a2cc10a9980e5455cd2d09132d2f02e6a6aeeac81e24792a1b33169980bae6ac8e951c12221cbd52c0713c4bd4bd3116b29611e52c4386753126a0f34c49c8296989295dc59b62288a957c5baa20194632f4472e62ee69a8e02459d0f41d4695640a50e4194255147892a99a9e0b73cc97825e4d96e10e2e4275440a323c4aa4ea385c851c9b31ccf50c136548478d1064ae6488a52f42a45149132c2664d83c8a90913448f3d53d14b0b505aaa24a4d119e2f4f301224a8978ee2a232ae652d4509b31c63097aa251d6b5249f
private lemma k_H4_47 : ClosedState 0 238 (0x40803000c000000000000000000000000000, 0x17fc8070000210802108000000000000000) := k 9 17 0x6b344043a86489063182d47d04b0e216a0da5c8fa1e4830428fa2e48b2dc0be4383c4668e24b822c4891a0914bcb9023a8e5e9662d41dc5c8d304baa641802f4791f53331c3b906172458459662596e4c83c4390ea04dd891c45703a9220fa428118245b30cc8d0e43c4214488721354707d0e26497a01d43c906a18c61066996a1320bd16c544f5244166488f1234b927c1e61e64dc13eb9aaa298f634c1d2298b90650870c6a59592dc1722693e11602f54c2d4f325c0e49f0488c6638f60ee22c4689f34c7d03e91a2440bc488179323d85c85c89a172309165982cc5aa8a27a7883ba360974bc748fa6595201c88d524910c704e47931c78922688116689325b866822c668da1cc991792522664a44f04704713c1740bc7b2dcb312d0cd25a8d98e22c85085008aa27a9225c805e2598e0311ac2699207b0651bcb30298ca648b94ec4c412c21c2331c5ca5a549360639361364285449eb7660c970851524683983781d52d20c0ea1c57f21c1d48526c26e908e927c0de428a92359d0398cb27c27c2344f09dafe43936c38a60488ee27cb307526c28e4d84d8cb4dc0c61bc9b196a1841a3ed58988988d15ec4c468a869980e64b84b4c710a2a49b4c44f4910b5345c9074ada2dc14d5649b1529885d4390a38723aa8616e2351f67418c286418cb27c214638c926c10a4d96ec38d210621454826a798e632c970286baa5a4ecb91924d84d83b031a6a3996617226c5996e9795a1161a216e2d44fa860f616565c634f4214598c912128a48825a3c83711c5a99a16a7aa6e328308910488bd16a4b95a2cc48425c4d95a15a0dcb30b32d5370611220720725a93e2cd451cc1964b819a799360925696e03c8f65b96a018cad26c458ca1ccb304284a1963086587254a3609713e5a81397a0a916a17a0d25a88617a2d46121cb73c495
private lemma k_H4_48 : ClosedState 0 238 (0x1100803000c000000000000000000000000000, 0x417fc8070000000000000000000000000000) := k 8 15 0x2840854dc5899e31d3b0b518e09f31c6982965ba8a5ea4e43820c448aaaa6a792f0748611528d81522f46396e5d89353c13e5ea56c080ac438a72d4152518599b21531eca731c18e5482cd3734ccb0449525ea7617a1455ac2f53b34c28cc749ca505a8134892a4a50a12dc47c1129d94a27cc703d8a2833a5e4b713ea292760c830a534c891625e854c8da5a236ad92b042aba09f10244a8a26a9b91f2569d99e5c89a84b46529610e126658b09729d8514bb0612e52f2940a954c9309baaa256a2a5e534bd12f29a04e55b256af84dc930f2a9b025085b40fe15c9329aa792f54d2d2dcd7
private lemma k_H4_49 : ClosedState 0 238 (0x8100803000c000000000000000000000000000, 0x10417fc8070000000000000000000000000000) := k 9 17 0x15d25a17249c2e5b504987f6d4750b96354d0488d7534aaa720b746d4b0204a917a6b828698a8a938b954424eae92d0d7172a6835d4d2aa9c88da960bd1967a93509a97246c9116a25a0f20bd1ea489722628daea1586b85e9ea14d04b97246d753165e8bb192488ba81dc2e4f574c730519ea658c210e1ea5e8cb2d45708d8b94c495846c5ca62aaabea8962096ab24ecb90aca5a30a9d99a09d96d5848114b2e44b427c1b93b34d373d411a1ec598bb2e409f14e798e606d2043992611a0794dd4332cf50a19ea03295220a5a46ccd0790b105c8735d4553d40f5276baa8609f1b5374b49b5bc17a2b53715751428a262ab93b2144ac0dd75131554bd2e44b49b13109b4dca284d8989373cca186e03996725c5ba861a695840a62b582b45d4b928a48818c3f922224b50ad0592e48555416b584810d08820c58724f87992e2ba6e3c9eaa899e1e208d1cc13733cf529acc8f219a3d4a6a3615296833433c6696a2cd6d15908d92b4dc1e54b5b45b54355419c4c49b0588c66ba9a0cd61c4c44d8f50a68e6ba8f2ae81575b5372a40f51cd5350d2d5bc1e23983345eb0e3386ba5a12d2629a8a5a6e8daf209f13133c49cbb26c1cc0e65d8cb2c4649ae0235612048d96208126e3f8286b09024dcb10105371ccad33cf5544d9
private lemma k_H4_50 : ClosedState 0 238 (0x40100803000c000000000000000000000000000, 0x90417fc8070000000000000000000000000000) := k 8 14 0x23652d31026c112dd4f05715f14b68c26e9d8f53cc2d4d34c423698aaa67829cd31962ee5a57f23609dac2575372aa53db7046c7711b3d5310b953d5f05ca62ba9620573d43d427d7305d8c92b4f34c4262a5aaa276a780bb54cb124c143204b114216d46c9699a13119abd936678262678c726c18731c19e1a902b09ea4faf26c82863391e31c27c27c6399232c6695a19631cb317313150c2b415a2a55323c2e63d98e9d82d2aba765ed3729c1924785992626e3c4126658cd35c32c4dcc92553b16e5887a816728454b3e2a6ca9ea4c5430a9a8635c27d3153c31d272ec1eaa193702549b02b9427a8f29d99e9e864832c3d05c9160208f230e6c98e2e47b126528c94ec0832945199a0da649e6030a5a668c72dc2361e249aee12d5b41024dd7f0733ccf5172a98bba761535dd5733d1f
private lemma k_H4_51 : ClosedState 0 238 (0x200100803000c000000000000000000000000000, 0x490417fc8070000000000000000000000000000) := k 9 16 0xb086a0f22d4750d71432d65e8b9050ca991e5e8b95d4f505a8861722ba5a2621616dc5753401ec775bca9992478342498ae9b85e9e29e85a85c85caea7a82ba5a0a99616dc575342443d84790e1371cc19ab793723c9501ecc715247a8a16117a2c4a98e61a157cb3058aba1e417a3990a4f8318459922ccf301cccd2c4214bd21ca504128a1372b45e8e6056b423691e16218711a3197a2b9269e94e14526c1363cada0e230a4589c82c4791c4f515d07331cc39363354304b8b355d2b0639361362a5434c4030644952c08420bab0aa195f134b90b506711a12669b0a6683c830eac9615d4a291a12617a6b4792d6699eaad826c27c5389b92b2b45a8b13d5d90499ea4c451543256b5aa200a770d751d44a9363d4794f4cf0cb0b331c32c334b50cb2cc1cc56ca519e63ada0a183220850ca788233850ca7b763c83889b96f19c3d48b56c3d410ea18cebc85b47794a3d42d431c4102f05618e2947a8e63c8478528f51cc0f22c4a51eacf916b7850d590f522d795d417a6b8f506481126c654f51cc53d4b5455d1753722eaca85e4a8b0a5d4850589267a80935bd4361c2c45e822cc923c03194e2f4251ec2b48731d752953d0cd0bd1cc2f4166c48bd19ab791e16f2940571049319e2e8668cf17a568588e29b87a84d94307b5bcad94a63a5a11e063856b793603c9ae335b715c5d4f1534d90518ce98523493aa2052b4e46829cbd19ea88294c74e56d0638675ac0a5624a924ead94f0ac98e16d2948d0c749d7505e9ea17217a24d6f0b954d750c72deb5aa2ae830e529d205e9ea49814e3d98e2f4a55d53d011a5e8cf2e5755351f
private lemma k_H4_52 : ClosedState 0 238 (0x100803000c000000000000000000000000000, 0x2490417fc8070000000000000000000000000000) := k 9 19 0x3d5315d43d49892756cbb093aba18e7a9b212d2f4648a1849cd30912f5512ec24e5d8c919a6c8146b5a6e8f9e60c705298e3c55b2ec27249d831315dc2f4649e68f96e0b557425a6c93628a151514aaa6e0b5575311374b4b90a198e0b531d390b58a8a86d08ad834c9f2d652cf362d370b69455448fa562a24c415a2c5a14dd2d3d44e46992d334cf0639b213d2a25d8b12442f44f487136938b90c70b12e44d89e85e89b1ae5d85ca3ebb85e82f4d71365d8b157cb705d8bd1a64883246990e26d2708da3e364cd05d83a96298972798256a2a5a1a60fe34c9102b5b3027d6f27ad9b2ea186c93d4ac9b4c42b64f48308d9b2af99a67a9a031ada9b89e96225a0ca9e89e856d1b34c29e52d3d272639ea0654f4a89ae5d8a784489b97a7a84b4833351f0cd0bb07335c66a860d756d45036e17abb9a72e6ba9ae0a134cf52ec6c82a49b0439ea0ad2f4529ae5d823c789ae0b72254529c53cb150c0d714a5d8b16654b0f547d3d06997a16203192e6c97a324d719a9b81763256f3640c92ceb98b11b2a7a7a9c92601cd8b29c4d9ea0bb3d466a5a28611611f5d46c97626e699ea3353d02eca53d5393cc4ac23eaa92b25aac825a5a896aaab6846d2d514cd015d6f16756d431510254bb5454515752d2b0730a731d3d08d050db31cd5b16d25aa893d4dc31c0ad1cd4356c2853d4e4f533d53
private lemma k_H4_53 : ClosedState 0 238 (0x1000803000c800000000000000000000000000, 0x1417fc8070000000000000000000000000000) := k 8 13 0x3c821ca91371957f29a4b8d302f5913061392c2b390e2729ea9e1b35dd4b2ec146568bf9722f41462c4a716b2f41624e9723d81520a5194791dcb117f2f4934ec01cc5524c51aaa5889886c84b46c93620c6f0275892a418cd324ca51aa5d810e25c6f0d524ca90a5364bd0830529522748706d1ecb94bc02c8fe6a94214914697854c51a5e9ea5a0524bb1469793d4b46d165053cb6aa6296b5aca498266aa9374bc2a697a7a968bf85159d0614b52f2f4a90a30b0a6a1a8b689994b5dc4dca5ad64982949ba5e1534bd3d4b40b1125350162b58ee51496a6a1a8a292d295492742b452c6516b0bb53403ba9a4e8ad35452aca50826aa68aa295493c4b7
private lemma k_H4_54 : ClosedState 0 238 (0x1000803000c000100000000000000000000000, 0x1417fc8070800000000000000000000000000) := k 8 14 0xa15741a213e10aa692f615474b42f25b54747c26aa882955d2d425e5e585074a8eb1a5aa489a8d31aa16b4b452ca92dd3704bccf06a89f2244bccf544a91514d418e5386999e13712f61d692a24e858489053aaa4dd2f06d2be0895548faa2a5952ae84bca52a251c5446785ad2f22434cb155463c1a62a4a54bcb5ab696a760bd28425e25ec294e9d82048907990e1122eca33455b0e90c20d2284b505a899136284cf12f1d253830912428215511424ea9204497a54825e9d8b60891c4bd0518c219e26c812140c24296aa8813226c8516a6784297668aaaa2879826c29a4489d20d4704d9a679ace0a527413e4e98e2f4e909f1a61b4b153c04a1d2c096a2760cf58c4ea965481761fd5526aa582646790a5a89d5440a72140d27481a4e901c9d52429cbd51531
private lemma k_H4_55 : ClosedState 0 238 (0x1000803000c000000400000000000000000000, 0x1417fc8070800100000000000000000000000) := k 9 19 0xb6963162a794b0f15242c4af82f4e90d956c28c74a3ea386c82dca3ac6302ccb0aa589795b14b58c3ccad8688c758c19cd32d41b26893aa4aba2721666c9490bd05496e1b22749f2cc2dcf35ec3cc74a962c2b1a7a04d4a4b26688d53cc2bac196905dd5d1835a53d2929797f56c30a1aa53d690a35b5475ad2d04cd8d3c40b324ca90b136569043b0e31d3902b489126ad80aa2d4a922555024cb51a26986999658832c524aa8632a65a81e43493a29cb317a69860d55292c3a5e05096a698bd3a424e3c88916218e1a231dbd2754b57429e6984e4d360c09f12624e2a5392fead84e4d35558328c5b434c93ab608534d554bd2d061d912c41a54b4d4166ae816269abaad8548428a90d31e4519661895a42cc65b1e58826d2d2b52f0b33cc74a7a9d8194214a11e29782365e8c75243bd5504b4d52ec5e84f98eb384b49daaa1a2a4a5e0bd176978f34f487001504a6890a5b8b52245d825e3cc4f4a48ee599a24e94612b1a40c4b506996ac09d2a282641764d92f10e1de58b1aaa89782e2a3ac228e97b1a9e8a481a23fac6a580ae32c5e8d2189d20933a43544904289334c792744dc2b665c5507f58ccca9613b4bd3d2a42a44bc791612c4d95741525e8b504090a10e28ca92ec3a40d2749490b74ac8529c1d2a493aa28a282d658d8d55421c3caba5154b3c531
private lemma k_H4_56 : ClosedState 0 238 (0x1000803000c000000000000000000000000000, 0x1417fc8070800100400000000000000000000) := k 9 17 0xd302044e54711c2143484098f26abb8ee6796611209d132204b30a70bc5699e1d218c9993e63868833c3e8aaaa834d71044b1052c791522849f16203caca4e8ad09e8ba25626aa592f1e47496625e4cc238b72ec26a6c96267833c7f02c56318c6b146051a921322c47d554a2a5e2de9e9a22aa4d44d45485896aae8284bb16aa29a613b58427c27c2dd6318c33c3646307b2cc534aaa663c8a352c2b44e9d263a620791624f827c391af332279a20999762cc9f16269825829a53ac64f80c61ec4f0ee4e8bb2dcc749c33c25e6996a0c66384accf14e31c13e3cd4f0b14ec97b0e09a96231d3b067ac6a5852c8d976a7aee29616d554a6aa2515474c447c25e319830de93ac99461493446a9e611f15d0b51e2a68a49d2af96e02f4a363c5242628f9496a49eb460588b51ec9f53d4d0d10b761d6151c1aa34cb509eb1e036962c79a25b9e6b184085a85aafa9784b4490449063a4bfb6604eb32525451494f55f25e5b80b6c187b27c7786a8b50bd25a3168fb0a27225e6ab3225aa494609f2d48351d5b04f827c58a92698d52d415a5198e28e5ea7613a3441523c46322c51c31c688c612f57431c5da6a13eb2b0641827c4f4b73442ecd53cd7b49c87
private lemma k_H4_57 : ClosedState 0 238 (0xc000803000c000000000000000000000000000, 0x11417fc8070000000000000000000000000000) := k 9 16 0x4eca18112668d32dd3d0b70b71669992615b35cbb0bb3642544e86b8f20d70b49903e96a10e4c84d912a2813a4496e089534b53d41aa5a81ea6a952449721aa2764d8354b70a72f41522a95a6b816f1e4cf196598174cf1965a819e5389d224b73d41340d317aa38bb29c6795209a4e9722882cc3ca6605b9ae3d53324c21c3545e9ae2e4bb04397a6c8e213b26c2646a85648533cb914329219e36453499ab60cf5bcb6a6ecb829cb90b5172c482d44299e32cad554f52055102642658f1bc2b64eca3294b304faee172a293b4cc1362944f8bd2cc659b209b13e033a6651c4f10ea2842a765c84c826c850971b4b916a0992145a96e7a99e14721c21d590a18a19aa438b949cbb3442ce5c93701f5972dc5549eaf2051b422b933544a489e8ab899ace065b6e2bade1496956b54406f32c68a36087274b95e427aa19371551374f4995c59509e96e1a22e40814dc998e22b5950eaa8b167a83d466ab603c9366785248109e9a63999a04a9762f47335d530d30aa0894cca399a5cab2034cd163d3d2862a22a29e95b0d32a239856d692e640aa617950c3d4cf0d998934d3d01c4573d42f4d7545371512e53b15b0a6ab6cca4e588679472662ba51d790a50d935c5ca9202c4f5172b799e06796a2e4f551d371590a91591854ecd3171292b6aa61a699851d7150d3d0589331b2a482e4bb2663655b1450b72742cc499aa9e86ca6e37819ea29722666b92713914d2725b4b70b92724ec35db332e0b73d46b8b90a419eb7827644b4a5b5530f4d324ead899899ad22b61725143b5e4a4a8609b5bc33cd91a151d3766c1fc4e8ad96a02ed4d2b2ad9494e424ead84ea7a3d85655b286ccb2201ba6eb583d46b86b96ead82b64f9ea9bb2e0a696ea293b50d7109b09e9660fe5b8b13d4d1144a1
private lemma k_H4_58 : ClosedState 0 238 (0x44000803000c000000000000000000000000000, 0x91417fc8070000000000000000000000000000) := k 9 15 0x1851145ad5911b13215447ca390ebc8354534cd2cebc867c265793354918421c515750439691854e5752541ea8f94900bcf547c99bae0c71966c91f66d590a708d92a28d3309c97935465a3e05645547cf517267b220b2ace43826c3c8b5594250b296a2f2292ba92a11f3546b94630b02508a184ed432aaa3858ccd24e8f8c8866aaab285089514714728c1ea5d92a4e8d9031cad16e4c99abc8265670b305c93a364350babaa9213a3a22ea61c33d913824ea8e09519e9d927595390334678fe2ed6505694a33cd9564d112b26e13209f3d54719eb38688b70438f2568b50b1b3a208a9927067afe95895a9e41933565511911752b20eac88da33419a3d4cf0bc9b203d172c1aa29d852581066ad252543151535474dc1366787a8b947c9984dcf509b016c1561ccd1aeb293309547d69074d751d3535330870c49ea67a8ea48b385c85c96e2fe55d3b4aca48254cf1762e51f5442a24d82dd47334544d74e55306686592621cf546cb1
private lemma k_H4_59 : ClosedState 0 238 (0x204000803000c000000000000000000000000000, 0x491417fc8070000000000000000000000000000) := k 9 16 0xb50d315a51cef2a219a3a40c73bd8f2e29883355d0ef54d4f07b0cd2b43420c2519a214a4c9332cd3d27409f5645105eade04127cc74c42a4a10132698cd62cb904396a2e45e9aa0f663850dd70c48ef62c9ba62146a8ae20599a63bca10e95458509bb161461d2c09021cd0b4548ef2855d51c02e49b63d31142262285a53bca8a6653821cd30529526145c53101e93ea1ade1431a6b88208cd61537143050c931e6668d12742562d25e5a11ec17a699e63a5370798b7a86b8aa69e817428d5b3441ae519960f532c5e95212a5a82e4572755103664eaea5fcd34ccb109f04cc152cccd09f1962f4668116588b532c02a5999a2f55d032c9f2c4334689662f57123c10453816645996334930569ea0a515cd117a4fa6e14e2940d750cb133468aa615a15a4582ea4e4b3152528ac97a3d80ad17a3c887574c7ab24f98e6c8102568c48f62da5999a16a16a2cccd04708b08b51c9b94e5c9a614361c4f5770b9b1e5c419a63a860b327463a7a4ad6f0a192b2e430a54d5525659a8a063b42208cd1934f53726ccf
private lemma k_H4_60 : ClosedState 0 238 (0x8004000803000c000100000000000000000000000, 0x2491417fc8070000000000000000000000000000) := k 7 12 0x269362b531026d9111c08526d5528a2e9d21ea334369621120165389d05c45d7241fc4c4cf14ebc826871274cd059826c55554cd0da5886783689d2aa2a9d25b86886d0cf06d2f4e905b28c9f0a29d20b7136c789e10634d670419362f81422d82593622cd30c784daa62789f20c5194e0ad26c5482a4892b228cd50c72944f976146052886268a12745d4328da588ad82244e9522dd531a958c24ec18adae615b1271ed8b58ca347c87
private lemma k_H4_61 : ClosedState 0 238 (0x8004000803000c000000000000000000000000000, 0x2491417fc8070000100000000000000000000000) := k 9 16 0x14d27cc70b11455cc0c7565754cc5d5430688bb23c0b75bc9baca5349d07907933c274b731d71053a9a62c26447853d752756f26ea485d8d10bb04e8533a43599e27cc763d31033d6328663829963028d3956c13abaac6c582b45e8eacc8b194311f27a5cca1b1e17a28c2ec518f35cc12a5da86cc9aa2d217616e53b320e92ea55cbb0b729cc2ae6a2a4e4384982ec4990a275690a926e4f5710adada1734f44f5a11556b57506cae64cd591620b1943594aa95b4f45d4abab226e58ae20688995d49e9aa1335d4a198ec782dc17a47926b79375253113134e1762dd9905b90eae8146ba94321cc7199515272941ec096539a634413e525511a25d814aa98c663805a5d9aa31c292e68354bb16a2385a8c71ed530d356d590a89760c663854c4496d2a41fc1aa2395a17654aa2ac8f219e0f634c6793e0a4aa23448708729cbb0a8a72534b314d2b42ec5a8688cf0932ec598698d513a5b9422ae1a650d7129298868409b1746d13ab89762b4715d447ca486a9532b69c82d4d32a2a697556495035a2a8a5274d305133c0f68f9a21aa28a3557316f50c2e2388a154cbb0508992142742a4d51e42e29892a598528a11534e40a960c2d50cc74f421c54c8d91e05989f23c5d15302496e8d89d6742dc9934415a4dc81075274cf031a6e30e498cf32cb13d42b45881049395207f0a923c4a9b21064e8b1294b31a60a32d42a4c706c96a4c83d4a704794ea996243820c8913d0b2a7a47d3127404d2744d9660b30f61d89b54cb10790570f546cb129cb702b96e15a7985b8f347c2dc710b70b7152c085988d953644c0a9e13720447ab25885989916229a2649d0ef4dca2a62498448524890c2438c0816e089362cc69ac62a6ac96226e1664e87a98e1732cd9909b93a31d4916d0b709926cc763d3133ccd
private lemma k_H4_62 : ClosedState 0 238 (0x200004000803000c000000000000000000000000000, 0x82491417fc8070000000000000000000000000000) := k 8 16 0x9e8a11c40d35dc1841e4228a53641c44e8a534c872ecf50699620713540727a962a18534699623553302e8a8aee5642942549eadaa181ccb153cbb0d91624b8a193729cbd35c26429e1596cd3334c365432c4cd09e97627447c2a2448a14f40a12544d97647cd10524a1b6e564952a210e9e9a611f0634f48731cf50779592542ea4a9760959332ec510a52853d03f8ae1332ec2ec99b2206d21c4ca7a4e9626b84dcb114e08124c538275712b207f5c4acb4a69a6629a0fe0ac95ac0902498449068f99a0999062cd1f2e4b70870b15645249c89ca7a16e59d510d0959544ada6e04d89359c0b159c874f5b308730ecfa8626e8f8694950b129aa8a667a8c48594615a4a4826db30ee6242a41fc269a6b18f52c4cd33c2742dc286b493928434c4384ccad1523cab20a52ec142698d12dd3d07323609b544a199e0b750cd12c4f503b94a13a23e598832dc2dcd301372dd8958c625592c4cf334f3
private lemma k_H4_63 : ClosedState 0 238 (0x4000803000c000000000000000000000000000, 0x2082491417fc8070000000000000000000000000000) := k 9 16 0x24cc390e0b93d4366cba624d85d5312de2ced9ad660c16a2f5770cd0d9a6e46d6f2b6b587ab1e698bb8e91723d5510cd11b1aa4087a85884a8b13d42c477943335b324c17698867828c952ec2ecb13d466ad67982e4d306b8aa20c16a7aab65d8638cb99a2e51f04e9a60850f553c10a2a8c190e93ab65d822409d2044c926988b13342ea519aa8f8b885cb6602157519a4e8b14c45757918f5a59709b545335dc16214f2b68d8259834dd1f3345e9e6031cad14228a2c411c9527442a624d8328b53d45e41eabc91232228a4e858c4d84d86ecb8d30c4172ba81328dacad68c298826e3b85b4c47a9626699e5b829ea897618e24ea693702e42328c41ac6126b9a3e04da9a9983545ca3e44827cd502949b4ccc72ec25c3682b8b94dcb15dc2dc5c81a641aa20f634d6f5ac32eb196760c56c09f1ccbb9a6342b1ad606958d834dc1373d420cb92dd1f026c5a8cd6cc26c56d7726ea8a9a9999e0ef07a93ea68092c4a920588bd64c9f1cd6305e9b2b583347a85a0b73d42cccd6655b4dc2ec2ba8f85da625282baa79332ecf53545dc33c53a6e49d453cd59
private lemma k_H4_64 : ClosedState 0 238 (0x10020803000c000000000000000000000000000, 0x51417fc8070000000000000000000000000000) := k 8 14 0x2c4274f5172a884e8931b2175255650cb937256a8895a3e48850cba8a194b5e4d923e668b933c19f58d370d952cf30bb0cd4cc15b3343353324c23e668d32c40aa508639365daee0831268f8154a11365dad60772d4aa8b79435d40a757cb59775d49509a8c61fd4b1750d91772864ad752545bca8a964d85e89d2965c8266044c712e4d80224d8871e4b713305cc932dd5b296bb8133604605ad1435d56521415a4d9b2af8b984dac6b599a67814e3e8ea23e2b64cc935d41226c86c86c9392444cc9b5d4950cf11f2665b8999a612613326ccf032a3e4ccb70b10b133cd36b415b47c9996e26669aea668af8062ad96ebb93952cf3534292ae82947755414e4889b5440de17ad984d9a629279aa25882dc4886999aa68244775541661975f573554136b9a9ab785e832cbd2924889b544cf0d10a90be9775b56f0b3545550af9221260cf5b4afade5449b53452cba857cb3545353652f
private lemma k_H4_65 : ClosedState 0 238 (0x10080803000c000000000000000000000000000, 0x51617fc8070000000000000000000000000000) := k 9 14 0x106668b90146ba93a66aee1760a3166b183bad69384dccd17a5b85893d3bcf306396a16620ccd17267859424d5d27a568b105a9222e44e55527a548534b905c99e2c45daee03f90607f08ca358d6b2dc0a3544910aeaa25480ee519de2cd3713d3c41aaae94d2e4f356455cb99630cd18e07f3347aa9ab581e22e57755c9b99e17b1662dc01f63cb30c92dd6349c19acc85c8f15ac10ebd96b69d5702cd5958d373cd3516319949c2b6be85b927664ad0cd5cc14f4e4ab9e60669529c83cd7b16563d275cca583557529ab1a7a02cc4f544d50b190663809d20c4994e66831cb70438f3595275d43342ae6aa729eaf613a27a54ae27a85cc870ab94f3cc0c49e6b6aae53d731731063cd6b49c13a18ec099a17327a4885a8489b2cc8f15d56305957d5d5514d417b5cd7508752c4f443aaeaaa8e0b568429c5a8c73d45c86a8b9aaa4f56d12b0788d563cb8aaa4f58909caaa4f45549eada18e2aa0b35d49caba4ac91172a88e216b29ac382da2f2488cd18c2ab4eba82646789d3c41e2aca6eb18488b9545350bd14729c1ecc73bd3b
private lemma k_H4_66 : ClosedState 0 238 (0x10800803000c000000000000000000000000000, 0x51e17fc8070000000000000000000000000000) := k 9 18 0xa914e2c55f06c850a723a55f27c58c355990539e2c79e60b54cc9c96b0af94e087354bb2dc09b19ab2a6e27a2a24f4bb354f35743344cc9d15b2965d82f619ad690a998958bcb5a0cd15d3329c0811dd5127a588102199464ccbb57c1023b8508d7028c2735c4daa25dad615b1363b96b08307a9930ccb30364b30f534db30f54cd9929217513d29c589ea2966c94968c1e21363d4310b76647705acc3ac63d82796653a561b23025241221199304d846999635eccd96b0cc43a9eaf93e17a1fc0b92feaf84898f55d6b2965d857cb1aea0f25d83347f2c426c9d4cc19abd80a7245513542dcf163d3d066aca1767a9b279a9a0ee2dc52c2a44f8b994b3cc772ec1ea2855f07aabe4f83549d09d2ecf34f4534b5856827cd12cc5d9e66ca6a1d20f51724e8d969c2725289b1752c29a85ec6ca7a2c4f528aaf82cc5889e4f40d26394526c2c4f5172a687a9452f42c41353345e9b212a17c1ea668fe589662721e413a9c94517c2f42726a9452445c91e0d52947f05888e4d9761391e2564950529762cc5ea7a1725894e28a197534a490a2725094679812a5d84e962ba85a93916314956ca194e17a588319431e66ca9a13658c22d4308b18e2f850d633bc2c4334a717631d7b0d96653d0ab8538bb3cc51ae6142365630bcb765cd4b4d409114e5eb32a290e28a3329e82195b2ec5885d4510815344d4a49a627a3d4a297a07921c4d99213a07918485334a72dd471572860b32a4489aa3c4172bd8a696161c2d69a94934ca88788f2a386685c8b33cca68132d68254d52ccf50799aaaba7a4e8574548a157c5ed5713d16a5154701424e8a96545eabaad8524850489aa5eaa25d8a6815b4f4cd3d4011c1b4f4cd3d5612745c96217a13e166166be99a3249d3652f
private lemma k_H4_67 : ClosedState 0 238 (0x18000803000d000000000000000000000000000, 0x59e17fc8070000000000000000000000000000) := k 7 14 0x14e35c9315d2cc13eb784d95b1e409156cf30f550d511cc32c332a195124c570ab96f13566415d2449f15526a528d115aba85559909f09f284568a55d45509b544bb0912f409f2ec9b2d4f104d96215f1bc798ae9352944996607b26c13624ccd2b40a58c6be9374d4499662d4cf00fa588cf26c5d4a8a6a599a209f1ec12626d752b4294a93249d
private lemma k_H4_68 : ClosedState 0 238 (0x18000803000c000000000000000000000000000, 0x59e17fc8071000000000000000000000000000) := k 9 16 0xb30428b30ceb98ca03496e2f46b952244d50b717a78809e2cd7b28618826d371e23c81aa5a8b721cd301924f8ca4d8cea3816e439a60993d4cd1920a609d9366495a14e0d513c3c9a2093294cd2cc1393346b92607b166af8698cd264509ea08e1a69caae5ba7a4e81a6aa9753349c81f45a9521222d4574bb96f5545ec6dc575349aa6e1a219249828cd13d49d02f45b244b95441eaae89a8f524c34ca901ec735d406f34595372ae87aaa24e56f0a89eabea7a588a59390f11222e54d0f105baae4e835cb75d4272525731a269aba0d30655ccb717a3541aa9c85e827c56b3215a27d751544d49d3c4a29220ab9264e84ea722e6a294a16f24c9b4f421c2757b366292a1856cf318f33a5e8205490a1a5669a8a1264e92210a1dc9b0d52e5510508a626c2b81a4528b921c4d94e17328626abd90e04f57b2443b15c5f51cbb04a9661e434c3d82844f09cac23c9660e62cc04a08cb3544b12741a6ae8beaea073276698b3196b78418cb16604eb66042a190269aa215b29abd84eae2a396a0630ad24c5da8604996a2c4a726e698699520934ec25c2b4932f45d89d97b0b78e6a1a6e2d64ad45077058af67a82c4f509376c3b275510ab8bd3541a6b99435142ecf14f42869b83cd5128638827cd526e698355512a55b13717712c176bd8bd9732cc5f05a8b129c4f86986aaf6bc8498d368c8751c910930f52960408b1574f55849d0ab94b634aea6e0c65cc3d85b9662ee1623993b34d6f0a4b1a0b328a4d4f527413aba8caa3832829c5686e0a9584790589ea3193a9e99a17b55ca282dcb30b316e698bb5bc52c16eba8d5574aaab613e2924285352b1a25eaa25c84e849b1a1ea9c84d57351414d274230498f55cc9d8e20534951620a9492742cc4f9723c5755bc3c4ba92b057c9d2c45b9ea1433cd495441946e40935d4155cc9d93a3c53d26ccf
private lemma k_H4_69 : ClosedState 0 238 (0x10000803000c000000000000000000000000000, 0xd9e17fc8070000000000000000000000000000) := k 8 12 0x9f19e04e44e5a729d5f27c4e413d2146cb1e13929d5f69ccf5547a8a882540cc394cc0e69983f87b58d971391615458729c03caea6b9760ee1ae02cbb0bd4cc1ae3349d4f55f2dc0b934e19a3d47b58cb716332e0793349c96e1024b93613606926da708716527ad38b1b2e5b8ccaaeaf83556309113e26d515accf53428a67836410258b0e5381dd5f07704e8eeaf9625b85983b8d957c3656b33d510cd14b27c1b24e8599e21661e25849d1aaaf99e9ea6a06495a2cc9d0b083249d1723d89f544b103346493a3d9b20d329c1dcb333d3b
private lemma k_H4_70 : ClosedState 0 238 (0x40020803000c000000000000000000000000000, 0x151417fc8070000000000000000000000000000) := k 7 13 0x1332942c43428f94760423e15a2ccd914ec08b15e4365610d094760425401d9b21ab02488d15e49c80dac3a8eb0ada09793250c95a6616124ccf514cd0cd1e613212f24cb15e40498eebb9962964acbb00584931dd7732d2f2c4d95444e459d812c603fb4665d8102c45560d775542b419a1094e12658a6e0cb2c658a86a38aa8a194951c0b92c44caaa978aa9e699812a7989359c04ab02a39335e4cd47cf5
private lemma k_H4_71 : ClosedState 0 238 (0x40080803000c000000000000000000000000000, 0x151617fc8070000000000000000000000000000) := k 8 16 0xc7017cbb16a6a8993cc274ab80f57317529ab1a8e09c9aa5d8b700d15d42b2ec649aa3c5730b5192b19e60a91ec518a74ec87035463b063181575cd39292a390e0b7344648bb3cc58c9380c72cc659b21b253ac6078b3abaaba16a99ab20238f64dc78b0e1924aad209313a6a83d98e9ca7652813a3d8a733c0827981e44e8c6234cf2cc13a0cf1ccd91a2a98ac939133544d52ec10e3d8439aa056ab23c93d33cc70638cf15c4c86a9525b9ea04a8aa5985a4b33323c82b42999e2cc730b323c0ec58c14ed9ababc9690830b71660b71fdb12c468afa4e80792c63b8f52041e4b160468a6e0912cc20c8716e6399a02194e2748702dcf321c0bb3cc87162c384e1530a35acb71fcb9
private lemma k_H4_72 : ClosedState 0 238 (0x42000803000c000000000000000000000000000, 0x151e17fc8070000000000000000000000000000) := k 8 12 0x60d530528d14ec9f05149d1b27a8604b09026699e09101f2cc204b73d435c091325270b735c7703183193a678d73d4b10979ae1392cc354ab99e13a5b9ea5d8458399622a40f52cc5a93e6884f97602ed8554cf533cd954435c6682c45daea78814a6bada19a4ed6309f27693ac20e61622ecf15640ee3d49d0645572964e84e9aa5482862a561274d90b117678ad20b735c27c3253b49c2b2af859d890bb3555729a7aaa29e84e85356149c5c83485c942a980671eca149c4e4a19ea4f85c8a493913959cf533d33
private lemma k_H4_73 : ClosedState 0 238 (0x40000803000c000000000000000000000000000, 0x171e17fc8070000000000000000000000000000) := k 9 16 0x1e279aca2ce13e4ecb115f2965daa209d26409d162478b0b3e63d731735dc2045157317352c7b4ec364f34cc4e461c669620d2ba8648688c75d44ec275392ea66b761615a41461a24f85096ec8962d1a8e0a8ac2548f119a19a19a9d8568b70f14ec615491dc0d116e6a96631cf50ad0625093a1521921066395a1a231cb33642a413e479b22be152a3879aaeb98544d552c5d5332ec1362cd6109f09f5848f1e258a7a28e2dc284f303d4f35442dd494f43cc57cab8a59eaa883cd514f4255472ec0c91a6af93e13d07e2842babe5acb72c41622c20832b4c71922ed5f27c2c61e2689662ecf33654f0a685c8f69d85341663da7616e7993a29a0b31ed3b2c53d0598cd192799b29b854d510515513d5471690731720b70b707c9929a4e84c8810c8ac2515732a669a662ee04f93a6880cf27561654b10b12dcf50a5a66938b9544272b08f50ddaf61e62c22fae693a8ea48ba95d2d22ba17565cb3ab22ce1735e5751731ea4ea8a9994750c2846c8142ae8d927478ae61b22b2525730d957d330b115207305517b2757724e588489aa5d87881541b274b71966b85644cca8936678cb06a854c33c69a664e8a9584acaba3060dc93ad1abe13abd953544b30b0951274b73d415d1ea585531cc6841e43a85885bada49c7105baea30ac22f66893a66a7a2a20365612046a96615209b902caaa25885396e7a80d0ab258aa6398a3933204cd0bc951574b95552f
private lemma k_H4_74 : ClosedState 0 238 (0x20803000c000000000000000000000000000, 0x551417fc8070000000000000000000000000000) := k 8 13 0xa484893354c09d29d370bb53d4706caaa1260cb24cb10a947d470ad0a48665916d4b52aa58a9a2aa14e1d54704d88d33c4ca9ab68122498a74cc0a3aca3892667a8a668176334931aa7982ce2ce43ab6544bb0934cd530669661aa5d815a338a70568ce15d752964a84c99a49812aa7a3e29cb70448d31b20c729415a489aab3879a965d85b8b38cd56ca7031c66ada418354bb16e79a3e43a8e16624c0b38cb1856d0ad4dc5b55b51ca70334b35b4d94bcf5
private lemma k_H4_75 : ClosedState 0 238 (0x80803000c000000000000000000000000000, 0x551617fc8070000000000000000000000000000) := k 8 13 0x18e678798e6b694f3d4334334419333cd2709b9e62dc1aa79815aa891a2dccf3d403a9226a8b997b4f44cd4d3cd2756416d61d7b2d60a331c53cacaf652d3d29a0f3079a9e525755ec21d5b04194a21c1766a9e614a0a64386a8f13cd734f45ad4d49c16e20da702dcb318e508d10295753cc33cb30cf31c1424e96eda809d0ec911a279b166a9373d5470d50c716aa8829454b0a4ad6506a8cf31d6d0a90a50ad9466aa4e05298e2d4a33d466aba1ea053b6a6aa4ea68528cd5553b
private lemma k_H4_76 : ClosedState 0 238 (0x803000c000000000000000000000000000, 0x551e17fc8070000000000000000000000000000) := k 9 16 0x15f27433c5b9ea16e6685b8354f533d590598571451664e9ea0a127a544d70773342744385d8c593a9e84399e7a96ea98a68334648f66c8cf4ec0b12dec394e26629210e6caba2ce5541425d85d8b727454a7a09d5cc9ba8ea294a16213a27a514a91626482924f5452b25284984991a6a9760ba8a33c57315106aac213a2eca14f56d02849d1e29ea8a5b9ae15b5741a6a98e619e36458415a48b0a4eada069aa639ab20599269e81263b96e13a59ac229213a598a924468a8a668518cb07316d04f8fe2deb6a7a4ac04733c4fa8e24c8d1331a65293a03f8f26780be9e92b0fe4e9a26a9660cb24c33465865a8e538659b205d5442a23989d34ccf2d426e354a90d519aa38668184991421aa3358b28a9e93a01b9422649d19a6796e7aa5e1432669b81b25093e2be0b329c5d942364f34f44f42b650976a2856cbb1330792665383b8a12ec58abe0b38c956cbd86c9223464d831c6a976364f557c9f04e8f14f4306a7a665acf353416247865095031c8f2eca11b24882b65cd3d28aaf94a1aa0c19a65d8b34f4f50b303f89b17c3548f2ec354334b31620d52ec58ae69e83d4bb09d26d430c39731e247a927981ea5d8b134c5180690c65d9e628d3d185515730274bb3cd7b04186736436429cf35747aa864389e8509762c403b21ca10d319a7a94e5ba8e0d53d41664cca75141b2a3814e69b6e09994a3d57567cc393e162364875740d319a3d8d92741b24e96a19a2d40c23d98e538ad94d2c5490588d9584a28f550c95a7615d16118f4ed732ce9995103d4d527478813a5d84e9627982755d60c13aa495957c584aca8e1890d18ee3d5993564e8d355d7309d09d68cb087a94959c51418d5f14560d734cd3d02cc9f0b50864394e1420b72ccf50a11eacc82ccf562c14eb682766b56d33ec1aba1aa9eac24e82c53d3c55b4bd27
private lemma k_H4_77 : ClosedState 0 238 (0x1003100c800000000000000000000000000, 0xffc8070000000000000000000000000000) := k 9 16 0xac8a11631020d309a25ecba7a50844844a5a02d9a63c8854cca529c28e968a383d8a39463f8af4f44749681b44aa424b53d1235453708915128c57a5e11d34c11d4941bca534c7906d092a3a32851ca491226ca528d332c42ee4488103f0b753c4b49a8e2244ab07925a5185249e9514bc9593606354c254b708908d57cab05506f1d428c498ee0821262d88d03f2ac9503a8555dc2549e955474894bc28e4384681cc4387e4a9569580951d58557c2b2af96d23414921c952dd232c4494a98524632dc558474aa91226c0eaad83aa663b89685dd2529e998aa9b231834d3327e40a5e08e93927eaf91a1494cc2ad5b2dd2309f88d2ac4b5472669594a1622dc0b98e655a9ead94714f15d26a97854d5b27a9685b8528b75dd254cc2be4685596e91858857d332ad2b284bb0082a7912528508998999231e4a529c48c48ca52ecc712323a2564c89f0870654bd2d27e23a0e627810577085565211469981a63f859c1d5913129a89196e51a5a09aa5a5181acf30de14625c378b718c2c9a60974d4ab4cc256438919372240629a8fa08f6140ae3189f55408f3bc4f13e1e8551d426a2c91aa896202d8a351c631160de09151c872c408e8a6368a78b29a89792356c2c413475544ab2ecb90ab01d11224c25a5584bc918e2579b24c85ed2f276052533494909222bc5505706311d51c9f12128e23aa8a7613f2729e89ca8e15526a3a8655452f057c7727c0ee9a92524d3334c13724d330af0951d45dc0fabda3a9aa5e12a91848855a669291a1260c61611f44aaa612124aaf93e9b8a884847911d5455f48c7f2c4cb
private lemma k_H4_78 : ClosedState 0 238 (0x41003100c000000000000000000000000000, 0xffc8070800000000000000000000000000) := k 9 18 0x4c843802d2b2ec10449813e0c6308f2b096549495a66528998870f324a4ac194358999461325b84394ea381d555544b904d9725d82984cca8abe51c9f16e599620fe08f13b4b4d8a960a38ea95ab24381d9670a71069589a8da12e10a2449b1472a2538c61254cc9f4bc26e4d9334841dc1f443aa20774cc4ad6d0975ec0fa3b88757c1f4ac807e79ade5956d2f69b92f26c12226c5505ca5603526c264a70faaa829d37266b28ea0b78fe9585347d4cd2534c5d447c909330ec2bc554a88ea1364c82c8f296827c5853323e368a8a5a3ea6a0f205326c29c8913236822c5d9362bc952dcb10f3266133272a78554254ad5104ad4746c25ea792b5442c4488c60871ec488aa9a83b846d390834bc872dcb533c2424889a844a764385389f0999361fccf04b89933cb72e40f249533044a724cd1f0485231e4a7294c702bd3d54416e9b93d4cc14a0896104f89793d2bc2dca5254468e20831666988d244bb15501f5474bc0f634d8f2a69d8478af4f48d9de0af5d411e2e5751d48d2c4041246438f22e412b4b54727a77828e9593d5d48d29c06e5d49503e8b6aa8236c290a1620792bc1f4b11d416c46c912155534c0a74bc9690e10a5c96e6797a04f8ab21c7105d9a6488029a6a36a8e5448b015d4f51ca891f1fc1d43294602544122c5d8c62724bc12627d9f23628e45aa229e9a8fe01fc59254552364682a65386b4bc8d9a64380ed2127212f52c8da8e13d34c9aa661352351f24427a4681d48727a6995e5885881262aa5e4384389157c544438910479620ce4389118c0911f41024389124cb1155352d4cb
private lemma k_H4_79 : ClosedState 0 238 (0x1003100c000000000000000000000000000, 0x40ffc8070800000000000000000000000000) := k 9 16 0x12323e0448f61d44b4545354bc5d02d9474ac12eaa93547c18c39a5e438a882ed3312d0fa31807d16431142998fe9a84d4b6a5a4d8b72c4cf0ef0b733cbd03a976097242798aa95d4bcb116e1470752daa8a5629625656c8fa42aa855434c5d0d24280da4d9a63aa5a12f23e3aaba6784dd2d12d48c8f98e2560852dccf00821e8915d4752c4bd56405913cb1038a5625e4d99e12d2aa9597a0fa2ac4685280557511f2a2aa92d2542348f1665d811a2a8e611a3b88f1361de52825e969552544c84acab13d48cef075234bd36409d4e51f04851f25ee38ce09f1722655516b0993cd1f2364bd5109f1722742965ac8f895b0641816a4387b47cf34d45507b08e2ce4dc7712e4d8116c1a3e0a097d4e49aa3e7996e6784c80e658a6a2a84c8438ab2c48d32d4f2bc15f1514dccf18e5981212543e8ee13f3cc8713f04e92a3b82490eb389099d12125497a6e679622d404f8911c4993642a62989c91a588478aa93d0a5aaa3e89904f49f4b48f92b3bc469b21233bcb12f44f40ea6ca3e4bc9a81f4bd0509e624d3515427a13abb8ee0d92cc49a6e4d99e04fa7a2f4b1027c14c771d48913616b4f4122baade5081dc598a61c44893a2f4cf34caf01bd472c45a80ce599b263815e059b22208f22652d364bd2942ae27e27e9292d51c0a69295b4ccb10999624840ce9a8e2090a6a28eaab220da449a62de5449b33c1915d4d309101e8915d4752c4bd01a49b33cc72e53b
private lemma k_H4_80 : ClosedState 0 238 (0x20061003000c000000000000000000000000000, 0xffc9070000000000000000000000000000) := k 8 13 0x26a19a136c88c88b9a42c29615341635ccb3b3a5855157c2ce4a85452d29ac5862c5f17f1223349b33c15162c5f39d4709c93616a48416ac8a72af80f20fd4718ece831af2a8865cb701d92d6741f5615440ee2dc7d57cb102ea5e4c7585210c74e42723384ac9b14acb96e15f04ab2a4b577484192bc9614bd512ec272272d685e85eaea1535349c92a17a5ab2e5b81e4a397a1672f4890b396a32a90ac2032c55654b52eabc85e9eaa8926a7816ebb95f2729092d0b2a72a38a78b295f60c1a64ac15d7b60cb15353705399a0c0ac616a3359109119abcaea4dd4d05946116216e668afa72ba92d53d31
private lemma k_H4_81 : ClosedState 0 238 (0x61003000c000000000000000000000000000, 0x20000ffc9070000000000000000000000000000) := k 9 14 0x46ac225e4d49127215f31c6596a12b0242aa922bba9e5252f0979129697a1a65c809132c64a5e9a85b92f0cd4d4a6a5604c8176bb97a3259324c332bba469793953c4bc0b519a1ea5e1969cacea496212f26c1a2bd9260458930f42c9a20961acd31925b818d231160b519a2b84b55529e439266589689119a598a88b49514bc162c68638f218e5a84d99a9c858d4929a1ea18e3c86396a9c844a5a0ca26ccd4dc1624383963c8b92d44899a2f4244c94ac5d425eb4895aea5a84da5aaa94e2a61692d53502f463b225a55330a968ba8345752545452d04397a97a9e05e94f2de3396a1a63452d4ac0bd2c44bd512d421c58a72a4976a38169254224a72d52b14d12d2c4042c184ad83316d39872eea58e94dc2ea5a816d2c4669e62dabb96e96a9e13152c0ee214cd27225a4855504d9a630666a9a09b60cbba969b8af985137554a5a5e25a08b12b5ecb73cd4f5bc0c90ae1665caaa5254b12f09795536e5b80d4f339d2b57c2aa5252b04896d5d53905b96697a9ea884b44d47b5e434e1085aa6e05f1369bb9a34ea7b6605b2aad98bf9631eda312f12f5549b83e84a8a724417c8f136d980fadda6a53c0794d52d16a9bac63185ed352721611941b49b4dc26d551b30a697f70cd9b9a10e26da34acd30a79660b54dca78ca0a7aee5ecb30ec9351ccf
private lemma k_H4_82 : ClosedState 0 238 (0x21003400c000000000000000000000000000, 0x40ffc9070000000000000000000000000000) := k 9 15 0xae6682349116a6584accd2dc11e3c8ab0af0f21664891a09d4ac4ac4dcf32ac4acb30f32dccd01269b91a195302aa9634d49132d5104d55524425e9599a2f425e4dccd00ed752ba66b1658c594aa85958b05d5b52b0aaaea97aa22a25a42f52b5342dc5985982d4599223cd8b0cd58d490b718e9ba720588764896918e9aa8e53852c2f469a564e55f0e71e69f89c81351dc59a96485391710954e53157c39d3f56c17aa886a8cb4e41969ca462aa02c88b29434c9d21cb1a721222d52b52c16a688bd2c5472ec54448d49090abe0ce9564bca3aa238a9e4c412b29ea99474e44ac9094f28e3f82a6a49315ec9b097b160ab57c97a9e17a3552b0798e757c97ab6a882a64ad213cc979a6ba865816a2cc791024999a012b1ad9d54471334b159416357d650234c299a34d5f544a384e8bb963544a9ab61ce58d494d42f41a23f96a0b51962f5752543cc5582bcf30b151c930739260ab7643929ccd535330979372f433419cc74e4a684e82565899a0bb244d518e5584984988f1e42ec910ab334af0bb04bc48956b694d33414e448a992f1e4166498bb244bd0871372acc72341567385c8bb3547f5440958015341ad3965cb507989893212f51c8124c3ccb113a66851d3926e6389c88535418425e908aa94d262cb81064b8ba92a95937544b52f4b709d07995e2dc2bc2e46316e5384880ed814acb10b30a893f0e533274cd04e99a21cc70870b34bcd54d51f
private lemma k_H4_83 : ClosedState 0 238 (0x10021003000c000000000000000000000000000, 0x40ffcd070000000000000000000000000000) := k 9 15 0x4cc9b053c9b1d4915d40d3154d2a9603396e5789b034c7f2444d96219e3bc8fa96ba96a1e62ac05d8ceba92a0bb5bd4b26c2deba82deafaea4d9226c858d7526e1752ac15e7380ea2896f5d4ab3642eab299eaf8cb95f26e0b565c5d55f26e998274ab2da8f96e19e13933d5f34ccd09113a1220772945c8aa5a84994f1a603b9a62dcb51aab7857d4f594cf0c70bd9625b8ba834e4daca09b141274515d4cd033c9d50433d4f3a55f06699e3cc3ccd34fd3302bd971dc28252807d27452956cb96d334324214cd2e4b747d5d0b50aea7e52425ebaab667812b5349faea5a81634ad492b6ba8b18c9574cd47c0c60554dc9faf247ccd16115f17619a79af214d2b666a3ecc84ad5f1792be56d3f0ada3ea6836228ab6a5aea6ca6a2b605ca5e3bd5b2ec0ee7793547c07f2445cade1220f214d2e63b9222e55b2ec2944bcef47d750b98532445785a89b00e6588bb5cc3f84c9a6b79226780f25796e8fa7225e3bc8f82ccb98eead8ba8979810670ab5bcadaea779352940f35dc27ebb9912c4a59de5782ac5885799207339cbb19eb79366caaa15b296b8803b594cf02b64a9e654d4d4cd9753c175254d93bd2d
private lemma k_H4_84 : ClosedState 0 238 (0x21003000c040000000000000000000000000, 0x10040ffcd070000000000000000000000000000) := k 9 14 0x4dc2d836436437a6e4d85c8af07625647d395d4750d9256166c28579362dc9509cab61414e49b858a566c85055b05b8ee798a69534ad1f02dc4a9363686052b21d474d44bc162bda8e26a2829c94747c47d495741351c4d913929651d3704dcb11666ca5696851d5b0b747c47cada660539b2322322c2a660a76155157c2dd1f4ac1a2a38588c394151c594a8abea4833ca485b4d95943a53357d2b147095a722f2a98bcaa2be8278a482d49554c7766c30a9c84cc95b0aa8ae68f8a58a5859941296cc9b216e2ac39c678e61b279aa29ba6a13551c0a751d390e74cd490b9aa214d4cca3a722f29aa3eae8a884194756c2cc5b4b726a1331b2b885c49b51c9aaa2166a5a6e96ac626628e6782bc951330e42ac6789998e2a863ae6bd8b28950ba9211d41d49133c1d4b15b42f6998b299e05904092a2aa664e8b12dc1369982bc429566c89991f051099af64d96d1d447c6c92aba91a2a206798eb18558b732416ea684d8716bc748aa12157da74cc1332757502c48d059a662c49b5d47501f4b12dcb54e42ca48d334fd5d0588298873640b9614b68aaa893613a1e65883cc8733cb74b54f
private lemma k_H4_85 : ClosedState 0 238 (0x21003000c000000000000000000000000000, 0x10040ffcd070040000000000000000000000000) := k 8 16 0x4b8cf18e0e910e678bb0752c4915442f45d8224bd18e8f8cf48404899e74aa20632ed2105d99233c176998b354451d494bc47c919494fd5d0c701d2a39363a8a3a566786784d89d5447797619e13636962968958b107f1561124286396a90a9a0a9a42b885b8919650cf21426cb5544a4a662465253f15f14a1225aa7211f5d417a5b88f9b233d210b716b2a6b7a7216223e458590710912424483bc91242588bb2f437a2a812f5dcb38aa3880d42c8aa4697a2ecd90588e62e40ec3b8bb92f4dc4b8e21e65b99e0b11c4cb545550bb0750aa67813a2a99ea885d826eaa97a32d511c40999e6b292f33c282cb9a25b85e84dcbd1766c9de9684a8ab0bd196b686485d9b2066679360b2099aea4a92133c0f24a9a23925e96e0f3364ef534af
private lemma k_H4_86 : ClosedState 0 238 (0x181003000c000000000000000000000000000, 0x20ffc9070000000000000000000000000000) := k 9 13 0x5e81552f4b754cc595623c27255826e4691e6489e81e6b7ada4697a0e267a761532ac478324d90c74f432454c6c98e9a824cc93bd3b2942f402090a5b97a17b04188b1ac852dccf2240c95cc652569d8528a106d1551c49a99e05b91233d552f40b6b3231d352442dc853254f2e404e459162c2ada468276429e6a88282c2837aa982bd6b6148d2956d053c685a5294a891a9da7a1512345b4b75345fc4dcf32720ee0ee4f5a92fe1531dc2ae45a7a79863a72b680b76a55318e64a9e9a99a13539c5b83085da6a2dca517216e5a82e42ac5984096e3f84bc9daa24f4b15b4166408598599024984dd6d08f4f4b13cc9c99a1722c43cc9c8aa0f31263385c8ab0f32c5511c426eab99f0b926ebd820d8331ea585b4be9729596e6780f2498554f4244224795d40e6308650790799722389303ca7a4acbb1b42b2078418ab146498aab68184930b15d412a5785d94617223c23c1d893176558a324418e5183995e30aa238818415e558da4485ec892e4b72f4f5
private lemma k_H4_87 : ClosedState 0 238 (0x2101003000c000000000000000000000000000, 0xa0ffc9070000000000000000000000000000) := k 9 18 0x9f8588b94dc9b02bd371de4d83245e9aeaa81924da76929b229a21469810a2d48906b8e2489565e88e9920e62443080631cc95156308e216e25e2dc5e8c214d2e45e9226b85d47511d2d4d309fa7647417553c8e8aaaa9920754741ce5ac5715e7a99a58826c5384b87a85b4ba9ea0ea215556552f14b2823f9220811227a99a2d4b90f313b4b41e67aaaa9b84bd4f2f62f660c0fc1048164cb32accf13b09db0a30a4aa5a29e0ab53caf554d95441972dc5842d55357d4d0d705c4b905096e33469419e0bb32584b957c2c2afa9ec299d5342dc0a594d34dc922426e54c6d2c4b949559053d3729a1372ea52ac2af8b0aa630a2c2a98644b0abea695129c53c14a5b8a89922c25e8d357cbb0570a8b0636aaf956151214b933d1d1372a61760a133c5e9560a88aa678679a65caea2a60b957ca9b6a33a0b12ac5c99e35c1d4d35651d3d533053ade0b10792bcf355c7386b8a5017a51ade1d92d2c42941053b23a598648a895314e6b96e11a2dc2763d86482dca30bd22d6f0ec0b72956d4b4b107a95e4eccf067a766c8ae16619a0e26143b16d4b4b10cd0cd4ecd91cd370579b206148d2bc649b2244950ef16e6b857cbd1920529ae448246b79166494e1926782556f01d5511515556f03cb1474234254598b13342467799233d3b01622f55116eab82c45eaa21551ac3995eafade19cf52ad3d
private lemma k_H4_88 : ClosedState 0 238 (0x301003000c000000000000000000000000000, 0x20a0ffc9070000000000000000000000000000) := k 8 14 0x4695e0f253abe8e85bc631790bd475591592ba2ba584bb57c2ec31699aba16a1769785e4b097631e58a668eaa20af2a22de9d846a66ae9b2a786b835d4127e15f2da0bd16a2aa9e9b86ba7e58832a2aa9e0ab53caf3655155430aa88ef13b077a76266a7aea13353c77b0aae82ee449aeaa853d4108d4ccf556c47416f475752ba5d86685551d19a468668e2a8810a1b4bb2acb7053c932c45ec2666b94e0ae5896e29e16e6b8cd545370c705bd772345b97a17a1cc2a68e98e5282ee468b7474c90d723a3d429454d1d153151614cd0bd19a7a91a1565b94e15b2a24682943895e3354f1ae6c8554a8a6e11d1fc2f4528915bc3b2c55f0af0f52353f0b10b795616f23c9b96209ba9e559b264853855835caaabe4fca7294c73bd3d
private lemma k_H4_89 : ClosedState 0 238 (0x8101003000c000000000000000000000000000, 0x22a0ffc9070000000000000000000000000000) := k 9 17 0x1733641a61625ca3a0812c42c5350bd14126a679eab5aa2057aa63987649331615ea99560af4d44987b06157b3061046709f2bc26c2f25d55d2ce9a95f54cc595605d5351b42bc912c4324ae9765c88e92d2053316703d57b276cd95560c13b24d9302aa3a3d53362c1ae32c6796233402dd9b4d53316658809332d1d154b55848104889b021497474b8b3208566d6133c2cc62c912c4b95454f06b81ea6bac2af85e4b3ab2a994b0a9813e9f95329c67ac22e2acabe9da662660cb2c45e9ae6ca4a13f04d56d32c669622dcd70bb024ccb35c5d9622dd53021c7700fc1c4bd24cb100a215c712f493142579ae19a34ca754c730a795e0a793b24c53a6614a3245e9b226669c54c9693553cb69766b8968a7a6a6684e4cf2667a9561ae324091194d706b955245512c405b4ae9eaa895924464ae205bd6d3164889f3d55533c192a7814238956294d72ecb956c35c0a33d55b5541227a864a964ec15ec1827d71272698b356c2dc12247465102c1ade67829e6683a88135d351511aeaa92536537
private lemma k_H4_90 : ClosedState 0 238 (0x20101003000c000000000000000000000000000, 0xa2a0ffc9070000000000000000000000000000) := k 9 18 0x3d45849aa7613e0c891eb0a7613e4ec2765581aca72e5753d42e405527c5baee6ba9aaf833cb90c99915853513b4b53f11d0b704d4b1192be94b4744d469a760a27aaae11e0a895d634bb6541563cca716209b3cc5baee6b84d8af0488ea1227a8a992a5e81f94a0e5a9a5446b09f0672ad7329c6781d9628e82342344daea07b31c5594e2c4a50d72ae2a215e468d329c6781d96247a76af8a98bb9e609f57cc584982c49b2ce79aee6ba7e9e8578bb98f2dc0b8abacd96962cb0aa20ae8fe0811559931c1b54745ed4d1556157c2be0ab13e418b369cc715f5853504b99e2dc2dc2dcc9044b0223c4099e2f47b02a6668c966cb9a6a26a1ce27aa20550c609b2448f35d5f2ac4741fc4899e2f4b315311a15f54d350ab544cb2c40e627cab0c9026c89324294bd196578544710c71fcf502dd532acd757416a06731d7f33c14a63a3a35c810638cb39c0ce1512729a93d664c757d732ec1544d8478338e72ae5595e1351d441857992668af89689b0968e21029aa761361c55f2acd73640b0866a6a6a14d1ea588e70b513513b2d446aa24fd6120415d4ed510c892d574176cdac29a91e06495e5b82bc2d59125aa9a6a13b62d512ac9353c0935c45c5852bc2c269d7735c1e6be8ca953584f50a79530c765cb705b8bd5844f47494e33d5f02c4daaf64d82f654c5724c6796e5785e82b2d2b1a614a50abac24e4b534d1d0bd18e19d5644f4a534c2e216abcab254d514b53715309304fcb1324639361025baee16e1571cea98afa9a26ea5ab25c869977034d3f29605d91a34d3f296c084fc9b5dd6109b04da7e55d954f55f0508da19e35d7713f60535153296ac9ea11e09335d35049ac22e41932ee5cd4d17f56d610bcb36645534d53f06bac25bc27e5656109b5bc1f454d612de798ba8f62c208d5d4672aca70811366c827c9f85fc9f27e278578b52c56133d5f4ed25
private lemma k_H4_91 : ClosedState 0 238 (0x101003000c000000000000000000000000000, 0x2a2a0ffc9070000000000000000000000000000) := k 9 18 0x29c156478c73bc52caf89b1debc9b20932ac33652c9358411e2ac935bc26ab080b13345e9266baf215e0951d49b1de0a55b477aba09335d2d5bcd9193038aa25999ea7827e5e8cd3cc2a69a84d4711de479ad35c3bca68b0a6a6481c4d708f135234a516a05349a91a4795e04588524cef2acc9161055b0a468713345e9b21351c42042c2799726999ead828828ca71624687106491a1c41c4668c92c4504a711c23cd30baab60712ac57ade0c767c1ec28c8f11d2ac8d03398e2bc9b1a65383d4598ab23c6399e0f323c1d962af88e8624bcaa64784d85e8cb4746495619216f26cd736462ccf53c126b781ae79ade578ab96f2ac5985298e77a7a0e60ea308cd0b756c13b4d4c913e4581c496a7604edb7584abafe5553503c9eaac8ae05191e6b828d613245ed5557c474a893f15b13e2dc23c4481fd8b64c17a7ab4651857d7b1514ecb5b0a1d83343f1891545b4b59350d74edb700d68416ec382cc4a9ab30e2b8ab22c2766589b34d1d00697a578334550c92542b82f4552ac16e9a8951946d24c5b435d3b2d696a7a26a26aa9834c4da5a9d85b4d70b7aee7a86244b9ea4756b15b18d2e2a882c28e8f3235574ec3d403d9ae2b8ab24c9682724986ba5a328c767c3f05e9ae3342f4318d324c9754d3d29c55429e6249118b64c4d4d33d41ea4b57126aa582d5d913525a47a760f55c40b31949347412e17a2bd771ce498b35ec33415e2ac933d56b049a9609b23d5109b4b53b4f44b430e5ec4132609f1cc16e2092679806e2b942699ea09134c112698e62acaf0f30aa9253cc812e55b0b7020aa202ca82bd96ec180e239ab60b126d3b2d679ade67831c64a6a27a4686493613524a648d9832467b0649864aa6a795e0ab13e588276b08f228c22c5195608f2c44495e648294ab31c5e9ae0a793629e46b0a15e0389262a84ecaf2540de2a94a558558235a94f4a899216a5b4f34d42a6558f34b4cd36537
private lemma k_H4_92 : ClosedState 0 238 (0x4201003000c000000000000000000000000000, 0x120ffc9070000000000000000000000000000) := k 8 14 0x256555392661b22c6595330d74f54f0bb06ab3aa795551c3348ea5e2da5549e827a4cd630c188ecfb163163555d06a92a59599256a78aaa8e29e5b4aaaae3882a2ac9254cc9e85bd9713a1752b25453318e5d84f4cd1ae58a9e1512ec0d529e1b8d765d3355c13ac0817a3294e275990689022755318e3541572de95852a7a538458cd1ae588438d72ed6d0bb13127a668d71aac48474a7176176a785caaaa8a8e5b831ca5018d3f31c1462d4bd18d35c096c384c808b1053d1e4a518cc751ca704c4552942bc5182bc5aaa63997a13203c8ce98834e9e912264d7294c7364ef
private lemma k_H4_93 : ClosedState 0 238 (0x24001003000c000000000000000000000000000, 0x320ffc9070000000000000000000000000000) := k 9 16 0x474b11591aa0d72ec4f55728e23a9baa649855d530cd0d12c45ea6e7981bcb92b64f52f0172bba624ac970176b7926479ae1854ec6b8cb8c597f345310162b3b025d55923a95a8e2ce2fe958308668d75a5c50274a52c4578b91642ca7982d5470b116a7992628e6a49e99e275774dc4ecad93d4bdb314d2b224a4c5470b11312753706d13d1542e454c6d13ab18a9b0205e9263cd531aaab8564b11729b92f6c42644f4850b92759902e4cf06d2c55912553415e19a348588fe6784dcb13cd651243a49585d8a39535953109d1656042bca39374c54d1794f4616942942563faca5349e8ac8acaae14a2f2b2832a9a9b858ca30d62ca3555726e988224b94943104f5570cf1670cd37594448c22562f21535a5c504746b9624f9535dc54c27a5193e224594dc4952f6cc1a6ab8a3aee27a54c3a466b1606b2145aaee258669360aca7a54d2f092972a39ae0cd1361e619a3e8af15c26c814dc12aa985654f2628e8f32ac0c66b9aa498528d706b90a2d4204791d2a786b91d4bc17a528564b1a62bba8e5d83cc3711d1a216a66a6e2e4b105c82e55726e698d54c42c653d2b3349d65cb70e706799a62cab17f2e22fec585fd672d2da96a17235cd5054ccd55c2e4978e756c5dc12a1645cac666a6e28e4bc0cd0f56525e5b89b87526d4f6144bc62cb92e60b52e41594bc9d95631d8b05c89e254d553c0a3ac666b0a18551d4f4dd790990990d926eca92a1361ae449aa9eaa219a4ec29a4a829b0a19e03356533c4eb4e638ba95d03349313a288b9594326b2acea9b220b133c19e7498e2ba254d55e405cababc8b995b675995454f15316703446baa6c89515954f15729e355634ad35
private lemma k_H4_94 : ClosedState 0 238 (0x6001003000c000000000000000000000000000, 0x20320ffc9070000000000000000000000000000) := k 9 16 0x1367996e2962d69b85c4af276ab9a629e52c4dc7f0c78f353c9b96e09d3343cd570f34dcd306d0b1a6e4fd6926d6516f03cc635bc6aa9e10218c34d3b0cd3cd37057a6e7381e5852aa0cf4ec082c299d3345ca6e1355ac2b29b89d3cc59a9e0389361365c99a7396205c96aa79572ed510cd0cd10e69866866ade4e80795b581027c7d1b4d317a8e8c299a0ca6ba6e1912626885b86b8bd28c698da1315342a84d8ea6697213209916e5c90e0b71b4b10b305b9460b2ab858b3e5c873a6e6685bcb7034c8706996e518da16e669726b833eb390e254d502f95730e5b97a53834c6aab201ac195c4b94c43445ca3a0b921cd72ec2c49884dc9d33419921c0b65389b4ecd31665c81a62cd9926e5ca3a67a8e08534c1a69b8ef2bc0d12c46d26c13aa393f06a93a1e4a513b09d0b72ad5727e57a62039aae5383c8284850f25396e0f25d9ae06994a5882c47f03cd652749b96e10aa8aae2ca2ac1622dd6f18b30e9b93a29ca33353d02099a1552bc2bc2c459aca668bb1c416227a3899a2ec14a668cf0472620960ac59475075294cd16f33cb107519e058aca4a9a2578bb5b49b04d93e2940b25585589f4ec2a2a781ec798a755d3b2bc2545441dd3d25c1e6398f26b97a0a71cc4f9767786a4b699a14f2bcbb1690592d26684d8cd345374d4d9
private lemma k_H4_95 : ClosedState 0 238 (0xc001003000c000000000000000000000000000, 0x22320ffc9070000000000000000000000000000) := k 8 13 0x52c4d4b98a3aa66b82d2c1829c492e5474743653b0aaa8e19951c0ee6699e3654b0a899e2e26ca7616216d67c5b4ac9623654754d371371592ba33260c5c8d55ac33c49a76a880b658aa60d95d44745cae6c3a8ea785e869852d3953caf0bb0538fe28e0c46d0a89761a66796aac93b2e45645dc6503ca8e588448b908929e3686a8f25d81943d8f20e2658559766c9ae071364364614cf4e429cb680eab68ca69868a6aa399aad8aa812e6c9de05e8a154c731aa5d80d55b2a65b8cb35c156b68588c58ada6eb6b0a14e364d70a793aa399a15e29434c4d8a50af5c49f01e4d91a65e8cb35d3b4f40626984f55335c0d74f4d34ed25
private lemma k_H4_96 : ClosedState 0 238 (0x4001003000c000000000000000000000000000, 0x2a320ffc9070000000000000000000000000000) := k 9 16 0x354ae86382bd6f36435d3d067ade2de3555d31ea89362e631c678b14d42de296aa813ac59662c42c45cade1a74f5635b49b0439620b14949eade1362e4d534c3553551c54c2c42c40a99625e95e9eaa23881949e94e13a35cb1092b0a4f4cf34d5715b16f05c94e13a58a8e69a7e01ccaf55c5981d47b31c55c16a929315bc21d3f51ca704b879029e79aa6398254752acaf03c9260e21ac4b9566b97a02cc791d4a51ae639b277816e798b6a7266835cb71a616728c1722c6b3946335851941ec5a8c70f354c19a5b8519720f663ac61711a5615632d6b79360b28f29c818e668bd2642f4890b7284d70af1a69da7a5385e8195630a58eab693533453c4d8cd2d44e82625b4d152c2da2d4b756c23acf9870d73cc1ae164990cd1ae7996e19a32ce754c0a333ec0a3a0cd52c9b0cf8fea7a6a08eada554d159c194c182cac5b3e6683353b2d58551c1369d8564d30b717a3c9ae03f8d326c750799a62dca53353d2c460c5445a99304b1592ca1488160c0ea16ad9aeea396603b96abb9a62ca334f3058a3a058aca51d1d1f41324f8564d88928e9720ea16a7986156528e8e99a06992ed9869b061367395eb182c6564cd0b28ee989a60d3acaa7a6ab581fc5a8b72644c4af0698ea5cab62a203299ac293d34c15eb482647331c9b4eccf0614b5163594cd0e20b52ca668aa8334230b119416233caf0cf2cc955943342acc716252ada4d815d6d05592a0b4aa8334af1ae20aca0d729e66853d630af52d6d09da96aa94d5e415b59d3b179335690590d75e5514d413e4d8a504fa7609509f1e53b2625282ac970b88adaa64995e6b97a31cef36537
private lemma k_H4_97 : ClosedState 0 238 (0x20001003000d000000000000000000000000000, 0x4120ffc9070000000000000000000000000000) := k 9 17 0x5f4ab654af04f5230af47d7557419a0894d0919ae42824647c755749eaea15e156b185289f0ab58cd714f0d70af16266b0aa6830a6b82bd852541ae33814e3caeab88c9831cd719ad2ab252a7a91829e4ed754f52f57c8d025ccd0f335d4d14f05998e1595d45aa9e4dd4d1af5753102c4bb2441462ac6318e2ecd74941ae9e9254bc2ec2acac99a0cf0a72accd0c91766ba9a2ea0c72f6ba8b515427209ebaab212a33b4a0c73321635ccbfb4aba87219e5d85589d827cd75ccc8ade2ea0bb1d49114a638c88b11e61ed5357419c0af3245d8e603d94e4a84f94a078515bc295594f531031c6b2ac0f234a6209101f46303cb13245d9ae92829e5589d4f492a5eaf813aca8854f4334a6a56a89360b4aa64982ac6514a2c5630658648cf2c49eac20b132465aa69d85a55303cd7d53caf020c3b8a2be97319b13d1512d2c2afab18a9a7666a3e1573240afb0a55aa66681813359b5854f4ac0ea5e49e84c89d024c711362a9565784985f4950cd26cab35d4f4bd35
private lemma k_H4_98 : ClosedState 0 238 (0x20001003000c000040000000000000000000000, 0x4120ffc9071000000000000000000000000000) := k 9 18 0x9c8c89794c40f227468a62ae831ca506b19a3a4ab13e07ab225fd312ec4b079a8e14733c4e8ce08f11d0753124663827d1d11d074262535752722a89613a0951ec274b327c5d846a789c8cf0cd2c423c3d45c9760cb3d466962ba80b112c1794e2cd6310c4ac4bccf1aa4e8e61720c5b0a12eb199a9581622ad2325e66aba0b13342ac58c046c594f59462d7533d2b25e7a87a82ac5c99e31c65a9e2c233d2b4755106312609f51c047aea4dd1d262498bb19c2c4973446a83c89d31c0f23583c94e05393ea68f55bc14e4f8ab49429d1d04a9560f628e2396201ca9e4ac9f2ecd1092931574d504895612f1ec7996266abe14923a1629599a31d5126c33c55cafb0a2fa8f8be87982ac93144cd03f99a5c80aa558b33340cd19ecf8aa57a561722bd2f53c3449c8bcaa20ab2f258493179031c4f155615449ca9e1562c2668ba9a295828e678c75d52547457cb08c895324c6782a89b0c719eba9694941e6d385547d3b4d414724c5389a93a2e419c51c274a515e3c82747916248aba2bab4a760f21e65183c8a35d413a4dc79122b49ea024c615bc52c9d5d414752d370d2a964e84f97b28e55d750cf12266a9a0a757c2745ca8e928b880cf66d755dc7717314eaf84ec930f5081694cf55d5d4c4027d611e45c91eba854d47049aa6aba621532c424c3ae49a9a5658d1592e2262c5854d4d2cabfa7228e29a40ad29ba3a0275d14ed5d26a2b24752509ca76ada5e0960a33d55f040aae0aa58d5f0a751ccf04e9ea26e8e9e6959a60770a11062a808d5f6955d0c71aa4d84e54d2ba0f2344534bd53caf0d118e5d4b482c4408721314dd392a23e820cc726c4e4093224d119e5595e8e81028f9e608347d631391e610212c2c55929e95841a62a684d82516226e1a64092614d2724a85e4ac939254f35bd1d11f04d20d5d334b7
private lemma k_H4_99 : ClosedState 0 238 (0x20201003000c040000000000000000000000000, 0x4120ffc9071000040000000000000000000000) := k 7 10 0x9b89b84ec7b15653857853ade4ea7a09c94a58a3a0558b958c430989ea5883d53116f4f49d1fc31aac89891f4e42be106bd94a0955ecb2a720951664e8c75d53d13d04e90a10652af6ae96e16227418b53c8faea3a82e585046b0ab090a2761ae3cc20c4689161485053893614ba92a9e85c54f054c935d53d47551
private lemma k_H4_100 : ClosedState 0 238 (0x20081003000c040000000000000000000000000, 0x4320ffc9071000040000000000000000000000) := k 8 15 0x24c3faea07f13aa68baa7a4a89c94107f13a9e82a6b18fe8e94a06493a4282cc711065282742c83ca724a8831669e8ac9750f22bd1d5ec2ea1262c59d4742e42824ad652bace9ea09524d3d04e95614b0a6ac61562a87962d8f0b12c65655339c47464a5e162798fe0b353409429d3d29a4289d85c8558511263a89562cbeaea0f35d44e54d3d48d0b909e88d614525652140f23253d23a4a96ea88c78e727604a956c293d0a483ebae4e81fcb70b72ac638a21495445247d2e54f0274c798320ccf0a69620af20c3b99e958f33d455ca8a3abe8b180011448d2ac528aa1e42c641814a1295e2cc730cd8a6a793a0971ce558cb2c409d18c3f9562dca70ba9514749354d35
private lemma k_H4_101 : ClosedState 0 238 (0x30001003000c040000000000000000000000000, 0x43a0ffc9071000040000000000000000000000) := k 8 14 0xaf01975d45111cc72ac5282387d0f62acb10c70cbaba03d8e62156310c031862249924e95653818e3c93a2c4005812722b200fb22b2b02574f50910751326389faee51d7533c57c35c3e9e60c72a63ccab2745744fca393759408e31d595d4cf11d0af35c935ec1532c45ca8e4dc31c2c4550ab1660ab26c4896229d6306f02a89a214ab0b13cc9d57c7f0a6a8e4dc15d2146448e82746514aae93958d6509e826c9d534515d55f0acac62b213a24c850a693a4aaeacb96e16108e4e88f05349e99e24c9d05c83a4caca0b95ec2dc07d3cc9d102588274cf03d89a58972b28ca27e57c29c2bc934742de4ea7a5284884982c8d7264af3d4d3
private lemma k_H4_102 : ClosedState 0 238 (0x20001003000c040000000000000000000000000, 0x143a0ffc9071000040000000000000000000000) := k 9 14 0xf514d51272ae85dcd74d435cb78ac90a15126c6984c8bd9360c59ce49aa2ba9ea1ea9aa92139042afaa8aba2a20648a6a8b361575242745599201bb2e589aebe8498ba8a6a9a6aa784c95f0910272baa9e3d57d2e64980c66b9362ccb104329cab046992126a78f52753d07b1323440ab18d512e40a255966159544b104c92e12e2824c86793a5c86796627e4dc5242acac9362fa4baa258aca0ab27e2beb9ac65642bc26cb90b924429e3d537254cf09b0ea0acabe46813d5926cf52c40abaa6b28fa12a2dcafa9e4ea9a2de0a2c585382644894e1281562bd9f29c0b25b85586795ecfb6228805135ebaa82af93f5bd6305b8f21852942be7ab1a544b104a95667ab29e84e9510b382acb1615536042faa982e65587b55ce708117f5f55f58c03b2ac5cafa2be302cd806e3e85115439c975f4a993a2c2195604ba97258a9e9aa5615f2ac2ac7985b8a8956af9472c42a25599e049829c8f33c58afa272a5aae0ab23c2a82ac638d6156b994e0ab03cb157c17501f92629c951514d57d2e655a5e9e82cc57a5e15325e4b956102798b704d826c8f0a2af828a6aba96905cb3a4f46757d2c2a899e1354e40b1154ab09da6a47aea2f617b1c58b02a8652c459c5f535235615449353c54cac89e85bb0a9c84d8498b12dcaf00fc932c419e588b91d42b24f5852144e424d59294d34dd1d
private lemma k_H4_103 : ClosedState 0 238 (0x120001003000c000000000000000000000000000, 0x4120ffc9071040040000000000000000000000) := k 9 15 0x15123c0fc398bb26c11e4d8cb1a62547502ec95a92a9a6a1ea02a97611a53aeaaf815ed08c29a8d328426cba8262ae94d5d4751510b12a631d854d4c902e8bb162af85988f34ca5025e1fd5d26a64956015463174a512a5d9aa08f942324bb1622ae1a23254f26248d53032468962095324688d72ec59aa639819e8e93d5941924689b0284cf1966988d15c2c48f2bc1a28e93d2cc34c5345951d2544f4652dd3705099e14f47435d2304893e0a114aaf8fe9897627a26e23a018b223fa469e94a284a70474bb294b731c18e07f33c49942254f50a512b23e7a97624612a24d3d2dcd51e433c688ae92b1a20598fa688589493257d4d414a979234ec0b75d4b11530c903965c064b2e3d9362bcb70a50cf26cc757c8f9574f40751a63f85b83a8b7b4eaf94726c19e4a95ebaa9a9883c8154510711d4950d504c89e9aa3c8a33441a22ba3c9aa679661351366a84a99e13d0d6989a65d82ea5955f26c2762f93547cc73d49d
private lemma k_H4_104 : ClosedState 0 238 (0x20001003000c000000000000000000000000000, 0x104120ffc9071040040000000000000000000000) := k 9 15 0x12f0b119e07b192589729a82bd1f2469d827a3899e1766381124a87933c2ecd54ac979ea032ac658858813d353244d4d14bc9185c4bb07947c0aacd81ec418ee26a36a3e48cc9135344af0c90cf34a13d23414e6494726d5f079abe55ca3a6a9284d4c947c2be46a469d8354710f34d413d1ac26ca331c13e3c8359762e4d319e92833d774bc919ea0648d50c91aa1c94e07933c3a4ab31d5f03a4c72aeaf8fe1253246a81364289f31c0f62149b15e648d557c16f1ad5f079065324e95ecb71771776cccb84f8a98310725383e84f4632945c96eaf8172b29e6ab9a698aba25e1d447c47cc92bc0ab57d2511f25e6784d4bb3542c662d2534cf5033c59b4a9289e923026c8f31a605792d22f2605a113d2e6b8a4aaf80a363cc1af2605254d53b033c1d2359566387757c1721d26395757c7f04f94e0eeaf95734d3102c4a497235d4f0cf1a652433d832ce0daafaaf86aa8e54d753d40b9564d70b93d54d1591730bb35458ca98bd162c68ab89fb16ba9ea9e87a835d5d024d752f4f556c05db6a278b90b889ebeaba0bc97b664b90c902ac556dcd75f53553c0bd2ac5d9aa15935c7aafa0ab35d414f52f0cf1564ec14e28cd50bea9e9a94d2e40a718cb90f317d1542ac274af1c4cf041aea5340498aaa992f2bc518e25e89e85c976639ea8f865847ccb54c0b35e4f50e234cbd018ccf18e8f92b2e41564982554f27abc9928e827c13f29c3bae6469ae29e1620b905c976c290a1726a91a1c4d703a91a57aba0bca3e4f5754752354491
private lemma k_H4_105 : ClosedState 0 238 (0x100041003000c000000000000000000000000000, 0x24120ffc9070000000000000000000000000000) := k 9 16 0x17d5244a865889033c9b6149526a5885982c4a717630861453a6e18e2be46a469e8318a49352351f29416e244650baabe30a9b8559854bd3d12305b8935953712305bcbdb2e59cc297d595374f41569793b544b11750650a51a2324ab18e5b82ae53d7d2ad3547c2642bd750ab13224495047d7d2ad3533ccd14b13158c0d35ec595634dc9dade06996233d3709b8ce63a8e15631c48c0d2448992ac9bb2e0af344ef0cd0a7afa55a6a8f80c72259d47c2ac624b8a7648c8fa92a896a0538b14bd3d02ecb11929182c45da7a13129e5a8af4ec33464a3eb791e05d408c7f57ca54f411a06d463094a557d3d2ec29c0ac96567c5f51ca7aea06491a2d591262cc85a8b18cf29c518a562c2dd6f47c29d3b31c3d4125a5185334594c9054c918ca5b83f81ec8d48cc7166a3815c79b0a1a119452aca14a2d4163246af94d5945a8ca23d472c431c13d6ccb30b534d7b05383d18c57c1549b1cd6333c31619a3246518e5b8648b53bd1f4dc79
private lemma k_H4_106 : ClosedState 0 238 (0x100201003000c000000000000000000000000000, 0x24160ffc9070000000000000000000000000000) := k 9 19 0x16d0cd56c2c66693b5243bc11e11e2999a8f9490aba3e98ae619a688046c88b7aca3f8525652f62a6cb96e5440ab23c234a7028e478e2ae95b2944aade2a21562dc7f06383a25e56ca8ade23e4dd6329c26e52962c2857c624eca8e56cb75956d03886929411f162529512341625296ec2ab226e59431618b5743fad65cd5f29412a5d9aa07636453807b0ca3c8cd31c31c579b25381221b94a284bb162af8328d551c0d557c8d4fd6306487919a9b831d5f26e09119aaf831c7951d8729c1466a81aa5291a48976b69ae029d5f23eb299a2b213a1aa528d751c978538b7aea1561aa5d8c716e52863858922364d701cd6f594cd57c7f04c831cb7aea649222bcef4c53d03649eabe3f8af0d905298e9e84f4c73bc911630c92c40fe5889e94a5d80fe0c4148476949f94a27a588d385642b24698e9e94a2c4bb1e42c42bc5d8c295631d630ef4c4d935c36431d1f4ed5509e94e03c94a6a8cb2ec15928e5daea14e09113ab19769e85586595e06104eabe3c891354bb5b48d0890449568f827ab19124e81568f89d264cd2dcf5
private lemma k_H4_107 : ClosedState 0 238 (0x100081003000c000000000000000000000000000, 0x24360ffc9070000000000000000000000000000) := k 9 16 0x12b5541e6648c74f42dc2785aa6e07391a4885984ec91112558cf0631425b93a16e5a98e0f22540a12ac1e4b331c5d8b18892dc9d35432e5b9a27a8b18558b33cc1224f47a95627a588e202ac2ac7162d751d47a855826414e63a9a0632ac2c591575751d429c599eab691a1372542c64e82643c8224a810e799472545ab2e5454d0b557412a388468951fc0a75bcc5956274993d4b706792616328c679620fa3244c96e14902c298c2ac607114c292a89971541a43f9851454f2ac336b98a78cdae61d813ac8a9e2885582ad6b276c18365855cda70b9a9e4fd7d31d353343cc4ac4a963067865cc1ada5245534e9a86796aa785ba6205b94624ccd1763256f27413d55c9fac65b41621445d8c93cc4d43645aaaac1a9e16e9882555108f176324f304496e24d2f276b78468ef0649e64bc8709d16a5bb1655811a594950991a27a94d33498a6e57812a0c41e445614cd065a761561226382bd6f0a731d753355d2aa091142639ea09ba7a6683d54731c6a96e05bb4e7a8276668f569cc74d4a5
private lemma k_H4_108 : ClosedState 0 238 (0x100001003000c000000000000000000000000000, 0x243e0ffc9070000000000000000000000000000) := k 9 17 0x27e55c4dade0ef09b5756f3640b116abaade14e534f551c25419eb582a9a552cb515b16f52c564d95541a65941e55533cf54dc4ec1b233d3b56c19f54d5b0d55454f07f06aae667831acd9732ec6cab69882b8910c38be926bdaea0155732fa489763643543245d9221566cada0a7922364bb16eac9ae17354c2944882b652ade5f49d5d414a254bb048b6a4e9aa9885385392a2e62be5749d024cab67c2e649af6a782c5730adade55adaba99a9e82d656d6d05cd9f4f54f35c1fc09b2457333c33eaf8cf1b2ad855857cab1aa488794f5310ab062cab36467ab69daaa0234993343ca7a16e2d412451826cd113134cb30449aa334b74f49d18b03aade4e81a65083447f274b335415eb69550334592bc5a9a69b99e7a8ad82f6a9ab61563555153d354bc1aa9882dc9d1aa15e2ed6d0b5122aa9ea09d5b42acb1a9a0b33542acb509933458c2d497274f50af9ea555315941f46885d92a14a1622acc935c0971d4ab4c43bc6b84fcc296d33498a9a4d5653641124a82c99a27e9d855cab1aa05d9226b8cd58c3553b4d40cf2ac9d95e09b9b26482c4952ecd75540b29124e9aa35c2742d45992216a2748933cf554415eb68559760a74dcb7029d4916f15c2cc736145245bd6504a99212ad880b932c29560664a55bd652742beb78338d48a35bd6505acab55c162a9a6ec2ac60a71644a84a8a5595593342742840a6b793a2accf053932033d7358c891424e96e07929c1aa0993a598244490509220ab9aab698b2755f27e5d9ea0648de21d2f1ce1620c965c192af8fe3bc910a50c5abe4fc9b1533bcd92ac17d1ead88a2157594baade4e855c9d355314f52b
private lemma k_H4_109 : ClosedState 0 238 (0x1003000c000040000000000000000000000, 0x124120ffc9070000000000000000000000000000) := k 8 12 0x5285d54726e9884b9530baa624ed7309892210e5c8cd53d1f25e0a5172b0836467a769885757907995e1e666a9e16328eba9554c49da3e0d951d2f1542ec156b1aea0d92ac6382ac20ca321c1766c847d935d4934c4a50aea622624d4d909d8ad8aa83a989b20ab4ed1f2f4af05d9a231cb93bc1eaaa8ae8554cf3d54926a0b899e7a81325ca8ea684ed4d04f99e2f4f55452b0b795e0a72954704ac97aea5a4cf1767aa4a2ea04bc9129d7519a0a74bc9bab6594cf07a81a43c90e2153b0874bd7551d3134c4ac4accd1761615d4365551ea06929c58a4a1a229c3649d13124a6aa560d31b2335312b297a8e09da9a3d52b5449b
private lemma k_H4_110 : ClosedState 0 238 (0x1003000c040000000000000000000000000, 0x124120ffc9070000040000000000000000000000) := k 8 13 0x1d4a8a7a33c630f50cb09d28c53ab60f513a39a7a1752a69a84e8814bc4d5374c413a7a8ac89d4f52b0f50cb1c424464a6a8f84f4a302b29e95128c364cb57c8d48cb100c430a7a36895a6e11f1b419e958d74dc570ae9ea23e5f4830d329c29a4f52b02c47d4d51f25e3b89187909333c4392a3449d0a89e626a47c9ba6215f2352323caf13111f08f9b2baaa229e23e0baa46b1abe468194578c94ac2f698a5e4da7a0c91624d91f5345e4678cc8cf4dc4f41962c4910413256302a9533641263899279a3e0d935d2f4d4ab04bcd35d44ac2454706999e39d410a4aea079b3a38a3e0c65752f544f5028cc3a8e588cf23ea686793703e85e0ce7a84e9a28f92f4d4b9
private lemma k_H4_111 : ClosedState 0 238 (0x1003000c000000000000000000000000000, 0x124120ffc9070040040000000000000000000000) := k 9 15 0x2bd352760d32bc2fa594492ec5c81544f47133c6aa3e0cf2e52f3d41a65bc2e427cc38532c5474945cc053a7ac894b2945ca6207914e0f22c5b73d419e3257d2bc5ca6a1ea28d5147c27a33d312769780a5234a34ec7aa46ae828ebb99e19e1792e6c6a7a9882de9292f33d3b033c6aaea2e69ea6a8f9230589ea2b64ed5505c8678b15d419e69aba7aa922aa1760f5156399626ba7a05cc5596233d8b4ec2ec2eca09722c433c33c5e97217231653cbb355753d433a7aa9a17306b654f54f52b14f17317353c535592e42f42f55b0c717228c1265e95e389353d51f0a7aea17217662c979aeaa814e2c48d35d3d48d512442ac25e648cf2c405390e77aaa02aca7324639de928aa85884395692a6a528a685bc8d054cab03249d154f35f53547c0954f55148c136648cf0c590e0c92244aaae59cab05eac21568f91e9d95e2c60b117ab0a762ba0a3156ba80ceaaa7aaf91a091087214ab0289566480f24194e2acc73bd2304a8a72ac0ef58ca795664816f254bd1625597695856424ab0996588498bd19614127a5e852996ac956979ae25e4dc2ea9e85bd5d2aa9d84ea5e4dd5f08f1560b1296baa762b69785d4ab0b59475d51f0b795695a7a0c909a558c709588f92b5ec1b0b10552945789111d8d04ac475d4a5b0223e4bd5d5544bc4dd610a70979922ec1b26d253bc2fa0ce48b320ae922beaea0870ea55a5e051ac2baa764dd354c4d9
private lemma k_H4_112 : ClosedState 0 238 (0x40003000c0c0000000000000000000000000, 0x1ffc8070000000000000000000000000000) := k 8 13 0x2e65247992b047b1ebe896aee2564b4a9890aeeb7828a79836b1e5b858cba8bbaa25aa622620b5184b74b5650698ee28634c24c96b6e12ad396e12d214c74cc4c42dc77098a561a65b9772bc4ace71490af1ce9886d4b54e56f1732622dcbb823c7b0732ace74cc1a42a64aca70459e634cb72bc12b5ccb09314d42544d8958f6649ce2c2145184a8a6614f184184cf825425645510094954cd814c4855955f0afaaa5140538731755f23409ebc9527392d0af98355416abe8c939c4e5491551772dd2d5bc2be5ddbb0d99e65dd4b0c6ac2026c89604c6ac23085792d2c5835953706715f39c52d2d0489874c44e4cb95e2a24e5490f31267385aa5ab789681dce7555334bc4ac54c959375844cc9a815a228b50ec32ac24984bc610598c24986952422425591197256a884ac63584e70aa842ac65bd514b547
private lemma k_H4_113 : ClosedState 0 238 (0x40003000c040000000000000000000000000, 0x1ffc8070080000000000000000000000000) := k 9 17 0x4bd5565c89054b3a5252b02093228a44839c8505ba8a9b949635610c905c9323255114421c2d4449ce488968514af9471ece714d0c1a8a57ce72ac0964c84c827b36de8a3a460e7152ba8b185ed452a6ba9810a954561184544a6a420ab39c9155403f09ac096f57c57c156368a294748d6118439c914dc15e0942ac511732a55f1710ea535374c413c9680963182429697d59cafaee419ce0832dc0c6bb82792b57d732ad434cc09b2243065a9455846103b2442ce778cb89a862d71027956c1aa2b39532de978c084c94d5e43724caa2a3802247154caf2644bcab25c2b4598ee10612d714650f65ba9e1471361565baf616e1dcd314f1e677a6e2a6032aee25acb96ea78a794d4dd31065b0612d06553ca3aee5b851c095645512c251d675dce750d3324c0ea24cef1234bc11e2c85d08f0961647905d01495e959431d42ac2e9022924b49582059d0f4132448a74bc204ab67c0c422459131035b3a7792f24c21ccb5ec14429297926c696a25629e968a19790cb5845506590225a3a96a2be2462b5554d521053d7324c48c9794f32c9105ba9e4bc59c5d4a8a9e14f306b89674dd6512306d2d42a4a50afaa20eea785ba9ab982d43aa9e1e695b1e2ce26a07715452aaa4c55f012c5557ca6a6ec095e16e0a6ae22debc9755552f0bb96e9ba5a12f26e498ab32d3302663196aa6829d830b52654900390e24c21c27243b3a1e821d6704092612643ac29799609792ebc85e52f2d52d51cb1
private lemma k_H4_114 : ClosedState 0 238 (0x20100003000c040000000000000000000000000, 0x41ffc8070000000000000000000000000000) := k 8 15 0x126365555c4162aaabe2ce57c2ee4b8b757496a5e08919e654b504985895e3658123e0b0926196c993f1b491b721a6d082c46595e3657155496aa617725c2acc70126b89614bc890af16a5896ea681ce579e61361e61dc2c95e2cc659622720a757459d2d54c5542be39d55286c09774d4919560979ce14e5585787512f246ce962aa91a7a816e2de56d375c40ae478a71b2afaaa0a916ebe87997f322af83d4b553c17b5c54f05857d6045bdb957c2dd1f55496aa60916d43261b2c099157c2e2a9a9e47d5553531
private lemma k_H4_115 : ClosedState 0 238 (0x180003000c040000000000000000000000000, 0x20041ffc8070000000000000000000000000000) := k 8 14 0x2ad6b6342d62b5510538ee77afaaa8aa95127ea985ba9a1e606caa64fd7314c2aaa98544a6afaad83cd7d08612f14d63cc3afaad864d514dd5d0aa8dab595a9a84b44adb352c5f53f09b8a59372b46a5395544dd2d4bc12a96849824c711d45446c95a4e55550416b162aa91a1625ba9a2b654c4fc2dcf313912f13f25ea6b2eaa8ee1022e42cc5582c94a6c84e4932c4ad4d56d0558cf5dc968b998f31215d5dc4e4a886d5ad5516b4b52f15d0a90830c6af65bc9892f1b4b75555301124190e5ba9aa7815a4b551296988b6a7e14b5442a42725696eae823426ec196eb69515542daa79371e696a5e1e616702ac5bb4e3cd6d262ad849a6e56aaa021aaa3ccad54c2b53f4d4f5
private lemma k_H4_116 : ClosedState 0 238 (0x100003000c040000000000000000000000000, 0x200c1ffc8070000000000000000000000000000) := k 9 17 0x25eda84bd535542d43a4af12f4b56d0bbb8a754a6854c534b54f09fa6253c0723184adb938ebd83360a2dcabe4fd532869882bc3b27e4dd6d39c1455552f26e96aa20ad09514edb8ae0774bca7811aa296d504112afa9ac085bb1e57ab608f6dc29c5595e11229e29e0e74c55f54c15339d6d4bd555bc1544b42aa5e095a9ab096a032d372b629873a5eaa82b55f4d53115f0ad079afaaa862417b2e5dd4b27e4dd2f0ad4d4f5065aaa2aa1932ccf54bd4f544b101c57b02bd3f1b57d5840f6549355541deafa9a0b124c4689f897af63524fc778a193f2f6c780a5b5312615734e5350378598720cc1621c8ce896cb8ee0591d45295aaa828256a9696ada2462bc112578ab1612aa0c948ca0b025cca90e2af8a99414fc1ec9b8a51e677a8a15e2460af196468919812555f25e558569627a89c89695224677a9e16a12b2d54d2aa15f16b04f58456a5eaa81e638afa9aa6205796a2ccf308932416a2cd6b0af3252b51425464c93067912a08558b148d4f09f8568498b35541652d4bc9a96207126ead8568798b35552f2a6559eaa8833879ada4c41529c95104dabe9784daa614b26d4d029d73057afa1d45ab3a979410d9926a6ada0ee4dd4f554246aa94d1415b45b5314b40934bc91962038840936235554bca99567aade17d04f584262a9ada1567aa6a2e29689a89f9ea27ea2897873a6a9885881cd3533c55a6e79828a1d52f0494d5610b106d008d352c47514ab694f2b5555e4d9
private lemma k_H4_117 : ClosedState 0 238 (0x4004000003000c040000000000000000000000000, 0x141ffc8070000000000000000000000000000) := k 7 12 0x2a69582dc5a8c203f0ba2562896e44aa226212c256a390616e0c616e558b31640538465c9322ac8305596e7993a1de153246aa81662eaaaa390649a660a731c598a094f14f58c10252aaa41853c9395e13728e499667981323d8832ac2645595e2cd2b3641a6a3818453cada8213240a8e3382a5650205834dc14b5dc8753cb70184b753caf0cf92f544b53cccf
private lemma k_H4_118 : ClosedState 0 238 (0x24000003000c040000000000000000000000000, 0x4000141ffc8070000000000000000000000000000) := k 8 14 0x1b33cd4d0b10d362d470b296751d51097aa2a4850ca9b3a594a684d4248b11641321564e9a2418f35243cc14e2bce71e64c829c8909526c5987b2dc1cc2cd4711f53447d5333c33a8f85dcbfa3e9a94d24655aa217739c132dd9512928f8a494f17150d475e40cf50d47505631630e74ac79815a588d14d41a24c9a6bc82b4579ce0f61e6578cb16658838847d3525ed282742a95a5343912f14cab544f5062cb753c778594b705b9e6a783aa6ed682c69596e17733c79a9ec8817f595511de8f82cad39dea7aa60b753d230ef50531
private lemma k_H4_119 : ClosedState 0 238 (0x4000003000c040000000000000000000000000, 0x4020141ffc8070000000000000000000000000000) := k 9 18 0x2642dc264549061526580e728eb18c6458264870b1aa65acab20c2acb327453a3e2960ab2b5530810ad504a6a9e0a20e402aa08a0882205632daa393733c0766247649914907b1961587986e16c398aa9351553914d2a6057a9a2e831932798b696526a9cb62292272a98b8a5616e32c2724494ecf80f64489b2dc1911248929dc351cb10204b75442da53c4bc54c51c815b47ab3ea893124c156a894e0632ac2dcf30ea58a3e0c754426aa8a3e0f6a389799f0a390e40847962b684b87d06323ca8a9e32216e8f84994f26ea6a626796a2de544545391791555c54b09b524116595511550cf0aaa18c62aa0e2a88b12a4554a5811cb318e3a96526d4715514b08f95aa3aa21de26d4954c15a13659a8e3bc97a822962f2d8814d793442a6baa829a820c2c4a74d40b33cc29c8326c26c0c299631ae2438cf50c1520181a2bca6a28ab6a38204688aaaa214954ca38c62a238a6a135544a947c0cf2cc9b14e0d15e43cd514d5371deb182aa9782655551d510ab19e06112454cb11a2b682ce2aa5e5055126c28e1675552f54418ea196d504a901e64c926294af18e77a9e292272b682ad6d29abc85b58709aada5357916d2f2a496215e14e4c831ca90b315e0872b45988626a2793a0a92cc958ce1232542b659d852f29a8aa55848db51794d45b5652c5510ab0512bc35605110c145b758ca593a638b3505270b2a9e0c753c93a46077b66498595275ad4d01d49958c47d75505310a39660af2542bc6393a25e2729a840a9aa88baa621954bd712ac0af1c5710af344990a884d84615e3daaa10e24c164ab04989e598a72b42a6438478772cc136bb95e7982bcf34acb13d4d9
private lemma k_H4_120 : ClosedState 0 238 (0x30000003000c040000000000000000000000000, 0x4141ffc8070000000000000000000000000000) := k 9 13 0x29c8f85315f2742dc1b10c49d0932a5a911f17f57ca195a27e47c14e10223c0157c8f95ab9aca27e58c2ea6cabe0b1abe549ceaa858d711d20ddaca1ceaaaea9f82e2ba8e92a55f51426e53d650579deba842b222722e22b45956319f5bd37057af614e9b8bdaa2af8af849ae2a7aaa0d914eaf85749d1b2a7a8a0a757cf548c5c4aa9451b50ad10a1363aaca0a607168475056abe34d653d40eab795b16f2f63c8a08ceafa15f1de4cacac08a785bdb92faafa721621d55d555910be97f0ef32e29e29ed3857b2e5b88f9cec0829cef6355500947b634042c086caaa53d5f5159f54c4e456c5dd6119b0b0b0264cb70b71dec7abe15f2dc604c683aa782eeb98ef2dd1f5947a8b89a906490a2a9732aa05395608537e1c96e32e698a209b63c14ecba56a1abe32e8f815eaf96e77aea12e2dc1a65b8c70cc02892a4e8b12dc4f0a70af2742dc69b36095977595a51650ab3d55102aaaa3d539065c9b2ad5d1f409b58d8f073aea95a86af8156cb8ef2dd1f6454d
private lemma k_H4_121 : ClosedState 0 238 (0x10000003000c0c0000000000000000000000000, 0x24141ffc8070000000000000000000000000000) := k 9 14 0x4e8ad3a415a245912d45fc7484d8d35bc2a55b0beb220535bcb2a72272a4abe18158c1b2b8adea78a486454f29654a3eaa8b98ce843992b2814e64aca2e6a8abe52d4509b810a4d8b32b4c75942a429e3185ed4f26ebeade56c13634d8d59555022ab614f5cc1a74fd753cc95acaa2a820a89363a8548d32d41395bc8faea5440ea5449b1a6c68548b99a65a82d639824c735bc9b0a8876549b2aa82bece8c6b4262452473afaa8a8a978085324ab57c24c2ac2b4932d456cb2a8a0ad2148f98e5b8a19652de15d0c732495aca0d935ab28fa296b7abe024cb3286b2b5a9b86c85986caaab7a5e4d8428af03b88756cb7a9e2b60b356d734bc9b9a6a68a58c095d0c9515650d304995a5557f1e6a8863c24db321c57ab62ea16e0ce0ab0c4a939c1325a95ea880ad114c716a738a295eb28338288a98c63cca91431431434ad7512b6b5650b108b664a88798e22a55b0ad90e12a1561ccad0f31dc6b5e4d957c7242f26c8bbaa215b15b544d965cc49876b456d4b4dc3cc3cc5f4bdb2e6255b0bc9b212b36597312a8a5e09554cb583a8f35cc54c32479ae629819c549662ac039aa2bd8b6244932b45942ad6b0b358d2b47d35
private lemma k_H4_122 : ClosedState 0 238 (0x10000003000d040000000000000000000000000, 0x24141ffc8070080000000000000000000000000) := k 9 16 0x4ac604a7ac631a9389384dad616609526cab3cc11c49c9b39dad052d6d06f0558d63a88557ca79363bd7505d01549b4e4932d424c39d99256029afacca462a24dca78a58a514b60457d3954c1c4438be9510ec664494bc2b62b647d7b6642beb7aeaa0952079a82bb80eea992648ca705ed4f0a69b96614e639de35a33ea99410325415dc39cab0134a51263994e26e59ade25625639aa24daaa0b99632b55529a099554a6ada0799525695514b53415a132b9aaa58d6d04fdad1ad6156c2ac0a267cab17d1975b4b0afe568578b33cd7915b0192a195635812a53a864fd650ad1e617f2b4798a2adabe0f35e52f0ad92f5351f5d42eaaf8baa7e2962969f826e558d6afaf21532ac31ce747d810871322fa15a4381acad48cab17956c12b0735cc1ad6357cb595615557d230938af15a558b33cdad03cd5b246af86f57d35a9faea0afaaa3cd7d1492b6ba879af2978534b552d514d412623c24e7992b2bc1e6126bb8ee59829a4983190e4894e588488106bd926568918f3026ca75ec932bc26e9180eca94bccb2645244395509b9360f36b437a4ea6834acfaf608faf6aa94366412a2a99f5453507b14e0aaaf663c4f13722d5b2de918a695f29e13557ca7b3e09b29d2f54cab3d44d4a684aca70f324d2f0afa6a2a6538a7926cf82b8798559924984882a465324a75e416a558af0a1a6e498a994e2861815053f29ebaaca06649a952afa465345943255f1813420f6b2a4624e9a81e6af94f2a54167c3cd4b56d45
private lemma k_H4_123 : ClosedState 0 238 (0x10000003000c040000000000000000000000000, 0x24141ffc8071080000000000000000000000000) := k 8 14 0x1ea48c3bd5b12f29ebb84bd4d4dc3ccaa8afa6a15624c29c3984997718c549eabd87ab1a48825e4d95625e4dd4d1231530ab5359115d25697af625612357d551eacf96a02443aa6a319ce0bb92f54c831665b8418368a996300710408a0e4512b4244f54d45ad2718c239560f515a254b701c4672dc2ac4d4b72540d65b95a34e15b594f32a57b02bc5b83d4b76e4990a095e28253cb73cd7b16c32c0e27996612f1754d4712ac4d469c79af626a3d5b12a4910231355fc26431aa993569c6354d5544bd392d4931350a79495745545455d54c2ba5d5a74d57b03e8a72ac6596a58815a064b2241b2ea9956031c3513449a6a25e27e545353d4912751f
private lemma k_H4_124 : ClosedState 0 238 (0x40800003000c040000000000000000000000000, 0x14141ffc8070000000000000000000000000000) := k 7 13 0x55821d471ce6385acab28e53831839d7551c26c108bc8b986a3d59f02ab625aaa258829d4712356c2925588347c282b2a561620e720caf0b398320c15e325392ca799232ac47c58c830ab48cc70b388f8aa13a0e2548de55966a8851d2b05cc6760d4917f0d14e4a3ab6a289189b1660919062cd612a2ad8b09514ac5ed1f664d9
private lemma k_H4_125 : ClosedState 0 238 (0x4040000003000c040000000000000000000000000, 0x14941ffc8070000000000000000000000000000) := k 8 14 0xad94313f05859f57cb3ab64ac0e75cd675249d1652be5041ea1da6e4ac27ead85cd6752413f5846150d3329c2d6265810c0b0a3d5510479923cd610b2ac2a08688254af1664984e4659560e21062895e468c480c202b3e60d61161504a905992677ab62a21a34bc77ace2a25953704dc6b19d5f52414e5580f6b99565a84bdc12bc59a5612216739c91ac213f2acd150cd903b16525e4aca38ce19f29a5c83e95e2be51cb73cc0fa5488d13a648a482da3bab64ad4104ad731c41b2bd8c2b08a4829ac2a886a04caf240815e3bab628e4bd2b504292bdaa24a89b98529215f19c08a1b4813cd612d4cf
private lemma k_H4_126 : ClosedState 0 238 (0x40000003000c040000000000000000000000000, 0x4014941ffc8070000000000000000000000000000) := k 9 18 0x5840632b4911672d68f824cd283e2fa31c534cc25e588338c72acd95442bc18ebe8be85ad916cc6f5455d0589b21b205796273b662985386895e2cc5b92a19f4cc2a26c81f4585a5554a1a66af937057aa654429a95a728f956c08604d928e14313f5558111f196aeaf212f60cb080c4ab0b139c24c6c91f554ad14d51d515dc3cc0f6286544ad94e6c8a9831e5dc730f655ae65f53339c1d2bf81dc4e81cca713a1ea66365850d9067a720a7365514ac19e124a717f2a21653029c8da07d29c392ac29a660910fa9985880ce5595a6caa291aaa2ca1b217f2faaaa669c855826cc74cc67af2a182a25e4a7364544cf5255f0559220af544ad99e28258412216522cad2c2bcb020738e648c7993a2b668aa26ca6e2ba2cacd8c0aaa0ad9a2c283cd332b6aaa721a225626e4cdad2cec08a9aeaa48bb8798e74dc534534d789e9985cd8f4ac1162cc950678f30e4ab67c1554ac5395656d6705599e74aa28f8b08595a328647d390525611a22a89bb4e1382ccd903b29c690bea722cabc859a920d93cd371790b715ac08d150c950a70d90b76fc3684611643ab6a3ac60b12441cc0395a2ea2984e824c75574bab722c216aaf85ec4560565058c9f9533cd990978ef3444fd614e4a089f94109f841162af9674e42b69fb32b28cb868b2a6e41e6ad94927450c15a2be535974dca48d614b4dc9faaac081a49101a9222aa5fcad2c5995e4d914d32203b4ac978b19915549f96213f13c2a64fd812440f55549115a58af226e4e414c9f8d09795d553029af6ad80ce4893aaea820c3ac695a928f818e4e8975045886389714e0832b47a8961ea16224c41b3e2f833c638aa4fc272248b94bc4a93616133d771b45840a919c276049c8798b18cf0de155430cd8b15e41c54147c302bcaaa568604aeaf23024e5490b112aa193623e1415ed814ac8751d6d
private lemma k_H4_127 : ClosedState 0 238 (0x4000000003000c040000000000000000000000000, 0x54141ffc8070000000000000000000000000000) := k 8 16 0x2642643e906156488548af0652dc8913713728638aca25612b6742ca548895840860dca55c47102c95e2ccd108d1564893a0c71ce548b389194d4dca7abe1927794302cd812445ac187624d0af65255f24e9194d13729ea0ab614a0a790e23cc7166548b551c24e5ec410f50b8a46b08e2b29b20f306d11a4d88f50415e166338c95044892a2665a99e0a99635253314d19e15f54ca6a660a91669ba8ec084ac450d919c258af83586c8ce9b92b15f266aa8821b222491504a7
private lemma k_H4_128 : ClosedState 0 238 (0x3000c040000000000000000000000000, 0x4054141ffc8070000000000000000000000000000) := k 9 18 0x28e5889f8a495b51d1f099aa20872c40eaec9370b134650c50d7109c29d5b39c26eada3e1a5470e701945167565504a9ac60688c75d54702b453a8e48c50d7b5d47509baa201d8ea488104751b92e2da962a3851cb148cb55b42d4348c897d47c16224ca532c5ec1732be99aea5285f4b9926161194a90d1093112ce9616d4224144cf614b54bc1969985799ea9a9e0c190618e4e8a747c104105850992ca4a8b53642d4a496214b59c16ace8364d1122c2ab62e60b76d4b50b3859d512e2289752d591039d51145854ac0f615626c952442ea5a962a4ac6075264063822ba8ea09f92b5d4ceaa25a9220ea0822e2104631b5164b52c417b6d4b528e095aea3a8b5364d15b424424d910d95b4104266d99a22458504dc93344488b68244a0b0a1b3344a0926c8aea3a824c33c756441b33cc9316e688c88345711b15b433ca385ba3ec8b6a5896aa7a9a16b2faa885896b1b21628fa9a2fa05d0e24c83a9228f826449365411370e75bccba4602ce8f95f1f5912c42c46c9a20294a73652b0af06d29c4acd94cc0e639ccf0c0b7a5ecd94dc77a8206b0c0a66588548ef0b35eca49b29b8ae8999621655ecd957d230ef007318ca75bcd90d919e03987a5894129d3357d5358c1e61e699b221513641972ad6b47d410b38d99665cd1f0b3afa535334bc12625ccf0d919699aa6a7aaa0488de558579321321a216648b0262c930578ab5442dc59a8e16e15e1a25b912a6a3e0a92cc1267984680ea0f89693ad616b5b493a5e54c5d5232ac1265681c4ad16a55815b23eb69754bca98e2579326c8548c09ce2ac06391a6c87392f47cab0ad2649129cf5
private lemma k_H4_129 : ClosedState 0 238 (0x3400d000010000000000000000000000, 0x1ffc8070040000000000000000000000000) := k 8 15 0x6508709914ab6815c9911627aaa04386b18ca709306f1cc4bc29d9f21c7f04fd5324c91916568c09692920bcabe5447f1529882fa624c0999754554d49103304a8fe1bc6315f0953cc2352309c48c5581552d03caee53c930938fe22d2351c5704d4911261d824c710ea0e20731243887a2d43b0d64a825abba4608d0491642695a16d4b49551ccb03a8aa2341ac0c21c8e22424692a0d65491e06b2d49b21c2a432ebba7e24e1429892505495153c5b53f05d14a93a522ee59d533cc32c27eaf94f5dc4b4c1a4e918ee5d80aa5db025441365983b891855a9a9397628e1fc15cab4ad2d0bb0f308d2ec2708d12d2467981fcc89662ed4715c48c5d8a484d976798ee948798554a6aa2979754c4d1
private lemma k_H4_130 : ClosedState 0 238 (0x3400c000010000000000000000000000, 0x1ffc8071040000000000000000000000000) := k 9 16 0x2ac938c60ab14749c6300aa06a56a68568b95d48d4740e2b291d07104a948388bb02109995e2ac7147404c3e8354c55112f23e2469989f88f95f54ca3a4aae9520af1c40f312c3e88f1512ec7102aaaa12625c2d82a892b091a3c850c6324425e43825c5510e4787d07905316c388a895d2243e95e024aa2574892ec2463d89329ca948411e3d8439762ac17628855a863184dc6b0ca06523cbb03e8f6539525a8152afa4626a26aa992324c57c9b95602ea422a4910ea73808724454abe5582424d49113329254c296aa8ee8e9260bb922539560988c65381943f8b560c9321d2f0979310a5ac69a922022c4910298922569cea885489782a24983194e3f96a2a51d057c9b949544914d412c3c8a94b5471472421fc4bc1262ac7f2d41dc1e9528e8754a40aa3c811aa78eea984fc7748c57c9489194f24c0c65aa8e43859c7707117c34631817c6309312239ace0e6af8fe095544ad8555512b6b3839abe4382a2488a94fc8b39cbb32c0492ed350b48922562ed3507f4c55109a956156798bb4b42ba9a84d4322a68f354498a660bb3cd694b47909fada5541121f5890f303cc4d092c89122054d0815b55107b0ab16e258248b73cc5d417c39a9a5da5a2ea12f5d52b4c412a2661ca9a007a4a8971ad2b262a682ac9700843d0351849306126c7d0499763cac2a8805d2ec95112a8829a3196e32d475d51d2d4d1
private lemma k_H4_131 : ClosedState 0 238 (0x20000000003400d000000000000000000000000000, 0x1ffc8070040010000000000000000000000) := k 6 11 0x16a4382b44a90ea394f2ec4bc2d49306114724c1e44a88913515551c0e5290ec1fc43892799760af12a2e9a231ca50a388e24c1dc57a5e15a4bc2cc9332c99
private lemma k_H4_132 : ClosedState 0 238 (0x20000000003400c000000000000000000000000000, 0x1ffc8071040010000000000000000000000) := k 9 17 0x12f12551c51c990a108723cf334c4bc08f51c9796a25e909a65e84b4a995229e51ca10a101b4ad0eca92f4106549aa0fe13c59c6b344b701dc790832644b8a92d42a4ad32c0a919725d510bd2dd2f07951cb30256a9a422d4bd03881ed9f1fca90da03e871514a9155484bd0968968da0c61a4c896a359a25b84389715e0152423682e256d2f2be909522be13c2565092d1523590a5b824e508a92dc4c826591242438144529263c96a2425e9a628e0992d4930b51527399610614321c51c6339c26c2860d89395f1ac909065b98e4485680f6af8fe5081c4632242641424989b2d425a1c4510f36440b23cc6b0f6508959725b83d96669851c8706b2dcc70638af16a359a24e82d41ce4887957d311274b417a7385e82625cc9534c5e95206301318495344b747415231ce70a92dd3504a87707f2bee09ce0254a92dc79abe988112344b757d2b54c49449c9f8238b90fe27e4981c489354d31a2798bb81c407a3891220d772a428a208a18d318ebba420448c6a18449a62f40966982193620c3f8d61062425448921d5f0475431ad272dc33214cc70b72f4e74a40c0b1e9c893aee39cb70b294f34c689e627e24e5b8639ce9a85b879863ace73831a4296e93a9aad8126a89452d447462c8eaa2514a907503faa2438948f2968a883f9069a80e214a4890e106b1a720c72842dcd14b42eec8a6aad823a5e82dd511226990e39d2b02f4a12dc738489652521e624d611e4302bc85482f4a917230ac243a4aa39760968da12a12a25c9332e5a96e16e9381532d4549065b8319ce05452924a5a9212dc5992625e28e5d8929212dc892f414724cbb09713a0b327442854d2d1474e59f1fcb7354153354830890418d69480e2302448448bb58c831ad4703190ea996e16318ce731d1f
private lemma k_H4_133 : ClosedState 0 238 (0x100003400c000000000000000000000000000, 0x20000001ffc8070040010000000000000000000000) := k 9 17 0x44810cbb28454816a949121525d90e23e5284ccbb07f2be53c53898a3ea984755f28651410644841976548b54a42ec15a5d8a7245352ac0b89069c8af94f50d29098aa61390a790622d434a4891fc10646854c831531394a5430a95148908903920ca12ecb71330a98ab5442dd4f26e9780decdb3a25e2bc478558a91c4114ad5544ad454a416e988558790832a454c568ccaaaa79374bc2a42cc2dd430a9515550a88a92dc97a3a94812e97953544053d7719d7b2a4a19562cd3324c4dc1269faa627e9480ec106bda4654a6653853d430b8838ad20b753ca90f2a1ada14f20c248286af96e448a15145440929525babe15f33a94a9ea28a882ea8faa24a4e70e73cd3f13f0cfada16ea2a521cea8a862ea0ee2ac73abe99aa63024a4286949335dc28a4a4a1ab629e99abe050a86585294fd230a9abe14f54543091abe99a3a5d97a07f2ac152979230cf8e653cab24c14f2b62086b2a44e47911d0a8a6650d551554e4a291213f2b414a2ad5f1ceaa94e9489184a4932f44cc24a9994359c12a4a4874fce72eccb04e49696e0a92dd5f27ea985e8a78892dd510ad96a049a9e4fd2f13f3cca50a295e0a293f21d4f1554bc932f454c5554505490605a952a291205121ca757c12e3f8061104a920c509262a6152285452725da9e5ba5217602252f26eaa93f3cca5057a5e27e23a9797a27e47415b4bd5127e5a8bb3cc934ccd3023abe29e14f2b419d3957d2903f8195392a55f23ea989a95327e2862ea4d55f29ebb89c89987723ea993f3cc5444d498aa628a098a7250ca554c4e53505390e91abe02384b31d53246a79562462ac194a98bb9e69f9265d815a468a948c2b52f052abe1644dc2d59f009c7357c8709309ea795a20cab32cd9
private lemma k_H4_134 : ClosedState 0 238 (0x8000003400c000000000000000000000000000, 0x20000101ffc8070040010000000000000000000000) := k 9 16 0x25a6882644e44f344b30d12e410215cd303c85d344b3054932132294ad1662accb0584aaaa2a797a4985452d27208e99617a30ac22be0d3685675455512d52413239cad166063294264b909b89609620c8724e5b8b334c13a15a969352dc10e488214b74b4b93541e4544a92f54729c2a45a8a285c8294612145a9a216a50a5a1a21a234cb71969c85a8790b71a61451c4bd19654834cb916e4d8514a9235510b3a660ab32c5ea3a0b6b68474e705489b3ccd303cac25e84d84d8d66896a0d30a9b3e3f96e0ba18d21c04c5d34cb502ace7544cb4b42cc34d4f0b593318429eb896b5548306896a79a8a0b74b451c16ae696b6456d05496e2d42accb53c32c355510b5345554e49307f0af12c102aa9312b43a82840be408a12d41ac3721090e5496e0b32a45c932294d3013c24c870be5496e027912215512e4d50a296a5e94e0932a44481fd51054d6d13c4e55b2929682dc0b25bafa12a8a6985784996a012a8a5989e6893a94821c8303a8ad4b4949560fe59854820d3910a4980ec10ea893967ca910a3f8205311b4b705745f2cc1222e4b316aa8819c932dcd107d0a9091038afa4a4a924d312f51f03386b2ac10a528239320a21474e4989221364c8339562784d4991e4b30a9018c4994e98824c2624d4a71661d95a2bc910b31d49909304d4ad14a4894e4dcab32cd9
private lemma k_H4_135 : ClosedState 0 238 (0x3400c000000000080000000000000000, 0x20008101ffc8070040010000000000000000000000) := k 9 17 0x15314216e16e294294d90112a38ba489aa5d85289932d390af845ab65d86ca9a98817aa89768e8928b70a506a8a54d41d52d2e42727996e698cb1252f41534e42724e8a94d49104b4892a44e49aac212525a5489c93558461024c54b3e6a8bd049a6a0698466a8934e495b020699aa24d395c49151c4ac1125b8548255472a6489aa0892e618c4331c65a7219629a18ec785ba8e2888e8e296816e2ad5f354658c74d5512ec14253851c932dc28a4b4a909d0b918c1fca9544bb0a509d0528992249b02329d4707994a0c5a8e53cf324cb507128e24c1c4a52ec0e213a2d5512241525d8798bb51c5252729c4aca12dcd303c95a1512043b96a658514a88c202856d23aa393f5a422411295896071224bb514a92f4224144495772ec1692947384496e5d8cb50c0b71dcbb0f60be0d644860c9d26c1841512244d9521e4712ed4310cc74a4252a382aca704e49a922799532ec0da4996e2f4d507b31d1f0a394a05284eaf95601395a9a844865c3b2b45a8ab24c29c26ac0922529762a602b54318d47294c736567
private lemma k_H4_136 : ClosedState 0 238 (0x3400c000000000000000000000000000, 0x20008101ffc8070040010000080000000000000000) := k 8 17 0x2865141275345a4b8a8e6985b9aa508a491f0a481d53c47d275341265a81b45a89b2dcbb51cd1011f17cbb344b700ba1a491294bb16a0b697632d4f0598598ad08c1ba9e26c6714e4986a85d9a25ba8e27e1662d449a8e0a38af34c2d4d12ecb754c14a09351cd92ec65a469c816e548ee2e21760cb08ca9514a1abe1aa9385d8d90284b72ec6cabe05e96a5ba3e02d4d12dcbb49d4d4c41960b315d4753c24c1ce3babe2d62ac2625babe28693aa216e2945e4a8a864ad472ec5342dc5ea5653a3a1a208515668847cd156c2bd512ec6c86887f26639c5254f54c2cc4c85694a07f2ec6a8d32dc32ce751c16eaf81e65a9a21a224ead9512ec5acd95340a529cbb16a06519c539261763546996ea3a720a90ab14ac08d5093047cdb9b233956688d32ec1425d8509aa344b706c95624ccb4d4126077063225512dcbb04dd3324c5d9960938144bb125512d4bd47567
private lemma k_H4_137 : ClosedState 0 238 (0x80040003000c080000000000000000000000000, 0x1ffcc070040000000000000000000000000) := k 8 16 0x44b461492f4969a611e234b30b122c16ab695f2d20588c654893024c536744b0eab08968588954e5491f458caf812eb194318c2f4d31b413928a31ac6c59221630b65883192f39c4b54926c12118cb502da60493484b4aaa1e2a697a16aa4839cb527209796e589314b42f4f11f45b429e52c932a46986996e578548489a91ce5783a8ad4b4a493612f4b4a4878a8e324b95bc14ea38c90d9ae2122a38c93a402de2b95e26d8105d39d5f554a7a42998549812de161114428e23c415a4d8b895e3c8548f12542a42c2aa9494d46484b43c8da1252a5690449a31f4b552cb101d8ab2a413512ca91f42a4b93a565
private lemma k_H4_138 : ClosedState 0 238 (0x8040003000c080000000000000000000000000, 0x80001ffcc070040000000000000000000000000) := k 8 14 0xbd0bd2d20eeafaee15f514674cb0b105bb6ab6a5a948025444abedb96ece97a2da96aa225a0bd5ed692c2a3814f1f43443d2dd5104d56d0f5471855bd490bbada0fa39d3314b68c2dc4985c85bd331611a6a394e2dc55b4631824c25acbb0e57cb70c38974b432e5cdb35344b5495bc2d25d5872dea382d2dd94f6753354c0ec2dcbd1290555bc1362aaee9685bcafb7662d490572deb9966aa8214a497a1742d416d14f65cb7674bd04dabe73aa20915256f0b5043b3a5e8e751d2b0e71211e2a693929204a89332e5b9492f46582fa2eabe73aa20174572d5514a531
private lemma k_H4_139 : ClosedState 0 238 (0x40003000c080000000000000000000000000, 0x88001ffcc070040000000000000000000000000) := k 9 16 0x9684d857857b2258850c98a5a9096e016ac89625ba564c565050cbd25a9085a896a425ba522f6998a592b025458b6a5a931256be812a5aaea12aa889883082ed793225894b2dd2d025cd32dd2b5941fc748549691d210e3a490b0a4281f4438b152c25a49825a43926daa425aa521d20af2c49096e99b1e08504104843b12123c8724cbd05a90e65a8604b9162445ecaf484788b7aa24a463d654c41f40329522b4bb26c77098b6e1694a4a8b1e4382d4368328af2ed6f0b796948551058b225e42ea4a94b63cc2aca5ba5a0dbaa23b82d5210ba0936ccd30772dc6386699aee02a84da5a5baea00f45a8da5796e13159499aea4a85dc870568ee24c26424c7912a3e8959292a2438439725ba96798a585a9210b1242a78738318b32554b4c415e988524b50d317acb96e1e673a562620b54c54b03b96ea7a7210a05496a9893921c26295895a9e5789a92b28616a0da578bd5d40895441969a90e09934caf2d5912c42921cea1a7229250d350184b72d52b52c1434e4a295274aca095a6a7381cd4f15529ed38e72bc2bc9b0e70bd2442dcbb84ad5129a7395e26d2109094532428a738cb4d4e90538fa065aa6bb95e2f4b14cc4c42bc1392bca4afa2e94e0372e44d87983b9a65796e286286286be8ba73ade1d25dc152162258ad09594e39caf05889619c7d06321d7d174132578166458892a41ac990f126d4b0bd484b74a55f1432564d42565a9e203b544958072a7a724d4cb06539c910a91224d89a84e47564427236aea2560b554c53d3364452495b062d814f21c5ca56a8843ac206987b25c4790e29d910970959252d48760cbd07d14317b08915aa9822c4958d91096aa613924acfa86c185321ccb2c44a44b49ab4604389b584bfa72928c1810aa892965cd30428ca17c9296695a96029896c0817626c8714e968da125196162a4a7251491008ab4895a8a54885185613a547
private lemma k_H4_140 : ClosedState 0 238 (0x1040003000c000000000000000000000000000, 0x1ffcc0700c0000000000000000000000000) := k 9 19 0x25a3cc6f11a0b374c8515e52821ca512d2425b94e05a9362e4af09390e65c3b83689b166a7a5a58858818c8329410ea7896a8e5a8099194871524196e4980f223c3ba9e49810a7792639ca702c44b126b595605a8132eba9e328f249825810a25a42319125b83987384c52f5ac6f05896754c2421deb3aa6a7832ea796725c53a5e4984689301c94f1de499125b95e0b5050d211d2a78578d363d5324c1532344597625a2be3092125e538a9850c71145484099194830449522643b5dd4f069b1263d2f24cb700ec8911e548ad01121ec490cab38e91842d4b129c0c23c56725e5b824c8334d4721c2dc0f200238906438328530ee4583c44c8e21a62bc3e8b31e40af1e44390654926015c85184788f212d21457932538968aaa424494a14a1564cc1ec630a592f1ac2a48720cb70908d621caf0aa92b104161484890e63094e0da589725e8598970e90ee1a60770eca94bca39261d255814a558b52245883f873a860b11e23091a498fa14a14a58851caa9652c45e9e20a514e5e8294812b4850739475dc2862f82643b04c87609d512be408fe03283524c52962264d32d48700c2528b214959c6f1569795e6581b49914a1322a45a84395a73815aa188615f50ca7a423a4ab1390631ac05a97a30ace4381061ce4dacea1896a9e9096e1211e42423c95a2341565e826d6739c2f41ce5491226c47906093912548204e726c6321c59c1990e4790632245696e1125594a1361362b48d14a5c9762425398e2aa04d96e24c0f32ac9b0a491249a5e358644b683a8498fa26d615444bc1ed910cb584a1a725896a0cb027aaa4982b49b2ed2f3c4d1
private lemma k_H4_141 : ClosedState 0 238 (0x20040003000c000000000000000000000000000, 0x1001ffcc0700c0000000000000000000000000) := k 9 18 0xaf2dc544bd19232c2ac2ac53c5b97a34c6595e1521815149c9225285b936ba8585432aa1735442dc54c14ada94d2258107339d55054caf2f469a5607339d4357c2ac20c34ca51365ba9e3bd2103f93518c0bd2948315e738294bd0a931cab3a40672ccbd07704197a5289b2dc798339560af089294bd16709504a5ba5a09ab6ab3ae618b59ce75552f0295310d32455f28e1512f465ace1512f4658254c91a60cb544a9a6207392a5789b55417a558bb9cea1abe3bc0a56d561013cdaac2af9435553748458c35851c3d8c71765e8c616757c28e4187b2f42a4cb39c1362444848557c2c608625abe9b9567481ecaf0af91a1ccbd19634d2f29c0d11a64d82b95ea78ef0428af54415e2acb509b2ec544bd34410a3e996136294c959c0e21532ac5d92254812e7795e1452a4a52f402246158485514c91a67483bd7313739c0bb8fa5b8a8a46a797a28653c9b99629e69a4213505b936cb851d792a2968e73443bc5797a09159c9a9963063bcd312d1392aab983bc1d9662ac10a171544832dc7d15116e578a52f44b40971f4bd2e63281e4830ecd30ab1a60558c24b922294cb0af2ce5cc65992a7a5e4985a82949512e5b81354f4bc2fa2e8b714f4bcaf00fca70ee5a8173484651023e96e4985385396a34c08d1dc47966047aee3b9761a125cab24415325e449260bb26e3b84494e9195e12314e1b8972e4bd0af93548c0da0da3c5971fc1fcaa96a05f29c1231a6a7aea3b9222949315f26e559962e24c40aa968f20cb077ae62f55125a4988f02dc5724c1264487525c4795e03b8ca2257525a528156258f34b49b2d4d11730ab16e29caf0931372accb324b1
private lemma k_H4_142 : ClosedState 0 238 (0x8000040003000c000000000000000000000000000, 0x21001ffcc0700c0000000000000000000000000) := k 9 17 0xa8a864ac16e6483e97ab38545431514ac24c24a3097a04c89116a568bd18ccb59c8705aa9200fe43932295552b4599960fa07b4ac2d454ac2308f12f4152489929785482645289ac081e454ac230814a9c945604913a421c10a4394926c24411a3c8cb21ca706390e06310e24ccb2440c72d416a43996c1ac23c4a5024c6324428609c8811262f86726c54b063182549b534c90e931ce704a8a1a9a4d8a484a8a914a69814a40ace6390e5b847844823441031c615848911e548b495a12b0494692a5611e23094e4387880c61a62190e48c97aaa12728a5aa4ab0949294bd2ec2d23684385b89b53c5b1a20b34b4306a982d45db065354914d594d304e479524c924c10e5c89307d024a464382d5231ec21c9329c244b30bb831ace1122543b11e439765e82d45449cb3254c14f5b4b482b89614d18c3d2d4930de3e82463194e4884a87f14322c1b405f1046d0ad2548b027135031b3ea1822463554a717624c7f3c45e42aa979355444d53924407f18c3b09524c47818c0ac7d0d6538bb0a493924acf8ca14d6102ec7f18c892d48732cb1
private lemma k_H4_143 : ClosedState 0 238 (0x40003000c000000000000000000000000000, 0x8021001ffcc0700c0000000000000000000000000) := k 9 18 0x5b849ca492a48420419c408b757c2344aa9a738a69266487398e34c39c31c568931e417a3b8aa92b39c2ac20cbd1ac2f4790931752f02b4772f42f4cb16712b4bce748417a5592a4882a56508d12a12b59c9794e2a4e70ab1524981841091212b073a862392a2564188f2ac07a5a88311e548254912b449cd08308908f22a5231925397a096855a465ea9e02f4a92244d96e12720cab59ca598e02961dc812544996e5a84a97a6987383286109792318cb517a5384bc91112122296aa94339cad32c8704497a17a17a978438554a7b3a979520612a478ad22485e8cb02b453b6a0a8738921261d80aa4197a344ab4bc4bc4c5752aaa585e92a48809a5490a0a2a5653d2f0b6a9e5552d0951754bc5dd4f4c4bd0419772f4d31969095e11a09b14b2b48739c22448843850ce726c5790a649720ea2d45c857857a9e05b2d5272dc1362d89585b92a2a4af4bc26c25e77897aee5a80763ea9e5b926061152989430988934bc4bd4f25c176a780c612643a463cd4f1552caafa6226252d2d14f0b309353d8f4bd77063c934bc0e297a5ab385a8a1ada246a4a4e5e84d4551490b3aa64bcef05590ea79266489884c57748c52c2969a931554a4a5e12615624624c5a8f15dc8753ccb1390658a792f2dc930932541f4478971265782ac478620ea3b89526cb5344b1
private lemma k_H4_144 : ClosedState 0 238 (0xc00003000c000000000000000000000000000, 0x41ffcc070040000000000000000000000000) := k 7 12 0x10e5b8e70bd0b113f2624382795e6485883cc8732463af21cead9b205e962798e747c2dc738648c747c2be55821cf31ce5d8c7365350c706394a324870b304283097a3248716e11a16e5286b05b8c243b0a5dac20b74e406321cbb364284d317a58820cbb0c70ae96a4b5490d318e9c90e74a8e0bb57c8f843831c1a6c59634b4a2a8e5d91f52d41
private lemma k_H4_145 : ClosedState 0 238 (0x4800003000c000000000000000000000000000, 0x441ffcc070040000000000000000000000000) := k 9 15 0x5e906112275292dc2245d8a3ab60a7176a3a929782f4993a434c689621a12844bc0bb0cd854a498a9625251c1412ed4f14756d2f1742625d87f0bb14925e5eb1234c9507f10207993a599a207d5a4d32c4a50b50f30f34bcbb04592f18cb70831522ac04751c5b91628a54847ca39065a94e044a822c46d0a88c22c4b52ecbd01ceb1a9608f2c42d2c7a5e3b9672ecd90bb04e9767384c860c8347d470449474a411e5d97a09d58c2ed4339ce92ce6383545896a16228e9496e14f0958c6a395b1b42da515512625a9766990e0d647c47c9d02a95658855824647c952ac6d2ec1069488f94e2c414a4595b097ab647c6d2ecbd0adb1a5a45056d14b614988292294774bc10e23c772c4b3976246106558e7344d909796a12f56c79a5203ccb7162948da5d9a6578798a69353441e66a8c70799aa699760d33444bc5882dc850811a4d518e34cbb063a9218e4494ea38b38b3b7625e2c4d116734c39cc706a8c765c3ccbb16351d4f03a4c739ca3a8694855823cab2c465c3cd472cc1291351541c42d5b4989620b48ca9c94a5d8c73649b
private lemma k_H4_146 : ClosedState 0 238 (0x800003000c000000000000000000000000000, 0x4441ffcc070040000000000000000000000000) := k 9 17 0xe71d417a2758d053c6986ab6248b3617ac6aa25da5e14b4ac17a325970af1f58d0ae96a073b2248873873b1e1b157d2b2d5512ec191544910b71665aa3e0b539c176c8962166979b2a681e6a8a5e1491d29185252315f33627eb5a5ea8866cb58b0af2979b25da8a15132421c2942ec5b99234cb151c0a168d870750a151cb114929e27e624c1ab651cbb4bca081a25a9621a64a85d4ab0a395b2ec6ca5e2ea5892212f03e962958afa6ea8825ec58bd879ac6a7a92a393611f1b279808e489e61a6325752541925d8d94bc0f332469b360b534c7d2c4875342540c91d2918afa9aad976365454e44c45252f0bb0d32d4b10ab079a7250cb705689d2ec638544b51e25ba960bb3cc2f4d34bc2f43a8698bd2d4b121c10a3a85e96a57850c17420487544b52e421415a5b8bb3540bb2dc73a963a4c71a618521c089214791d25282a96210e2bcbd05b8e752c21ce931c26c43851ca11e4d50a10bd52c1f4b1344b50b518320c918a592f3540b6a785b898aca5a9a60505632dc73a96639520c71a28f88fa9e9caba05dabe5b8a49e607996e39cbb28ea5855879a9250c1311e65b8e72eca3a9635810a5d8d953c34c34d8d15d3cd494bc21c08f2ec852f4264d33a5454a4284588958488b082e64d9229892b39d5106556cbb1490b70538bb21cf359c244e947c25e548b1021ca111e3d852c8720c4d95e24608357c79ace079aa2988d4ab6979560c62be0cd90ea49e6b3857c10ecd8d6bc8a3a921834e4a3ab6978234770fe21c79a965d9b20af1ac1fc2ac5b97616a6c92a09c9c719cb3056c6b2ac26cb72ed2f0af33603a9365a8fa589a216e26225256c39d492ec39cd952c2641361512b44589b21cbb39ce931c29c25209b09d245512523b976a485242925a8c966ca719b2ec5b8a489c8b7166ba92a8f9aa1291e65b816e3cd4729c3cc4a4d504090e5b9763484acada8e2629494216e25e16ea89764a4af34d35
private lemma k_H4_147 : ClosedState 0 238 (0x1010000003000c000000001000000000000000000, 0x841ffcc070040000000000000000000000000) := k 7 13 0x1260d918d5f23e6789f9e614f13f29ebc9b247c8713514f51447c9a84d9792de53c8f82664ad5f2dab7854a3eaa829d5f23e9a9b2064abe99a8aba92a0a71dc6c55d0f114d0a95755b33c4d4bd8aaa7e0f3296ba94529abc84d82eaaf92aaaade6c8534d90ef13a2a55d47d2f
private lemma k_H4_148 : ClosedState 0 238 (0x10200003000c000000001000000000000000000, 0x1000841ffcc070040000000000000000000000000) := k 7 10 0x1535753505487f6844eabe0a95154f0aaa421567485e8c7aee29d2f0ae98f22c2f46a8659523b8c753d510cb17a03faaa4d4cb02fa5a952aa97aa896215232c648528a7aea9087789b94f5f43bd530b114eafaaa05497a324b149414f324659d2a2a662720555f5550a7aaa2869aaea02ec6529ea2829ca94d5752545443325255109b93957d6f55405d5ac5555f545454bcd9
private lemma k_H4_149 : ClosedState 0 238 (0x50000003000c000000001000000000000000000, 0x1000a41ffcc070040000000000000000000000000) := k 8 15 0x644ab0873cc28a558f357c2baaa8539e6978908f32aa29a3c4bd8a1aea5155f0e709321c39a7e0ad32d3733c5ec0f15f4aab4ea586a4d88648d6af857a7eba827e2885392aaf8a680c91455f534a4aea05154d454bc33c49a96bc9b21912d439d7f1e60e766c2ee2c5952fa1956455d3a41525d8cf48553054c635fc04392aa9afe678f352c03199e364510ce73a560875fc798578cb0548935cce72ec1ce5d856afe19e39d552c42b6ba9b29f82ecd91530cbabe56cf339c5e4aaaee978658c90b1b7e67857d2f36537544196a884fccf5d467c58cad93f5d4950aa8b3544a487995556c366ae873aa2a985ed5d0d156cb5a6e9783cd5318e192b98166bf8f333c2acc72b5210b1956163256a892133c648cb3a51f
private lemma k_H4_150 : ClosedState 0 238 (0x10000003000c000000001000000000000000000, 0x1040a41ffcc070040000000000000000000000000) := k 9 15 0x4fc698ef024d8d65466c9caea17a6aaa25d80d35f5734fc1aa2c4a956c2f61a2cd9395d46aaa2678a5852c6357d2d63f8a95441dcef47c136cc97707357c2e65985f4b35b426cd333c1fc698739761de6cab619619e2e817acbb3a17d2ee6cb2649825ca497a0cb2d4b117669aa20499663880ee6ccb35f43324ad7d15b26eb8ada166c49523bd1f55453c5246747399e0b6b26498f33655151409798f5f53924c3a4c6874821c935fc1cca7b365d819674926b8b2a2fa47c1e533074a6647d9529447c47c1a6d9a5e439aa25e2be644a59621e45b426c69a7e2725255f0d353ccf090976364398af15f15f33c6e4d94e43454956c3429c89c89c8d9644b10c0abe90a6625e1623326c9528faaa19e1762aa999d205d9d2a893357c05fcb5172cc99354467a429f82fa57ce733c5b430e538e75e4d94bd4509b0d95ccc78242b799e4cc6cabe1b27782ba9f94b2a51f4955304cc6c992af9370e7032cb5068b16ba9ce31d1f12f4dc0588aa3c45d0debe82662aa9e4acc90ad86caa2799635ad5f0cf0ab0c939d5f26ea18fe15154c176b68b699e5456f16f09794314918c59ade6785383b8a73644e42ec67b6273aa2095242678f34cd5f1431b20c74853353c0a8a8a6ca5e9b9361622a69793705399e1762de544cf4bc2b66780eec896299a9e25e9bafa2be4dd6b34d4d
private lemma k_H4_151 : ClosedState 0 238 (0x10000003000c000000020000000000000000000, 0x841ffcc070040000001000000000000000000) := k 9 18 0x29e0a94fc4aca7a82535450c708517628a13a6498eaf8dda7e2be28a9fa822be9a9d205d4795349a8fe5884bd5d29a12e3f815eaa8324e7142af94f54c6e52f4856f035956156588b302be399ce528739265d84fd532821764999e2ea15625654c2c40f21bc630ce4a87391639abe162bdaaa0a754ca0a4a648578b10af1625685a84993561c57c9a8a785896abb8ee26a24aaf824a7e7384394e5d80933bd2f296a281e697a8a1430d6af93f5d53509b9629299227e0932d54b0f34bcd10cf135484c75e44b42ec64aa626aba82ed5309aa7e39c29cc90a292d50408eafa6a67aea4aaca6c82ec74ae617305dae6bea42af833c2bcb157c9faba1769681a26c8bb0d333d7f1e61623a41527480a273afe90aa64fc33c18ce752d5f06ca429ba6a06c9212c40bb1443ea422c52b0b70248c673a96af9375341e45a82dc7913a648d31490811527397616e25654ce733c24c1263b8aa93539cb10f31666784d4a9073aa64a9920b32644d4b1344d94bd510494bb3641262b55d26a1aa31c2ec5699e1764ace757c344514aa99ea78ef52c2d416d3656f149545550c3a9239d5d02cd9d36417d21c2eb0e39d495152f0ab12f34c28a4e99e74a521e601b99e34c7d57c0ee678b71de0635bd5f5d43642ca4e8b553c2ee5b8f31de2ee2bc6cabeba92a12d5dc162bb96e3bc14e1bcd957d210c715f27e6789319f0af93f33c648d9644b115525a0c0aaa494d957c5553f485530428104a73655f0638a299eaf8ef3a541014e4e99e31ce94a533
private lemma k_H4_152 : ClosedState 0 238 (0x10000003000c000000400000000000000000000, 0x841ffcc070040000021000000000000000000) := k 9 16 0x28acbaea5b831d3928a4955f0f30e714b12458abe9a853d451451450a95ccc7abe4fd2154c14f72545296a082a4cb8ee2b453c19c428b88aa1ccb50feae879a6a9781929aa5e04922c34857c7f0548cabb82ea9aabe584a72ec63a4215f21c21d452142ec49943031c7d57c0e6afa863f853c51496a460ca9aa4252c0eeaaa5e548248135325234854502ed971dd5525a77ab62725049180550ec951cc17632495162548919533bd55077a8296ade0bb48c4b43bc53d4548c4fd352556536439c34ea58498299ce0931cea594f484749523bd5307714f5ec2f4b71de02d5971dc0fd2b5b452cef05397a354b75552f0a0aea15d54c4955548474a6a8f823e53d5d28a5b85554f3cc1b2a585a82d4bd1963c868962ae82dd4f1532ba57d9d05ba5614f2aab595f6745d5152f0bb13a0ef214634499a632d453a5290aa9520fe25a4aa4605492339dc90e7246ba8aa8153214bb13aaf94f5159f09192639dbb3a42c47792d0428b757c11eafa6e2be9caaa0ae2546542dc49aaa4b54f0e6048d9563d4f23e14f6048faaa2be47d2525a1980850e6c0abe53d5567d5348533
private lemma k_H4_153 : ClosedState 0 238 (0x10000003000c000008000000000040000000000, 0x841ffcc070040000421000000000000000000) := k 9 16 0xd9012cbb3ccb108501b17a1bc950951524599e1520fa4989792928424c24c5090632d4f13f25e083246aa877992a7832d3507d196648f35cc530b50f333c23cbd1dc25416c12aaa92536410a5e8c9484a90ba9b21262eccf4d4ad21c0798f25e9260a9196568299e6678799620418da3bc9300e55125e0a12d51f4d43cc484252a4cf0ef344067a7e3bd815f4d365c9709501aca89065487924c2741f4569262a24599203e8764999e282076a981dd7d60454c162a9b02a792f34c0252544597633cd1095021c1c55120ca90f24985d852d4f3cccf08301f493106a785e104c909197633cd117302ecb154d4f25e69aee0ee56c10eadaea05e8cf15c4eaea4a828aa792b524c7a5e1620f667a42db8484cf0772c43451f0a692933c8f83b858916cb858abea78648bd3bda72dc2462c83bc2d45ca6aaa8ea126266a281262747d142c08cb5846899212f24c1bcc901e4952cc4999e2dcad4dc56c13515b2544b82ecbaa60c496d255514ac21c0795453516e4a85d8514a926a6c92122c3648f57c10aa28282beaaa514a90d917609e3a5510d14a5354fc1b233c8b4dce7
private lemma k_H4_154 : ClosedState 0 238 (0x10000003000c000008000000100000000000000, 0x841ffcc070040000421000000040000000000) := k 8 15 0x8305eabe91808523c4c97a259e603a82c41b2ec698a61cc951161532523790a6784989904987620d4f05499e0935552109f92f5cc1925ea9e6c8a60b12ec26a4a99e32c77042b3617a365510cf1929a95a4384a82ac1d847c831ac4105e49812a3b8760950ec8b0ad24ccf04a87b106a9929090aa64a54f1734bcd30589520b11f456926284c92dc2cc5b8ab05ada32cc69a5e1b217290a46505370499762c412a5d97a0955140c914c49a8a548254909529a99e14557c246aa92d54457c0be0ba5e10e2545699e0da64a6a6c9ce12926e4bcb7166092aa62a29aa4213f19d451bb4cccf05332c97
private lemma k_H4_155 : ClosedState 0 238 (0x10000003000c000008000000000000000000000, 0x841ffcc070040000421000100040000000000) := k 9 17 0x2c4bd05d9622f52f0428b514510e1eca11622e83c89707716a42826ea69291dc25e35a562e86f5ac3cd3533c25c0fa1d85eac2208d124c3a40ae20d6b05e9d2a995602d62e97a3baee24247ca73cc06caeeba96219290a467783787704e90a0ee1d88b3cc2d43c9260a6b2e9584a8b5033ca12543d88354c02792aa6b2e958ee2b60b5644b105d824a664aa9a4a4a0a9e19e14d26a95a929793734c4d45148f81dc4196a1e54d2824a87884a89319e5a894a8a9780fa1d92620d4b3440da2b4930484bb214a10590451b49d32422c34c9712a1921e41321d8ab1f420c9506d0ce5692612608518404a2b8f24a9765e96e02094e09d1dcb754c91807d4bccf1622d864808f1b55f2ec67ab60f2a8a422a2061174072248fa67a8a1161ec419b29a810e3b8762e4192678b11f41b21d8da0da4e80a75f4d954c26e6c94552c1f4b11d29284a03e8ad574788b625e6c827e554d956ca8a420990ec1f42e99232c1f44d4a0ab6594cf14f12b1ce97a524cd4500ce9f92e5845315a9288a05e8e733c39d295140cf2ec24d3359428acf81b4516455325e7494b0a999e1531455148485028257c772dc4981063686739c539b25d85d5450771840e95954521447c06f3cc568762ad550484692ed4554c3642a26ca8a9784bc6743d1242640d6018ba6c80ec774853533c0ad54ccf0672accb254a9
private lemma k_H4_156 : ClosedState 0 238 (0x10000003000c000000000000000000000000000, 0x841ffcc070040008421000000000000000000) := k 8 13 0x34418e4e8cf1e6b1822ccf13abb81765a99e08f33c33cbb57c16e94a9e0b9aa631a3e4381a64289d21c2a45089d56c574274f10a490a39d510265551756f33c56c54c4c833c6896a4baaa0538972b487574068baa9a96aa6a3e17b2a45555104289d52473a8a94a5e13207b1162ec569520a092963c6f274cf05499e5e818c9d32433cd33a410a6482dcbd18e031aee478974cca704299234cbb05b875174af830a3e17a5bca88478974cc21cf154c23e5bc971452852f26a67a4211f54c10e4088b17a34d21014e3a86533c21c4b97a908c223e06d574a1274b1
private lemma k_H4_157 : ClosedState 0 238 (0x4000000003000c000000400000000000000000000, 0x10841ffcc070040000000000000000000000000) := k 9 19 0x2841122ce698d521c5054f03f8e2aaa5a0fe24c73832c96b0208908932c96b2eb38e921d2526a07e15634c32c5eb02928b0a6a1414949a89aa96092922a3ace43832ce9135244950b6a820918ce308a0912af93f057d4127ea98afa46c092d4855b1530a0a724d42242ac919536052157c2ad3f0870892444e81fc9113a9b81941ec214dc95a6a10a2752d08918100e8f360496ace43a4aa394e0e76049a94b050448d8957ca7a724b4950aa892b125483b844956af94f05558b6e44e41556048750d5f29e9184dd850af90eb0a6a13f2be5acab246a0a420779250c65da421220a90328562bc6104910a40a424b44fd252ec2a42244d97663824925324870bb0c91a262535053c490ad94f175752ed21255791350c70929352ec5eb022724d496ace4bc870a90a08438f353cbb03f97659a721762f52d255471470124ab126a195b4d4968a182a55b2869c826ac4af296a962822829c82ed794b495594d90772560852f64ad4f2aaa082854f4b42ed490634bb53c54c2dc1843197624d4f16d16d2dd5f60453c798c0ada6ca4214f2aace82f496a82428d914f0184bb1749cb0214b14f36589614365554844114f00c669a9e4ad41674a487985dabe12b605471494bd4b0428a92040308bab896a14e42942b384e5850249395b4bcb020ad976a7a5a9090e0c090a2925a9a60594413bc852f4e94a425a5c4a1094ae2aa850a921762e697824ca92724d49499609c9352ac5c8c66489497a748488346bab026c8338a097601c9125392214729c28ec0ace4bcd94e40e25d83bd713652d25533
private lemma k_H4_158 : ClosedState 0 238 (0x4020000003000c000008000000000000000000000, 0x10841ffcc070040000400000000000000000000) := k 7 12 0x2720ce9a2ad9494d4091366aaabe53c0c2abe4fcd156ca4a6a19753d2d5d427e7381221f57d4e49692959c049172c198b59ca98648548d134c2a6c197d57d391832ce5cd2d55415119c9305e9763cc5d1670cbace2a85d1491a24aa722ee5352d53d2f09789d33c5e82a4cf1969a89c935324e9
private lemma k_H4_159 : ClosedState 0 238 (0x4000000003000c000008000000000000000000000, 0x30841ffcc070040000400000000000000000000) := k 9 17 0x122a484bc9f97a34c00495833eb5b3a97827eb997a32d2355417a2eea0ae6a7a4216d2f409d0f56704a89d16434442b269786e968448e70469121d21dc325b75cc48c634a594113ad885e86348723469b0a0cb224a94945fc79a6a0672dc7381142a45532465b3e9cabe04393a9a9214fc0821dd8d0874b45ac2f417a49882c6805cbd1a6968c294932e9c96ea7ab625e26e25e95a6a1262aa4ddb913f2a627e0e2b68a7ad616b29e97ac25e8cb674224b596d4b5210a889d57c9b86480c92453729e5e860cd313f3cd8125a9094b5040bb505211212dc3a44e52157c244baa7ea98968a0a420928bd8cec6a4252d5f26ea6ab62825349b81522d55b26eaf93f4d45040e6ad93757d39594cf0324a113552c870d1068ace9c868a5a4a85e8558bd0453255f16d3021e6bd8af94f54c21c2f44948ca91374d411a1f4c93bd2104a9763cc2cead8468914dd350aa95232c155254a92ed2104fc87324192548ba2d5255e408903d2542240e21e92ac9976978196b392a1534ad2f4d412612a919531c4091ac25e8e225433e5d52f282aa8bc9755c4a91922d5215444dc535670870cb25535029e54976bca5ab29b20cf05e8452ed77033a448b954cbd1a65ba420875dce90cb065a4252c67065a7258c830a796b21439d4b0a788a90976af82255b29617a344e701ac41b06ad85e88726aa9abe08720c1515dc871d25da9eb382ec1676744553c95a4217674a7e0468908b390acd97a0935dc2a2b3b1a968ce9b25d86c9e633a25c025c85674bd0ec9314e16724c53833a44a9e1ce248ab2a45c9761522653917d3cd55151041ad659d210cbad659c850b739c6ca561362dc59c52d2b1ac34c32c610d912b1acd15440b7184bb285494bd29
private lemma k_H4_160 : ClosedState 0 238 (0x4000000003000c000000000000000000000000000, 0x10841ffcc070040008400000000000000000000) := k 9 16 0x9d4bd330bb05d00e4655d4175c92a428e959374bc4acc0a966783281a94e12f1ac01c4bc249764393a64813ccf344e70c71a60e928e4d83582286d2827492f2a45a99e0832a49594e099a5eb089586b09799e43aea4e9420639d24c81ecaa8e910607a95a8e538a384b8ab3a40d61a6181284b33a4166aaa5ea38ce67828575063063936284cf20426a12b26c539a6a38a399e18e7390e19e55976968d397714957ca38a38b70a71126a85b8e731c2141b4892f5670e7058d8556caaa8e292af8a38a38b70ef3546381b4892f56721c6b0bd0b3a8ee386e4cf61459c1063390a12b33c689ce13322453818d545672e24490610a5da5aaa80824195233c266a882e887614a9a5aa781756b12b2dd494bc26404d8baa390a274cf04289d33cd317a74a52044b02a382c2a394e10294ace0b094ea3840a520c951c302a399e2be14239d474a54b1ac4a427e5d947252a082f547604e94942ac08726c26cc939d51050850b025e92d06494e25e4dca18799436e4e39ce4b55133c21c5b828450ce72ec7999e34c31a4b4890e74acbd4a521
private lemma k_H4_161 : ClosedState 0 238 (0x4000003000c000008000000000000000000000, 0x4010841ffcc070040000000000000000000000000) := k 8 15 0x5e8a094d5ac2eca53cc4bc25e5e8978d91a65d8cf24c176a0a4643849867b1a25e52d5506999e19e2ac4b012f2f467882568835549c92616252b2e4b80963b85491612a4d9e62a64985a83b94125e9081647701d8ee5d85d90607b0ec9365c282c7856d751752542ed2154da700ec419763baee69817241a3e16d322909332ec34c2547708e678932f429a52c9502a8da2d4b1155272979a25b86c831abb96e94823e4a96e15225c17c4ccbd2dcab54c16e5e8b90a519665447c6c81511549325452b2a6158d2ec5dc4a5970bd09497a34dc52dc1512f46cb1a5d56b554312a9a7297ace0b34bd37
private lemma k_H4_162 : ClosedState 0 238 (0x3000c000008000000000000000000000, 0x4014841ffcc070040000000000000000000000000) := k 9 17 0x2f4b75d45d55b0cf05692aad8184b747d41077064b0a19e34c9516a5ba662662568fa7e26605ea3e5b8cf50452c2345ba3e17a12633cb35443562a2b8ace99a5e1972dc3657506ecbd8d95bccf0912ee1775b4a90bd03d8aa4996e8fa821a61dc2be5ed8123e5ba660b536649819721cb69528faee9faa613716216e5daa217a18b5c5374cd235541755dcbb15b1a6122214bb19ea88644adaa617ab9a3e0ee1a60d2cb9772dc5a4af8152234bd19e4992e2ee59cb70b71dd2f0649752145aa9a48d330b10b148d37574242428292678d12dc5a4d32d44847480bd6358529417ac6852ae2568f34bc14a568f34fc32ab3a92ae817a598b5033ace6c8678da99f2ce30a5ad930a5674bd16736465ad23262bea9aba52d2f034d2f0c9a5e3cc6707b1dd6716e9981b22085dc870bd2dd7b2a2908e9505554a4173484b7049ace17d4cc8f85f51f614a502cc9d34c4d96a9785b48f92618f2ddb502a4659a634585295290932ce19628497967047cd959c0508c29099e344b75d4950cf0ef59c59c5ed2f5b44844842c447d671f59117b33259c24d215b448b6a067ada5b9675d4b55341a6678cb25e5ac33cd381e6b699e3251f02a6548ad33c6892ac096e23e0bb2ad290499634cc32d2954c47ca88af9534cd2f59c5353755539
private lemma k_H4_163 : ClosedState 0 238 (0x3000c000000000000000000000000000, 0x4010841ffcc070040008000000000000000000000) := k 8 15 0x21c23e42aa209e21c1742145e90ea895211f0855448705f26616e2954932a0b734c67aca4e80c747c5ea8e0f347d2f21ca95742ba5aa9a0cf1625091f0b114a176508c894d0c94bd1f57423c3a826642a5244815a42b3a6780418824296e448998870548971545696e678c907f2662a66798e8faaa9085b85ba821512241ec6a8bd47c5dace0282a39122ed2934c5e8cf04b9aa0830a8ace56d292dc8915333c05f1341d90e5d8ba09913621d4704e9125b89e9781764494a1121762dca531c31e4082b4b71742dc8733c55433c4a467aaa4497a9084b82747f31c153252c290a15a0c6639375ac0d2194610208fe0921fc999a60eaa190a0814cca91551b54733c2a4bd3a409b51c8716e06d0c22a8438ea6784a46d34425cbd2c52d
private theorem closed_H4 : ClosedState 0 238 (0x3000c000000000000000000000000000, 0x3fc8070000000000000000000000000000) :=
  (br 134 (br 148 (br 151 k_H4_0 k_H4_1) (br 93 (br 103 k_H4_2 (br 108 k_H4_3 (br 153 k_H4_4 (br 163 k_H4_5 (br 168 k_H4_6 k_H4_7))))) (br 103 (br 102 (br 135 k_H4_8 (br 142 k_H4_9 (br 141 k_H4_10 k_H4_11))) (br 92 k_H4_12 k_H4_13)) (br 108 (br 102 k_H4_14 (br 107 k_H4_15 (br 87 k_H4_16 k_H4_17))) (br 83 (br 153 k_H4_18 k_H4_19) (br 73 (br 152 k_H4_20 (br 142 k_H4_21 k_H4_22)) k_H4_23)))))) (br 135 (br 136 (br 107 k_H4_24 (br 92 k_H4_25 (br 102 (br 88 k_H4_26 k_H4_27) (br 122 k_H4_28 (br 142 k_H4_29 (br 152 k_H4_30 k_H4_31)))))) (br 142 (br 63 k_H4_32 (br 68 (br 143 k_H4_33 (br 167 k_H4_34 (br 155 k_H4_35 (br 158 k_H4_36 k_H4_37)))) (br 73 (br 103 k_H4_38 (br 101 k_H4_39 k_H4_40)) (br 83 (br 121 k_H4_41 (br 61 k_H4_42 k_H4_43)) (br 88 (br 107 k_H4_44 k_H4_45) (br 93 k_H4_46 k_H4_47)))))) (br 144 (br 148 k_H4_48 (br 151 k_H4_49 (br 154 k_H4_50 (br 157 k_H4_51 k_H4_52)))) (br 148 (br 107 k_H4_53 (br 92 k_H4_54 (br 82 k_H4_55 k_H4_56))) (br 150 (br 151 k_H4_57 (br 154 k_H4_58 (br 157 k_H4_59 (br 163 (br 92 k_H4_60 k_H4_61) (br 169 k_H4_62 k_H4_63))))) (br 152 (br 141 k_H4_64 (br 143 k_H4_65 (br 147 k_H4_66 (br 151 (br 108 k_H4_67 k_H4_68) k_H4_69)))) (br 154 (br 141 k_H4_70 (br 143 k_H4_71 (br 149 k_H4_72 k_H4_73))) (br 141 k_H4_74 (br 143 k_H4_75 k_H4_76))))))))) (br 136 (br 120 (br 107 k_H4_77 (br 142 k_H4_78 k_H4_79)) (br 141 (br 142 (br 153 k_H4_80 k_H4_81) (br 122 k_H4_82 (br 152 k_H4_83 (br 102 k_H4_84 k_H4_85)))) (br 144 (br 143 k_H4_86 (br 149 k_H4_87 (br 145 k_H4_88 (br 151 k_H4_89 (br 153 k_H4_90 k_H4_91))))) (br 150 (br 145 k_H4_92 (br 153 k_H4_93 (br 149 k_H4_94 (br 151 k_H4_95 k_H4_96)))) (br 153 (br 108 k_H4_97 (br 90 k_H4_98 (br 102 (br 145 k_H4_99 (br 143 k_H4_100 (br 152 k_H4_101 k_H4_102))) (br 156 k_H4_103 k_H4_104)))) (br 156 (br 142 k_H4_105 (br 145 k_H4_106 (br 143 k_H4_107 k_H4_108))) (br 90 k_H4_109 (br 102 k_H4_110 k_H4_111)))))))) (br 102 (br 142 (br 103 k_H4_112 k_H4_113) (br 144 (br 153 k_H4_114 (br 143 k_H4_115 k_H4_116)) (br 150 (br 162 k_H4_117 (br 153 k_H4_118 k_H4_119)) (br 152 (br 153 k_H4_120 (br 103 k_H4_121 (br 108 k_H4_122 k_H4_123))) (br 154 (br 147 k_H4_124 (br 162 k_H4_125 k_H4_126)) (br 162 k_H4_127 k_H4_128)))))) (br 122 (br 88 (br 108 k_H4_129 k_H4_130) (br 165 (br 108 k_H4_131 k_H4_132) (br 144 k_H4_133 (br 151 k_H4_134 (br 67 k_H4_135 k_H4_136))))) (br 142 (br 103 (br 155 k_H4_137 (br 151 k_H4_138 k_H4_139)) (br 148 k_H4_140 (br 153 k_H4_141 (br 163 k_H4_142 k_H4_143)))) (br 147 (br 146 k_H4_144 (br 150 k_H4_145 k_H4_146)) (br 152 (br 72 (br 160 k_H4_147 (br 145 k_H4_148 (br 154 k_H4_149 k_H4_150))) (br 77 k_H4_151 (br 82 k_H4_152 (br 87 (br 42 k_H4_153 (br 56 k_H4_154 k_H4_155)) k_H4_156)))) (br 162 (br 82 k_H4_157 (br 87 (br 153 k_H4_158 k_H4_159) k_H4_160)) (br 87 (br 150 k_H4_161 k_H4_162) k_H4_163))))))))))


theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H4 := by
  intro c hcent he0 he1 he2 he3 he4 he5 havoid
  obtain ⟨hl, hr, hne, hwb⟩ := hcent
  refine use_word [(114, false), (123, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true), (113, false), (124, true), (128, false), (129, false), (130, false), (131, false), (132, false), (133, false)] closed_H4 (by decide +kernel) (by decide +kernel) havoid ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [hl, hr, hwb 0 (by decide), (bool_ne_eq_not (hne 0 (by decide))).trans (by rw [hwb 0 (by decide)]; rfl), hwb 1 (by decide), (bool_ne_eq_not (hne 1 (by decide))).trans (by rw [hwb 1 (by decide)]; rfl), hwb 2 (by decide), (bool_ne_eq_not (hne 2 (by decide))).trans (by rw [hwb 2 (by decide)]; rfl), hwb 3 (by decide), (bool_ne_eq_not (hne 3 (by decide))).trans (by rw [hwb 3 (by decide)]; rfl), he0, he1, he2, he3, he4, he5]

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H4 :=
  OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4.result
