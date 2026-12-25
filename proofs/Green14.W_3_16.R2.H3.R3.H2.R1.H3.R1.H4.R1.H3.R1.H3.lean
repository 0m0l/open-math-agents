import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Lane-parallel unit propagation branching certificate (`reject3`) for
`Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H3.R1.H3` (i=3, w=3, extras=[(94, True), (100, False), (103, False), (106, False), (115, False), (121, False), (130, False), (133, True)]).
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H3_R1_H3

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

private lemma k_H3_0 : ClosedState 0 238 (0x202004c001400000000000000000000000, 0x4d20b0490000000000000000000000000) := k 9 14 0xa10cb2a4152a892d0448f211208952d4908f13324d4f07b176959ee08f17654a26948a784ac1720412e658b72a42248394e09312e23c09c5b84a46124c2508b11e24a8a2ea999567484a4cb07508115c6396e1125242252b12741ca703484a11a19824d61252524e90abb4248c6b08b0c3a525b88255a428e89080b8f73a42567b8449d2538b505457525c25c499422b420c3d8074933dc2844192e4f85082ee4792611e4f9ee5d84b82852722cc744c7306b09391e34823c4cc40906a584789f13d29cf7049849976479628e82148f4543dc99813c2b96e09323425c7d0949ea8a14e0f744c6309915c29c24a7b90f63c0d66583c86b20c5dad625812c890418aa12e1e4812a413e4796203d0f24494e49829d4b0d65ba3a15a2c47ba2a948478508970a15a469047a92063a7a585795c423c63829c9316eb4a3a3c8342c481758906545081048c5d06434af225ab4ae206388f6a46953409f24d692928e91216f27c4b85385382258f2c49316e8e8246a192f224286ce902a28286ce88e92d584a71f529484d70d708f091a9293a2a0c71ee3583dc8f27c1a448c9f2c51d0448695a400c162b58960e649a9209325c23c9f0cb116639ae1792242e61ac58a46a4a4e27a13e2c423c63afa0e631d892251348491
private lemma k_H3_1 : ClosedState 0 238 (0x302014c000400000040000000000000000, 0x4d20b0491000000000000000000000000) := k 6 10 0xf11a43c4994f45040e62ac788d22a53d06927a205255f40695d4b6aa63025a4f1095a7649c2ac295752da9eac20528d22653d18aa0830a928e8288919e22ae0a73c45ca3e14695a820549e28f92b4f40693c53d47565
private lemma k_H3_2 : ClosedState 0 238 (0x302014c000400000000000000000000000, 0x4d20b0491000000040000000000000000) := k 9 17 0x224a54ac9288e8a090225644cf112554d7b0408e61423c892821cf12a6bd8b62488f8a50a108359c4bca71dc102bd84921c08f20c691120872941029792548ca189209f5ec225730dc670930871a4144890c490e284569022d82ac9302507324c4494230a8a0932040ac8f0558d222450421c3d023d7348c4920467023c470c55cc890891261261c902284730559262846114d2e23ca420ea1cc14e3e8a520c124870a08830e621c7503a84a28ab28fa1b4a103ea8a24a50d7914d0538aa12b4746d63407218aca2688e82a8c6a3a5954124a3a902039aca4747d1020508fa0ee32a8a1286d26420411d4ec9ea424ad6113d3c47928c674294cb14904c9e29ea1e1895143382844c9e22faa2a7a053a8a36a5e8f8b5850d6b0a8a3ebea5e1733526451f29ea080a7185a92928f943059d6f2d2c69514bc5f4b5a7ea6847d530a98e623d4d2829ea4213d14251d4525e167184188408b795b1844bc7915c50c3d534514514815c525143049a420da4c8a54f492a3a0b920c514225212ac1ac3a8204751f4a34ac97069049a42448a11020bea8a8f8518a796e9192750452453c6a5575342e6a7a3a0225531cc5c94e1e22e4b747c51428d1f2ae92827c7349d3b08f9261424382e8d224223ea98538a323c0d29095652a7a11221e55d3b073043c732951d0bba3a5353b067d4f2aea9a829084750f2be92800f5147d2dd2350c28a08d1ac3a9025b847c62a8a5184485da9e57cab4ac8b0a089a1544741855311d2e209aa0a8a4082caa491d1e423a5e44d204469e20890dcab025e8f8a7a56c494908111eb281ac2512f31440ae2a2925020478a564ed4524a8e8fa0fa0b891d3c4508fa15628c811251e46b0568825397208e8f205b0c6269025d889294a9
private lemma k_H3_3 : ClosedState 0 238 (0x40202014c000400000004000000000000000, 0x14d20b0491000000000000000000000000) := k 8 15 0x16525c45802c0a8a24a26ab8ad20490645351520c56513425c4c98a30e44a8a0d8892c6a52b0829c55a8a143256a28234b709732ca9020507514a70a38a19474d49da8a0ae99956b08c20b8902a284cc929355c5691c41335c413ec789594f2dc5309990214f4eca1b6655ac212b022d2b252a994b674c8b020a314a9593b5840e2c6aeaa28308458971894a4690f2a484b814e30b42b69690a19020a662ac22c2a2a6a90812b24e9089aa28538b08ea9a850c29e2565d8a36756b6145ad714a4f1
private lemma k_H3_4 : ClosedState 0 238 (0x40202014c000400000000000000000000000, 0x14d20b0491000000004000000000000000) := k 9 18 0x3dcc882154f484a29462c40a19162b8358f603d8ca629022a4971320f62643141d4358f22c48b0712a49f1450ae18c10a3187b17c4d4a393e014d2109ab781e0811d46282b84189094b61c2c232840a9eb8ade078251e41c4a91325b828e298a0a0e318588a927c8f28c10613423c3d20422c28c811d423c852ac4a4266b287350c27649c908c620d0729cb90948bc8458298f23a969020c4c946999275342241b533a9a97b5e467429d656c44d05d8a75e4208aaa280a699943635295848108126a04d2054514d14d1d442ac20539021c545077595293c402b2248b044ac25248514d2d208f4d4948248458a3135455e431a106134b6a6ab0822c4d515b120429c0f25391610623ca315410728a9a92950c4a450d3d6c49748430224eb090228a17629c810bb1a57912130a63453d454a43c499841c8311e1e2485b31a4172909332ac75090847aa634823c692ad3d504a50ab0ab25c12447810a36ac65397609394e399161320925c8a714524e5d80f42aa8a43c970a714733a9390f215850ab0ab1241c4a3041d3524a0c21ac3f03d29c810a086e1e21e8e2061584895145149e92543c106b094949ca916909e87615214e27aa622cf70898a7a6a246a090222452a420ca04d4d4929020812ac538134812a46101853d26a54acaa292627648c27c2a42488fb321123097623e4b88b51429457d231069390f19c87
private lemma k_H3_5 : ClosedState 0 238 (0x400202014c000400000000000000000000000, 0x4014d20b0491000000000000000000000000) := k 6 10 0x5dafa4183989a8fa28a1795147b9271cc13b26a4fae63ea4209f12ea29334a5130919162765589d96e15225c25c1d48b27c16e4b8a29461624fb0a32820c9700ec2b9161ad452ac514a34acb9
private lemma k_H3_6 : ClosedState 0 238 (0x202014c000400000000000000000000000, 0x44014d20b0491000000000000000000000000) := k 9 17 0x1e20f22664087128c544185852d424c5149f040a8a4cca30a2946658e614f30a07127c518fa16a49a8a13e58c9182d4f10a72058507893e2647d0afa4633a4e4383290f05d0da23e314b713e44c83156035a8a9181f436a8a0ca24e358c526406b264388824f96e1432b4a71564584fc99aca5542ca4d53f26643d4f2260e205560481514a305387614eb290a5c81262d84728c49c6597602b8a760424a822081c453db112414e0ee51a760854cd270999ee14e28d3b042a6693aba07222624b1ab0802a13545154214518bb0c42ca0282d1e5812044cc01690e22cbb07729c8103e9763885d8d2a2815cad4ec27c2c63b94e939e2528665450a2b3633883029a789290fc9f03b2b52304591210208e23ebf83ab52458b54d429c284ab02ab0294a7a0518aa388318171161160ad036518b73dc571b526a4a421c508925d9020b554c142409763481022594e27c2522485684a5d8b52254512909994eaa84f827c8329c8b17314f049514810a791f205292ec11e2a96a9394a08f0a71f4a1a8a09a8ea40a9e0762461463158150ca486288114a9d92702523e82c2328712dd431d54f041c9f14e3ea4e9a84f83282dd53035a86518ae142309ee26a4a43e94e04913e29c7d315450a19612043884f8f753c93aaa458204134a515c0f22baaa011d351944f91662822cb709591628c570948820ab1461c8691f427c5b9423584087d29c10617cb70418721847d3154525c4297209329425ca1041887204056458830931163b88f284294ad2ec674a883c8a7943205610972e41cc368508650fa5c80eebc87209315c1e96b2869490215f0ada524fd8953c7151403421c7914214303cb95340924084b8249020d65cac21292041ee2b97256aaa5187b82956f4fca18328449515f4116c093b4a42dac09735c54516719b08d14533a4b88759d4f1ee05855b1f48b16a93a6a27e1356643d9ee1350ed275549f44d21
private lemma k_H3_7 : ClosedState 0 238 (0x302104c000400000000000000000000000, 0x4d21b0491000000000000000000000000) := k 9 18 0x17228203912b5f5451f45249e8f22464894628a28a1dc9127c084122698830e41dc2f11608305d28ed390e5180baa28fa244972a41245857d2845441742785c4b2b0e5189f5145245453d43c02b585322b3a8a5252f0a107705d28c284cb21c096be9229e8aba7e8f828c7711f21c3e83b93d1e45484f43987d164994a42929784a47744d2301dc9947c23c41a7a8e9262560fa20450d4d47414610e528912e414a5cb0aa08488a14f41dc21424b0a0b290a418651e5291d427a428948535852929793d1e406c0491cd6727a45814959c9e8763990a43827ad199314943d2f0498e61f5291430732052b28ca7127059c5f4ac9d9462820f6a2a5e083116a2a2623e0568baceb125a447cb0849ad29e828a9224604b49c95a7a5148aa8214547c0c2a2a5eb885252714948d4d047a7a24ea5a3a488b394b012ca90cb24c91129127252979322853d04995a24e25c9f1a60910ec4598e89823e97a8222ab8a9212e14ea293d0d359d2b21c27a0d32b4518a75d4bfa3e12923e9e9134fc25c0875ad4504bad694b0e04f4a088764d1f2264989f59d2f03d25e44c1222ea7a938e612e0d325c5b9520cb1dc2653d27c132b2893923534a10488a14f4ab1a404a2a22cece94917425e8985245d48d7108113294a8a089afa5c5512928a85382489a0ab10e95aa22a294a3a3e8d625227ab184388d4fc4fc29c21cad5ec5b08e8fa294094ad28c12911f5148a95a1d91654d6141f408d10e9484388b57c8fb8220b3a13f4a491af240825e278a35f424689a9a5089e89493d52cae8624870fa2184389e052b3eae844da7386a588e91307d5442ea1a81b95aae93f5ec5b02052f2860faba9891740b44bc812b5452a4bb
private lemma k_H3_8 : ClosedState 0 238 (0x1000202104c000400000000000000000000000, 0x14d21b0491000000000000000000000000) := k 8 12 0xa596b0968b4b3ab5a8a14f675510a2b0a15528ac887153c32a2616b514146ceaa208d0771c420c990978ee4094610a1f45acbf8e22649f05191e5881276c4791042464c85d8c7185452b5131cc20c91827d4f09f14e3284195ab584089e9496054d05ad8320d2f01c54524ebe85149ea9e27a32896835893514ad5ac15a9dafe02b45a902b3a8aa6a261416840a71648116ea683e85358513d5e41265189f1c46503e94629c09c29d4d0e22584196e20ad68e90e021c45b3aa28558a33dc1c4ae8ea3e8a294e07921c4580e4710a683a3c8ea021c715148e9760715a4751f41d48f53c2ec5380a4931c429c9904397629c792b40a4226568f203d05717430af24c81d4a31760e22ec4990613210a3895a29d2f1dca5
private lemma k_H3_9 : ClosedState 0 238 (0x100202104c000400000000000000000000000, 0x100014d21b0491000000000000000000000000) := k 8 14 0x2b86b18a488b149c4f45289185890e295491a404210a24430e4188f58496a3abc8f20898f613e4192e12263812b24450a8a5352308b2dc1c43a94a07848cab14f25e4ecb707b31c48c27c8302846b1624b9a62ad9b0ec21425cb705049d92e5b88e94e45841c5f10722c1cc970a7214ab020c3510711c31db325c1141ac630ae56946a18aa87b9b953411656a8a28233ed4a7609f2567ba3a968b08d09152aabe80393154523adc9a94d404b58421041d75175a91355a5711f4b9
private lemma k_H3_10 : ClosedState 0 238 (0x202104c000400000000000000000000000, 0x110014d21b0491000000000000000000000000) := k 9 15 0x55d2304faea3dc27cb14d549019c3ea6a595491324385253525602ad75504a3014ca33140be2659b2c5350d4a6a958524a34cd4f13504f8a7144b10911167ba4e5c84f52313d4cd13099127584a484ad450a292f26415520ec49992640e2a2952b0847c2aea28c71dc56932a880fa195894d4a6a929390e28215629d5707b31c55c20c9790729c62869a4e0a31523586148c544312b59852c2a0843a6a95a8a15520e938505894ad3b2e42645c83dc1e4bb2942a432c9924d650b39232e415243815ab3ad65cacaa881080b599028c4fa8a16af24c81542116b02d6640d413e65819195792645142d8a32a48701946b2647d0a318e1852c23283695ab5972b8a26968878096588ea0a314ebc8f2a6853c2f09f16224643829045ae6145185852e4651791dc99020c914f410689a5a2ca09a24ebc9a951407d44c95872968cc84788321d3d2a4362085595994cc4cc95a4e07d15c2443e8d61574aca7514294a1825a5696828c58a561271d54f4d4b912d27a12221d99065624266cc819513095a9ac3a5a4d43d02e4a32662b89e94e12728e4d44b16e35828d13032af29e926a2932b080e2268d623c1ac8302991e20c8714a13e20c4785e4c48ca2da2c29a8b71dc8714a4c828c1610d475132588f753c5344b5451950558975cc96b7212728a12b12b08438b15b52b0b10a78cabca3e5ca822820f753533099809965547585154d4a69454ac4d495a3e0348d61d4cb0ab8d64182286507110a548658b19063490e9ead21691045a41cac210209a17b55cb08ee478209611f423c4986b20c8709693d5ac13b07114ec39710f458411d792d2a28ca14e2f21462c8715147721c00e4650398962484ab08b4b22a28fa4c82d68f9131944cc89ac212715c1563e8ea0ea58a9e04d51c18f2e6b096d61d6b4acb95451d
private lemma k_H3_11 : ClosedState 0 238 (0x302004c000400100000000000000000000, 0x4d31b0491000000000000000000000000) := k 9 17 0x4f48a8a227a22a1529ea4e27a9784215649c8a82a21edd11453d04ad570814bd450438d22453d624490251231ac49c51d3d23c13cbb06389e21c0564092314c2047744d2504fc95aae2a297a8a0335142c235912928092a3ed9b421080ec6b17634a7a568544c70c749c9784f5730a327a9d84f57b30ac0825e2981212227ae89b91444bc54c979271048154415a03bc21584c0b4a448614ec0562dc4d08a9eb429280a321d3b13b24e47d3d6844f5815245e42f25a5974942b41342ab0a5cd510b9a4ab0a8a0b9a92be80f4815841cc048a789a01cc81106d989a1d561292c6851415a0c8b497d2247310e0a65c90224a081092b09251cc4bcd71455104785b9562882942b16e34a7a90a9a0875cc30a5b52f47c15a97a461734bc4bd9148458c1cc2ac6390e13d2723e1220d624cad4853d11f24e0b7aa24f46b17656821c51a56b0aba2922969e811ac993f1cc0844fc93176a7a3e0912c6418d349c306518a8ada0c2a4a46a6831d5708749d1550421c6155703590e23d9113d2564bd45018eb597f59c8714627a27aab97f47c44d23021c3592e10251a8a97832cc749c9906389e9454ec5bc1841d11aa08615415451f028c2b6145e5452929189ea4ea689f93d0a2941069883514a0ace13f19d3d21c0b916c3696e04d5148a9025189e8f29584bca5a921529e844c874552758565
private lemma k_H3_12 : ClosedState 0 238 (0x302004c000400000100000000000000000, 0x4d31b0491000100000000000000000000) := k 9 16 0x5c84bad62582d892a8a156ab92611d08404e108ef21ca50ab06b2a428618544d4522a5680fa4b9725482a5232ad7103984b9725689794e2ad290358e612e5c8a7265510548991ac29c528f213e2ac13c2ac6b35c44c494a92e429c7354451094a5e02c95a2a5132963582b43d0215944bd4d0392ba5345344a5710f42ba4a09325651d674741510f567454870d2ae203d534684c7a52455510aea525342a448c48d29614b4aa20e64bc17654a26b8a4a09e12e29c0d34ac9287ab38a3a5e4381162d95215a4ca26b081769789e2ca494948418d359c25c53a9643b3a208534b4a52494156c284543d69424aa2952b882e2929522ac176548a715643814e14e3087a104972e55117481012cbb23c18e0b91ae30afa2e92e1ae21c93023d5154c2a69d895897a4abe98f20418e468639169186b83911a499560b91e4278a281746910e9e82ea4a1081725254d27a2e88ea462081ae1a59f0fc5127c2a63180e44908221c28a9d82fa928faa994318c4190211625c9329c5340d23095a01cac24090e1e4a5484276d089eaea35227a1743a9561a10e4ad544685610514baa7aa483d84f8a50e423c558d207e28a4224e0778f69eb42a8817955ca3b422e86d03d97223c9f13d0d0a4227e97aa2558524a88ba1f4a91ac0470dc0cea88762e80ce0491ac33aa22e86d6843902ea423490e2920ea0a22eaa22c24f40162e4638a216c55b3e19c9f09f1565489ebe81e4c706588b31c5c93e0938c60ad212ac54a3a03951424aa6891925157645451741ec32c3d98e2424793e09faa29189289fa460c649a425585584f0822a21722ad45174a95c491
private lemma k_H3_13 : ClosedState 0 238 (0x302004c000400001000000000000000000, 0x4d31b0491000100100000000000000000) := k 8 17 0x12100e8294848f1510ba3e85848f077144316a8840ac23e94624663c242a78fa1dc9f001d1552123e9e851a3a4794a25e1a92b54505689f5bc11f634c4b3a4954548412c4848158429a4556f12b15147c47c47cada46c8a8a12722a40ac2a08024a5623d51282ab840a3e1721f54751412c49481584b7a3a1412e432e3b81181742ab66a88458c256a8a0c708b18c484ab2b56f048492af62ae4bccb205615c404b34c9709732c4fc48c256919069782ea7a5589582bb6205f18c12e959563e94605612e1465588f5240b65690654832d3d0ee4fafa358164ad0504ad1462c80fa518a51dc39514226658d30d32b41f40523b856c771f456ac2519020d605d1f54f0308fa20c5308aab622aa7816862569564981dc9303ea8a4f811d5846b2465198e092ac2518b589614627d232e4c5
private lemma k_H3_14 : ClosedState 0 238 (0x302004c000400000000000000000000000, 0x4d31b0491000101100000000000000000) := k 9 16 0x3082ae2b4d723434a8a0695048f0a304684684a978a31ac1942892655820c5591a08b2dc5b14611e0ee10a5282591ebd846847a8a1b83b818d4121c529465d8978358b1846a76518fa0a31060d90e5388e8948544ad8ee268ad5e424a979450b62f2879ae4990214327645822c490421e42863c8478da408418478ae429460a30942052912904ecab28d4147428c24229e2f883584bc8a6a694a1060920847d0f24f80a1ac22096e08115c23a51d612dc2f9160412dc8328c10a3682dc558fa054acaa3821d652dd6106d504610be8ba07d23ac896e9092e0da0792b5210a24f8205610559025691e3583e89712154c14554ca1a96458ab01e54b25e4b82dc6b24245821cb72a4830159160ca0ba195530a8916295434840f6106a192e978e60a3a8220894842b2650c3463d82096eb38286c28ca2b54b0b2a76c190211d16e408958fa909465384383c83c96e29c9711d025c39252a28084b74747d04b8a74748548408b35c1ae146358a71056522a42a82629720308c63c821c31ca51cccb09720c1440c63e8871671cc8128c2e42e40fa20ca314e2dd45544044c9f14e3285951425027a56d7b16c51a522ce5cc25c25d2f1469588f92356d455044106d01b5292dc53972044d611b497152a28c2097a5650cb714e03e8734eca707d2dca32046b18908e8961f428c7354406b2b47306594e0e6568ca30816d850595ad4a48eac24092606ba3a5c549043a3aa2827c518e61a420cb90a906b14b21c5b0b90e651804b1943490e1283131c410438b60b721cc71854131499
private lemma k_H3_15 : ClosedState 0 238 (0x100202004c000400100000000000000000000, 0x14d31b0491000000000000000000000000) := k 8 16 0x17d22421c9e820879534a083ca6a9d84957d29a0832ec7b8454116278f75dcb69760ab5dc9d8b714a3a82ac812c5691a40c4a8a454495f40345f5890b981aa4a9a44863854c9dad25b52d055112b082e624a92a68f26b84f428a338514d36257d2240a512444afa092033afa24956a0a929384f412d611c42b6b0829aa69a84097d12508f0ad892a2840a4abe81157d5358922513022c439629a84587313b66c4fca1a2a0811d430e4ec1d9b55e4c51432c5350d435c5b571027ebcae2628f75142faa8a2a08114ca282dc638a613e28d074d406b16229a6abeac226a22a2da19b1349fac2116b9a6a29b3a3880d61ec610d2b981548b06b28c8106908b030ade3dae61620d22a8398624086a031c7321c18434916245731254d0298760763687d13b33a5041cd350158dabe90224e35cb7494b9
private lemma k_H3_16 : ClosedState 0 238 (0x2000100202004c000500000000000000000000000, 0x14d31b0491000100000000000000000000) := k 8 14 0x8911e02b8e6266479ae41c9100fae18022181744d46d06308e12a5e28a9f8e64b81ac5f13e0be053b6a2a8e62263590a0638e618c852041e44084fc5713e0989f816c812c45846b0568ae5388e0f20ca4089285f21599062a26a592e0b153c53cad05f41c8f28c1460ad4ec4708f2ad5f0a314f18c0d72ae53abe5581cca712d8f09f21e17912e5887553c0ab63d4f55d35028c8f0fa3a8f7079224a5029a3184b474a7a0e11327cf748c55c0a69d9ee0204650fa8e8ea03292e28c533154f2dc8b012d451ae538368259121121893e0810f26296e06511d694b687a06a2a82d05387e0d72043c96e14e1acad1042b4538ab1841ac478e24585b83695629c8500ae1a96e408ab92f1ac09f1f43c862628a728c0571aca324483
private lemma k_H3_17 : ClosedState 0 238 (0x100202004c000500000000000000000000000, 0x200000014d31b0491000100000000000000000000) := k 9 15 0x294f70a52ac294b70791451745292e11e25c14a208475830848b31c2820a8afa55848cab27d45174910959232ac2044f8a52dc14a3182e93e0e6558b725c29417c5b91613f3dc8391e0f24b853c8b0570c647810c650652c497204a3097025c41224629160811d4a331c23a06b28c5585595ad082ac589ae14169d3b5f48112b23a53d232440f08783282a2949f09f48c27c4b9060358ba05d13b2044b2c45b8a525cd3015518c1586e13c914ccab0a50a527c0822996e0899624b89790f27c528f609f25c5b90617729408318c48c475ec17c4f83e0ac910b70254ec919160a60a69d92e55ade1d8a093512f0894cc91aee08316b4a46d0570971074d45b94e08b20c6b18a408204389ee52820eb5ae229a94912a281022b4529a635c9718e16227eb09468983dcabac217f5e44a45e53508126a6280a74a58f2058b5855b05347931e40a4a4ad3b12314d0b391628cf72ae9582c2aba5616141d4b52422caba268ea5a29e16153d3b13b52c2da2a2a7a760a51c5456a4256a2b7205ac612a25852b27642a920448c22e828c44902b0841da102ac39684256d0889185a90124a7185b95144ac4ac44b521ee025c6b1ee30a8a95b72aa89da2abe88784fc97872b082264943958465062a8a8384bc93ac20a331435b420a2b022e804b906ceaa21aac22a2929021a5a90651772766b91d5a53502254f5545449aaea49425e18e9a89a897aaaba8ba26a0c69da4a1160d6518e2d484fc62ac21945149fa0edcae22a21164ad550beaaa428d484b83a94604d47528c555fc5552f53d9d029c6d0a71548108b0a725c61025acfa7652c8991603a8aa4087928c210a50830e414852862084850299160d6518a51c5614a47d
private lemma k_H3_18 : ClosedState 0 238 (0x100202004c000400000000000000000000000, 0x14d31b0491100100000000000000000000) := k 7 11 0x17123c0d22a84f8bb23c62a5222454c0698f2c08aa9485345ad614b407e2ac5391217615429c54c94ae2108f249a3a49c8709f08f2ac5bc224ab03b8a71e41b35843f2249325c25c0d9a52328f221e399266985580f71b45f0ee23d1d24cbb35c2ac28c8f08131425c1cc9305246923c2fa53577276449566b84781020ba47ae21128eaf23ca2649c91
private lemma k_H3_19 : ClosedState 0 238 (0x202004c000400000000000000000000000, 0x10014d31b0491000000000000000000000000) := k 9 17 0xf70c08d26b848d4509a94b3dc998fa10f6040bbace574ef25eeb8388615f491a8a6b95222654421451829c5188f2055f1514bd330a303687321c8918a12322c0ad1944728cf702922ea76b88194a30358b64b96e978538358a92b51f5142564cd6303094e3154543cb908512b2e22565842510a2c252ad20418d32dc99087294266c6ac204187b25c439320ca06b25c7d027214b75446102143bca359c0d6519ee5b8e20b5a9e28a92ad2286b284ed330ce93b4cc93b1a4b5610268b08d651829c264650c64b892896ac20aea79461e819422620b62b0895a4a42892805e5389922c4bb2230aa231212d3dc16e38882b4892aa2a09020496c467c2e46b8d62ecb714a1ee1af6754f0a290e3dd410c69514cd611840964f83596e0d724c5291e0961ee096899ae32808763424ecfb3ab0941104491c4033a665054f256b08286358c5264256bf8a894550d9d01ac53b1a342a8a66226969275842a6bd8a88a09ee43d8f49441096a8209d9ee518c68d08fa99ac20999eeb091f5a5ad0a594f04697624c5b14f28651ac23c9025485385394609714e5c8539ae3187b88fa5a4ac0f72e4a3176318958f6b585384b8398d313e29c7b0439525dad625843c4f44cd9d25ad9816cf721ec79ae28229687807632aa69690e499628e850d8123a08b25ac089aa2621e5051d21c1265d83684ac7b43c9735c2825a42c46d27c5381783e8e229e5692b28c1324387b1466384487d2140da7b8898a882b8408b16745353c9594614f27e5190614655a86153226438850f634c02553d5114f56ca35ac20c6981f54f0a308e91328d8f0a8b22bea8613f16230a822fa9990213353c93893a7e9a803c81ec18eaa78871433dcb758435c2669d91320422c519ee43d252e515
private lemma k_H3_20 : ClosedState 0 238 (0x202010c000402000000010000000000000, 0x4d20f0490000000000000000000000000) := k 9 15 0x1434846105e494a8a90902099a4601825699921304b71f44a40e695a4212b3dc16a2825d8ad58c5bc5092f16e95a521161cc25c17c5716e95a42a2825d3f051cd914ea28cf93f4ccf105aa9a15a9aa42495310a993113d585750a09ee1497144f5754854508b0a65941311f54f4a4f1474a50a08ea13d614ad0198470f758c49448db729c4390a25c37042a761760a5644beac612eb9a5604530430a4a11e0ce184bb1252152302844a92518420c552ec14e1848930414a51c63002aca1c90a128474610a71760f407322c4283a246b684a2561caca1422953d1254508112319c29c514951842fa19b534515412ec1d42554547461053a3a2a91627a0874ad7d0a51028e90a1231d4174918b7514929820448f754c97a56024aaea1a3a4ba4213148c2ed210a094a0ef2a6be94747c9084289514a10645a46a2810640a824c4204205412628f84eca69412952157414c4ac8301d22525365090409b23c4484484610833648b131083095a5256a8a0f71e2a281d4f74851d214b9
private lemma k_H3_21 : ClosedState 0 238 (0x202010c000600000000010000000000000, 0x4d20f0490002000000000000000000000) := k 8 14 0x2a8a102b48f12c77023c39095514f712549c9f01e42891623c4494e07948422c479e24f81dc8b1060761dc4793e2e609f48477255131f40fa1cc4091604b1cc8911e05122c07511e3986216e474a29e24a808b3dd451944790a11e4493e14503c158a08aa02b0aa478159162581593e091b06418812dca10411452541062b91e284ad4240f24a889021444a523c46708510210a254570c63994e14e0f262807d770ac2844a83c83d31405375c5f0ce158ae02f895124a718c14e7896e4581e4a28e601d84a3c87d0d923a3a9e203c8fa2843b04d29c8b0338ae1cc851124f8298950351162248103c8be3281283c9020ec1dc2f92a06317c2e86722c07119c2fa52428ae0b61e42042123b9e250878916224b720ca50198830ec484042a295a2c4950f71353c450d210810ae9210ed9d42466c2047d49ca7022d7d17416c08b514651093c43b48c2428e894a4e31825412a988d948c390851747327c87
private lemma k_H3_22 : ClosedState 0 238 (0x202010c000400000000010000000000000, 0x4d20f0490202000000000000000000000) := k 9 16 0xa54f4730a518c04c88205b54d230cc1dec28e64283992e8e8428608b518d470399721f40315148e94a2e4f104b06e84878811ca51721883b0b194a13147c9281b8730ed0910903328ea2884aba9f89604caa6788f64282b42b42092e2241b4a1424c105d12916324a485450974c4a52d48301cd09048d7d282848da258304851ee42451428a8f82344b10eaba120961f4f754c07703a1344b29443857ca1a462046311a908a283c88714b18c46a429aa3a0960ee3147308918d0f22c4a41e2484a51d416a2c642a522264ac21c5296a27a42a420f83bd431e21b40ea9884843113d3c57d093a428e8538755048542410449c16c3929c1ac971210928ad0ba528874c4849b20a52269496a3c823c11ca58b186e16c850e62864ba126082e44a8ea1ac1041753c43994a3a81e8d62c4970f10849e21286284729c20c751124281345d097106529132d410605650889424c11ec424898938908d92e424e5384ac733dd090f121252429a4f4750ad8e2a2a421211ad3f09c07d1124c5450fc2e4d912c424898ba91820c8d0fa2e607e1f46311a3c809c8e90e23a484b93c46ca6a0109b2268418ea2241091440b91e0173c43c94e23a25c5318c0d94a4f1314a522c9f027d131ac3a8438a52d4031124448811f4c1040a120a512a7888491d25627c6b1124b8195270751125287d2d4830328773145388704194e1ad310a290f54d1d01e43e8ea5c84742528ea263e88725c2523a827c298ea3c94a00f252b069390653a4204d29448c1eea290f54cae9e28484b9093048b2dc1121d4850286b0819abe0661ee39aa60e6a4a3a51c850872d4a700ad092841d4a510929c970f1084a7e51c6b11221214a424890ea29c85032912284c127ccb
private lemma k_H3_23 : ClosedState 0 238 (0x202010c000402000000200000000000000, 0x4d20f0490000000000010000000000000) := k 8 15 0x40a8a7884a87b90222521145025c1325660a6628a0671c5333c41d4134971493dc2ec5389755d211f44440811d52127e9585fd212b410a9f8f70810e27882d4670be0852ec254d920417c891429080ca0ba424cd2551403194e789021c5310339ee08e03ea9e338e22252104d05a4aba424cc7514e409e28e94a1410888a6a692a2342140c414d4d28a4a88316410a3c5650534a297628c9514515461121025d8d0f54d053494750bb1066c90208e8925380822494e5d8204490ad36497048c31164852241263384992e0921751d42aa425388e88e94e3022faae60824c2242b11a458078a08aa5d8a32850908490e27e07111c870124752b4a70be4581647d015c4927c8d05920497022d212124fc87214b9
private lemma k_H3_24 : ClosedState 0 238 (0x202010c000400080000200000000000000, 0x4d20f0490002000000010000000000000) := k 9 17 0x1211c416a388791f40770e47929c4241c4770a11f41232ce4fd2116f474f714ea983b88491d3dc539e24a827e1ca1244c8f03c8939ee1d83881c49511e1d8ce43811d515650ec12154c485431211535954548c52ade13b262908888a2a46848124b90f25289093144d3f0f704fc9da42788159352e57f1352c60511346318a5382b42b0e247867cb38563143b49c28402e1e204e4c52161c8714c47a9e0491421e4a514f25688a1e45890842a1206092e3a84b8d6121246848b929d3f01648514a02daa6b792f25d093bc2ce84963095972515430b94bd0f0358c56740a2909094fc0dc1e29a84612921236a7eb181b738ebe94d4845fd4956c03ca627891d4d5630438d69fa469390614a09511e19c3e87602f043ace20876158a89de3a832804954d092429591325c4298a08b49c8796203a07d5844129c7b0898b91f43dd4304a4f11b2b194309c07d1c52124a0a84945107b9b210621c750ca5c83b815c7520c790bb18a3894a02c8ea41823c6b09c3b88496314104289961d455bc1d406a908d69f9ee29e43a4610f03c52b21eb1a9e4fc9710e8894628a2de0174771f4538f2285210428e2a294a0f71444b82555311e3c82085130450a121091e212f4a49090959c970276a1a421d8116b8a762421ad435bcf744c93
private lemma k_H3_25 : ClosedState 0 238 (0x202010c000400200000200000000000000, 0x4d20f0490002080000010000000000000) := k 9 18 0x1e40e2bba9e9083c9e203a8ca2f85dcef25c29e0aa999762b47744c2043bc47d5d3c412148d771670fd454240ca2f89702faee3b94a0498ee1f4810f70909093dc77ace43c10a3b88f49cf10214a1b0e52893a269484288f2e43dc59c7b94a2e411e5684cd674751302c82d4fca7a4608d6c40ee9594f1f56369c2544b89309391e0812942b4b925c2b4a763c0f03bd1d3dc2341388e81c48512a5d9ee2f83c81543ca660b490a5d8c558ca503282c8a2b1a120b12b5131dc0499e23ca1211e5c94e09fb0a1281385f50c975dc4d40f11e4588ea2ecf71230ad44c3e8ee04fd9b59d131724b87e3182c807a11c273bc2f012ac284a138474590295271de788ea7b8be01eac22094e3d85d8254a54ac08329420cb94ad570b914a9384d48495a08e8254a5172eba86a7a5618c97049aae5ac1062889303c88514449b265283c45109db3aae890a6a14514453c0acad106ae8515214d5b70814fd131dc2b42041dc5689f976c9a12538ae13b47c1294849aa9e0ee9da260bd8eeab95b48c2b4474cb05512124a13aae43c4245dcf70a2a3a879de0295612042b4b94842e5294fc0b615cbb1571d427658d4f0b188e87e0c561c1753d5714c1022c4ad11d2b50c87
private lemma k_H3_26 : ClosedState 0 238 (0x202010c000400000000200000000000000, 0x4d20f0490002280000010000000000000) := k 9 19 0xee8794a5a8c10224a52265a8c123c1211e4a50158a543ca125c15403aa462aa2621c4b07d13344c1645880591543b21c5b0a256926021d55474f102b8ee1e24389383cae2205092b40aa08643a265a92a0570628ae3b8f20ee0be319120e215c0715148eace3383c8339120f11e4711dc93090838a8a1180b02a95a2243880950aa1e8792052705b0421c5210950490f2569e2b3832c7112a24244a3e1d8c283c84a8e23c54311c1e44482e8789b22d59b05905d1e45a9263b90e0be3c419c810b202faa63c87121412b2862f8f24580d45b0ad4ac2b4388761b24a40cab18663390e4194a01c42043eb66949e2a2803f0e29081f96a498831dc0a23b8bb8369ee4991e89823c0f043c770ce9792310f15c258aa849425d892892b0a0813c424e9a840a424580821e89d8f2408992151d121121524988788851dc10f12d4323e448fa23a2924c47717312f28649a7a0fa0512043d11d24a2424753b1235049f91209192aa68a0a3a568908ad08e92660a7aa988e82253d5d45d48e88ea7a428c558465c102428c55f41414744191607b58c8517710e27e2597691a8a8483c8990239291e44c83a1062ec0f40f4bb21400ba1e4741d0b2c38951e412a2e9420cb214991dc2540ae18c470764580c45720c21c11c0471069091d50c570ce4584590a408992b40ef2a684892017d530ae848924589081444b0f61290a28a5a91252810e4287b22c4b84b89482a8f11434255302043088e20c4b48455d3522cad2e4a7
private lemma k_H3_27 : ClosedState 0 238 (0x4000000000202010c000400000004000000000000000, 0x4d20f0490000000000210000000000000) := k 9 15 0x20d450c19061452ec4f8514bb13ed185aac651a522fa9282841c40ac1248105ac4328c338e2d49e2948188631062863384a48b43c08153494a567ba420a328a0f758c9f11116d16d0b544581352c3a1e9487ba4a0a7b52c3854c2191203c8a6a9b5295a429d84180f89727c09a13ec390e2425b976045a523c9260571e4a74c41352a4810a3514040976a292f6344c4594a492a4e5289084082ec813642c2909125280948f068569484c09125452506c8a64a89088908914428e19d3b262112558f16842b6a29256244943640be28c5312411226952528352057d0950f10c12246ca8a08f0ab1941291231525262b885c40438ca2097620d3104c56353d4947c156988304ab102a2a5602a43514aa99020a98a6248a32ad2559423c52441a7e4ac9780a323d0f47c959315d42764781462989255a4a88a120d60432c2329461e22544a41ad3124eb180ca3c59725d7127c1129281dc5312a212a2890852a22b0902135484152b9a4a095146bba224784252f2661465f5313c409f2a6c4b765fc25ec697167451497b0a24e266908c1585292ed13
private lemma k_H3_28 : ClosedState 0 238 (0x40000202010c000400000004000000000000000, 0x400000000004d20f0490000000000210000000000000) := k 7 13 0x12716129624a998a2a4eb4a3a11f29e5c851817c4f8ab1ac539722953102665d94629c610a59332ec4ac286b18865188b2c51d0a3041c49514a54a4f104987553c06d0c43291625c314a92e41291e43146d22c0d6a8952bf81612ce518a90840f2a793f5c4bfa260249313c43cb36529760a7025aea5a553184584c54752105da520a10f2949652940f2948514bb1064784944cb5
private lemma k_H3_29 : ClosedState 0 238 (0x40202010c000400000004000000000000000, 0x400004000004d20f0490000000000210000000000000) := k 9 16 0xc21434247891648c3053302a883ae650d3b266a285a5650b4a12a2a4a0224a70f72ad45304226176a7943514f14a42d2608f14c410a22c1244290e528788458c6548514f1012a8a8482c8514a786e338305472ae2fa66558424590711620c5184588b22384950924e418184590ea0753c46307884e51487109266558be0f61ee4392e0b2132318a293121c7728c08d4ccab02cab0a66a29312a40608c255852902a2a125b8a290927d2b04a9821452a453cc143c21412ea29827b80a72956113406533a29840a8ab08c205118412a309020a6479821574ad1142549012a9a5244a854827c532e430234ab68f29498a09192b584b895225c252498a78a6bae5b855c3f0c6ac2a192748c8b0a303387e95889a524ecf702058d584a68a789196b584a4a564ed0908f09a15629d2930545065023a864ec4cd4d2623a82a824649d735141463892a308172b0a860b953d311d58d342baa42058d331eeb495205d94aa681c529514989e205c511524a2a561562153b424ef
private lemma k_H3_30 : ClosedState 0 238 (0x400202010c000400000004000000000000000, 0x400004004004d20f0490000000000210000000000000) := k 7 12 0x11620d7d1212661814840d9225215f494a8a21e4845158b1215cd3124e528be827c895c41734c5530519b2182a6844ae2a291e2a22462e62985248d12e959822e2544a6965224514a12ac0d9195452050903dc8b27c27c2dc02f28e3590627d496146500f629a124b805e418d65484388305322c9f05f0c5a122984f8c58591854528c2ca545090570d6a29569597216351441827c8757cab84c4bb08111e848f73bc5fc28a408a29335ccbb48513
private lemma k_H3_31 : ClosedState 0 238 (0x202010c000400000004000000000000000, 0x400004044004d20f0490000000000210000000000000) := k 9 15 0x3899162410e0a83916a0898e2438b918424ec4aa2c68289b20b9184314549e20614c44c5d114443c6144c5531472769fa3e0a154462a56c4828d3112b2625290204c835952129e204ac7b20c164bb28c4f9b204095227c6522429c10625d751165498ab881531dec4a624bc9da3e0bb50c53c8fa7e08117329ebb8f72ec41a92918264309460a24f819c184bb2a4608892ac16e2ac830370924f9720a12ec41825ca3156328b094a40a5626216118a5d8834fc4c55344d654242a2108899310770a5a626a4655cc2950763407121c4bc93b1ab988943c0a52ed53112109625514ac1462ac830d918a0723293e43c4c42dc55a56152364bb13e848af8919312ed135c5210538409465d829e959634fc146959ee071112428d96244ac27eb686cb0ab1a0e4bc0852ec498e20925088163428c2146ca622c94a0ab14ea8809d93eb6ae23688548410627ca3364b9005f6f54f634bb05d9e2a9835ec497690a2694821c2494254420c4f8518a52ecd918209f4fc25ea4840a8a5285d82ed4554d13022d452e42ea3c88129489a62788978a31311292ed230b50988213c479097284030ec6b22a29e22490252806e1c8795c40c24b83c93e11614c0d6a29061d4a31569585b8a30b707528d2b2e6879720458f2bf898828545204bb44d2104587916a9d84a4919e24851308b13f26651813e9591612b5d4a33c43c9728885d4ef11f24621e0bb4bc9da3e77844ca7a4614f5c51f4fd451752e202105b87725452b1a5c5450a7a6249d752ec172ba8102309514c456ccea76a2a1e9080a2b28146068921e5a529411e19c810069022992aa480cd91e87a3e0773bd315d5114254d
private lemma k_H3_32 : ClosedState 0 238 (0x202010c000400000080008000000000000, 0x4d20f0490000000004210000000000000) := k 8 15 0x21ea1a424fc26a9484a4889b2b18b9847ac20114b52ac71102be94d48487a621763642d46c82b85096a09f104d94fc10255847c812ec4f9e243d290bb1b2156142b685588b2dd4305da8660c830bb19649a4213e010a8624d7d282908f74954509184211134a528444a5534810a52ba4f420d7d2ac27c52802a8ca4194a2b4bb196408154428c206b184254d9204548a12ac054af6409762148f51443c3688786d4f42ec4f89797547c50c13e358bb4fc95a4643d45111534f14243c4256b0ad202ec559029594942417627d2b1434d4f15140a2a7a4ad5f48c29e78853c83ae6a28bb826248c012955f605430bbae650d3b48403d8764b88b2dd0f47410208cbb023c8128a28a23d292ec2ec26889022d4f0ec658464f82b48b2dd230a28204d916a23d292ec1250dab39230ecb720d27
private lemma k_H3_33 : ClosedState 0 238 (0x202010c000400002080000000000000000, 0x4d20f0490000000004218000000000000) := k 8 14 0x1295741c43ca4221e9d87b88b51412548ca3a8a1528789e81542d86d54c9aa8a43cf10ab9161e40da54810aa9a7a504f70539022a48b0750a75c47948c22422c428ea0a75d44b4ec1020f25d8a353d0f4851d097a221568f85354549413d5851d0b2041214bb0c2a4641a922462040aa254810a519545091856a5ebd9569082d88b1452a43c4a5048d7b2a43c48b29c48c1d4a088b204b70530929b23a820455194ab196a984b816ca929c5587b94677a121551d40650c6db8a61dcad041a42424106315550a9116569e200049714690a3a3296e0c4aa6a8829ea2a52494f70c6a8a0f2aea1201d94f2eea9b6e11f54c11e9a832a82a7af61162869283dc65106a0aae909760848ca1e4bb0294f71951d32d13
private lemma k_H3_34 : ClosedState 0 238 (0x202010c000401000080000000000000000, 0x4d20f0490000002004218000000000000) := k 8 14 0x938559ee17627c26a5d90213f51423c44afa0832043ca6a52814aaaa6a0a74fd451351315148f49c5041157114514522609a1854f5041b428cc55c555020862ae25549f15a9a895a4a5ca4217212b28cf706743d5852705c4792e40a73148106b2ac47ac20a722c48c8993b3dc2ad7554d21016c8b49c30e45a42a2a3a10a47407a5daa601461588920c5b1dc0ee538aa215450a4a422a6a084f827c6d31453a8a0b714695a4a5c8528518bb2045091e0154830dc6b2ad0905ca6a4f40f21c838879135b3093913554aeafe14e3d85189f0b71563581021e477294bb0be81dc834d52729d3103698a0f60b62ac8504d2044ca8a282020b528faca9ea12023483154b713e02694a104830452b4bb0a2813a7a2a88529c29cb1474f1
private lemma k_H3_35 : ClosedState 0 238 (0x202010c000400000080000000000000000, 0x4d20f0490001002004218000000000000) := k 9 19 0x2944c48e92551c9397607887a194b713e24e1e242549093a9e02faf619aae909760790da0ccbb16a65a4612e06515412c2f94a0aa09617ca511ebd82547710cbb44c25c0f2255672ec4f83645d8a71e429c6d48c3644c48e9e24256320c514364f721e03186558c2044ca26a2827d1305dd23226528b9514f706c853a0e585230f14d42d489aba938a48b943d290b91561452e41ac993c41d425c892040ac4b942848256ae94d0979e22ad3d4244ec0a14ad534250f44418a4083d83595621e4b82d8792ec43c8b3c424e2d83192321414a43d3d0ab4ac9709f24645a128eb0a05694611632c810752ad212520791029084842ba9a87a6205d8a33c4429020f10aa408ca0b51544a4851c54510f051a8a05694626a4f9b29fa5215a17c5385382385f2944fd3515c06114c9714a0d909a0472b4508a617c5728c5149894e06329e4c4790268271046d27c8b010ca308122cd90928ea4295601f28c28c28c4b8f2989069088782948b03194a0be20c1f28c214459560724c4a7484f12e429ea2854d452627881b2518ea1465681061953f28c2b4952ec4fc7b93e908194f7495130184830d60ca2c24c4810652643d0318308ca408458d6c6a8a0ab4ad3d055aa69283282a85d85d8a70f428c5518c2ec612041021e8c4aea3a8484a50bb54c29422d532e428cf11e42424b8d6a6843c57531242a6827c971461460da45a461131b4b75142e425c518da92ae22420a14ac90aba04495695a7aa0a120b0829c8b4a5453c42c2958495530458a348d4955c2641544ac9dac24084c8bc90278a8a84864c14e51856916c3abe43c03aa5651b0e2c22c230e5c83095691916425570b9102053a464a4811232e599053d232f2408894254504b82086122cb907503ab0e788f20652ec895d52147543
private lemma k_H3_36 : ClosedState 0 238 (0x202010c000400480000000000000000000, 0x4d20f0490000000084210000000000000) := k 8 13 0x49800c5b1164187b0e25481ec85116056a4242912041a8a38844d5d11355461d351e420cb5042879164d915c020d5d6945aa423c8ca9485180ca849522d80f83a8774240e2519ee428448a122c22c5b49319c8f0909293dc338428328ea3640a23b89a9551d4444d92540ae4a88503911d1d48303a9064595a24e538f204997622c790bb1c416a2ed4d1d4a109303c92641857450521194c52a4f10750a30570938ea6c8a91e48300782b03d144248ea0ae09c1062d86556c7922c0bc4187925cb9
private lemma k_H3_37 : ClosedState 0 238 (0x202010c000400600000000000000000000, 0x4d20f0490000080084210000000000000) := k 8 16 0xae0ea628ad1944a8b38298635dc18c41ac61b803e318a60a615ad384e27e2ba260f11e43a811603d22c4bb0e2b8f21ec18c752e407249c1953f1162b83295641818c851323880754ac04a288c604a3d8f2264f11564a8be07117c2e44a92e08486e2185f07107110c3c9760713c4c507916a0751543c9763152b20c1940788f2628ca03d2e44a84851320c7515c8b2dc0d90944104944108312a2884855f02cb0e2a926a28ca1260a20712ec3a96e1ec8305742503d025144570ca3c871254121144572b4f1044cbb20c0aa2b802b836899764196e289023b81ee558ea1214742425c81dc511c475063018c85144590145551d4813645702b4d91641547124c8f
private lemma k_H3_38 : ClosedState 0 238 (0x202010c000400400000000000000000000, 0x4d20f0490000280084210000000000000) := k 9 18 0x3b8ce548ca121062498990258793143a90216a1e52925c28a3882b902121514ad96a09618c514932a42042b92e4782a88b03d031851c630a62190a23a458ea018c431d4852b53b008154c53106428ea194370b5002c90ab6b46998c622c23c3a87124c2547b4ec1211d43d828881164851521b8ce0f61023a8164569b224c3725c1ec418364672a408f19c3a9024b8be558050a523d8ce4489902c98a1423a83c47901e441154810329e2629062ac970490f21dc0412046720ca907b0328862380aa3290202ba86908f2424c50204672a43c91208912a2484085caa605e1042e4408a603287a408b7a522384192e908f20821062382984c52126a238971e4409e23a9165b81e2298f20ca0568ea194531e45702b809112328254628a608961c630963c8be05f204428ce11652c99837085045a4e408f118c55814c1b8ca204044cf1254508a63c83c90a2b84582c88b142339562f81e4339020be24e339420288ca339120aa0f22b86722cb720c0a631865a9e0a625819c2d9061c4428be4982122d81d8f25088502305b2044488518c0aa1e4389e20f24082d80c515c253c4792544496e16e1211e23c8ae4583881521c46702ca52424555146506709605312c1baee08b1543ca26789263b97608224e4182d84088e9211e467254448204630811542522e5211e40821247505b1e45142422595a409e24581e42a8248794740c640a8a7882b41ec7718c49a124b8204411260999022252924a338770330b188e2ca1c90607249a1205f2045c89d8338775f48e87211d2101c8474c407aa982b9de8e83ba8a7890a24e0ce44824e4ec57574792d4a7
private lemma k_H3_39 : ClosedState 0 238 (0x202010c000400000000000000000000000, 0x4d20f0490000400084210000000000000) := k 9 17 0x2584a3d91a0b21ac1e22e884a56102629064b80ca0ca6286b15c790652040550ae2aa0434ed5326a238ea1211546b2b48d0228c20d678932083102359524581e49713210900349c750d60d6314a909f9131ac6292e4182dc6b07614f2dc1c450aa60ad2dc7ba260a92dc0f14c2222383886b14c63015c238d69390603b16c11c630a90ca0e22846d0ad1d45303aa4e4183201511c49c9a91141c06b5fd272dc226919ee1182b84c98a0da588964593e07116e358610751ee0e20531024ed211d4b707103aa762a91e17c8b03a83204cd6f0ec750dc8502c9022660ad164d9214972ac0ca1041ec10f3c45315c0ae3a8d61c479152458938651274ac830419e24c807918d2321e1e83087507b1e41eca920c01e4c50d68e87a1d463061c270947b21402f1446108b106788852645f06d0712a40060b749c4109385e118d610f2dc751e41e41c45303aa4e4183dc6b0ad1d41431e21457f1ac238f21b23888200bc6b1e4b72221191608b106789324f82d8102c18ca2384080ca358f2ba81aca7a424246d088a424d44453f10418a3c8850642aa26018c6b18adc8f22143702dc571e4428be4b83c42126ca7e4847502b9071d441c712ac05a1e81695a0191247518c1d43882b43c8ea0c82d27c8f28c0f6258a5893ac651c8313e09191625c3b12703c98a8e952aa80c6848138f28e92950c12149d3528aad82a53501e44d13524e358460b18ea258669181ac8d06306d02503f1b57712c4852722c1549710a4181271048b12e3194613b22c4b9565689388e8524a1a3a54a424444852941ca7
private lemma k_H3_40 : ClosedState 0 238 (0x202100c000400000002010000000000000, 0x4d21f0490000000000000000000000000) := k 9 17 0x91044d1512147491182588a105a8ee03c891294750a12c4359a64b88782546310695835a3e4341e45081088fa3a25e9892e10212b11c2f8f2428b529421412a4289708343c790ab89eaa6959ee06e25c6b424264474970c522c314a92e427a48c2a43d0b28e8515234248729c67c1ee458821740ba20ca90849524281dd0921a4884a0b94549485ca3a0870faa78488278fa93853d29152898b90944741f4488734540942453516a9092d0bc0968923990e0d96200361d84b614651546281e412a018a50940875844104417a461184383c88716c1b9060b18a3a4e918063194e0244490ee05558c5d48c230c60439522481a83d05d154910550ca3c83e0491741392e0c6278d605c8e64387d13525e2c20e69aa4e41c1162d48711e2154d08550421d3d48c14c69a8e07d4d41726c929212918060b6032916214490a6208092b2842214790350975a48492a528ea4f89391d0fa0b1a567ba1210a5c8184d900fa464cc6b1622e822d7f29a24e4c4910f7424810831291340661f4509ee1691b248897254750338fa17c61095902284a7294ab04294e08b254b28428250f2948ea31403758c8309747412a408a106b2a54503b9a60c12144b906b480f2418ea87a1207514227c8307122c04a4f92e5c83b83a8a7a1249d4702a45ca465389712a8e90f21cb701c47d48c398528b9029db52e4948ea13e0954ac8794a21cd90d69081ad2706312a2650906b0ce48a7a09123c5b82623a8c554c530a504f8f221d6309f4cc6352cc7
private lemma k_H3_41 : ClosedState 0 238 (0x202100c000400000020010000000000000, 0x4d21f0490000000002000000000000000) := k 9 17 0xf45d51417412f22a2a8ba8491315c11a23c872a41748e89e887424ab019a8a2269892d11605d48410f53cb703d2aca14a4a50a4850a122e92a04b10e5082644b2a402c60fa86689222a48713d0908721b91e5580e64b811c97116cf8b517412721c5c9421c82a83c83e0ae398964f81944109f344113076ab86e29217c5b42412e7790e5b810e5584892e9f89f32c6b0a5044c411651e4a50b721d2904f821e2d93e23a5283a428062534110824f8528426881e96100d45b5842128409f16c6b305090a10410f24f8ab2e47510f0912ec0a51222f8672ec4a48496e508a902986b2a44288b27cc50b909080faa692d21527121474a50205851943b821ea492953496a5e1772dd3d42414b22c42a4e0ca989723c84bc06e50d474f5090a5921194b91ac20400fc771545c86a9a8c52a405549c3f2d48729c25419c0be1545d0770ce4589115ca503c87212125c05d1e54d25a9394529452c0ea1ad9f484b927c082b18b90a508701aa6252aea4a808b17d2b295212acd9
private lemma k_H3_42 : ClosedState 0 238 (0x282100c000400000200010000000000000, 0x4d21f0490000000022000000000000000) := k 5 9 0x14c9f04113ea293b05d84acbb1044acf712aa293b2940528c6b193e4ad27
private lemma k_H3_43 : ClosedState 0 238 (0x2000000202100c000400000200010000000000000, 0xcd21f0490000000022000000000000000) := k 7 13 0x14c2e4573141d417cc503b02b14c4a4c50ea2b94a2642122fe898ae0be0711ee258871341795206317c1851e4408be19c57294589760754c48480fa4090e25d4f05311eaf82445ca2a425472ac0ea5c81343f10e388528992541a24a8548e22986b2dc51404d0d69583a194550a3a120965c83c8b929463023a5dabea28c748ca7
private lemma k_H3_44 : ClosedState 0 238 (0x40000000202100c000400000200010000000000000, 0x20000000cd21f0490000000022000000000000000) := k 7 13 0x539020ae528be1560f221ca711e1ad630b10364a51229081e4a54a41dc3ea3a0ab3dd2d54c530a7a4214f4850f1672be95804e2056721c9eac60a51442567ba5aa98e610956ca481d48e89f2e494949484474b101d90e9ea461220ca19ca50410fa1422988f27c14f4ac9fa424b8b734c0fa4a45311e0c758cb8b0a09f16e7b83e88757d1d0c700ec7d11e4f8a14a4bb09924513
private lemma k_H3_45 : ClosedState 0 238 (0x202100c000400000200010000000000000, 0x420000000cd21f0490000000022000000000000000) := k 9 18 0x12c3393e1762ac3309f34c21c478438849133dc9f0f72ec1723881d4a5254b7121226638a60a531404b28454a1204b10eae850a2a899760a6558be01185b88714d230e64f84f98e35812d2b04604fc854ac551cca7189052a7e435311470ce31c2128f91543d4913110949c8aad20c634c49c848b9153115226b1853aba5944b0a909f14e108a789514e3a84e12a23c5d48c262398172a29491cd2d0688e61d55d2941d425a614b92124f8bb2dd410588962ca5b42442a521262424030a7a4213a460ea14c0b617a4603d2e4688a721c0eea9a125b80fa0d5a11840d4752951d0b4a62131455411094f45ec608d113d4840c2365450854f53104aa624f51504f8a74c50d0841849e895aba0529b2a293d4c44f51512726286b5201989629435095174915f40ea1ac9f15623a15b2e42e4d94843525480764a94a2e4d94c427c09634c6351c18c1a631a4ea588eaa6b4824e488b94545cd0d25aa486a08f12a8e91514f0b147496a824c4991270358c549c8706ca621b29094a2ea6a10e0964889582552b48c31d2d42427c21cb744c0ab53c264d10d4b95c5750a71761273dcab0750b90fa8e98527c24e4387d0a70b194e28487035a4e3dc9f48c0ca43824653ac63185484f8bb5a4d351c27014c9f176488b902f0285771dcbb10929c2269f92731d2309f13d1e4474b151c4b0a70a91a23148701954f2268e80b69184614c9f2e4b71271762dc2128e81cc3b2ecf705052b10951c44c84a3a7b82e12d23a7b92110413e3dd350614747929561
private lemma k_H3_46 : ClosedState 0 238 (0x202100c000400000000010000000000000, 0x4d21f0490000000222000000000000000) := k 9 15 0x12a1d8ce2125c43291e01f84e938910ba12a10a628b10ec3dc8f1cc2442e8f7043a562568ea8e298244870916bc21c1f40b51c23c3a8c52943144b18c08114227d2109f19cf70772c43dc2c49511e318284570b92c45309582c90e12ca11522c46b25c21c29825d1d1acb700e49128423a4884884b0ae5083e8488d65491e1131d4424f706b0ea5a8a925c12c2850922608724458c244231e414c971ac2444396214d08751c390874a4848ea4f84280ee194630468e8fa21e13e91a1253996149254255090318730ee84808c34c5303b0a6a78ce0750f2529131cc0e2528c64a80925292a0a53dc838ee01643d016508790a21d8e64893e15211d2265a92a2340238ea9187601b1dc73013f6d42364c0775349f8463aa460631f438a8e1c81d8731749f21c2122442445312c44c11a244c71cc1094554734c9f02b913244066c789f0772624b457424a10950ef474b123c0ce1984a8c61292045490e0ee10e1984384688751c2548118c4bc9584aa4639a120570c60d495294a72ec0ce2ec810b4a5601c8464fa4612a047b42948a92051d21c29a338a92c25241a2b18b19474d44cc6cafa8a84cd2b4845a4c882a53d25ebe94105d495364a48aa08f13c21d35095364674c45a51d244115174910918a612314d5b0a49221523e8a112329d2b0630e6a79ee01d4bb4a54306d09f28eb2a4697818c8f17d17414cb74f50908101c44719c538e60399222049514e4b81d4910ba08385e319ee4794a0b20b200659423d472563a90a09f364a92e4ab
private lemma k_H3_47 : ClosedState 0 238 (0x202100c000400000004200000000000000, 0x4d21f0490000000000010000000000000) := k 9 18 0x13e0d6146254a713ea889580592a14e06251aa22c56926448458809d43098a563456b115684810688ca1dc934a41324f8499422560f22649f156ba89396314324c14363d6318c2143bc0a22c8289763189f1e41dcd15d4a3030440a8a959270514bb50d2909f53428c5ac9493b4ad1d3dc2224a8c51230815f464d295142465d90f5342ed2d4bd0914d008e2cb0a3b8478a30c527c13e3b976a784f877345290bb08328c1243c8989a22649f42412618ca31626ca261462ac4f825ca31621161564b8c2053916215870539162142c571044214ab5fc0e405b0fc26aea5180d62e92e97a6295887851828c69a621ec9710a2352b02c29c28c28c63a564747b0a323a3185188b1350133149727c650258026cb93e6284f9b24b85198e09f25c42822c9f48cf714c11e22c26aada4e4f8ab344b905103aaaa5c85d8538494ac365552ba908314538a1102a2a121312e50d02589958429224813ec6a76514d9012ec89496e4392e5210909131745180c390a9092f0e4d91e5310102c69763087542486a9a10969462844da516ac686c8ea0a71240e4790712145aaaa1495ac29eaf9630338652ec95a864bc0bace8d95ad8d04ac5d1eeb5b52a2868a5a01a0f220401122ca1102c48921c55d4a413e34c55a76029aaa4b87744c535094441116a4c513b26224e4c5554a40a10e5291d535049825c4989619da11840e25d8f714e9485c8ea8e94a03cac207e2c6ad9335253506cad25250d0494840e4a48515694ac9184d4d114d01aaea6e53553c1a6174b4a6a9d9454841469aa2a12e12ea7a225c84f98902c48b1a6dc89aad25c8254251e51d0b8a2a12a1674ac16b276c49494acf70854bd7d51448d1d29a8481de6857d4244a825643c9724ebe9354bc00f8723597290a620531a212e246298d16e4b9026571514a6a121462c4d944c91
private lemma k_H3_48 : ClosedState 0 238 (0x202100c000400000080200000000040000, 0x4d21f0490000000004010000000000000) := k 9 19 0xa290d09f12b21e8a92949c8e8638428b52ac252474f728c5da460425148681251506993e94a4e1728e81e49f18e10a2d4ab08eb3a12f53c235351e48494604927cbb48c270638f62ec0f634d71014e19a825249eae2088172cea825243d12b1322ce508d95156b1150f22c634d271152ce5ca6a258585350b95042821085393284827e568c51e43082490a9490d29428c146508991728488f85ca12545131410994f51d44428a0865c91d2125582847514e2620a558caba120a792f215235448a8f21292b4424a78a7a5e959ee51825289ac6474cb0f7047072135194208920f24250f624bb50c2841ac6c93203d092b29751942ec29c5d8830bb75c0a87a0ea13e89819a12b8818e3283290a4c8a10daa289617612a0ea0ea1c85d28c4180a8752ec650ad09f1ec4189604b1ec4ac689464ca4613b29aab8ef06393e28c12aa094d61462a260994253d21a88813e908a60d42ec18450b6e0b87b8a7264a5012c610baa280ba52a8a5c85249f0d34ad270ab85d5571de9584ad9147cb9475354b41dc358122c695a14687855976848a98a981e5a126a9e8c3a629d83bcabb424d54303c9095e5234740c63b88e9962ed1302e846134a524c2b45a84785d95a0f64f84fc911a255a120932b4264b50d12ad1d01d4ab14c4194a0b182cb62488852ac4fa4e33808e328932141b24b8b504b88516ac28671ec9f0c531c12ec684982b4c712eb19221324a51d32c4242b430e5694a3c84a44b55d242899620b127c592ec3b
private lemma k_H3_49 : ClosedState 0 238 (0x202100c000400000080200000020000000, 0x4d21f0490000000004010000000040000) := k 8 14 0xa108990959c0914ec770a18c3a26ab850a3eb397b12c242242ab92f59c3bb6e4985087723c1e42ca15808cad11c490411ec2e406543d871e41261c932428b529c2c65083595a0490751e4a503598a5089922c123484a51323d98e14512410cd902546308e248b39b2de82480549111e5683b81dd2923a5683a9060492043892a5281955d2c41242a8528f253b12048a8a5284b4989b214529447a528980821241cad621ea6a528eaaa12a05b2043c94a1434a51d122909760ea2ce04928432abe3dc6b10f0959132541c43caa243c1b0c51d410425429479614112ec06c02ae3888893a6a0921654125ec292d1d47b0164750d64b8b520c9f
private lemma k_H3_50 : ClosedState 0 238 (0x202100c000400000080208000000000000, 0x4d21f0490000000004010000020040000) := k 6 10 0xd61d4254d90d318e18e2ecad08b10202b4fc911a25583588f27d0908f0258935ac176bca46568ab0992d51d06381420a8ea558d314c2465d89720ca504689f9222d46b0558d64f858cab32d27
private lemma k_H3_51 : ClosedState 0 238 (0x202100c000400000080200000000000000, 0x4d21f0490000000004018000020040000) := k 9 18 0x2be568328a103283092a528a15fc5302089208ea421e4490b10921e52303d0964095a20ca702c89a2540952950908b0b22852914c41810cb9085102848d60710865c89136404748c4129c11d02a459725895605311e3a8a704703888e1385c9091ab13555c26abf8474ed8725e958a49de0b8aae57c5331c790899222525689a94f14f4bd2b3dca3018e9495a1d513044c28d292b56b42453c84a3a65807111c41a8a5286c87944c1e51d03c84a447106a294a14a12b1348142426ab383ca428e84082394a89b121132944a51d554bb029ca559c9d825d3b24e1562ecc709192a3b82e54d23a95aae212246b881723ca269082eca50bb48d454fc2264253d0ee978b39de14634c23a1e88312327c770cb2b46893204f8d6a88568ea12a14e27c8b0952ec1573dc8494618e458569760a8124a887528c5d87203457121a89927544cf8ba918106c4872028c9187a2385361c2ed2f1e41d45d8c2072184710a7264a50535a755c7784bc9f23a89884a7a435111944fc7b827c8b0a513e5d8cb0a68ca0cb1944fc775844fc4ed29131534ad0c74ac3d04fca531c4f8a6c3850c27d2309944440a261571dea688aa824ed1d0454ad132898f7425711651292b4958ab913242d087bb6614e4348982e46b1769f9271b73dd6b0c717691829d2b15a40a8a2580868cab3ac64ad4501ac99142a2972029d6758c830b1a920771a2b38f75549f0b91495d47ba5693832832b120778ea3c8a52e51d4d52d0c39961dc0c65c4ad01b9462acbb08f88fb66538bb43d091351771961763baa611e09ea122c87968404786632ad21e5354ec43c2ce7781caaed08c4a6aa183c90948d1d09185dd3b246db8ee050ae24881e8710aa5687b899474cb00b02e15a0ad1c41caa23b8554550e24797689828c8f10f01983764c9194629c7729493
private lemma k_H3_52 : ClosedState 0 238 (0x202100c000400001000200000000000000, 0x4d21f0490000000084010000000000000) := k 9 14 0x518bb9ee05c9562380822caae2b8518bb3dc5f03589391e7b93e04194a2c4bb05694a2643dc3c8c65184793e3b88690908788e899425635d4454514a6a121e51331c1ac0ab28cb905720c5f11e0b12ec3143dc6328c4f8ee2c621e4257510944c1e52131d9b02597602786a1648f1724f82944c856a4251497032d9923c0a6514d325c4189628a24249d9f0f718e5d87b9164fb361d81b288a7610d524104505150494849f1969381644c8d616325e4a9b29887b87b8a298a248142c68ea12b634f753c1ac9942449c31c2b4cb58c2b4d308aa4e42567050a120994c48e82ad631a6848d610927cc54f41a61ec9f023ab1aea4a8ad2ac2b4cb3dc12a0750ecd327c2124cc9510655a5ed880eeb1a225fc3643656933aba82b64593e2ac659ee0a29a64b80a64a8ad5ccab4bc027c9711ea7af23ca42cd8ce0484d99134fc879166384ecf70254791eea792e11d424c728c12e10912161c5f11e7b94609931c8b18c07c424c710925c0954c4d919cab02b49710665896a1862825c33996212628d61791e42ed0928414a1e84f8bb2e250862c28c58aee8a996212628ee0ab59c29497028c25454772b493
private lemma k_H3_53 : ClosedState 0 238 (0x202100c000400400000200000000000000, 0x4d21f0490000001084010000000000000) := k 9 15 0x770aece87a4598e24c1264f84b9a611620cbb03d92e0e22e49f0852ac0a161c932ed2f0155290e40c2289b21411d41ecc52e52117412d22cc71a613f31c69ab612e1165d80148b1a60764f88e94e0c722c2149f1261e86381d46298e458a6c3818a4598e0831d44993e29d5b48434c5d83d8a709584a69840976c380dc7509994e0ea4f8ae41a5e3c8079484250948b9484a28924b811624c3b1942b62e8390754fc8f0ee4f82aa4992e28a24e5152122ca701dca124c22c812ec102268712acf702fa0f4888c240815630902848922ba0714c415548421474554242ae8ea88af25247909da2205f24c51425c5d8ea24cab03a956638c204bb12249026c8539324a8214b902f8a695a27cd948423d2921a25e4d44cc9aa9e5240898be4189915c4f8a225605f484998c6a183b82292a498f22821313bca4a9a102a2824c4a8f22055d42459c184ad1a2102075365272764753503d04aace4bc370a611e3184a8f60790e22285124c6507b8830f4994b4a3
private lemma k_H3_54 : ClosedState 0 238 (0x202100c000500000000200000000000000, 0x4d21f0490000401084010000000000000) := k 8 12 0x8511ea18418a205518e4b82b87b28c25a4b81e59b25a518478f64fad60f623c4f825c9f0c71ec0f6969a6b589607908b08b23c2727c17c1534fcaf9164f8ab3dc0922c42eea1a424584286328ca7023a261ec2144c94663a4609f20c02725c478f2ba89381843688d53c1e446810aea93a2a16959c08575474b112704ac8366d3125a9780ea48c8b27c0ae2ac75096a183c8a14b5214d41576140f21958527c0a3156a79136142504f8f22652d25c23e89815c8511e51811ca31ecc70a69461464851d29d11
private lemma k_H3_55 : ClosedState 0 238 (0x202100c000400000000200000000000000, 0x4d21f0490100401084010000000000000) := k 9 17 0x7728c6b1620c7031254689462d458a3a05d0ca4b9061714b4888a088a9514f42f22155715750ca6a5a0935c431d114cd1d0cb0d698b320d60d11ac58ad624d8906b12f5ac4984f893035aa223ab88358934341ac499de518c766420c988205710571261ec9547400e8ea478832140421389309ea3a8892a0651ac9927c08115c499761952548a93e50862962bc8f21514546286284f8ad352c2991104554628308820b56d0ad1068e89995d2a6988428aa94108f3dc3b9462ec59c1265691125c534f757432c59ca793ea9805ca31766384f877344590ad05093e11a204bb1041ac588534b59111041693e2a2484bb5b41ee568bb51427c25c81474490570459a2358659262c49905707524c23c20c6290a0831ac9927c10624c9f1765086396a1ca5205d5d404a8ba3183a8388ee23c932b44194612f021a8a4cd57153266bb92605d1dc17c639462b9766c84acd30c492612cbb08b035a7a2598e16b12c1422a9260958ba4b8ab80ec2847754c68a764bc9334c2547b8498831dc0ee2591e5d811e234750491ac8b08b25cc72b415aae828895a221759312b102a183b815c7712e0be1dc9511a3c8d11323182b8314790da3b8a492e0ee4792605f25417ca11eca309490a14405123c4191a0751642492a093164853041dc1dc85063a224a84b47509194634d6b2b4791a107509202b22a3a8f29489e89692a45511284116359324f83c8264632540da4f8aba5613ead9433dc1464a89f0f697822c3d89f1e410413f31d3d25e24854c58c09496aa695887a5e9e863a7e3c92a0592141649526413e9e84f4954bca14441325691d087a864bc9fb6611f12354d1d5dc9303a8c609fb0a50c632542b450469c274acf70ae92a514b2a5e4094e0ea0b24288d0a302a8b29e86257d2527b942035a8a9584a9761451241169594e25cf72044f4d12ad09
private lemma k_H3_56 : ClosedState 0 238 (0x202100c000400400084000000000000000, 0x4d21f0490000000000210000000000000) := k 9 17 0x2424c40ea98921050a8a84b12212121212c6a8a43421a90931212c4847c9394b2269886ca42d08721090e224902098b725c9090a1018a3a916308a12e40ee308f2c4890825ac8a4242444d3163413109c611423a89590f21a1b212e214b90909b23c8a16cc43436461142beb12049146214b90d91e450b421c808212521364849022654d09fa4e44c292d28d2b0ac686c8ea13e19c1271056924211352c939216340d10f03ab0e338f72d55509d94b554525c5155292b196b13b5b52d0878f609217627d4f104184650612560c2b1a0e2be978116214a74ac0340ee6c8c22a40616256d2fa3897617624d0f63412b5a52f095882b58b392141d555140f2068408a103294617689b12248628248795544ec899316c4ce8e2aea520a315f27c2523a9569d827d3f27625297a261614b4a6a1288812eb08145172a791f085912aa1843ca42444c507b8934ec9884982d56b51498b52948518aa96905aaaa222aea764c5291d5350a71760a7040a8a8487912c33b420a96344d1310a79212043ca9a50c4ec262ce92d53453d4371450c675455ad2912904a05c8d1534b0b1a308b51d51d
private lemma k_H3_57 : ClosedState 0 238 (0x202100c000400000084000000000000000, 0x4d21f0490000400000210000000000000) := k 9 17 0x4f8671610495454501c93e28d8926409a0e42ac22c3f1ac53aa210ab4812b52548388a797f29a40815d4505d8c620c4b0d124d6b4a4544544b4949434132869494c43652102051512448414b434968d6a88555212c4a90a926413e0ca51a5e3ca6a2a25a40f7296a88d62c4a90f28e8156c1906090ad6408aa9310b12aca2a6a51815f2ad7f27d234a41565483d92b02486d4d49193e2523a84b1dc09490d5fc9f2565589541d7d49c4b48e843d4d024c4b4a51d2140f2099475512143aaea0c48aa1252902c8538a35448505709a3693214b1ac214a72a4154a68572054503a8688995d4a3028440a56a88a1a5214727695a3a7b81e52b29213b5c4a30104474aca494e2225f4a159d150b894614905d5c4175295144a52d2a4c542423a4c825a28a97b0a3b8518bb0bb1eea284fa764bd4f04f8922868a88534529031a3587558c1d57127c1e45d4a31292a4bb4240a6246b184b8831d4a304bd111624a89783b8d110c969462a4bb3651303bca32c453829cab0918c50612c45300a92f194a728c06100707ed38a6519a6958212628a728d0f06d12e12e9683182484f14c8b0532ac0520f25884a1623643928c9f0a30f202998a29ca31521c8364a30f22e9060c52a450806e4b87920c0ae089164f85494e0f6638960298924f8a703883202ac69a8e4d555226299071840ca2988f124a31d4b9
private lemma k_H3_58 : ClosedState 0 238 (0x202100c000400001004000000000000000, 0x4d21f0490000000080210000000000000) := k 8 18 0x13ea2812b121e56105d0f718a24859525350bead25250d0aa8c50f29a826a58952bea422921455a52b17148c1749a97d091a9a06d314051ae283962315a94d54f02a8d613e28cc55145341a6175a94d53b4845142d64f8584150f25184fa429aa2a1214d408e2988fa0ed38128299160f251811cb12ad4f444b9014f28e51aea95828e574954ad1145423e1c96d02d654c3f3dd2b25ec4843c2498aa486286b0611744cae2a294d4242469794b0794840ea22ab48a7b4251812aaa94547d4b028c5f2e453d8d1b2978358a94857d01ac5daea8a8754d531021425264146358f701e4a31ac584f7162dc97202ad2b0bc12c532e44ac995a4012d613dc5da5625691a8a84a3a12e246298d111d0531a25c842932c4862448c8fae2a294d424262518c736513
private lemma k_H3_59 : ClosedState 0 238 (0x202100c000400400004000000000000000, 0x4d21f0490000001080210000000000000) := k 9 17 0x2a46c86caaa5742549d91304c58d21e5d85384918d1352b514525554844c4a4a1a26211e4bc5082500844198a5c8a117442a8a8480f75152b01c9b2939135841275244909f11e2c213ec6a762c2205453645a40a325db90e4b9484090890b92d08cab721c9b2265311450204bb14ec68c21d50921aa68425a518a109694226d2b0ac686c8ea29204c8926c8934ec4bd3114f44c05731cd912629c850b188605d4ec899ee5aaaa12b29e7b921053d2b3dc90ad62fa5252f054d873645388f851b0e3dcbb03094644d6303b97629d0f63428645810ca358c0e2ce9eeaaa8a2ee55427eb182a5d75549f02844988118454a0e5d818483aaa3aa5a07955444c98b6267423c0f60a640883a76424a312f44d8912410404963441204212458c681a3ca9aaea5201dd871d45745a86727c1d4d30752ad3b04f85189f5549706102b2ec4f8ee8985852d29a84a2211f24e246b085149395212e5ca42444c50810f74ec98833a7b9215ac13e628f74ec98b5294802047128d552d29d9314a4754d41025382592612b1e41727b87912c33b420b0853a9a48449152c689a0832ec1dc9309929d2901c555096902a6a5209228cb91d51d
private lemma k_H3_60 : ClosedState 0 238 (0x202100c000400000004000000000000000, 0x4d21f0490000401080210000000000000) := k 9 19 0x35820d2b0a3194a70a88724f8114958161465842aa51aa2a2853982b49320a31ee0c628ca58d614b584a75442d629c27c538bb0e458aa2135690830f729c0422a8652c5a92a409f32c6310606b14ebf85aa9a15509710545182b58146bf8aaa8613b1e4089983b8ca344934a413e42851c2394e04922c9f1ac1dc538a282b6138ee31d3b2923d81ac972ac31c5345d27c18aa28174c55c48e861c6313e3c81ac49a2a68810635a564caea045ae21394508e8722d62e83ca224f89489493b62c4b49d85a49ace1454a49680ca1894eae9491a2a594614948c14727e8a8608815152b24ebe8a784ed15011ad6a2a5694822a4b547099102a2a568e9ee0c10793155d0855342844c8114a1132e18418114a114ebb93b15c0725c4a9132baa8a9782ea95a2a2560538f22cabaa892d07912e0632044b44c8f22561894625e0be9594e12f204ab5c40d15d551099102a2a3a4aa12025c4b1ad1d01ac835c45451d26411127c28aa68aea5ec28ee11e07712e3d9461623149f0a292f1dcbb53c4bc49c7b93e17cd14a425c31c2845149f8d63156312f097ace4b8c75c49f0a309359c48c29aa2a527b82a53f23e6397684806307724d551d4a3012abba22498572ecd944c1162148f0314a91426992e08311604284e11d2707541c7b04c8b2318be035a563d92e5183581ac310da27811c4189e1b48f0630471ac9901388e03882a238574d406b11ca3029e1786223962a381fa0e2467b9161461062e80ae2c8393146500a3644491429d8a618a328d64b804e28c318d615c8b1063c84181061caa235822c9703720cc52a49f02581f818ca367c5f24e1781ac7b0938d60c63c90602ca463d94632827d350a31eea2a0e53815521025c591ec25c4c93e5185084f9460a30a309c9f1ac8b31cb9
private lemma k_H3_61 : ClosedState 0 238 (0x202100c000400001080000000000000000, 0x4d21f0490000000004210000000000000) := k 9 16 0x2ec0be41cbb19691831c65a462980561e93e0d66385f5232ec63059c332ec830a10a114c5684ec750588751b417c630b23c814a2ba563bcf70368820be0ea2b8a60ae239165185292303892a0f20da2395a3185288795a41844c79212519760470e21d48b2120b18561ad090750e2458a60592ec454d920c14f58d1528a424a32ac52428c5a9a20f212e2646b16256996a1817549cc54d425644cc550413e31d271721020971ac26a82172b898a282294bb025c6b314b14840551341544120c568106bc8aa2d46b1628e8102294551dc3580d54112b10aa293d3150903b9062b44742682e8394f46b0358bb504d94c4a900cc7115a2983c8a11dc1dc1c4174a520c0f41dc174830b6ce95a5d818cad00cc3d4240ec279422c45aaf60f251996035a8e508a990606b424294d967423e51c5da62475352ac14a908a3a3a699260c60a94ac9709183316711f27e254475671ac8358c02148c1ee199262991655823d270ad1568487932c0231ac1561c84fdc708c7548c3143a9a64f80cb116298ea9186331c67
private lemma k_H3_62 : ClosedState 0 238 (0x202100c000400400080000000000000000, 0x4d21f0490000001004210000000000000) := k 9 22 0x3c87a16e28c5f0ee09084a4474acad13e518ab15c05520c20c339a64b819c8b31c02988a1dc790791c48328c2549f3140521654b45351d5e444d31204508154104850a428c6888f12400ac8b146c48a6134ad0c723c2764c4ab02da5a518d30e418a20852424810711563084b8b52852905d0f616e31c2702082f87114c4784e5182685b014d2d12414150c531846522cb902b8424a43146503d8ca2842703291609695a458d32dc11f4b44190209ca3025a5c89695a458d32dc07a3282705715a40946c38a600f10609ca313e2dd2f1e47506710f0ad174919161524f82e8b18ee2620210215952d554418ea0f24f831848d4d1854a4792b4a306704aa760ae17cb91d412d2aa3a92a309566c82123c88119451471029623ad58ce28d4d2040770ce2a8632a47106984214619c4118a02102284a5e3c906024a521e8238c48ee129262c487a0570390ec319061023ba5e3c81e5291c4ad0ad03187620c670249b230871254bb0478ea2b41dc3881747902aa8a389060c24a8ad2ec14233808651a52389561314fc4745f11e699260958663d89303c8b617c1e41252b0552b43302490223a5152d18c499160c618421ec38f25d84a4812d4a7
private lemma k_H3_63 : ClosedState 0 238 (0x202100c000500000080000000000000000, 0x4d21f0490000401004210000000000000) := k 9 15 0x12e2c6458ab0a10a71e421814e284f748c48d1322c08e17c42a465588361420c15728d41088915544a480c6428a1185454ac4342c40da21946029444248f2a784c8a15153506d08694691827cf70ab48c1253509c53c8696e9382149a94543428d094bd85094045aca328da091b065186244922c750971ee29c18a518a74ac22c518a71d4282458919465690a14715c02c5b84593e3581942c88328ca726428c2dc4c414cc728c4fb0e146978518146cd87a14629b0e1469781213e0c392f0ac5b9463a88494e88841d650a30a36e408441d230a30cd4d09d9460a645b363a804e5184262ae23c829c4d4959463a81ec9f089a22518f2264b101acc50f41274d4a31d4a14b428448c15011c3595a468992dc15a23a90a4653829d1d0314570b117c53a5643c5903d00e4530410e2a087a42814d3102708a0482dc2e842b88f22c47504554f0e423a2497124234411c11c27072dc90948c0e26c875174ad28c59408e6c8a71b410c15c388a722c11608516221aaa2988f28c75059c432146b2ac05d4aca320d4301eca321454409a3888d1140f429845a562b4851ac214d903502c90f1747909f1c443c85314a9
private lemma k_H3_64 : ClosedState 0 238 (0x302100c000400000080000000000000000, 0x4d21f0490100401004210000000000000) := k 9 18 0x3688d028d854a48516425a8e80c2558a72ec4b8ea1414a40a34a4ad12743d4d0a08ea0a760ca34b4850309460bb12629c3d2b45e4035a862088e1dea5a521848501b52929c4b8aa15604e4b92aa283a827ec2a5608f4a543141524f702ec951265684ac4729c4bace04ab821762d8832b44ba268a8a492f03a91e20ca300e485194a70ab1064baca408154126338c20ce40819d112548b0148ae0c710419c5318415c358924b83b83b8898ea309465082149f14e24c2145d4a30a30da0a32b493b6a4a5b908548c53c14625ca115a2355d0a312e7793f69c27c3b18e1381dc5088d0c54ac77946085142234752b40ea454a10164a111aae946163175534752b5b314c10408328c6522a4081284ed7f11d25aba8ea56ae22224a43155d0a3043ca111ab28ea2154d04f8428ca51856aae96a5e3c8508b704fa8e204570a30a115aa993f24c13e4ac7792e2146b0498779464294e4c81ac4d0ad0ad1ac6d13201695a4686d154146498ad07b8f608d164a304124ca7214048d41084415840ba108f20504411642f94e1ac85314a9
private lemma k_H3_65 : ClosedState 0 238 (0x40202100c000400000080000000000000000, 0x14d21f0490100401004210000000000000) := k 9 16 0x1462b820c6896e28c5692609f11621495135256a28d629c4c425441bae21a9184aa2226228e13d276499ee22d5318e32831c12e12a2a3695a345790458da2d416c3083296a4a8538459260a324c588a71943d66411613d24cc2a8a0764440c72dc058ceb588f254650a703d2ea28ab0a6a444775a40840711545a96e28e6992609a0931c4412ec0854ac215611042142155704906d10a2aac23b94e10a2464d429e9aa1aab82aac206b2145323c6a45145502c2b2a8a2d90a5695210a2863880b2aa9452145a83586592610653afe29ea1902089a8aeb807aa992120c53902226688a092d26213b25ac388f956eb8a693b262e2afe2ca1631d54f50cb704bb0e0a3104264650f423c2644185194e1f8a1996a281b43093207161c2708d10a14e25c8105688327c478e21814f49951410429c650f44b03583b20c5380975143b20cad2dc21ea594315347c935ad290409460ea418d105e47522c5d82a8450ef5e44ad2929c27c519a21384a4751522642140ca518a9264595291311211957929c3d024c654d403d4d4656640ad6846512d2221555522abc823c2916b554229521155ad295c479
private lemma k_H3_66 : ClosedState 0 238 (0x202100c000400000080000000000000000, 0x4014d21f0490100401004210000000000000) := k 9 18 0xd60a93e31c29c8b0b532c2141ec4587a0cb62c2554f08c2c253c4108b16d105075fc15611508c9f5242ae97a1aa384544bca7b1a9095a918a284789f3644c8a38ad0469811544ac87a8ac1859c6b098a961eac654825e539523c9061210570ea428128b12a44593e1322a4b734c1b2a2820d352929483ca1a02e8ca408a10a89290f455840a8a1682853516d36420c4fa92208514654c52d01c44298a29d4504794e989525185080da1d8d65b813c531891de6c9460548b524c6296e08a314a35542a459c7b9a722c2a68f92d24211f5143dd214a41b49924c03bc811421e8a623c931622460e2499b20430c6228932a4a304994625c4c9961961466c98e5685181843b82a96a4a848c7925a5182e838a46569b212106d1024988d2b41e425e4447709eae8d118e51a5206d0f241848c550468aa418ee0930710daa28aa569525d81557107900f2319962ed9b0ec4bd2d4a40921b46b1624c81062588227e49c63a465493e0f22ca08a926ae9534a4336568b5365311d513
private lemma k_H3_67 : ClosedState 0 238 (0x202100c000400081000000000000000000, 0x4d21f0490000000084210000000000000) := k 9 15 0x48d3123a1ee0c619c9508eace3b89f8c723d9d0475b119c54ad20b943414527a7b8c74ad0906b12a28e688919968e819c4712b24663a621189588492322aa28588bb4740cb1ad3d4c42662c449a3a27a84824d3d4c58b12c0634747703da560750631ed2b03c1112546305d56f2543765c146318d359c970262cfaea9180ec750b2095aeab78f616c9703906ca624247519c1094452f27a2ba8e24203cb3e0797283a9e1522e451c11e54a7a0ea9894f5e41269e94f42453c0ae95a2a2122e4756240c60386987612c0d61649710710923a3d9ee31c2f06c8ea1e43dc7108aa8e31c8f0dc06b1523198e27883877869a8e31d6f11d9f09590f484454a38c74c42551d01dd2b23a698934246702c64789518c7b1265aa7614f1042424bd7123acb84a8508ce926295671dc27e8a8548b94844f51d14d14d4348ea667b8c744c19f28c838d623c0647707929228226aa4a2a0d63653111513d29ab5a1208f58484a3ad881e4558c634c18c0981eda10b1a4644c2309534c09b62288761960f622dc703c8ea15c630c50791d4d319c14604611e318aa2d46b01ea6a0710a29aa42424c5048c77484b12a527
private lemma k_H3_68 : ClosedState 0 238 (0x202100c000600001000000000000000000, 0x4d21f0490000080084210000000000000) := k 7 13 0x3c83c8e20ba1b44a812c2f1c48b1260c6226184364b48294518f21854f51c5720e4183087505f1021d45103c8be31823a3c897a125288d0528f2319060f744c1444b22c2044444459d4bc27e47c3f12c0d96752321a162258848d30dd771090ad00f4410f2bb88e9ee29856a8a25a26498ee0811e4212518c60772b412ca106d0be559166383a8710710a317c4254f0ad07b8ba50a262b8508790a11d40b22a8751131dc5312c8f
private lemma k_H3_69 : ClosedState 0 238 (0x202100c008400001000000000000000000, 0x4d21f0490200080084210000000000000) := k 7 11 0x50b0612a28c1564a89e942c184b4241c450972029a7ab1831858d8f424a311613528c0b911ca34ec22d1315c4443bc95a3a0ab18c22c4259d28d3b06308b051204a349d5f01272a5634f46303ca6a51a8e35828cb912a0a0a3ea59134c416f0aca345422c09aa3e455a711d3b444d90528f609514252916004a3c8a23b89729422c8d10918c22c7b28cc5
private lemma k_H3_70 : ClosedState 0 238 (0x202100c000400201000000000000000000, 0x4d21f0498200080084210000000000000) := k 9 17 0x10618a0b64ab62288dc8a11065483c86983e12406e3c8d30938ef61c365770314470a6c3a5ed883c84a9021259b144314569523188983c94a1ee14a9391303192a31456b620992944ec815bc5115c03d142cea2606e12f57cb3b6e18a0b4409969d92613b1ac134254790da45818a528991447703582b1e43b84f09500fb0e3b86b6c412a3c8a29ee0710f22383892122a7b8a28a541c0f03c86b61c515bc1722388489090961cf708a97283a86077332629523187b868c6334c1ee9589583a0f2318a39160781e54f0b948c2e82b83587731441897972d88a210a314589523d8284ef07ba5e3b8508c515c0e2ce82249818c6b1260da36449916558be039056c884cc6315c01e958a688791509417c3581e318165750208595d4c38c62bade1324985152b09914d4cd1d0b909518c3ba421728a9ee1de57424c474630ad03aa9e2b8ab4ad430c52a50908e80f08e84a998a912631828ab78c6959a64b88483691600f947214124951ac364a18ea2c4630770a3916078444d90ea1b22927bb620ee0536248b5bc510899ee03318c1591613d4315c8f
private lemma k_H3_71 : ClosedState 0 238 (0x202100c000400001000000000000000000, 0x4d21f0498200280084210000000000000) := k 9 18 0x5088e9ee3b88e8be0761024341f8ee01f2944c53f28a04c8ba2952b222078474b195d2944c8568994cc1ad4504aa4206e23c4194a2b44cb361d80ba2a8d62c4a901349594a2a53b19c6310909ab361d82c43595219c530508a93154512c3dc3a83187b4ec14a3183b44c5711d09890947c888ba142869264b8508508a904c3b81d43d9422a428e3595a2582a4589ee0108aa314a91132c42122a95a3b88485f4a6a6244ca101b53f0ee2a95226244cb525c2429887ba123392607712c1dc63057c3312c318d60f23a91e65814a9f8aa242474f70f70754fc0b91d43586e91822d3b50c5302e4b107c22a4ccf720e9d8b187ba66938c60d64180831ad2716427a9d80cc6b49c11e31891a7e4acf74240dc13449c9da7a3595207b81ac3d87eb49494352712f4c4d919c0338d6938b22626c82c41d8aa2424bd432e406c8aa9386e1b2339520ea29403949c6b03086b254d90352a46709322c20c18c7512684ad20925d41ac49a422aa4ad2f162ce84248f02b92a6c83d8472c54f17c4ec0f6222a48d95b53306d0f6a9814d6316d4cc06b0a41682b4246c92a03590a3687b2e4568c60ad1ac9325cab
private lemma k_H3_72 : ClosedState 0 238 (0x202100c000400c00000000000000000000, 0x4d21f0490000001084210000000000000) := k 6 11 0x252458c62490231a5c812484841024e1db1e94866408429320ea5c9ee0c613131c908f70f452c3dd0904290693ab602085b06e418932145da5e3c811808c7b19c0632043c8ce0ce4f9760931e48b08125c95
private lemma k_H3_73 : ClosedState 0 238 (0x202100c000400400000400000000000000, 0x4d21f0490000801084210000000000000) := k 9 15 0x10a3b82b485051ab6478e209716a4988f28402e5b8ab085104810478b280a62095a23d552147106391e0ee23c8512e408ae82d513262a69421c809a45819831946479020ab23c711241132ce56d854b428420db112d24e1068eb0a4c56512d12d3822093157402598e2b916226262d8906aa81944909512d25289a220b70ae45849d2911344483111255551432aa4c41330ca8990688a9a25e1060722ba328532b40a65694294aca12d29a47439086a9a0968a641a3ac4816e19450a2641a22b0af23c8ae894aca096aba4a8518955e58526203144a8ca96aca0ca27ebc84fd85095444b2a5a4c55d04fd4f0bc25c650c38ca20cad5347905e5114a4113595311234454d0c74b4a109491d22cd142448416a9093e0568a62548b04192e12a20c5f28c4c4bb01043d49c4449527c7905689522c1474d41262f877554950572b4a307708b126aa804e458952b5312ec1114d41163385f4b4952ac610a30a78a61242597602488f254ab1469d851a4e409b206e25e5b86301d96e12127c7905701e8b64f94641818e2b89f14c05350cb704703c8a65b8ae27c6519104101783d15c4f8f25b9064585580e4388860a6156318925182b82b8551248b23cb9
private lemma k_H3_74 : ClosedState 0 238 (0x202100c000400400000000000000000000, 0x4d21f0490000801084610000000000000) := k 9 16 0x2122391606334c9703d28c1ecab02b44722c11618cd325c1211dc4b95a5182145b07728c4593e0ce558ae025809f024490bca91947b0339a628c79005e548ca3d86380f4a343c7922c0cc12e27c390a25c80ae1884328c71090a1e1a64b82f8770ae8ae3bc3b96e1de3d9463c9061090f25087125428412b19ca291334c9708b2dc8131425c484255310634ec0f29fa2645824e1c8771e44a93e0f20c21e47704b8f208512ab38ee3182f83c83c87b11c1c8ae4180e47927ca303387b2140150864b88f10633902559b20531e401188e31804a288be518f21b20be3183893e04308e524848f25b8ee4a8308950b701e85d2b4314b69422b88982b8949311dcad18ac3818c6105f2a644c57254790670ca03b15cad2048b044c412044846c8f216e0ee0770725b8e22182f8022288be14b29e898978463b96e3c94610205d1dc12153d312262b8f2508364810ad1e49520cbb01dc47a3a1e80c2328ee1c4ad0830ce23c1a28e8be6981b803d194212508f2bb8960038aa418a144c7704a8ee1c45f2ec4742b4070a14841e4445071ee03292e3b88f19c3bc4b81e4395551d16a9d81e56701549787612d671dc15c2589480f88b57c255670ec479ee8993e03090a338712ac93
private lemma k_H3_75 : ClosedState 0 238 (0x202100c200400000000000000000000000, 0x4d21f0490000401084210000000000000) := k 6 10 0x32085116318418f62f809422c6d0f22b87b88f93f21a89858d2b17c6b08a95a0d60630ec7912c3d9620a912c284519066292e05722c5ec2348b04b87622d1d1212b46b00ae458f2518a11d4b7
private lemma k_H3_76 : ClosedState 0 238 (0x202100c000400000002000000000000000, 0x4d21f0690000401084210000000000000) := k 8 15 0x11d25e12e53cb122610a12e28c27d1345428205592e95a6a13e28d1553d110a303aa6a1e4434740f212317c5b90a264a318e8484a03a93e292538f223a5884593211609f28c1342f91623c7911a0538c70b42f94622c99614510750a109f0dd4f226055a564cd1109f504b2a2a08328c5585184f8f22344c8d62c51d08d0428991644f8d63654508b04f94613e4581adb925c478f207925cb1132078264970a110a558b7099242638760418f24f845946264515bc11e4581ac5193e14604730e1181942356c9f22c2c4194958b227c26a328888dadc92e0d625c5391e3c84b88b2840d62ac5392e012e20b06a08b21d4a321414629c588ca214994b40b713e1090ca209060a32143caa21282152b1066c8d61460ca0851ac3caa21294e09727c12c83314a9
private lemma k_H3_77 : ClosedState 0 238 (0x202100c000400000000000000000000000, 0x4d21f0690000401086210000000000000) := k 9 19 0x1ac7102c92e468474568d602096e29c6b2341ee1b91e4281240c821855819124b101e832508ea0158ae04516c3727c1ac3183593e06b0ba2b8212c38b23181046b27d9b01658714c4d4228c54bdd725c7905b0571943c850c278ea2760e22dc2e98e13c5705716e558d603a9561b91e08e84a2c80ae56a8a6384ac5903d1d45f18c8528c06d14c9f14e1432c420e3182c45309e4f895863156a188394d0f72ceb4b465184e0ea0da118c702385f28c0ea2596300349ca718c0e22386504fc5b2b40ec231463585fc63a262982fe388651ac016d53155752b4468ea0c2ac28a8da0a815231a4e01805e968da1e44b27c18414e23c630be36829c631d4ab48c12c3a8c504f9ee1d46501348d1e413e2ac7508e9214ec938ae7b95a08e1132b575089ace7b89da8e0484ad2ea5842305a1fa4e3583dc6b1465396e22607ea0858a5630a12127c4748fa7650495ade078c289da8e0c683a5a0d614629c7913228a220a72dc25a36808c551e428c0a2368551ac7127c03f0823588f28c49ca708f14e5888d1d427c1d42dc4f8f213d2106d06d27cb112d3522c0ae4b82264b8a15ec2344c9163580411548b142468ea20e0a2a582dc750d60752dc93a4244c8b04fd131ac1e4d925c09785e05cb71ac629524f822cb71330428dab18d625a12c93a42015a3687927c5095293a5e5381ac990ba06b1c43a8358751e40e4a91324f836893856c570411ac751e44c80fc0b4570888ea4f8f2264549165b94603644122c1aca948413e358428a11d4a32ac83
private lemma k_H3_78 : ClosedState 0 238 (0x400004302000c000400000000000000000000000, 0x4d31f0490000000000000000000000000) := k 8 12 0xbb2f25853f27615d54c18e43854c875d54727696812d4749427c58c24439b16584ab07312d28cc74ac24c0da958930a1888a76c393e010a764995aa98a482b57354c8f0888a392650c89020d47286499220693dcc12ac50c5198e8e8899470c1041a9e11e13b1ac7727c519220888aa9f94298817451020c91175450afb8e02eabed88a213b22450b0a5585086731d2b0af9474ac224c749d7d0a9a264ec142a98558c71a46ba8e18eb381695ccab24c2c27784aaa6a1812a02d24cf75d4a8aa65253b47435c0694b55351c28677a9e98862cab0b0956ae839835d67292128ae9674b4c749d41
private lemma k_H3_79 : ClosedState 0 238 (0x4302800c000400000000000000000000000, 0x40000004d31f0490000000000000000000000000) := k 9 19 0x8158455cab22630a18520412302aba8a3b2a448952ad4915704f8e6b5a8a958a38292b195748ca3a8a0ab5240d2608915153b49410e4080ea36902448519a29682ecd1ac25fc89828d4928aa18ab85bc55b225854708b146a193f0409b72f6a38b48b996915c30ade4fd491490288fa205611490a75849906708b04b8e622c671762486d2840e611982a2a562b61a22844ca862569d9474b44ec5bcb0a5604908428695aa2508ab982928344c597227e51d6149d650ae94f4ac116b0849853d2b2a645827c492ed69146a18a180ce698a34ac8986358527e04587aa89654ad43050d2b544afa4acea8a0c15743441692dc8b4ad434ed290c095d2c21560572e444815cb91023eac20a32ad9d5452b0572ea49c55caea4a4a53b12b0d10938ae4897b2aea8a7e2562520448e62059d4ad6b0a3aba1732ceb19472ae95a4aa2afa0ab912a18aba2613e5855b014236abaad82e54727ea48b7a869182ed4f0519dea1a52040ac22c2aea262ea2fe04d2ec4fb624b561525275043bc1562ca1fac2028c415848167496868d472c6112244bb031a6247d0eeb2ac201e87eb0873252cead62d6aba8a2ae9da560a754c214b905954749c0b7b1a5947d51ca9a564b561054d4148c0398f6538ab54cb8a56ab820428cb94ad6b5251d
private lemma k_H3_80 : ClosedState 0 238 (0x6302000c000400000000000000000000000, 0x40000004db1f0490000000000000000000000000) := k 8 15 0x478e631c4ec4fd23048d614fd2d13f4c4ad13113131c48c92a8a5184c4812dc146b08b0aa653c2f6ab94f4fc0b895ac2820d5315348d6155c18e0c2896568a35c5612ce9fa5a04bac29fa622ae25a408332c282dc40afeb0ace638c29671235fd3f49d410a0ace1512c2b3a8626259c5ec02a409235dcc390e35d5f14116b5145fd3b53c2a22621855fcb0ace57d5d505274a408a1d43d946127204b707514522427e27e12ac21723447509193f5ec895fcb893e09399d364a303b89f8fa1cc49284bb028912063ac2a19232842849735d6514f08309109889eb09252ec6b94214548c498938b0a7e4ec6b0b7112344246a09315ac48d7524a2e81163e9423448727c27c1de161245711dc48cd16742c69f89da5249d4f28d7d
private lemma k_H3_81 : ClosedState 0 238 (0x4302000c000400000000000000000000000, 0x40000204db1f0490000000000000000000000000) := k 9 14 0x1752b54c4ac30a9692b54c8118e048a8e4f853aa613b2f227c2ae2d94ea98e61b22564b5492f209736405aa39232458b00883191625cd905d131031a564742d44411d232456f2ac0ab50c4303d93e1534ad111cc28e5247d1969198eba844891b4e11d4eca0850451d4348c96a925e55304b8888d127c538c61426987792514923a4b53b092a769584484c93e1262822095a06b17425c5b2852909f069b3a9484a56b1742b450926a28e617324420c568449325b8a7049284810d704b9a60da1e4832dc22c28e4b9064f80822387322ca72e422c4ec27c22cad50c6312b0459422b5730bb102a18e663ace4385152b33e5ec49424431435a9225a68a464ed5712509290ea192b57c4ac0b74ad65524a0a4e04ed29204d109fac613b1f4b0902256494c70441650ab82a4087320d2b12b28694845a4aa2820cad127027d9d4fca1a5268ab62560e609f4ac7d31c9559c1a23c851c39222488398254731840a21847d061254d104981117c4b88894123ab0812748d471f449afa489560ea0ea1f4398b21611ac4ec5859d6c44ec9880d52b262b891d1f4a19221b229c9931c12324aa4b3a122256091585491ac06e958ea558072419115244c4ef56cb95d4a3
private lemma k_H3_82 : ClosedState 0 238 (0xc0302000c000400000000000000000000000, 0x404d31f0490000000000000000000000000) := k 8 15 0x20c2ac731229e8a992904b57154c68a963c831c94a5628aa4824c5157328255aa60635475d4b8b3e14a18e29d47222b185385291158c1325142525aa98e63465c40d60372e4972dc53814768c37514bb58cc19062522522e2a9902176294538e649ace049224344ad1532a40a287644aa6344b70b8aa653a9643828a558c752455cb5a560be23c282ab94561455ca2926a982243d8934ec9685cd452ae2825dc545911455e53b08f15728ac28ab94524d3d02b4733052d54c24414a488996440dc55d9b0ab0a7514632252b04991e2b4559a2ba84ad850a50ab912304a71cc15324c7329a12b6855751429c4398eb386885254505391e9e93b54d4b2540ef5146390e29425c2ae95892a92a283143ea562b4c724404a8226298e06b2ae959495149902f1650106ba9563a8a764450455ada9583592d2b4b909e9562524986b344a3
private lemma k_H3_83 : ClosedState 0 238 (0x440302000c000400000000000000000000000, 0x8404d31f0490000000000000000000000000) := k 9 17 0x790f7145584530ca00c2158ca27c7322c4b8b19431230d62c23aaea60ca300570045b91628e4b8096ab9271f487584610a3204f74ac22c0615156728cc7014c7d0538c522c41ace43aa627a0271cc16e2994952c790afa8a28ea983082946159d2b06104f87ab384fa964b8194610731761ed6731c870a293d055d4548d611844082ac4b8538ab58461102a489d81848551cef3dc8901e9b951c0d624c7935c5141276b4b90940f26b8b91945145c428ac29894aca997210e30e9e98e1454ac5287b8ca55ac23081e8a58a3104072b08624a48d624e3dcd709188243aa2428a5204a9055b062760f748d455843dc5148f1832ad3d0c4a76161147515751233dc2953d2ac2467b828ac38c6519721ad2ac1dca32052b03d8478e64f895895947514a30a1aea2567b93d2acef0a18c628a28a5857528c50d3d31c05312c09f12d4328e4456729643aa6488252958b08c75253d0b1957514a382c2514633025584991e205493dcc1
private lemma k_H3_84 : ClosedState 0 238 (0x2040302000c000400000000000000000000000, 0x48404d31f0490000000000000000000000000) := k 9 19 0x2ae0912ec2c6398f6639291512e63bca3849c195752aca2ac21de948d60e6088956b1951124224295430ab2a5571572d2a39270328a1902318224a51cc16354c630a294a4447322c24e4f953044b0a398f6020ac220489016d452e49713e15a0aa5497629c8359c8700ea2990e63850c9d90ea782ac8149c4eca3824430956a0848d4713b091956a3ac2a88c59570a953d455d431c20cab28a9e810e2047514361cb904a543282b8822054976a79475156728c1291941947327c5b85c82a4630e64b83b93e6982a48716527cbb12902c93261d4528c28a504d3052a822925cd4558c27c19c4f8e616e69a762d22a2a48b582d2d799f5ad9d2caa293b53c4f4c380f48113e2ed631531631ec18cbb1cc294152d0ac664ca359c1692e6c385cd8733ed1967515470518732ac4ec428a3aca40a4eb08116398f611605322c21cd3204b703a8535845848116b514a303700254527ab094a55aae0c20da18499052a822ae9e82644894a0a355d23514730a28fa28a28e09c5b84a10a2081045684243912127224a72ac0a989a458d304c2ae2e663d41684584b5aa230812d29461585652e57516525a13e2dc2ac9683589f63cb90a8ace538c55045845948518aa4afe7b8b4827ab0956061504b09720410c25c8a78d7abec88c39572bea1813e70d115853b0c71569e8ea28236a1836f4c6a76b0855caf9569e94aba8294c706393e29489064d71286b09492e4194584224c7084a931454c2a2ba96b5bc5845bc544a4ad65859d53c19d5d4b8ad62e2cbaaea2a420ab9eec285281ec41a2248c9f0890c11ec5d94e3984889914f2ae918294370a51650996a444b3a0a3185855ac2ec51a8640827c8509f264655142dc2244c94a04494a0891225289f54c732463d81272948713e4497607d0188a22b89f244a331c55c645750088064459500c6488735bcbb0491852141d03f0924691211624428d8b1755bcd12ac95
private lemma k_H3_85 : ClosedState 0 238 (0x400040302000c000400000000000000000000000, 0x248404d31f0490000000000000000000000000) := k 9 15 0x295271632aea3b1655818247a9643d450a910f28e49d6331c2224785153b296c28a295150c0ca1ec850448ca4589d90f1cc154a524c584429452a213b28eab94b28a4984ed111572224c85d9a2c284ecc711e5490e0d1a768794714755c12247a9612621e4eca5aeaa88f212616b2aedd9975dcaf814491145056b76ab9262dd3b09308f14524da151cf754c17529ab996d54c94819c10a1095252833a221a208214e2ac89077344730d11524382ac73244934ec4ec5b5a103994554d870c9aeaaf8398a0945684664b08a997735eba8c52945baae01736848924c730d723d5318e87a860b0a8a47887a52a5818eba8c52945ba4e908514732522ae54455c21d4554c3458550c224a68c3aee1532ac63ac65a454d4551c2a25155304a8f754c22454b0a5584a8a983ab0a5589f16e49a767785b8a50a518c518214a90ef26424224d610852a452499514650ef0ab8ab9269d83421268795f5d4a8a42126aba86a98ab855d211dea18484a54ed451cc2c2b18b18b18c615251a760a290e27ca516ea192731d67
private lemma k_H3_86 : ClosedState 0 238 (0x40302000c000400000000000000000000000, 0x40248404d31f0490000000000000000000000000) := k 9 17 0x19d5ad0f00b767d9116f5b52348494a821295c40892e455aea31a62a420a6aea908a084a5a50a6a424a415185504971612056954c0fa498488399ee5589f3bd3b14149c5fcb08b382ad6f2a6428c10b49ee0a716eb4a962a29081b4a29ee12e29ca2a9618a9087a0c13dc90862b2211e2e54b0c15a49f0498d308422c21c930a51cc890f72964c81cc85304670ce995314a2922b0817262b3a1722559530a8885bc595692542644994a2ca614850b290a1320f244893295a55353b18d0bca42161484409eeab8b3a4e02dda12242e4c555c93a961eea3a5a2d210a628a79272760b0aae9193b3dc1445849693b6854b6154152455c2fe11e2e59f644ce8c553c112d084584856112e28d8f24c594a98484891a2d08a989563ca50689125b82e2b392a068adaa994929a9082925c945664a343c08359c950a4813ac25156707355ca33bc224778224c7172b3a8e968224ab141151644bcaa634422c49ace096b225e5530a70d0aae458a7996b390e0a522415a218b0aa6ab844abe17229e218344950f2528a290245818c51495294cb19d2c20b75bcb0a9e2a216ea988f43c63d5f24d210ad063860d9b4855728eb09469d85152114163c59d6b043ace0d7a96504c505348b59d45484a9a9e14524c53c4b4a2ace519de948ab8d1051d511574b5752542e65b8a69452a2c38ceade15108f1b51a561282ba82ee5c48931c2b46b94954d4518aab81ad61063b261d58d0ab9165257957d2148d43
private lemma k_H3_87 : ClosedState 0 238 (0x401302000c000400000000000000000000000, 0x4404d31f0490000000000000000000000000) := k 9 20 0x730878c531c7705323c44c12c7714723c28e3598e4f89580da3a88520463ac25189092f06b60c51c1215bc6b1f45cc53674ab02b05daba468948fa25610f20c65841976035892109162525185623e06b8aeae92b4a45a48f34c0363a8948ae31cb71e412b4859514714d4ec97b4a0a214d4ec9e92f6942502514a18e2ac6b0510820b61481e9611e475126ae9222a2524c285353b25e25e4ad29694524c28a380a315c75126948ab21c2ac9103d0ea0772442c89205634c791cda509415639a5a3080946b0b0a7a3a80647312246805d22cc735c5849e9491ccc51b4a112904c4d713eb09731940791f547252958328908585474ad512523584b452caf9574ec0f232a8eb08b097925a4a54d2623a89589789d84b1212a62992b67d61314b905706d0d65c80543d21c4ac47831c6712e04ad5f5a425ec287d08408a5223c7903c91e0c71e4251b48702998e4885d49110f22c419724f82a640a424bc22c2144b9065c8958bb09e08f2c61384ba42172978f23981290e5381849715d07507ad28f20da34a176258092d287ace84a3147304b13b12b14cc7012a764792212b4a4468fa5082ec81043a924ed2f0870871953d2ac1d43088701d90a12f3bc2e5471e407a3390e0e94a4483d82054b29a5d89d87780f48754d4b15f4849793e07d1212e447ac213158c7792b4a42e451c5331ca313b13b2422624188f28c1264ec894bcab3640630c42242531c0d64584eda523ca106b2ac20c242278238498724288129c6942569e8ea50810435abe1569793e3982ae8992f4f42852b35c2765252b0508ab5748d1f4c1
private lemma k_H3_88 : ClosedState 0 238 (0x1400302000c000400000000000000000000000, 0x4504d31f0490000000000000000000000000) := k 8 16 0x14b2762b81cc6b8822a49324602965b8f2125775340b3b0287a964bd3d12318247d4527650810f5dcd4a9a4ed2f28a4082b64ecad47c5142b55b2c29780c156cbf8ca5696152d310a293d35c528a293d59c36420d0f2fea5828a5d8ad09f08232b0a4f54314b47c27d3b3bc033ad0902b4abe0c0916b78ef25ea8a860c296f60d9d03dda159d5d2c6a2807309252942ae858d5d5153d4ac1768996709e8f22964f48709f19689abe16351498816e0772a4875149eac6418ad47c1123662b4a759c9580b1a8a2e87947c959429ea1ea9827612cad47c2c6a9854c7311f2565189d856a3e89a8a28a3bd4359c0248c52955f23e508c14f4c7
private lemma k_H3_89 : ClosedState 0 238 (0x40000400302000c000400000000000000000000000, 0x104504d31f0490000000000000000000000000) := k 9 17 0x24c8fade90890a9658c2e415ab8863b0a5a56f10f1135bca8aa6a19270870e648c24ea49212ad2f0484ad1de9d849a7a13e2b427c56a8627649d6113d276a991e2c60bab48418309262dd210a33bca99561634eca1819ca38ba2dd3d31c2501211a43e98228e48ae22e6b1a761135bca9a8618e23e57c911821b25452115311ea5a620a499641818c6b1ee15b4857d149584ab4bd5d09091631c3084908f0920a712e0e8c24482ec14a2acbb20490ac215d485313641a402513c208d24480d2538ab6947d03e8ea40982015831c532dc7509224230b120ea04a11489694a14b41f40696846128409321c508c22263bcae8822a29091203e89170c630670ef2a6308132ec28c226488d9574a982ea42478488a1089044a4254c910d73649304887b9b2aea4639823e2dc5d48415d1331c2506103e8731442ec1cc17690b2e538c244891881304650830d09422e84484bc8fb365da4252a8a0ab5e42761cac22464bc87aa203924cbe8262c596f2aca2b429082aeaf91e2ec49aa613d58498a9211e27a184ad0590810dc20806e558ad23c1049713e34825cab13e48823c9f1cc390610558421a53d6940531a42b5ad5e49e83a608be8a504fb2e0fa14c3bac214a11ed08558d25688e02b8d2b084f8a31dc10e1e4212b46309f0a351452c9091e14623c60cad2ac14914c8f2043936414a14e295451cc24e879470908ba1a427c4f57c051c9389eb08ce4f8a55248f05d823c5124439aa20213dc97b0a5591208158498896857d4b21c89aa60a714687822cad35d212e485
private lemma k_H3_90 : ClosedState 0 238 (0x40000000400302000c000400000000000000000000000, 0x4000104504d31f0490000000000000000000000000) := k 9 19 0x21c3d8085584391f462976081584a303491e558518988a21a49f025e6b8691ac5d9060d60a31ac5d8c23e8294610628c24b82a2128fa1448d31c28c4c45123c1041044c408b0baaf896105bd0f40fc3c8da6b8574391a40fab08438d71dc06bb1eb8863b3a1c8822a631c268ba1a80f4d7055d612626b8690e48504183bb5a5d94a4095214719408b13b1856721c13e458b090689aa6097ac24189f5240a3b165188b11aba8c285c44283c88568422dbd51ca4aa2308259530f725ea39430d7096a4902959720874ac32832855b421083385b85c89619d2b09398e5dac228e01161293e3c812952ba80c43c88527c558fa1cd51144584544294d90da3a8548ca4091231e226a992b063b1205718ac48920d71143e95210854d89095b123c8ea2c25a40b731c790c2c486295222618e2e45b012c8b21c5b843a1e3c82561581cc8b12e62b4216f0ac9392b5444909592716c10e44c5b58498952de87a1890bb156c0843aa21084487a0ab1132ec44cc708b25c210684212244087a2484f4096158a923c40aa6022b42024c50812a4c71e55d00511e02522c638420d20d42295208b0e6638b93146d28428e348810319560a391e6b8734f4a58d61430ef5848f0918d21ccab3dcc1
private lemma k_H3_91 : ClosedState 0 238 (0x1000000000400302000c000400000000000000000000000, 0x4004000104504d31f0490000000000000000000000000) := k 9 15 0x33825c7520407312622cbb08b20cab00269091631c2529c123094732b461029cc71f4398f20ea262d698502509792d50d21262ba84ed2169424209d902908af9ee539160631ec20c8796e0b25581cd450f25692e3160dc2783191322c1f43c90e25ca318420415312f51c831564b8569460fa638720fa484c51b4b90a1856c4b1ee9da4205bb5ea2804a3e8a28b733e5cac230b9213b12c2ba9d897a8a9085c8cf872988a18a28c20811ac44812c811563097212120469194102348b901dc87204348c21aaf22e65240875dc89aa6a18b78908a3b165ca5e0b92243e80c2918fa2e465091a2612a8aa8848c908c231cc52a42e4b080f41c8a6544a90a8a5e0594bc959ee55834230811c568a967c895144ac44a9213167418c4f827c559124ad9d0e42e47b896a3827c558d608f1ec3dcab18e44831d9f2ed23029b3a28a2ac7324c250b92c22d2558a38a18ce63c9f1d431c0f631d9f27c25607263b3e5198a488a28408c6122102ae844a922781ac4ac9d9125589d81a53b23d5d048a76b0848d7500b4590d24484a06922445514f71631124c42b455d612629d82a45684a15719f684891154544c15a9883987d1022dd3b01f46522545484c1
private lemma k_H3_92 : ClosedState 0 238 (0x400302000c000400000000000000000000000, 0x104004000104504d31f0490000000000000000000000000) := k 9 15 0x34209102eb4244a42af8ab85d54c256558b94bc02e50f57d27485311632ae0a50f75bd5d01aebc99165d21292aba5e0891ae97abe044aae1a922409a2e8875e51f48458d1354d4515705590a1562ea4e0a90b99675152143c145524908ba958b1a26a982ae9595697a7a01baf2a293d0631562ba4392705c5d4ab9890d086e0d611e224f71a41527b8fa60931102328514939ee021d535dca94f44b12b179262a2b3aa380a8a99790d2368a293d57c153624a506d204910a995b1745b93e153055aae54d3d28a2e8a28448174892441243bc69a8a50b420398655145d1a4a51530a98a9a9258461684814ac09f18c524d33dc56d3d0ae94568cb1946a38256ab890ab624ea3ac216f48427d695257f4ec05389f2250f4845e4c111f08fa1e58d450ef4c435c10e8791213e29c2e8934c40ba24a7aaf8295634ec63cae843aa6a391e03dcef2a642ac22620351f454ac2ae823854d4525e87898afe908a4832a8a2e9022764c41aea29612044c421c43d2151553097a1e35d492e54b
private lemma k_H3_93 : ClosedState 0 238 (0x4001302000c000400000000000000000000000, 0x44404d31f0490000000000000000000000000) := k 8 14 0x2dd7330e30ab4a1e2ce1a612d910c6967615692c2ab9414ec157282b1ace9f84a96705caeac8a8e2c22e451c504a3b6ab685750f16d0a9956aea8e2baa694b5d425ea0859cef1572ba1712554d43d3b05c92f27d3f61425e10a28d8b2ac534b6972caab62c231c4783a82492a4481845512a50827c853441535d431cabaf2878156a996b55c54d0f4ac584bca7e4bc7301cd0f0508e62ad5754ca08478d098ea38aea5e6b815d28e2498e21e90b4a2960b71641e44a8aa11224aba0f2b094210f224d104934a4c94a9e89d89dace0b897f6149f1612ed3f15b2ba978518b70991426baae8989e85ca9618e2ac950959a20ce51cef068a764ad0f5d531
private lemma k_H3_94 : ClosedState 0 238 (0x5000302000c000400000000000000000000000, 0x44504d31f0490000000000000000000000000) := k 8 16 0x2a47789394d276282574a9b0a528504ef2a6b2814d5146cb0aa993b14517f52c9d9de28a5052f06155d504a5a4eb3859c97a82b6858cd10106b18d7614bca9a4ed5d03da2659cef12105694abf856ad69f8b286b8504d7595714bc4bc2ba97a9a5150f56c126898171614ad1aed98518bb63d6716b02384194631db321c29ac6816f5c4c5584a697627d21059d63584b2a969f82e2b098a296a28b3852cbb1aec28215852b4ef0a6a8a2e23365c4bb5dd3f1a29785c4634b8b0a568a984988b514d70a2aee0a9ade6dca115cbb3dd4315d28a1ee59c15324db735cb1a8627e22649c9798d35c1829fac6b5814a9fac6635614f42429f94b056d674fc28d4b0a5ac69ead62ca0a308552d7f13f5e444c2ed411a2b3b0aa68b88a68a2ae266cbb4bd1f
private lemma k_H3_95 : ClosedState 0 238 (0x1004000302000c000400000000000000000000000, 0x144504d31f0490000000000000000000000000) := k 9 18 0x97aba04f9162ecf712f28eaea861475cc4fd8502092a25e44b2aa493106caa619f296d9863b1e778408ef020c4996e05665aa61467785857f574ad09e81f8ba24c5baa650c16ea9a466baae1651675fca504098e584abb1e0b298e3dd6148d3f16d1452ae4fcef2ba97a2614a2a651401642894aa9b0a1a6b09434ec614d75bcf71ab16d2d6322286156b69ee4f55316959c2a6baa92cf86b83484c5752d66b92ab7a8e24659d3f4ac21c4bc9fb1627e64d13063553296ba8a592f51444c1a6898d22a65bc9f854cb392f25451b16057126ab99344c730adb4e082284b898d54ca290ec285c489aa64fd3127a568b38a282959f2dea9aea0bb5742dd535ad2b00d24aaa627e33e4fca5172c58be13f0538b494a4585ba96cfaa65cc8751d1f12b25e17f19312eb5a3e4fd53056a3e50d4b2b60691824a822463c756d416f4ad1f54c2760ea8995aabaea0b3a2612b47d535d54518ac884a847d2b5d5490055a56cfaa6baa3e352aba7a90814615763d491754ac9fb16558ab82249e92a28d5d14916328d2b27e0e61752ce3992a1768981323992a51b162264f4a482ba55d136149eace51c44d3f664c704adb55fc2921294a2265249585b85b8ea0a318ca563c2c695b42ba855d1327e31a4fd2b59431cc558527
private lemma k_H3_96 : ClosedState 0 238 (0x40004000302000c000400000000000000000000000, 0x100144504d31f0490000000000000000000000000) := k 8 16 0xb9a3e1732fe8f83aa266084f8b391321ea281ccd4825c61029db70c47300e8c2349124a848c1d59481054da5254d15c424e43d5b06544d810d708359c0d2158ae90613f55c20d672ba568e08ab8c3acab8a8e24e87a3e18e3bc3040695d4c1574574a5ae21c8408aaad8b88ae9760ef27c509ae1673bc4ed5d43c27e41a46a1af23020635b35153f48425e7b8484979ee918518c2afe2152756c0a3614a50a359416e5bcef048c695bcb3a7e4bd4544d6111f11f21e77812a6c8559a2ba94b57416f18e89a3ea9828a56a862fe5bc03494a24d752b55b2968fa42988639531730ab14668aea1a522427c519b2c286c8790795d4176c6889121365a503b9b2284552940816846104aa4211e2e5c90c15e48921549
private lemma k_H3_97 : ClosedState 0 238 (0x4000302000c000400000000000000000000000, 0x4100144504d31f0490000000000000000000000000) := k 9 16 0x2621f42a645822cb750ca397205d28c246b09312b40d44f8fa6c8b093b09dac2364c12241026c81958d0d94fc47d4b5b43054915309f31c5584f8a30ab24c305231cc1210c4d90d11546910eca8a1985035182a4818aba15a31c28e48cd92ad315d49504c4ad0c41cc52d791020ee2ac2423995a6c8459323084784481845d2b44f8e61f4c10c104a98215215ab59320874fc2acc10659ae548b96340b94846d12abc8c205c9025583495a1464c9b21532d660860a9212313227c2106b30561011625c9f14e3487330579224650548da0e60e6499320a30e64c8348652a5a10a908992b584611a5182485a122424639824c7319130a4a8992b407320c990fa51830ad2912559b222805d1ac7d1840f42040971747d634612a40b215a146908c24a8519026c8aaa284ec31d432b60d42102dd2b0990a32e439a46b08c2628a28c716d32227a988ea2d25e429443a7a13d54c9f95d58c8303bd75514639760860e632260aa614e2dd71028677a8a2dea3a62ba81065b91f1454fca3ace43851543020d4527619aea60ca30c094201cc67124a164459ca193f0c58ea2ec8109fa8a33ac22ae16722c51a864fd853dc25c1745a41094aa285282144c8c14c5451940d28f822457294a3956152079152c48992842acc131d3d4ac5d497828d570b70b722c518bb3dc97a8608fa625852b5145c44f82849f0874acf74fd230b709fafe2863bd6327c27a54850ca9142a284094605d204584a5364bb01cd5754c58458499284989ae89821c9d93d1cc5c4142398814ac624b4aa6a2810eb382baa9b1e59d3d50c4ed7f09509918298aea638574950ef18954d3d23d0f0d109f28e172a5a7e27a51d2b13b039a7a28c08975d3d28ec599931d5d49d65
private lemma k_H3_98 : ClosedState 0 238 (0x400000302000c000400001000000000000000000, 0x444404d31f0490000000000000000000000000) := k 8 14 0x58c24eb0843abab997b29449ca982b452aa63986b93b23e14a95819ca5126c5895ac2558a387504a95625ca531d7501961a94aba852852aea6398a13e23e4984f88f86708f92f43c93294284c55144fc4280ba42a569784191f2420891744990a093224755d421c21c4bb3e1063394a558ab81ad1f226089a8a54c5d0b19522590a1d57509f91f242448338ea5291e095ac6398a984855314c5195263afa0d762c156958c554c1ac17558c7331c03158c730c70ea55b8e338155470315d407748498aa63992688819c19d6d0c411e2ac850730908439263dcab11f31c670c6a42a1b4a528be86b86bafa90847c908ce6380771cc93485535d54d
private lemma k_H3_99 : ClosedState 0 238 (0x400000302000c000400000000010000000000000, 0x444404d31f0490000001000000000000000000) := k 8 15 0x2428991f54c089a86a99610842a444976016c2554c531ec6598e08511210a54aea0a54ad852ac0752b4508960891429594a398a280732145d30468aea4bc15b29e2e89591f58c73106d88a28528528e62adb114407328460a5649c31c8f8c882145d3052b55c5152f61447c95895aa60a2a564855314c23c06eb18d641952be8418ae95315d0d0aba54c3b0c70ca54852d8119d631aeb587b82845d1452953f0c0ac654d2b1aea185281e4a54ad614a427c538b595208b0bb1124293e2acd11820660733dc3c84a050b4a12844aea2e83086a09f54c0a954d1f24e4785494308314e9590f4a404196eb1947304549564281325846108716122c5d9426398a18209f104448c150c650842140892149f08b2acd101ac4121412950c6b224c112b05596e609423aaca1420a15ac5d16e23e23e14ab489213223ea498eb18399210a1a4249cc70539060418ba60b0a94a1e51d4d
private lemma k_H3_100 : ClosedState 0 238 (0x400000302000c000400000000200000000000000, 0x444404d31f0490000001000010000000000000) := k 9 14 0x308a512a14a2555328a2a8898c715a3684382982994a3a821c31cc512a888ad18412e628da2c84580988702b514a50c494a30a8892a18a3688d1240c72954d034a129a618161455294174c54a41854a455c14c251262a82b295111e40938ae6987b27c50827c4b8ae0610f25098a0a2a56948d62e831cb28c20ba0ad32cc710a53825c51a567b94a18e02498e9592958c9f80f647d53252c283d8ce538478d68889f91f029d1f54d0f0a715a6b9264c85692f24e129042a869092625e88b6e0f20c719d210a6a425149492623e214242a9aea049574a514288a1e063ae6252a185a541614a50ab8a896b575851850ecb0a6380c6c284a55ae634d114ac284282308248568f25094a15343c5d82144ba1e0a51ecc71569585e44bb0a94a22b19120192344a88f851421064254492b44443bc1265689f54d1324e1115ac49c8f10612a5089485d1212524995a24249ca76dc0329084849309f54d1325ec69ae0832b41ac9f1290a115ab58ba25288ac606b25c2142841d43593eb58ba0c719c4a42e895615114acc118d05d89328429a9093127c5f4ad54c04fac6c290a21e2c643da509300ab294a94821c2495a02521c33ac60ea2952b2acd1
private lemma k_H3_101 : ClosedState 0 238 (0x400000302000c000400000000000000000000000, 0x444404d31f0490000001000210000000000000) := k 9 19 0x1b44b91a24e242288652149f023c63254a7022c47aea3a86d10a5682b8075124369162145db3e092a8956113444a398e16e3142adb104f94109f14e888b7614250a719c21eae889a424bc930dc24e14c358358c21b4ab12f03a8ca2546329c5f05d52123c594a2a522591204ad47194c1079042b52d0a620a223c55805d194370d312d2b153485a11216e57d08909091e42a820c1515292a410f4a463b0600b25462ad20672ec234114628ae2ad2908b07511a2b8ab31c410478ee1e41dd9503ca5262828929514550314a28ae02eb0a628929482998e259422220ca958b49454a431d270368c609624ca90c50a2508b717c4ac50422287aa63bd2918931c412642143181dc610f26281946110a498309ee02ec571dc3db4a5140ba2547702e92e19c75154248248cb11613231634ac68c2a1e2b8c74a47928430a4582e84aaba3a81748b019c5d31c7718423c06367cab2522e90a02153447c33a2218e0ae93f61c2725e9590f4a47922410621e49a620ba86a3281dc2e84a44afa0832ac63a820c29495207504784f8572247512414c248ab1848b02eaa60478836945905d22529214d12941ac28c9306501614446531465a524283b91118e3c88226214629c28c528ca0d624a52093a76528a331c6107b0ab1b4156ae8108248823686125c19c19c612ec32c3d8908614a40848f1e48905184a06b22c6598e06722cab09704a88d19c314750ee1480c26298e0c8aa02e88a22c1dca35145289205532c458458154a510f314570a71252902b23c7928408a07728c5d98a0f20424494a6388f2a423ea981848b14655821e2c90a0c20b2428a32952934487
private lemma k_H3_102 : ClosedState 0 238 (0x4001000302000c000400000000000000000000000, 0x40444404d31f0490000000000000000000000000) := k 9 17 0x1310049195a156c98b526b822583049af62ed1353c0bb5bcbdaba9193f6741423058526214f1021955d2c627eb3b1a2de2a64fd6320c59c2ce226a7b0a4c56312366cbb0a59462962a653d6d4850f47c5e465c770c153d6509f0b1a9e4ad8d0b690a234ad059d3f53c1de12120d3f53d8d1672be0c1a4214ab796753caf8b3aa2c695a004761da16dd853bc2cea7a426b89f8b38ef60c5bc18759d6f60d4f4ad9d03dd530b79ee9fa9e14605c9164c9ee95aca05b89f5bc54cb1aee7b808ec295aafa76a185085b4aeb1a5690f0c695a43c870509763e89885d81846725ca11020c212b594ae94f15c21e2b86524c256878f6d994a15a1de8994f03995a8f86b9710bd9a647c306418a3594276c3aa2958544a5a3e9085957b2569f8ba1212563089586252853c10a32aca176152328853bc2dabd92b4fc5d15117947d212057d1671765c46b85a59d06109214f2869890a3156509716f2ce508a90b910e42aa29584ec570b78ae29e559063155d14b0b7a82b699110f0549062a8c56749da425ba5e13e0811054104295a27d6d26212127ea7810e3dd2153c98b3630e1ee3125ed2153c98891889866d132469093f53c66c53ccc97953407addaa257d43097aba98b1a5682f84bd8b1cc25e4c8908c383d4bd4304bc995b56721c25e4382852f5b44fd8b0bda823dc9faceae85b85ec34d8550439234d7b5f5670d31467ba9e958635432b612f6a4c6ace25e48d5d0d30f60f6a7869aba958c735c1a69082cec1a9e1422255d4ac0bb5452b4bc3bc98a9687b3a0cdb5295813244d7b2fad498d504264548958491842645483e8158c22a4a11141323090a15d35c10425e3dc670762e8d490a95a823059d05b4a1a5653d2f4c4052348779134c5795956b
private lemma k_H3_103 : ClosedState 0 238 (0x5000000302000c000400000000000000000000000, 0x40544404d31f0490000000000000000000000000) := k 9 17 0x16b5c408327c5b9ae5c57b02b4812dc51aae0a91124986c90209364455c5ed972cab58e6ae8b38b39575f53f4bc16f1b2ba92a2a22a26dd9129e8985855714756c5ad315741632aeb094f44d3f48c1472dd670b293f28eb390e0e60891942101294a4fc990295635bcce965684f705ed4f27eb385bc6746527c5b81cc9713e6982240ec7327cbb02528cf75ac2dc30a318b90e62e609f1aed399f2a2c2830a52a7659d612dab79ee1655eccf817c955bd470264a5644b68b5828afa24632818c232ad9d0085b758c2556f5954f5d408728c418da106358b79931ec1763dd8d1b217635c4389125434c8518929481013e318872ed2308328c650bb0508572de4b853c5d27cd309f14e918a31cc29e5188328e02444962cba88220d232ad2f4ac48cc69471511472cebd89db262ca5456f4ac52cef059d2f26277853c122615732da4aa46a98544a7a8e0735cd670b496753c0a72cec292aa9851c875459f13b2a22cea9b262ca14a14a5b92ab7a56ba854c5d58533a1935443264fc730d2c29315c4ad14f09f92f61465d315c431d9b2ed4d1852ba1de97830a56a269faae8f82ceaea5653c1b93654f15117153c544de9235cc096a995f4ec5d095305750b394f2b448c08a4489144c48d4f35d570b72ba29a29ab395d66c29ab395d02dd512eab58adabac695a2462ae59d4f12344cd702042ce1f90e2ce31c735ad5112f5752b6744bca785ac59c9f882a8860c83246a795b19c1ee8985d8d753c93054d2325ea78a7a2612f3dd2b5cc15a5f45ba5e5d51f5b521
private lemma k_H3_104 : ClosedState 0 238 (0x44000000302000c000400000000000000000000000, 0x140544404d31f0490000000000000000000000000) := k 8 14 0x13115f028c448c10e4269021942aebe8c6abe778af85c5675f53f4bd13065d1354c0ae0ae448baae6bc85d5792b6039aa2b985bcbb8aebc8b8ace56b0a9d83b88317117651cef4bc2a2be8614bcae2545674fd1f05bb3a0b0912cb8ceb1aa785d96d47c1436352f034d9b24d4f0d495a126a7a3e23e1022a60aed9b12584244508c215b43d5163573085061254349b29882ed9d02996b2ecc3ac29f85cc102c695acea769086c832e4f8e6c6827d8753c2c290abe2a61b202a926c3a9e90a620bb14a4185bd3129e90a5e10e1635b414631d9d5851323e10e44d4f4fd23
private lemma k_H3_105 : ClosedState 0 238 (0x40000004000000302000c000400000000000000000000000, 0x4140544404d31f0490000000000000000000000000) := k 9 15 0x90dc48c2ca7bb12524a50b194f44c043a46518cb44d1f0919ee958b8a429f831252a569d85249115b10f0ad95a2ab2252521090951224246488a78633dc90a920c215a48818291993634556452b04ad1f28e9195f01523e94a06218418421214a3595315d4024d0f52c9fa422be89a6200ba3e8ad2a4509761426294610e0488ee3993e024942305650a511cd309f16e3d8488a8942519ee0b39768785446b19d2255715115128d3f4852b5ac06b9125da9206b912a494f48c2ba5257b051a8e4ecef47c53c2e22e8f70ba885174608fa13f5244948c1f45449103e88a5094695822485053c455c4ad0930a725c6c82a9421732ac4f9222e82424292230430aae94f05cdd11445bd716a410a488c15d423062aba2e2a49b291820cbb12b25c15a268418ba488488d94c421e18a42528e60d2069214510c21311440ee2b521184349b20a223e5252122427c20c1f4971c12e2448ba25643d47304650152558a34ac1ae2b46b0da5b8544b4a563bd470e409125c544a32e695889a7ec4844c530c29122341b4550ca56ae25c80ad176bc895b3a8f8b98a5b3a98842a92908024611b20ae3646512b0518ae308d91545d2052f
private lemma k_H3_106 : ClosedState 0 238 (0x40004000000302000c000400000000000000000000000, 0x4000004140544404d31f0490000000000000000000000000) := k 9 16 0x14305dac29f835cef0bb4fd2f1430b5ae6a4a1e2860e6a8830851c879329885b982ba84c84c84fc991022859d0956440e6248418c208240ac20da021584615c56721c0672c22492e0ae4f850ca10a193e4b85c94e2dc8b1612ae5584f813e39a8632220561284bb14929e12e2147316b54c7b3dc29ec38b594f6bcb4851c9f14a12e4084b97269810e4097616e55a8604b94227c5d04909f94e365312c2528e69785380fa43816c8711ac39520e6509762860c20d90d6b584d4c57512f1870d96bd4f60c65c1515adbd60d6720c1320c57517501cd6b26454aa22893e51a5619f5d41712ec53cd754c3dd4950c29e6080ee408a1ae25d818b1f5a95ac176a88c66ba929782c6a79575d41312a2a38a1aaeba92a1715842a2b1ade55cf70f714608328c2ac2248703b02319c9f2ec5b40615d4870e698b2e35239668d61292528fa18b39668d6114f524491490be05127c102c197b2ed5118d2f4ac5c44f85ec50dc721d2b2920b6b1a5ed2b3dc041902b092f2ec2849f44d3f48c2a29582f658ca794695851a929882ac69a560a796761cb7a5641853881021d2b2922e95215629cc10c1284bb4bc3125452b55d1f
private lemma k_H3_107 : ClosedState 0 238 (0x4000000302000c000400000000000000000000000, 0x4004004140544404d31f0490000000000000000000000000) := k 9 17 0xa9041025c832e45495a2346b1b428c3593215716b1ac5da564c444d3b6840418c2b091a0fa15a399326c812e2656721c156d29ee44c30655d8548c4ac8f81ee349566c86146b12f095b5304585212240c726423e898398d7225852b5510448ba0fa4c821c2da0c9751f45d048561084ab1322b4d9090912246246909561022e4a312f2a224647c2509701ac834ac879462a56b0d744c99011d611cc548398b92641165c902568c209f14e448d90918960f6b98d935c0b64483d84ada1224a91563e84f844c8b48c733040842b42512b1495ac4c51304c8c11ac264936342e42b4255e461029c4fac21086b873304891b46502c8fa032558988ad0c42425584ac370570270aedb85d89753c73057322204692b408fa62ba95611609324639869484ad36431c164a32646109f07ba56a3897834ad64ec2628f88f9492629195617614c246c8839a6295946ba81759b08fb6e5583180ba41af2a888b53c286bc99160cad2442ec224b995735c3e820431846926398319225684886c8e64f8b7304950a48ef4bc525310548fa2441222f89f1566c8a4aa295821c479523b853c3903906b09712263881184a90418d62443dc812e427cd9624714418909520fa2e4246a499153c9103d9721041063086c8a9074209021312a2308fa03a34b1200e4a305d8a71f4a906b2e58d1842444082e523081484ab09127cd95842107334a1b40e44686d2a40ee1061dd8d18418c4bda9121246bcaa248831c20d611840c7484612540ab1a4870a320c3b9226c95a11315c204102979131f439b1a1c30ad15d790e40610bb254732b44f9b2608aa0a193f0854906301f4b92a42505385390e1e8b58ca4ca5604b2e49185c8a905caea09e5b4c88b20e6208fa0512e45191a4c9220fa25e48d750224b95d44bcc696f0c7172a194f58421484c5
private lemma k_H3_108 : ClosedState 0 238 (0x40000000302000c000400004000000000000000000, 0x440444404d31f0490000000000000000000000000) := k 8 13 0x2762629191f048c6706889119d31292ba88fb2a90828d4926208552498a460811a2319412628f848c93093654524a5484262ba89fa4288b161a2294164688915d4484f7027c33aea8884f8ab09f15aba8a54843dcaba4609faee4b95747d6f23c11f10f4853b5cc6544c57548c18d15c3d8ee194a30ab898aea3a8bb44c23eb985057548c028b1a2b87b1dc3294619609fa829397689b1605105da82c28ee09188d57541242448909312b599015c734ec2929d93f4844fd23173011f0cc6729473246ba9134c56f31c185444a4a760a895761455d495049fa4624627eca8a081e89f4ed494841760d49266babe3bd954c553
private lemma k_H3_109 : ClosedState 0 238 (0x40000000302000c000400400000000000000000000, 0x440444404d31f0490000004000000000000000000) := k 8 17 0x13f11349c14644d8d2b4224509762c61671eea191f4fc3452f0550c20aa184255052911f2528882ed2f5240835843b8ad364084b58390165312c250823c532e4750b0b064886509094158449d310b090e1e5490f4244174770358d1210299215840cd6f23c1d42623a9223641e48931c112d6956ae850d7f21e05d27c69890ac22b6a991e0a608f14cd91125580c468a865c90aca852c664021634ad0b943d5b05bc9394f185a157c31c5cad69084981dcbc91e3a8d09993642acd1575310ab25e48447c939a21c92240a2ad92f3645383a122091146cc98d53c555241272b428a82445855d449c1769391f28c127584814bc14b4fca9a860ceb365da5e9482929da3e4a511020c14e1e902c695a1232269f8cda865d89d869040a5e50cbb12f24e87a9290b4a24e093344a3049d235852f058c9f1612ed4325e94843d2f12744d3108550565
private lemma k_H3_110 : ClosedState 0 238 (0x40000000302000c000400000000000000000000000, 0x440444404d31f0490000404000000000000000000) := k 9 14 0x1270816158d0a10a7942b09a5050ac213f585a50f4544bcaba9485752f4c423e5c8898d904118256b0a043d794ed1f44434416b164289516d45c5a90d12b42ac915753112f0b950414614e28cbb13e3e82e5710a78b58aab89b2544ad0a313e48a6290aea1560fa5c807b27c5191621cb909f224790bc91216d2349f131282568568891111f4349566084184698213e248a3828d692828f84f8688b928c28d2f48c2050f5241842864f8a35ac28d234a4172265750d11e460a62b28ca15724e0252b51f5fc48c939ae0438ae8d212afe0f753d3f25e13f70c4fc52d7f13f58cd950d2905fd4128691814148c8f9b2c194611297a9227e0834fc9da3e4a511048c9f3441234fd27584081525270a7a7e5752323ea08614ef2a611317677a8207b976a191f4fc97a520ef28c5752f4c56514112129c4849f09707ba4248c9f012c732245689f54c8f006953c5323c484ad3645ec19d4f1312b49107bb0a449560b725c5581a6568b725c558a766c28297b0a25e14e988fa16e2ac48491b321494855350cb95d485
private lemma k_H3_111 : ClosedState 0 238 (0x10000302000c000400000000000000000000000, 0x4440444404d31f0490000000000000000000000000) := k 7 13 0x3a9910b0a42be80b2da8ea1b51d4504a5b8200a2212202c8912da568026c8097a86919b256ae21221566ca224a8505230bea464ed4f17109f25489ade29e52421c278342a890a0b23a94613b195215f412eb789d839091a9e50db51d57102b47509535cd9504ab0286e08026c8094489b23049502548b1460a30943c8ca12cd91223a98eba81ad6f0854a48984a85bd2f0a928cab0548c10d4c75d565
private lemma k_H3_112 : ClosedState 0 238 (0x10000000302000c000400000000000000000000000, 0x4441444404d31f0490000000000000000000000000) := k 7 13 0x2ac146b098e037ad39ae9180b7104852ac40a56b08c161412a054a461a98a638214529b255aea2c212314611234a6c8420d56121c242b0851837228aa2ba9852ac21cc29024285198abe84ec0e44848918255aea13e0d15d425650575146c595623e5cc918a331c9506390e0920c7124950571e4892951107b815228946ba89782881945106d4bc51842baafa0951ee95ade5583057531d65
private lemma k_H3_113 : ClosedState 0 238 (0x302000c000400000000000000000000000, 0x5441444404d31f0490000000000000000000000000) := k 9 17 0xbca3e9d92f0d905e51f4ec14748c5d8c697aea4284ed7509fa566389592f09da3e4acc711eb78baaa64a818e8994b4fc16151cb79ee0a355c55ca39eea186382de5c55328eba92a8f821416e548a135c48aae47d1348c27c7b8ce97b11f018b225b56f0d754cd90418955d4a305d4891612856f12351cf72ac049244508e603da223982456d0d3b3a44862d9d6457525405124454aea05162d6728cc700a359cc72a64ab0a40a5619d0438c1912305671674fd851672c25498e0584f75fc20cbdaea5580f6b392a09111cb194663a5613b28c15a4ad8531d1f49c23e2562b63ab220734ac48d432b61121ae358f76142226badab7869c286c2b3e9595b584ab4bd4100baaa652d9133ab9a3e53c53c0398fabaaa653d9133a95a7615129e55a5e08f33e448d90cda7650c3229d9436d5610c10639120391220ce44b6ac8aea4a89193b0e662ae20a118a4a97502451f1114ac950d909102b4010c4896d57518ac884a819c9509562cc767541047c89862448898c9a562b62b6b892b6453b17501541aa56ba895ac25e53b29652afa90888825ea7a22bc80c4810a115454895a220ae24ac212b3162b814ca104ac482565fc16d613423c9420f24095a051a1e53ca9a762ce9fa22c289d8256448aeb099d12f1612229d93f1130ad0933446c90e13e2246083d86509d8b24f9a23e8608471a6398821b20bb4bc9f9a227613e08e519a2225110944ec44c89020952408f2c290a1522565059d08790a2a2345852f29782567ba7ebfaca1120a9215850a304712e13b27c52ac2448a948425c27c6b89da9e3024ed2b584a131529
private lemma k_H3_114 : ClosedState 0 238 (0x602800c000400000000000000000000000, 0x14d31f0490000000000000000000000000) := k 9 17 0x1d41d48108b0b728c5b45447444c8e8fa11d4acb9113165125604d712b15634cb94cc5241028e9ae1b5185495812923e96a10e012b02998544812d4d704987d03090252a6624aa0a3a24a5cad207127c898092b08715dc1c52735d2d2a412527c4944fa3a4884cc9791223c4aca7019533604b49526b824e10214e25a660f695a3a3e89989584489912e4096a6ba526082925457d4cc4a54f052aaa099a5e4a54927ebea4e0c51255e4aa951505130a8a9e2d6958505b3175684126488aa94abc8429614a5332928e89583182e835d772145491e1275cc6b4cc10a3e8e614e14ed082ac5390a5282a6958a613e8996e4585480d6308308c624a2595212b12cb725cd3055d551d42049114f14f24ebf80d4d49221d4614ac12240a0e51972012d3328a8e8fa0899272244793e2ac910a715215240811e9992f27c539266b98207528a5c84cc2be4fc535fc9f044aa64a4bb44c2b64cca4afa939429081dc5dc4d51322ca914b04311c3196a05ec530548b513c654cc18d2712d17d4844b5492245f451448aa2112a492a6b8488013d7d35d774cc8f10e40818d5151cb92ac0754a490a9e14721c07710e40aa248a4e13353c2a210290aaa3aa26518a38495512422560e29481c49792690ada25625255ac66b84fc63095ac60a89291756318c7b08712251a4e4f9b20d91225184d41462858709c871220b593e1a60fa51976438a54a44fc2954d4852709322a58c154c48d31462be0bab7807ca30910fa4987b1ad7f15f11554494ae24f89483b85327c0723e889284bb44cd1
private lemma k_H3_115 : ClosedState 0 238 (0x4602000c000400000000000000000000000, 0x14db1f0490000000000000000000000000) := k 8 14 0x948b89272445f51311308520c48498976129484098ae2a7945484d71492449f017d53d47175310525832429390e2e208753c50c7d4a498a265180532553124429e5252104ac0b5d49535cab36406c88e49c909469882629a8a8890a7e4c52949c87048853d711b24a4bb28c26a9f8a795f1dc4fc56d5149c5b93e0e60358922aac2264a144cd11272820d716d291b2055a9e9486c9a2149049d511d54f4a429e949b2c1851c29cb74c57528c13ea8827c891a29483446b4c46ca260c0aaa1c54f1251aea284fca1aaa2e60754c4a1872a89415f45542bebe824ed8b1eaa8e294a425c898813e6cace11e03da9e91894a4e4f84f92e15724e4494e909ae1412fa0831ac498e6282514d727c0be8aa39a52508b544cc1
private lemma k_H3_116 : ClosedState 0 238 (0x100602000c000400100000000000000000000, 0x414db1f0490000000000000000000000000) := k 7 12 0x1a4146629720792e412229875063a7e57d1302c2cb9515353f0daa664fd2949c13f14d7d2e298afe4f89385352721c49c9894a24a28a4c4a70ea3520a90bc6a4e68a6a7927314b94ac29a938938890499124a47d122898448198898f240931294bb
private lemma k_H3_117 : ClosedState 0 238 (0x100602000c001400000000000000000000000, 0x414db1f0490000100000000000000000000) := k 7 12 0x2541e49f04aca796e08913ca70852a417757c525271ac22c8919c1521a46b02f29c8308394e2a4bb4747d031c4b849c448f65b96a4a8524134d920c0aa358419b24a8989250a29062a24a9b242823a3490a0412144ba8a4493e23a11d5d48524a5484a46b0f20a2a3a6dd670aba9649c312af896ad2a4b525848907b1169594e6b81a49711112722424c49c890d2b483588884954423ad2912a493e17d0b5474892ac91
private lemma k_H3_118 : ClosedState 0 238 (0x100602000c100400000000000000000000000, 0x414db1f0491000100000000000000000000) := k 6 10 0x8e8d9020c48a9a445752141f42ec792d444c4884756129a131625511d423a1c448aa25a4b51271874755527c0a09162a848aea3a815548d4d23a438912d4ab0948ea224a5
private lemma k_H3_119 : ClosedState 0 238 (0x100602000d000400000000000000000000000, 0x414db1f0591000100000000000000000000) := k 8 14 0x25e2460842da6259b2ec48d555340845d848c175557d049c8721423c4a47128c10aa784cc91aae152102088820bca320c03e82b17c8328c54a560a69551d462a9e0e2988a6a8a4f97213320c0c62624384091e5d92a02086519c9692a053cbb25444a664bc93042abe55c9391e22cab0851332623a82225a8851c551098894aa214d53d1120c2e2ba8a7aa2498f22564584a5074b49f0634555540a8a923388b5dc545275f4a935c2a625c9504a491ae25ad4f0a193f53c7512d17148c949765189992d2a513
private lemma k_H3_120 : ClosedState 0 238 (0x100602000c000400000000000000000000000, 0x414db1f1591000100000000000000000000) := k 9 17 0x55862baaa215619d6915117529a585691e533045912a084f87909785589f5d4a691213327c528f2a780f2a49332957735c14f554a8b7229e146b0a6614f27c52912898174a7912055ca3156a1a9e14a938ea14a49c988538970a76cc224a520c2945389695823c4b9561251d4a514e6b828c6b04695628c430a519b0ec05355462ada5d54309714e2247d22d1d0256418ea224b708e94f25e5b92e02dc8311e3a83a92b1ac8b12e4f84184b4851430b715750c96a5641c830aa842478ea1aca311d12d4ac0fc8929c7902248b31c0ea458972ac6a41275149f8fa020d6b1757524ab49294ac28a49d2b41ca700ae9594e1ac8300ac872047528c61075088ade2a80189fa22458062428dc8aa9580c4852241544448b07d05d2222a801916ba9251d4ab017841c8f0fa29849c988aa2f8ea1aca3244b906bb1a3025545e4309ae2f2554a55142fe4f8ab9ae1672ec6baf228aa88d8aaa8985454528228a93830e91852cd1ad669a4e0a7883b52b5a8a95933584112959270939492441e804b1ac62a4e2d695a8a1275e55515430ea29552956108431a62891828a109124587961c4c4133555a12257512b0830bb96b0e4bb03c87e44a9e03286b35d8f2d6af80caeb96e28a24e4cc111123daaea890a0851ac55ca78a1a5650429ea8a62c489885052304f9ae9987e262bbaf21335d4aaad238a3a12614108b53c4cd276751d09786c47134c2cec69615458f292aa92d4a424657c83a660449a6a4a5e1a60af9a6a5a6625e4a5491930bb34c555234fd2706b92b1dcb0949085545315f4a9
private lemma k_H3_121 : ClosedState 0 238 (0x800602000c000400000000000000000000000, 0x10414db1f0490000000000000000000000000) := k 9 16 0x174a31445344d5632041462ac28c8121c4d4be922b085349f1ae608226b58438d704ab0a8a087585490a38852052504f9221062e4870910412e408713e559062556728c087172c4843aca51a260654954b4d452c10e1948994652d355f40ab2048705da8a0a29a8a293560ca307709912a44a96a6aa21022e42041722646b1761a8d48ea4883c96a0410790d91f4b521c06a9a8b52442ea48972a68488c14741b29aa5a68843851af20e621c488d61d451c0ce28d4721c6b85f4a690e35d4b0a9146899b20d953414e3389782c92abe897aca6b8a6a266083a826a488d6364d11894acb94c429625a5a9a20a48a12ec8109f8e226a1351543e90e0812eca528d61063c98a5ea7829ec090e4bd3f09890225ece89f9332aab0a96b481e889035cbb53d7f0ada2608226a2a88521c44cd7585512a41464180ba519062349f0a30b384d56702a9023bac65190611a09ab0668d6702752c979465d803d8fa31427072b0897a6238846851ad625a919a24f90e25e6b84c8027902a8aaa418594be90e5d946899b216a0b720c8e8fa0831a52644bca72d4d730529
private lemma k_H3_122 : ClosedState 0 238 (0x800000602000c000400000000000000000000000, 0x90414db1f0490000000000000000000000000) := k 7 11 0x1a22a4a284456952d3105d45a49a8b493528c26a4a92f2acd918288a624884b5470ba9469582a491052c8727c22248d7512952ca33654f035a561314ac969b2a29720a796a50417d53d4d2829992f0264791b2b0828cd9172aa842a8296a221435d444441b1a12201b31cd95541412443e976555335440971352be488831ac28cd958c052ac25b58d14b5dc770d931cbb4c513
private lemma k_H3_123 : ClosedState 0 238 (0x602000c000400000000000000000000000, 0x80090414db1f0490000000000000000000000000) := k 9 15 0xa89312e4514ab888813d112641631e45a93e2acd951c1113042d4d951c28e88a56ba80652ac4fa8e6c804f89917231ac688a8eb390e1720348d6a092930417610e1324f8bb58c8309f24cd952c444296328775b41732c2448d9305454bcd7032a6a504081614830a91065cc022c2ac232827c8317644a960836443658550c1461ae32a961292c24ba861714c5455bc2e2a282a439982a089185ad5552d1155c08935cc10614a3584ad9414a42f2ab8a0a6a88a5e8985b8a708e9a623a3e829c7b1a65caee1293046c84a5671672da328608d958427c92a0e418d335c0a7a224889694a98829e0cd7744409924452a22cc85454f4a51d08e92d30416153caf9522e529096a8e6c9ae3c82a529014c794440168fa222479b2345754c491028e2a89591125c839b2a781ac549228e8256a8949365452e41725492d28a529460aaa965352905044b5652a45ca522526cace04957154431d4d4443054155c3049a827c4ca3a26a5c5111b2a880a63e8735441ccc14a54f01eca31261a732652ca30a927d670935dc7706b126182172208790931961399327cd757d130279ae06c8650ba98d59cbdaeea38b994953cd7226888292bb81e41e44f5a54f35c2aa96a269484b4c122608935d455052f01cc9f14e6b8910524790610fa4caea44d3117500a313ea7af23ca3a028a9e3ca26a8835c730428b535c52a5a4c84755125a14f28ea881e46b1125a86b96e29d75039654c111328511014719d112465589191128d7508892329e0ea11153d5124c9f14f25a0674ac91825d474b5750a3a22979566b853ca344cd925533
private lemma k_H3_124 : ClosedState 0 238 (0x800001202000c000400000000000000000000000, 0x54d31f0490000000000000000000000000) := k 9 15 0x2a841574968f2508992d431c2ac479460c723c94a964bcd904a4b51d40458ea10e3392a23cab09701351f17c478ea5181d43c94611e4993e6c809325c45a5a3c8498cb2d4a11329d88f92f11f25e6c89aa4208f5d44bc9a84f55318eae9751e41560ea664395d423c23cc755423c4aa6a6c8ba80e497574c10254d906c956478c75d5154c491099a4207536479053058aa64b82c55341c8b04548b122588224588fa909562560252c43a81f4873656307d48ca3043a5a0d95c4630c709496229e9093ea98aa84fa4210a99822c48962b195608f1623644544d29e48812ec98a63460359a2c2ac62384844d52c9f09f18e2c6a58ea51821c47b4e0588be9592e69a76181372269350ba9622c2a5a5a1494acba80fa0990c6358a70941792441b1d44d5d4a3455312e41e423c1165298e6c810eb09465c8364a31322c21161511b22b946288204cb24d5504b8fa1b23046310eb192214229414420412e47972aa80fa409b212d36462972439464189686b0b39724b81449114a05bd854b498aa6458a331c9f05455d24447c0850863baa625b120960688ee162968c11540935dc7718e4884b4909425285889121d791e41463b9570588a554c07d1dc4790e1061f4a509a8ee58ac240821ca531cd92ed13
private lemma k_H3_125 : ClosedState 0 238 (0x5202000c800400000000000000000000000, 0x80000054d31f0490000000000000000000000000) := k 8 16 0x488a12ac29c478224ab24426202c449566caea13524a30e55d3b14f27651d2b095a6a87ace438c38411811cc29c28e4b8a75848102c81cc6327c538f65c8b787d13325c154912ac50494824ab0a8e0ab5a53b4ac29e03dabe4f8975bc8f156ae84784b97202844aaee5a5850ec4a47d13d4902e54721e69a6ac88d0824d33246b0839823c44ade5f497055244ab04889727c5384484cc55244ab1a65caea0ab1a64b89991e034c631ec970b18c655825cb96142508f02f922558fac19622660b09295c411e35e4193e2ad5f4cc9a94153c10f5252902844192e2dd4f4cd770ab0ab1334a4931a69da4200c4915e4284154912c2a495614219c3423389212360c8931d3d
private lemma k_H3_126 : ClosedState 0 238 (0x5202000c000400000000000000000000000, 0x80000054d31f0c90000000000000000000000000) := k 9 17 0x2665bc6394619f5bcb123c31c28c29e3bc53254419b255aea13d04ab18ab92605a9121e5531072621496152b5856908f044b1655827a55d855255334402c49f14eb393d1cc29c8154c639320b10b407b1ac5d91e13b14cc48cead24a8a88ee2484389713e05bc3f17c9512108b5e43106b304ab155097116b496244823ca31e41262c43d2649104ec99912588990532a624255855d211cc15f5bcab167242a9a7614758535262a48244242a495695855a76c48fa8e859c870811160971544592258802aaea488791ec58c4d491aea59c8b2c42664b9074849f04584492e9096e26a50431e2a817cab1ec145991d425c838ba823b0a1284cd071f4b10958a092b5d45508710f60c91916629460aa941614731a60b3b0a02389112eba8a63d93e09f10e3a89702387d0998aa0c45311eba967244ab031916539622aa24aa4831d752a29a92b28c53c53c7b02f2baab6a885d55b5250f25690a7603a9565181889593b22d2104901c45f06327c18ca722c124972c401e8d61d5830ab59c4928c13b5bc3e916908da028d3b67427c518a604a0fa1c475112559164885189102c4874ac9d827c12b22a3b0e3ca3a2fa1deaa94908b08727c1e44c92e11653aea21e4cc9580fa28a6a52453d2b5d4a34c4b9
private lemma k_H3_127 : ClosedState 0 238 (0x1a02000c000400000000000000000000000, 0x80000454d31f0490000000000000000000000000) := k 9 18 0xef0b52923bd750d931c1291223caba015c7d1e44793e0732964a98e6c89e88f4b407b05e538a11e405bd2918e3c9420f248aba25a05aa4aea5a89e94903a8931e434aae9125082d4893452100aaaea3992a3d98e6ca76528a69491312429d82c55d4cc24c4b93313d09714e9da422c692825c17650ada9584b83c8ba92e90a9e39812ea79494ec0fac88ae949484b3a5625692902a985885dc50aba0d35dc5b5534b4b1a7a0538c63d85b845863c7d18c4b8b71ec5daa604d477284bb34d2b1211512429a85287918216d284284a52ec484b754c0b521c97196b1a9e12d1dc41859c9334d2f025c4b15324cb14cd290484b1ae69e82956d02248b284538e695815ccb4ccc735c4f434d3b04baf227a4ed2153c2ea5aa3e24205a94e588a4a429d93325a4086085189f4ec9693313d26603d82a9d92d5a42c46885889f5a47914f049a7a53d992f24c85453b26aa4aa64789685a82d5634f49104493e14e6b98263a3a09f4ac27c638ea2242764c5813320b11ec4588e8958ea0ca539460958ea5198e3c81d4a325e42a5a26a4ac352a68a8a6a9d91d04ac7d28c5241494ec9aaea3eaa60a9a9a458302a99169aae6a7a420ca1060d71ecc72942422980751642a8f21443b0a507d1d4448a63d89093120c9f364b9
private lemma k_H3_128 : ClosedState 0 238 (0x141202000c000400000000000000000000000, 0x800004d4d31f0490000000000000000000000000) := k 8 14 0x1331534f42a2958d2a76a485252b5a42664f5791950a8b3e5ed2b0e38ce9e94152449008f10c73544b511609f14a638ab0c723c911912926083988f3448909d9331f413e28cc75bcb90102d596f57cb59534ac9e89589d849a7abc820463a56a48f20959790c4ab0ab2944ac2269e9555e4256a8a92588559a230489096a46175584aaa2626625ad4a56256a4972ab862836819ca891e062559220a5184339a20912aca99824484185baa6049825c951d49f176a98e613e13e4cd6f2c2478f210a0ea2241123153b2824289122c12b03c1d8ea292448f25ca9e15315555d4125a0b09729693527aa582aa44a82153694caa920492ad3d4ad07
private lemma k_H3_129 : ClosedState 0 238 (0x101202000c000400000000000000000000000, 0x800044d4d31f0490000000000000000000000000) := k 9 16 0xa783d8248c20531ec1d4d31e418e27d531466c8574891b268813eae91248a560554cca08091aeab08bbb0e52c7d4bc0c5956dcaea2de1da82aa82a63a8fa9a84d5250a16a453c2c2cfae24f81535b5571f41416855f0b7ac2aba4a4b52b4ecb9024d5f4f41515fd2501ccb8aa69293d55c534ab88f0508b134c9341d330aa925524555354bc59c5bca493d57c57ca993d25aab8a692b27a1622ac4f59f0504d92946741c14e27d2b57d3315b2a60a99291e53d292af84cc96896aba461721572be95894abaa493526697ada1290448a16c59f4f40ca94a2d5991e4ba820cb50bf96aa8823d7f5d55d0bc9612e6a8a6a17154d3d4cc5844ccb0aba0d9585354bc1512ad3325e0ab4cca0a9a5552b53c30e958b78998a486ab0a4a3264cd3d022d6134c11d2501ec25cb0916a98a695818ec49129eaae14d09309716e13e2ba9589a45b0ea981f44b12924c55a66a783d8930999564a55d15725692a5e9d9ae13d276bb8a693b0554895ec5ca82054d9f2664f8bb24d3d35c5741462ed3d2824990e146050b2226ab38b75c49f021ca89162a2bd80754a57b28c65b0e9a9415542966dd2915d15d1531552e294af60774a5334d42f694a7abb976a78508968245332842665352d282bf97617324aa080e6145791e418ec4b529e8494aeac24f53b0638962dd330ada82919ae25a2969eaaaab84f4a1193153020d295ed4f4d49eaaa08954c0e649a7a15d5dc5ed534d4bb47d13
private lemma k_H3_130 : ClosedState 0 238 (0x4001202000c000400000000000000000000000, 0x800104d4d31f0490000000000000000000000000) := k 9 17 0x4987b4d4a68044c2f54c732523d8ab27c23a39ac69d828c2048344d4b03e94112b2b69daea0971269da26031d4d282b1a4651809f54d1327652851972a5ade1120f21462c4590969583c8d9050b122ceb48254d91723a84b4aca50c70b14ec9181725b8a358c830a6a6648c448a0933364bb44c11e498d30ef18e0792e431c428294852e541012cc716e45a761129eaa6898898bca7a9981b2a9a6a4f459c2c44aa9a4cc9eac64ed2b15311353423d3348cd704d477ac213263a7648c13b22cc71de12e14d6649954d1302a639ad25889d9b90a6912b489ab12b3a568eaae029cb154d69058ad20c726468aaa2a69890e25627aa982541466cb165582564a8338655d4a59b2284c74ec8e94a0892e66444a844a7aa980d9294432ce4a83c8a104b17918c994f4c706d14208b05a8ca22575254254b1364ab35c52c55452d532c43bc18e6c86d27c95a760f21b41e45541a9411b52b0312958ea3ca628e84956302647b1564b9626b972a380f29a8d116106d4d59f27c05a51a5609f31c13e31cd9142ae80ea5c8991e5350254d918a51a565282aa9aac20519726386881e4b931d3b0d151d6704c87d5a41e4b94ad1d1330c704b9625ca5603c94a59ca10953655d051cb11b53535d0702e4752940c7ab65bd3b26694851d6d15b15655d3b3bc5553535c2ec56c0daae8d14ec99a5209f4ec282b0a6a344b944d2f
private lemma k_H3_131 : ClosedState 0 238 (0x1202000c000400000000000000000000000, 0x804104d4d31f0490000000000000000000000000) := k 9 16 0x1dc898fa0219125584797634cd70ae8e6016257d316647908111e69aba0faa89ae0f2020c49b1a948c71e55d294a103a889294d10c70cb35c224a526418e54c790559ae29549035d9908f09f31d791e424c35932ba808f1265d89f54c638f234d690a78625e4494a789e94f5e47913226a13ea48a78a7a7a9189e96349431612444956979ae3365d42f28ea4a5c853d3518e89aa24889481623caa64ad610a98c735d510b0a8e0432c4d70d70d74a54f0b083b946a7a260ab35d2b4d42eaaf8a8848c989560fa5aaea15124c0864a95658854494a9e979ae12625c01dd9b15cbb1cc489462525aa2628e2a63c8670948811e4504670aca55745d42ea9894a17d28c9d8a394f4c4b904883a91e55893091855a56ba92a6ba9a6c863854d1d1f412b24a44ad20ce2eea79474c431d1324424a44d5d03b1752540a63c87d2c41d45349512323a9e827cb11794f55f09355c730475852c48154c27aaf94731c30aae8af92f4952935cc1
private lemma k_H3_132 : ClosedState 0 238 (0x4202000c001400000000000000000000000, 0x154d31f0490000000000000000000000000) := k 9 14 0x176018ca71569091213b2462be4ec93b12045b3a95927585211214c54914529221e2d41615258d10f674a706b2ad2104854f16a4ba2609320424c4c91e0691d4a72c52947425644829c55858ac2096c4a424c5490a7927484126909ee9485d824cbb2c424c638570658c75ac972b41060e25088d0be8ba282918d22461744902a95a53c794a405e15d6b2649f12923a5aa263983645e533246a084f81c89f16a624894841562054718e0bb92618eb592e1912c49ea8eb8855afa988076bc8d92240558be31d9b144156008cea0a4e01cc4b4848904a99609e8f712c8f18e4f84782a62591e4f85848f32cb1058b3a06323c41b422423452312655a928e92208325a48cef11d62416228413e29cf704f0d2224b15848f012ca71429e98ea4812eb0829c811251d09e8d22764cd7103498e5154109da8a15d4eca0b3a60d890c705bb122beb0a3aa4912102044ac247a3a3ca4211e5942c490a9298820c448a292a90822cbb141141484932b413e13e25d6123cb104192e5a9b20448924f8258938e612e40ace2762665e54f04fa9ea489393341c2b6a495f29ea186744758d524475435852101125089d94ede8fa1266351d03d85728450c9294e27d45058c631ec6996a7b826649b0a11617624c8f0731164f8972b44cc91820cef1eea1951585134a4d7
private lemma k_H3_133 : ClosedState 0 238 (0x4202000c100400000000000000000000000, 0x154d31f0491000000000000000000000000) := k 9 16 0x570bb09f1242bb7a948448162b091e161124ab52412645820455083184a30aa8e25aa528e8485490b124294815cbb16228c0ae51893098946282b0a520a12ed531dc0f23b80b23487a20c20c5516a9493e898e61465041472563ea924c428c27c1542b94607927c27cbb1a48f0d90d92ec459569a84b4695056102485756c55833a9096756c0aab0956de8418b193b0b095d4d4a0a9e09f132bfa9226a83b52349314a416a4484c85ecbb1464781f444a9255ac213e0f2525790d326553024d6720409c408935ac286b0850cb5a9e3bd672dd294742145d84b49a93f54498ac21760952ec4faa63989a93107d11d50449d3114f25a9dafe0fa50498ad60f7544b1a8694a264380721ad6f28c147364952ac1475848f1569e88783ca6a90823c890ab12a2c22544f8479463c82046b265790b09561432ac28c03e24956b0899544156b0809255ac23589e912b1a928e85181425d83dc4c8f24faa639a2609f0fa4788e814635a3a3e8a0b1655a4e4881a45044a5a51b48b03d8911e423a54449090ac22b4250750f216e0ea2c523484878aa04743d48c1509648821d3529e4c4d922c9f09d91350c0d68eaaa16298827c478d60fa08711cad2c47bb3a1de4fc13ec28a1aaa08f0358ae5ba86145410488d68eb3a1e87b841d7f0a08d61c5470a494749d2327c0b620cd90570a67b90e0d65bab65180248910fa908ea43815a51c751541549f000f184491d4368e21f4870be5891608b1022a8438da07d20c0ae2a9222046b1431291c421c81364a32acb9
private lemma k_H3_134 : ClosedState 0 238 (0x4202000d000400000000000000000000000, 0x154d31f0591000000000000000000000000) := k 9 16 0x9d8a7a6a05847d28c81162b381065848109988b24eb0b065183bd55028d4f584aa93e04ba9eb0840aaa559625c8b1827d6150c8789992b01ec9713eb192d59c26ab1b06589ae056a9e16153d5d03c95a7794608728c0d25895a5d87798e8981022156728c1620532c49f07510251a6a0a390e51a46a7848a7629e1744cc4cd4559c0412b42864ec4127d6721c16310c9712326a489626b81634fc8126ab3a4e0952ec03b0eea989a91e4a4bb1571232ecc72b418e3a88107705546120c810159723a83091a4382889a93f2c62a89a92522c91059d3518e2a8e65180e6419464ca26a081d4a30931465d85d82b45528c730555234fc3c820c569460a317d23c63a7e22cbb44c870ab18e14f2ac25c49b0e3381f44d066d5712926aa7a864acab0a28c2252514932b48b09d9334a47935c33aa2850c8b5542464cc44d3f58420c6ba8abe824eaa8d748c35c815040a996b53cad95a0665751d4ad102ce96150d352e52116726a2521e41dd3504a5a158d83129484871210911294849f006a40a82488504910fa4f962020ac64ad832420fa03520c48ac22154f0959569d894965514a32e464427c2c60090e08658ace48402c44948c7b27c14c44956278215410969412ca449562425a9066ba9217d2ac171154ab0e42b42b4ab35c1e410a3a9a151c4d4391471432ac13351d7126a1c893244a30ab07716f23c494ab35c5c80aacf91e01de2a83558425d6f67c8f35c3bc0da13a8208b50d352e5752c421e09d94524d7157c9a9ae0664bc95aa1a6a5ca4204796226a5697613f2bebb84a45d49ca30b89274d4c744d31
private lemma k_H3_135 : ClosedState 0 238 (0x10004202000c000500000000000000000000000, 0x154d31f1591000000000000000000000000) := k 8 12 0x1163883888b145470bfa7e256a38722dc256be84ad7d4fc4d5274840914fd611270b1a6a9f95a89850dbb14151c3129a87210a5b8b482848114c0a313e5ba9e096afa3a10f14c5d4ad4d52100124093528c4fac213e1025195a898ea0a1829aeaa391613e15a076a780ad11c6d5d54734c9706d12e05a56124a40a425d4912ac49c21c5685689f14953d7551c07d0e2baafa087665350e407d0d48703525c8128cb10b11460f628c0b0cc86648b146c896210f4d5212b4a7
private lemma k_H3_136 : ClosedState 0 238 (0x1004202000c000500000000000000000000000, 0x1000154d31f1591000000000000000000000000) := k 9 19 0x4fd610169022c400c8590147793f56c1acab28c2c40ecd325c28cc700418b020d61023a82044120eb381ae4d431a02b02106a0902b390e18f26a4083bc9704390251b0626a4cc28c4f8e2c8962050a765152b1de7bad209f1024582dc439025180bd9d029c8122c0a720450b3a60450c9fb1e1422345b25c366a187d28d610d41461454d48b50cb795a9080940ea694811b411d0fc3dac20470ae4082f6588f711c752b4a70448f72dc991424584ac7511626441817c8b16121c4ca6a1061ee14e1a820c928a63a90e31c8113b0388eaa781d4106c886a49481142298412dca302262384d0f48109fb223e84ac8787a13499058902928698c707791208e88922c4b15a7b96e4d4250d70d62c410e28cf7162408b70d411d63c991149718413527e1086290e44c8301b4878ea114a713f2424d49f036ace242128c52dc8b08d04d44b16e1284525cd304090e2dc27e44ca7906ad9463c81cc690012423680a5b503925c4188f1f4142097484284c763c1f9ae14e419021131ac22cb1234336a196312b0ad8f2b184d53f48407927c6b9623dd81051b0a6354953c1e418c4f8a114c4d499b024b51318120e105270841464181d4a30830791349f05f04f584a122c1f48391e38824e29c4791631d2316b0938d62c41858533ab09454d41ac50d2108b11a7b96e568aa0c725c5684194e12e264b78c284a11620d430a78f750ca488996b0f750c4ad3b10f52551034a8618e1283bd5b6b54118402f1d42b9463880f75156b2c23e84583682f90ea7a869096e2921654ac28c3dad64954503bc908ea51a9e1de11a23cad13289a461560d33dc89b0a14ecd83584c89731c53810e568ae11e538208d61552561e8791d4a30a3047484ab50c04cb1e20a3a08f60c2595a41d2d20485
private lemma k_H3_137 : ClosedState 0 238 (0x4202000c000500000000000000000000000, 0x1100154d31f1591000000000000000000000000) := k 9 15 0x6ba862269f802ad88d61ae1b76c5550919ae43d9d21413b3dc22c1520525514246298aaa56a8817f555134fc2be6ba86b08a29431611512aa2c2545454ac0d245833ab094521c25aae0a321d4f50c99a460c50974ada1097155292d084210a28651561161524692dc5240a4ac2aba46a193302aebca46a1834c794cd55053c93a4619d2154958429e919275e5451491335858d2051d0918998425b85149d9332040ab474a2aaa56d2303c4cc1275d4550aba46458ab1a6cd87612e29e2a8154ad8a60f753c8eb325f4a3030a9e29e2a9560aaade5f5571ee053cad5e4c0aaa1995bcb4b1a5f4810a7aae3dd2322d435042b4488bf91d28c332ba814d5315b2b579038a8a15a2c5756741d441c41d752ae8eac24581b48f1ae55853c332b0861c4d2eabca3a45864d1d2ac0da1e4971221060ea4582049734cd714f43d9b0ec31c4ccd084f87228a15b0d5756a59d14f020ec198f6e59b3526b89184f8358d2dc969475611f535
private lemma k_H3_138 : ClosedState 0 238 (0x4202000c000400000000000000000000000, 0x154d31f1591100000000000000000000000) := k 9 15 0x266b0a3a49c26a3e8559ae49c6909ea76048892afea98968992704f57d4eca081c49306d2aa40a3a49d692241566b8ab82480ee408891259d32a9593d475490488245751754f0a092249428e34ade5595302d435016a3e86a8e90e12e1b45a9ae244690910ba8750e210a3a4d4795a43129e8244cb14e479329881763c8b523c24c12628d6120455a3a126204266b3859d61059cad27c5192ea78674b0a4228cf714f09f146ae92149d131cc1eec08478839563e8c68ad891a92c0a5a07d28c4b817628cad0ad27d81262398518b523c0a3196568bb6044944c30e1e81382ed9d25a1e8e623c28c699021430f493474870399260c2083a7650d6916123a90b0e2260251dc449a6055204ab1a4970258ab23c286c39265d811e25c5d092c4834c1a5634ad252d4d74a43226b91302593e1165684f8b09510690bf96b1544c46d2b427cbb5741ee4f8cb54c730fa89824c1548f2ec22614c399a61812049325c5249596a6ba5208f5c41d469044a46027d790ac895f41a53549c1d41ac6908b2460ab66c671291f52721c2e25048902ad25135584690f2b48c0951059d4f282a197f5e453c1450c2b396953d4302aa9e57449c09718543266a78ba83b3a29e13553d43266b0a5201249395f635614a54935c07158571048a4a4480aa4fa9e3025440e6a7927674ad0b7b1a0bb24e41a6a4cd614a513484a1
private lemma k_H3_139 : ClosedState 0 238 (0x202000c100400000000000000000000000, 0x554d31f0490000000000000000000000000) := k 7 14 0x204a981322f87755ca38ae19d5124460807d5845caa24882a24a58b2acb549c0bb13e2547d54403caa65d84a912a89220f21f4c143c2524380a3584254a4650b70a38d62c40fa35893544a49462925d8f20610bcb1ab38879711c52904aaaaa496a3052d0bb0931e403f534870eea485354907958427d6f23c162248aa8438a55e45bcb0b124495611a07922c9f03a8b122cab06b28cb904f4b3858adada96a16a01d59d21c6d2b5554a521
private lemma k_H3_140 : ClosedState 0 238 (0x202000c001400000000000000000000000, 0x554d31f0590000000000000000000000000) := k 9 14 0x1750b48d7665530a4858a563e8162958fa8fa5a43c0a5a92ab94714509d91e28a40aa618155d493dc0811cd2b18e938258ab93154c4f5694ccd714908f17634c2a64793e11e126449567b84ca6648a8215a08f18e3c82dc0415154329c1043a956c491218902908f0b5a52d4224b082ac4709194e2ac495454552409db12a8812c224b7625610a88f6a4a8a548fa1492244c414e91a92a9844d7505dade515a10b0a929191e14954c12a448a95148105399616a4098e6b825c730ab24c24c0725a8f21a5690a1891b3216b1a5a52d40d2428c48c4b2a4f8b551549245210a29ee12e908c70550c615c08929c4c8c61ed8f025c672d5a10b50b563c08f514a909729c29c42932b58960831e418d6754548407b54c533dc22c22c971328996e04b96ea594305144b0ea7b92d21ea9816b6259d5152124c7d149153242d08b884f8ad04bb0212b3dc87b3a524415ac4b029cf721eb58aa0968f2a984ccf74ac75099053b1e10f25c224a713eb5896083264b72d443d2535d29
private lemma k_H3_141 : ClosedState 0 238 (0x100202000c200500000000000000000000000, 0x554d31f0591000000000000000000000000) := k 6 13 0x570589024385f133052495ac26286b55c276504a5001312c5f0c610952534c502f90258a9e14f162a5a0e4b8189270610d67b80fa309160fa5188d1d4b7
private lemma k_H3_142 : ClosedState 0 238 (0x100202000c000500000200000000000000000, 0x554d31f0791000000000000000000000000) := k 9 18 0x4794615a11ca70a7129262138518a60a74a44121429c5898a04b0e2bc971179169554850a716262b420c60a318d791125440212c40b12b4b9ac2535b9035ac25359950c28644d7914f6654115f4c4750518d61563085691218e0ec10e2ad5729ea18a1a5a4c475554184548538538c218e4490a18e32e318a0a2632a8a0e21450542592203f092b08aa90a5384f98e28cc548c15a3c8348a0a26428a0929087a864c44c57729a286a0bb60821432ac408c21e45bc5bc50ca0b3a63d4f12d252878f776c938eaaa8112ab94f44c2a6a699517701daeaa0aaa4a48513b0b8aae5855511545097097146aa810c4192e28c85004b084531063286b25c518f26296e04d65c358342cb8c22ae3584f8a72c43510704205388f0a52d2b432e538319563085685dc0d5312b5990411791621a80d60a8092c4495846d047815096ba9223a861c6640c6a1a0e96ac262a6a16e08e43c06915c4ba9e5b8a314c0841041e902c3810814c5701a409ae1074d46b83d1450c698a5b48108424828d4f24e0b729c638960be29c4487a01a902d28eaa681a435029c352dc15842ba8114650ea1e408e29d2d204ad1840ea418286208ae4485681f4613dc12d2056d0c7a52aa9751d41e48911c1d4448c6428628892a4a5
private lemma k_H3_143 : ClosedState 0 238 (0x100202000c000500000000000000000000000, 0x554d31f0791000000200000000000000000) := k 8 14 0x4289104790a0409ae449522184cc61123091ade1d8528fa42813c890d654848c85244f70528c20332dc554a49ee41c850409122927b844a0e54a5a1271ac204214751622181d4910751f42a2999410c5524a93dc10a0f848d610f406a438ab2b4276b089d9672ae959ee13521c2fa0e27687a5a0650628ca1c44705292e2f86b12910e2ae53c9708512e4084e09109710a3080c63aa9e98a560ea1acc714d8708716e0422b58f021c211d462a5a18a29e9aa76b88f251820812e42aae57c6b03295223428c215572be358468a31d4430a71552669584f085048d6150c9893561c2149aaa22e21a57563ca48f216750c29d4b08911e0999125b8d725c5180e22b481224a955c87a5a41857c6b1621572be358b11f428c11a1287d2145488609890a1c5870895d416e42842aaa29461cc55bc790a32560a5214294970a714a25c4b08920c214518eaab90f4b47b
private lemma k_H3_144 : ClosedState 0 238 (0x202000c000500000000000000000000000, 0x10554d31f0591000000000000000000000000) := k 7 12 0x1d49106b0ea0ef1aca94cc17528d2b2920a34aca4a3e12e12b5d4a33bc87a5a0f718449c3dc610ec16f3dc8996e0538821d902a881847107b92768443c7bb120b74cc93aca4285383590a21e5ba4a29610a1634ed6114b1ee92a661254cc98a1e49d690b29254cc93a8a54858d6711f52ca1836834d552927b90f54c06146523e5b89f44c7b05851359c16119456acea19467780a71e5672920ea5187b204c74b529
private lemma k_H3_145 : ClosedState 0 238 (0x202000c000410000000000000000000000, 0x554d31f0591100000000000000000000000) := k 9 17 0x538fa0b554c870ab15321c5247d51c2c24782a4969ae1f5532569990f0538f21792a45512b096a86bc843b8a0a91555531416921c79055048d575c41b5796d46a59d2a53504d498b1e4994303b87917629c931d729a4baee07b1dd5f0790605a131aa6a9203f11249ad20aa12638952438659220a71a4084a91f553029c791d4244c50b503f18750c24cd709f244585131e41761b445a9e5542664ed6129a3c84ad2d1a569091021c81126d085da46a6a92a98e617948c4983883d84397632c9105aaf216a25cd71e40b52ec658e254aa60ea1540aa4d5711e42f205390e35da94d4552a56123c204544afa4605485a1d5230255a15549a90224d531355840da4b8b504087123c194892a4d705f1ee25c20449aa624624d8b026a479522aac2488524890712a47d2ad2107d09735c11628c548fa047aa25489d88911e909ae31823c468fa1512d4d71a51210c3a5a2a82a94d2d55518a43828c224591f46b8f6b58097544a908f07b25d2135c22c11e658bb2a47d036b3a09711ea9a5a1521a6908aa04cb1e5255534a5a829ca93156b12c06525d2d15204087d0e69092d1555514d2d418a4b45a8fa25a0ca1e412e102548aaaaa426bb1e01c44b1deb89531f4081555211de6b82864cd211de3e83b8c504b4710f717c2995218a90aa63bcd75ddb324d29
private lemma k_H3_146 : ClosedState 0 238 (0x100202000c000400001000000000000000000, 0x554d31f0591110000000000000000000000) := k 7 11 0x10a2a20bb54469af2a281549303b84bb1e499960fa1dc20c872ec01e8c22a8851dc1263092e51ac21260aa09f155611ac1671ac6705521c830bb1f425c459125580918a1a6abc949155612de3582ac632248f09a8d602893e658ab19cc7
private lemma k_H3_147 : ClosedState 0 238 (0x100202000c000400000000000000000000000, 0x554d31f0591110001000000000000000000) := k 9 16 0x45822c4498ace85448f1120aa4baaa0458893159d0ad08b5fc98aaa3184788b0a5a8aab81f8b8aa2a189385dd4f20ea184788b5fc630b510a55b42055177314811560811940825e4650ce8ca628e2012c8f2ec55aee27c856844b40714a4988aa276504c52041531555523d8f24c2ae478a992609f224478498be17617712c8f0cd930a29022244783c8328370964482893e1f818c5591227c035442ec53831841a8a5048903085387ea881955317c930989452eaa893ed4842a929184f494aee07a14c3284b22444c1e4890770ca0831545582ed451944153c10220a1e4981952727cb70478ee20c124184ad20420c24c8111e09f20c4082589323d53019493185451c429e0722a812623c810ee7baa6515791b5350518aa0a71462aac229642812cbb0bb24c518e2169554684c50a70b59432ec224b71c456aa6026926da852c215544c48501b8aa214c558414e28c5508920e226554b0b0e1552c2389a6a5a8a408449230a4aa24b4bb0a289f2eca331c15424c4f8e2036aa64986b23c25a2182785b8c25a9125584684b8210e21a46b06b025842312635290892ad451141ec28c23c6b176aa90a2490e04125c4488f09711223d6108903083087a134810419023c8695842104109f17624cd31ee25a04119c698a59574b5892ea3284f80f2bc8ca2ac930c22a8a0969019d8951462ac2228e209e8e24783b8832ec4490a52855ca8a8a5a4154528c68258a518ad28c2045b4a635452054908b2a20655159d032a8ac685282244b8966290214519414a40b1a2d26755518561096945694ca8c499531a0ba9515149a94e0922ac6b15436a4494a05da5a5148118731cc55842107b91654420d890c981c987655452eab09550b5969694c6809229c6293e28d4519427c5d87b06b28cc70892ac4121410e4f82491605e134bb08508b204c504188b2ac611c47d
private lemma k_H3_148 : ClosedState 0 238 (0x202000c000400000000000000000000000, 0x10554d31f0591110000000000000000000000) := k 8 13 0x3bc5581e8478ad21452c1c84d314810ad03d9122b44911e2620a720c428c510410a1e8f24082a8d31de10721e3dc41204935ac24c1262d48120c2ce3dc8129c3dc5a9125b81267ba660ef18e3ca1e49c1025a87794b0813dd3307943c93aa224ea28628498aaaa65246109d8b3a8649844c59cef585531c52d35c1c49883583dd2b12758422c711849896e2561245145ac1c5552ec4946502ed2d16c3298a20831e628b54b4585516b4811f45244cc3bc41cc71464084ccef1c5610a587705328c99ac2a082969d941204276aa8b0a9e7784cca5ac221e92aa614f3dd2b5a404d0362090e12710541514a5
private theorem closed_H3 : ClosedState 0 238 (0x202000c000400000000000000000000000, 0x4d20b0490000000000000000000000000) :=
  (br 114 (br 96 k_H3_0 (br 116 (br 132 (br 66 k_H3_1 k_H3_2) (br 142 (br 62 k_H3_3 k_H3_4) (br 146 k_H3_5 k_H3_6))) (br 120 (br 132 k_H3_7 (br 148 k_H3_8 (br 144 k_H3_9 k_H3_10))) (br 132 (br 80 k_H3_11 (br 68 k_H3_12 (br 72 k_H3_13 k_H3_14))) (br 144 (br 80 k_H3_15 (br 92 (br 161 k_H3_16 k_H3_17) k_H3_18)) k_H3_19))))) (br 116 (br 52 (br 85 k_H3_20 (br 93 k_H3_21 k_H3_22)) (br 57 (br 85 k_H3_23 (br 79 k_H3_24 (br 81 k_H3_25 k_H3_26))) (br 62 (br 174 k_H3_27 (br 154 k_H3_28 (br 142 k_H3_29 (br 146 k_H3_30 k_H3_31)))) (br 67 (br 51 k_H3_32 (br 73 k_H3_33 (br 84 k_H3_34 k_H3_35))) (br 82 (br 79 k_H3_36 (br 81 k_H3_37 k_H3_38)) k_H3_39))))) (br 120 (br 52 (br 61 k_H3_40 (br 65 k_H3_41 (br 69 (br 131 k_H3_42 (br 161 k_H3_43 (br 166 k_H3_44 k_H3_45))) k_H3_46))) (br 57 (br 62 k_H3_47 (br 67 (br 18 k_H3_48 (br 29 k_H3_49 (br 51 k_H3_50 k_H3_51))) (br 72 k_H3_52 (br 82 k_H3_53 (br 92 k_H3_54 k_H3_55))))) (br 62 (br 67 (br 82 k_H3_56 k_H3_57) (br 72 k_H3_58 (br 82 k_H3_59 k_H3_60))) (br 67 (br 72 k_H3_61 (br 82 k_H3_62 (br 92 k_H3_63 (br 132 k_H3_64 (br 142 k_H3_65 k_H3_66))))) (br 72 (br 79 k_H3_67 (br 93 k_H3_68 (br 99 k_H3_69 (br 81 k_H3_70 k_H3_71)))) (br 82 (br 83 k_H3_72 (br 58 k_H3_73 k_H3_74)) (br 105 k_H3_75 (br 61 k_H3_76 k_H3_77)))))))) (br 132 (br 138 (br 158 k_H3_78 (br 123 k_H3_79 (br 137 k_H3_80 k_H3_81))) (br 142 (br 143 k_H3_82 (br 146 k_H3_83 (br 149 k_H3_84 (br 158 k_H3_85 k_H3_86)))) (br 146 (br 136 k_H3_87 (br 148 k_H3_88 (br 166 k_H3_89 (br 178 k_H3_90 (br 184 k_H3_91 k_H3_92))))) (br 150 (br 136 k_H3_93 (br 148 k_H3_94 (br 160 k_H3_95 (br 166 k_H3_96 k_H3_97)))) (br 158 (br 72 k_H3_98 (br 52 k_H3_99 (br 57 k_H3_100 k_H3_101))) (br 162 (br 148 k_H3_102 (br 160 k_H3_103 (br 166 k_H3_104 (br 190 k_H3_105 (br 178 k_H3_106 k_H3_107))))) (br 166 (br 74 k_H3_108 (br 82 k_H3_109 k_H3_110)) (br 152 k_H3_111 (br 164 k_H3_112 k_H3_113))))))))) (br 134 (br 123 k_H3_114 (br 138 k_H3_115 (br 144 (br 80 k_H3_116 (br 96 k_H3_117 (br 104 k_H3_118 (br 108 k_H3_119 k_H3_120)))) (br 147 k_H3_121 (br 159 k_H3_122 k_H3_123))))) (br 136 (br 159 k_H3_124 (br 138 (br 107 k_H3_125 k_H3_126) (br 135 k_H3_127 (br 144 (br 142 k_H3_128 k_H3_129) (br 150 k_H3_130 k_H3_131))))) (br 138 (br 96 k_H3_132 (br 104 k_H3_133 (br 108 k_H3_134 (br 92 (br 152 k_H3_135 (br 148 k_H3_136 k_H3_137)) k_H3_138)))) (br 104 k_H3_139 (br 96 k_H3_140 (br 92 (br 144 (br 105 k_H3_141 (br 69 k_H3_142 k_H3_143)) k_H3_144) (br 88 k_H3_145 (br 144 (br 72 k_H3_146 k_H3_147) k_H3_148))))))))))))


theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H3_R1.H3 := by
  intro c hcent he0 he1 he2 he3 he4 he5 he6 he7 havoid
  obtain ⟨hl, hr, hne, hwb⟩ := hcent
  refine use_word [(113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true), (94, true), (100, false), (103, false), (106, false), (115, false), (121, false), (130, false), (133, true)] closed_H3 (by decide +kernel) (by decide +kernel) havoid ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [hl, hr, hwb 0 (by decide), (bool_ne_eq_not (hne 0 (by decide))).trans (by rw [hwb 0 (by decide)]; rfl), hwb 1 (by decide), (bool_ne_eq_not (hne 1 (by decide))).trans (by rw [hwb 1 (by decide)]; rfl), hwb 2 (by decide), (bool_ne_eq_not (hne 2 (by decide))).trans (by rw [hwb 2 (by decide)]; rfl), he0, he1, he2, he3, he4, he5, he6, he7]

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H3_R1_H3.result
