import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Lane-parallel unit propagation branching certificate (`reject3`) for
`Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H3.R1.H4.R1.H2.R1.H1` (i=4, w=3, fixed=[(128, False)], or=(129,130)).
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1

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

private lemma k_a_0 : ClosedState 0 238 (0x400c0023000c000000000000000000000000000, 0x1c8070000000000000000000000000000) := k 8 13 0x87264544cf19205190e4c84c5472aa0ad3355133c64b320ab92d53c0c23a845544cd19215a122588a704b151272488ba96a678a889795264858d510a4aa25a55726666afa5582b427956156538488559522d4b1056aa20b183d67456aa2488b496a16d1495fcba9629699e15e2620511dc83b624c8b49312a25682b45b19e2ac2bc23c5395615a658932c5753342a2548604a895a66992a982ae1f87348c0cd26464a4616333410666aa612d69c35ad6558fe15209129c4b8f209920c54cab3342453d33cc7
private lemma k_a_1 : ClosedState 0 238 (0x40080023400c000000000000000000000000000, 0x4001c8070000000000000000000000000000) := k 8 13 0x2cc059244a893a13aa9811aa892124427a2447b1564e857818ca711e4582b4912ad532c409925c57a5e1229083549715e3d890916151244ab2e401254f2745cafa354552cccf010e318a920cad15e08b0ad24ca71662bcb10aba6250429c29d7d13146d6b021c478a72b457aaa58d530244870b996d74cde8e648d554bcab023c832b4598af056a0e29cab1692a22b44c8545890832b5992e41224584184089924cad0b12bc23c96972a999e6685283341b4d953c5543356354cab01d4d3a9e2b624aa990e25cad14e1220630aa4888d2b42b46693a284ab09d1ec33415b67c4cd8f0ad51c83154b333cc7
private lemma k_a_2 : ClosedState 0 238 (0x40080023000c040000000000000000000000000, 0x4001cc070000000000000000000000000000) := k 9 17 0x2a42e45494e2bc638978918c630250414ea9a42498244a0a8e4bc9190e528a395709d08714e318a091a0af19c7120c10e15a3baa62749307322ccf04fd073245340398876a4838ea909812b5551492d69595605690ea38c9054c8b55c9693f5a42d2ab92d524909620b121c2545102ad7736415129a559b218e67b8e338166cb8ee0a2569261d23e82b4ab02aa3395a4acab36421c2cad38761f4b10ad9b119c3e99e057b365684e9534f4931c42a60af264ad0931dc870871268285acb3054cad6049333c559521554bc11b6a4cd99215d46d5554c2ad3f0ad0554872b55151c630cf8e6049b3e25ee395a14c871fd3102ac9d08323c55039956b989685599243da705990600c4cf23c5790619e2c4ab17515659b325c85982cc4999e2bc9d0679062cc20c8731c5ac18e568a8a0eaa92b2ad7d05dc830a65687114d12141c63aaa51c87aa6a782ac5792d6240a720d99017831d8920c490558af20c4a8e2a98146c4a0e5c9373242a667a1e2ea95ab20c72b429c15a31c5790632c870af1bd2301f94e0c609921cc715e4182444698e07327463afa2d68d966678bb89e8b90e9262be84c4ad4dd2303395a18ecc91b5ac20c2b55704e88d154c70ad29d532ad63
private lemma k_a_3 : ClosedState 0 238 (0x40080023000c000000000000000000000000000, 0x4001cc070040000000000000000000000000) := k 8 15 0x21c2722d44d27e67825ccf0cf32cab015a39aaa67890992a982a2678c96640ce99e48d512442a2879528381eca501064b85aafa978ba25e4842bc8309722c8704b43b4acb133c1061c48715631cc904bc872ac25c4399e6aa9e5c8378870ba8aa2a4d914e16b2ac9198e083484c90919322aa53c2b553082ac6919562420e22a57d023c8b156318552c429c264b3090aa653cab0a91ecc71212d4cf034e63863aa6a792b2ac1565cc6329c154369526482aa55aa62c663821d53058cab1fcc753c06c906b594d4f451d2f2b4cb24425e5441552132413a4884e856c9faee8d8242cb92ea98aa2425499e578156a89222740b112f1c43192212217443952a884bd752d49099e24633cc72e531
private lemma k_a_4 : ClosedState 0 238 (0x100000080023000c000001000000000000000000000, 0x4000001c8070000000000000000000000000000) := k 8 17 0x33537057a36a7a5e4cc17a2e2082b69222bd0906795a66a82053ad605399233cad55ccd15e0ad2d64bccd048c715ac978e924411e3895ebe8b98088cf17a56ada09d0cb2645e95abaa6219a11b33c2d6bda560d52e2baa464dd0901c90a1994bccf018e4c8ab1fc53a4651c97a0a9882bd750bba366782562b57d0776b5311672eea7a5e90809895e48a5e67a72aa86380fe0e4c74142140c754d63414aaa12488478224479565e84e99e5785f4953353d1531560b915e6790a0cf4cc95847853d572d642863c4cd7d33d754c42ac2e4655b5650b296d04088f48c55ad6156132668af5d4bfa620915ad3d025d6b2ad2f4142f44ccc713109799e1fcab172be80ad4153148c97adeaaa3a1551f421421555067ab26a9720ab25419eb28ca668668a999e08914e5e88e99e428552bd2d04845ca5e082a7a4748908324cab0871265385ed2f28cbd02c4712accd12d17a18f5acab31cf5
private lemma k_a_5 : ClosedState 0 238 (0x400000000080023000c000001000000000000000000000, 0x10004000001c8070000000000000000000000000000) := k 8 15 0x33c63a72175294d94c42550915348432c33c067184cf13aa78bcab25c83185988b33c4acab1626689c83f8870d26a89542419e4a95e9685c82e45599e31c5e96a05598e3f8b129419e324ab2551d056851d7315a6685654b4853111d03292633c55a123653d05097a2126383558d2b418e43833c6aa1217a98b7aa3a828282ac212498b12f466a7a18e3352d04398e9c9ea11d4244c53908708124c538489215e43905299a1565e8c9054d31624242a9a8211d52c4b54f121505a110925a4e56514108708f1dc11e2e85ea79075e4cf0638b535431cc904e58d53c839563f87a843c3d122678c929c6104bc9119a988f536555
private lemma k_a_6 : ClosedState 0 238 (0x80023000c000001000000000000000000000, 0x40010004000001c8070000000000000000000000000000) := k 9 17 0x589963245e814e2cd9f17c2f46595e3d8224bd10629c5186c827ab88e24c47b06491620ca70c707f354a351c87023ca50a532c9915741412d31c8f0c91625380914e4c91722f94631866898842932294c71724385785899637a463220b917c17a2e88521ca70162cb8824392e17257842463058a9e4b88b023cbd18e8491d21c12e23d4b08753cb9048a962728d89d2bc7b082a5e0674f49c98e2aa31c4e99a13a5782e9725982489789293d54c9132ccf11d0abab21574146692d5941fd554c4256475570834b490a7a1094f492841a5a9f847483142109244224af32c55c63d6b31c48411aac91d244cf4e42aac184883d13f5643d498aae91808e25c4b08903f11c6384608e31c13245534dcab0af0a51671c4568879622bccd12104e5654c5550b2a129289ca3a64843843a1e26207b53c914241569e9594840ab26e7a91d65d692f49303797a2742724f44e43249d112a390e6383244c90e53807c8719a32412aa7819c1b99a568474872f4474b533c02254154c97a361d88f2bc931090c716a9c895a82020eb38d6c1a5613d58c5bd3348c27a12ea0a56b5aaa2421aa5058f04b08f19c23c5f33c1fc2e4272be91b59c6703b10643a5ea7826243aaa0a097a31d2527a0bd2bc8daaa26224a9eac648841d5524a6489e9334755309ea9e5044e49bac62724dc18e9c9371f431c64b02848588c9275572ac0b592e2f853cb5937334638ce5580815f46a9263382d663a9e4799e0a519c59ccf1bcb30af14f0238de04c23c630c704b25d9f06360d530974bcab02d91e1075f4a99561395551b33ccb06c9062b419a11224c911062f8172a593951c0610fae3aae9190e84843816a2fa724cd230d54bc7928d7b
private lemma k_a_7 : ClosedState 0 238 (0x80023000c000000000400000000000000000, 0x4000001c8070000001000000000000000000000) := k 9 20 0x16209793f554cd5043542545352f26e15b1d4244a383a9aa5bd2f26eae812615e1b51b4158d0ab15a6ca7e02fa8e978aca56a5a821412f4312504f50a095a8299e9ea1206e13d26e5e8c92bc29ea080a770d5515aa093d54cab02e4325a11d40bd19d0919a6ca8229a15aa9a7a678aa98d02e43933c64828d970ad18c296a7aaac68ea17a6c8ae94d2c52f48413a48865a3615607531c5799e1aa64a1210e036942274c715e679ea9c831c9109110284a3a02ccd11624889d3d417128e488d93d4132aa99aa08aa9050ad0cd2cc26453972018cad5ecb5ada53c2ac17a829596341af634db856aba7e0c924c3da6e2aa9186c86caea19eaaa56008244bd17231c97296a084bcbd01c8935ac4ad2f2ac31e4bd7d2a667a7a8489e85e9562e414e338998499562045510a7a8588ad024cbd18eb594d4f40ae55a5e828aa82a63a8955d433d554f45d4564abb162b2a9a6605f59548cab4accd054cbd24c20aa999e024c57414ba9562e52f09e95695a128e815a534d52aa8482b44e98e2bcf50598ad21255a3a9c85b42f86e19257854c0e62e4ad04997a2e4975056b2ac0f5172568a716729e62d6b05548295aa795b5dc126b695b54d4114f4cc5042b5534f4cf0b90b30b32b4156339726780f27a90924c3d46f2f44acb11553252f48551
private lemma k_a_8 : ClosedState 0 238 (0x80023000c000000000000100000000000000, 0x4000001c8070000001000400000000000000000) := k 9 16 0x15c4ba9e112274af059aee2362364486693a578de0b1264688bd0af1052c4cd0b10848ea1662c457b724c84c4af414364bd1ec0b917c2f47328c6348c0f21315749e93a2444a96609d2e40612e47b2c49702e92e03785d2444c896bb82aa488992e44ead62ce11d414b292e26683aa65789893327e16231c4b8acad60424395f53151d4f0b162c8f33c07325c63ab227e20ea7a8223a4fc23a4ba6228290aee27266438e2584b8de0730accf62c06515d315dc19e1fd2111d4c423a25a7a2b24753953c5b4c581624a8a33d496ab227a8ea5613d4153f5ac27432255d3d05ca42b89221222123d44702598e4195a0b38de9e84ba628e845992a9817d7716513d2724cdb92e2838aba6e01fd054c4910d913a6698e9182f6b79531bc3982f953246c58ac95506b0be1bd772a61975ac0b237820c211a2b584d62c29e5057b5dd5715c1b2bb84dd7709d0d5ad63984c906a7ace338408688de4ba5e5583c8488af2cc15a5881b94bd6719cab33404aa5eb381bd5715c475072acc90670264731223b8c92b41222b44e92e12154cb5a0e5782bc672cccf0f500c45f15e2b84756728e3392215e9697a4989893f0498c72b458b1e07a97a48811d3346492631cad1752bc4c49f962678048a3a4858b55cc4a7a11b11e26a622629f956a98244668c924c1221724bb2e12e011a9e55d7b2a6489a2554ab049a4205ea3649922578ab8b928d2f025ec393f53cb18212dc9053345eafa2ee41d532ac2b455ca331c334638891625ca4602f49333c12e4198e568659621992e4a351c87
private lemma k_a_9 : ClosedState 0 238 (0x80023000c000000000000000000000000000, 0x4000001c8070000001000400100000000000000) := k 8 13 0x18c10e10e5389732c6395a0f6214b90518872b4474aa97264851c870f60cd29c4799601cc574bc7b0cd24cb307d1721974bc7328cb111b0f50c7b1a56837a3a3988e98911d192ab84888e92d33490a660ad1926688e84b2c5b762c4b4cb84f5051ea6886358c54c4e44c4bdaaeb185f5972dea78669891751d420e5d5952158b48c55c59c2cea98848cd53cc70c729d8f01645356562d57153153475671bd6b029a2caea0668d1474a6aea3a8689eac585c84889321c32c5c84c8d1172cb92e0575f40b925d7d5ec4747ab16aba9e9795618e04bd39324ab1668482ad95097937505092e4d5
private lemma k_a_10 : ClosedState 0 238 (0x20000023000c000000002000000000000000000, 0x8001c8070000000000000000000000000000) := k 9 16 0x345673246702c4579926b8578c929d53097a2247547082b4e28e5e8b301c454cab19447a3a0c92ad212462a88e90f0cf4e423a17a4754f23d751e40832f46488e99e5595e04f8ab48c8799233c9d2a44443d457839c710912a57b0671fcb303192223a4d88e84c51d4144a9621060ab47487936081474d72a415c3884e93e13a5495e23a15d48c8e9ae2bcad324147584555574c49687397d0469062aa4088f5844c55315d11e0aaab891ac29ba421975142bc2cc850ab155610af167242b08ab53c15623cad0d69e8a78388156398aa3faae98a3a15612a578b1444cd082a461372bd21048b2e09165d3d0915551d0af08e91151cab8ae26e262488489ea33844491a6e4fc4fc56c23aba91153c9fa4612d48c8ea8e4f9ae3882453125a15723c35c6548428e55c8f1568e8bfa1e5497a0af1c420a514be95654c39c3b99a047a72b08f28e9a2a8852848c4d93a1ae47448c8e9214ec8295209f2424d8838a9a460e6909ae24a8e962090a765291d2ac1e403c889252745595e6489790524216a3251d17728a15255882911274af33c15a9189e873a9e4fcab0ab92f48c23c5f42ad235441022ad515549ea3a12f040aeea7aa290ac21552a427a5551d0a748c9095a05dc631cca71492acb10878ee29c524ab2d419235d4f25e57aa6015622ac264a462c28ea8a66a6a013c40aee030aea668319a25a8c939c16a2c2a892d2ac2ac1564897a25a5aa8a9780815545953119f5856f23d474742a26687a89133c16f4747a95697a4219e13a05a8beb794f51d2d0a2a3a4d52f43d43
private lemma k_a_11 : ClosedState 0 238 (0x23000c080000002000000000000000000, 0x2008001c8070000000000000000000000000000) := k 9 16 0x488474538ce6688e8106488ce3887f5441221f8674d410546c92a120ca0fc3347b29c11b0ee3899a4a95208546c2424755109091d544870a91a5091b30ba95623d430baaf60e22ac734bc20aa085447129e4fd310a1843adaa3898a7e9a92d46c50c8d8a184191d544554a1ade9782aa53d2f276a8aae9084089793a8799a568a784f8e608527c21453812f544a3a361d9524382b43b2451d02847d09f1cc8d0929aa092a361d8d521ca94241451cc47a4212f485093d4bd03c88963c0d341c8d8ca159254a591e11b15262d392d216726a3184c9a62a5751110f56521c0d30f56f15d04111152cacab651d312441324384fc3b10f27e3985f12d23a484e704192a1b25690e3189681e440aca15aa38c60951566c8aa9a816d4d4ad46c23c2456f0615951d044902879520b08ca224a7046ccb87a9892d053d3b47487aca2aa43d5b1dcd333443c4749090e00ed6743c8e90e41c7f0988515470595bd2d43c43c2ee87a769085bc73474d33d4b503704b54f19d4702287126a23a548ce24200cc672444e8e20ee3faa222227acf851c9113abba6a06733419c3f922548be055848a22485511c43641951d24a548969785389892f05bc7752c5bd4719d7743c51c08f51c670a110f2a4a76cd3b2cc10e222b3b6622223a445b341c23428a698e627428a0cd5ecab47434d114f403892255a3a01e089076a78e690aa29784b49d10521292a7e2ee5142de90aa60928d617c1c4568965bc3b52c4942980ed651051315449765c0eca74fc1970ed5103b21c4b469a0ea783161d94e2aa29616b3160ba6253c9717b053b2eaa84ba9ebb80760b95565ce75452f46caf
private lemma k_a_12 : ClosedState 0 238 (0x23000d000000002000000000000000000, 0x2008001c8070080000000000000000000000000) := k 9 16 0x24651c14e9192135c1ae4da1e1462aa4f44c484aa25584d4389562c521098932262242a18c60514bc329360a79ea0990e24daaa98834a4227e132aaa6a55a3643cad090aaa087aca51d350ab26c1b4589525384d47528cb503fa8e222878ad027a328c22c56d07509d1544da6a20a5494a2222360ea91aaa2b4ab2cc4841234fc65048c830ee328810fc3d94e03ba464946528c2049f041d534949084d891891a426b8a684bc3f1cc4ea624f84d88d0484814ec3f29c15d1023294e284a32c410754d250398c607318ccd1525381053728c26e3993e5684ed2515346c20c3353548c2868484d52f2d68d846d35444276528a948d7917b026c7f0c69091b50c0414dc672a56f1050914c44c49ba1213126a6690948c1066689b48415d11544ab324087aaaa88e22a424207126e9092523d3b13748c11690828a208ca5488d29c050c6354d212223292e6b820a9b9074849289081f431122a881cd2150c8d4241944488f06511223c0aaade97a4216f4850f0a746d4318ca52f426c98820a4e4711369784bc0a273a6e4d8979315bc14f5f5371cea89568d85187148cd1
private lemma k_a_13 : ClosedState 0 238 (0x23000c000000002000000000000000000, 0x2008001c8071080000000000000000000000000) := k 9 20 0x44411121e529662bccd08e923264528474991532f6242a1848936318a92b42bc2424b9122840399121e497116a18c60d7104479525e82accd2cc09542406aa291b19421e1a80895a4095204c9522363288f2b40fc4783189b39cb51666681f46ba122da236a18c6048c5088223c3b21c6b9525e83a8478c626243c8e93e69a8e53813118ca7246484ad12106b0c627e4dca315e919ae0539494c52313b50c13640923156a7826c5505594f286cb8448a75ad054bd1d11111b57433454a3a04e87927c558fa10f584ac9362b407927c558fa161274559360fa234a715a1a84d89191135c0f2235751316951d19424255888a7622a6a06a2b4074a6e55d652ea9882b5310a7b6e6ba6a1654c53948c14eab854815cab65d2f47415ea7a368282aca9254c909514e15d11e22408b15d3b11d4bcf54847909691209ba4246cf504b1948f2a42b443c9091d3d4912f44743884c4a7a3a2b4cd2cc46c53c55d0512d1e51d34410f13544537082a4643c9d27c2445494e12321e9b89d28c2768e825a10ea4a3a3d51b0439524794e12d48c05518c2ea2aac247a3a0ca8894611d15c539666682224b50f4c452c96853a368e8978d715725e10296a1e46c0872049b474cd34c0b5a5a4e51b47416123d1d222518b33444442226b8ca051a3a548b523c24610e96a3a8d97aa3843c0f2baa3a48c4840f22688d23c48c9d097aa25582624e95308791d55c9fac2ba82a46d04785246a420978962ae38879475511542426b88892143c454d421e47848ca991e2757105513a1b51cc4eaa607e9ba760578e62755321ca502bca912291890a1e7a99a20a0a99231e4489ea2552100fc32a424483d51d01c51d06b2bcf5484b491e54812a1b4d30652a4d74b4bd1110cd474d14f4b1
private lemma k_a_14 : ClosedState 0 238 (0x20023000c000000040000000000000000000, 0x8001c8070000000002000000000000000000) := k 8 14 0xd11921a23258d0cd1a64885c897166a3826535166166488415090514cd4d4b915a6485a9a60f66394e04d8a54c4415092ac0348a29a90918c0a2649521ea2ea0a2a89794d48482624da9a0914c4b1a6a102829922c4ab07b1620434dc539565999a1231ec11133484a9a514ab3444d45489883348757c1ad372ac24a2cea19372ac4d4529527388489a99a9198e6c8a382f8122bb8ee0fea3b661983c86907714e668b914714e1d8735ac514848b7a624ac26a24a4d4af5fcc3a0e04f4d421c2b643a8a25ab199a25684a8e21228a09611aa2905624a9097aba5144e5055454f02d49123c25631ccd2cc57abe3d823cb102442529c21c972e4046a38538f6599160399ce0de2395e0958a918d652de12b0020de005d913f20ec894f54420a6cade1c863ae2668828cd424ab0b1048a8a53caf0b112b4c412c27a8a5c80e6598b1244cd34ccf
private lemma k_a_15 : ClosedState 0 238 (0x823000c000000040000000000000000000, 0xa001c8070000000002000000000000000000) := k 8 14 0x58d351350ce4389e814ab69362ba9a8f627d3b09da6a6782b53d0118a32c4334a751c4f49989e932068a8e166a8a6e12ea996235414ea390e3d81ecc71a616a146638529aaa393e0ad29c2662696606304bac63f8d351c9d9ea0971665882cc4d334b933d2d00f6b28324688f621d512c4136344b11669ea7622206989a9daae19c09ac7841d3529a2f93b29c4f89733d2b0c90ae8cbaa2ca8aeada7a899a8a16f2a67a9450679332e45c4b5162a19370679ea04ec4734d5d2a2598ad4f52d02a5712765289989a9450d119e9e92b2ccf54e4584b58698d154415a4c85499210e6994e29617c55c871450b33d45caa214e10259ade678588b50cf1a25986686494e4d9b20cf2c45bc33c6893220cb34f53102cd3d25a9d83655d0b14f5314452f
private lemma k_a_16 : ClosedState 0 238 (0x1023000c000000040000000000000000000, 0xa081c8070000000002000000000000000000) := k 8 15 0x4d4aea6625617d4d45533c156999a225603ea8e97aba009a9a8c64399e3452d2e428eae8a3a6a2be1332a2b09494d52b051d5157523021c21d794d5474b41532955d059a8e9a8a38a3a6a4f4302b28a3a6a4f54b075161535514ac28e0ba91aa394aaea461460ea0b270ca318ea3a5ab689f85bca88fe2ea46a7a0a4aa29a8364ab1622bd3d4ac28e3a8a398e96ac6668334b916614f1ec678ea14a18e5c93e2b69c82c467a5a17555c525514d4334364b303b2c53d4ac2a29583254927aae92d4bc1b24f49b031c9b36458d5d4d4172679a69289e8d50ba99a3444e427a4e5475b41723a8d55455d24a46a469d848d51026cc92ac599b20d12cc494c74f404ad252e55f1fccf42421c55819a0ea6caba978528c951d6d05a96205c90e1ecb14b429a95892a7e4bccf1610a52c457a7a6985a8a713f0b5aba4ed5b28e6782accd0c915b19a26db11440832ca649560ba99ab1966339b21c719d3d4d531
private lemma k_a_17 : ClosedState 0 238 (0x23000c000000040000000000000000000, 0xa181c8070000000002000000000000000000) := k 9 16 0x1330c709113527ccf3d46b83d53f09d93131c2ae7a99e9983798b1ae9ea7209f2c41374d53b09c9ea9998e0a54ecc936427c9b89d9920648d54ec6ba6a9982ad3b4f40f69d81ec55a765899e83810eb296f57c29cb385e4b295610a569922ccd904ec285431bcc74f5090f527218e2e55103d8144cd58c43aa23f8083195453242644f98e5484b4cd08d28c4f83d898851851af66c535324051152c69652ea8282ac7f13128d3525a668d1544b10ad90618e55815715ebaa0a26eaea6220e9693954418e4dd391390c9172468a28fe92abe13b053ccd584a4afe6489d8a295e2d463a720510154510c4b918e519ae9aa660351ec26a4252b1225582a24ccab0ab26535212568ae8378262d387656a6a588518ae829ccd4d4ad04943d4dc575510a893333452a6a558334a7156549921454c429201795639dad54429d5b58c6ba6a07b29c294b304d491194ab414105264a70ad11a3881922a88d55cafa6a5198e0848b12ac8d344d909aad651c1c44d53b059a9e9894a26e2a4569ae0b1a8e0af5152f2a415a4c8b101454f27eba96158c2d658c98aa295a6a0a29535c450498ada544a94b4cd07a94a1c4d14f523
private lemma k_a_18 : ClosedState 0 238 (0x23000c080000800400000000000000000, 0x8001c8070000000042000000000000000000) := k 8 15 0x4bd330c751c15e668c917aa8827618eec90751c256ce93d0790c8a12baa8e12b5cd350e4152638b90cd1722b5751162eaa228854816620c574bc1943a99a5c8c71564884881d4b911e669392c42b25352b27650c19f54d43025489644a0a76048856a8a66ab827a2fad61593344d464972a185dcb7ab299a0e13b5b4644a0aa229a15715760c64d6b5149aaa24cd55041972335434bd21082a8a54c5256f04d5535fc19a9a93956c4ad6f41c4bc9588e882a5e4e58d17aa3822d094fd1b0515892a4174d30459092429d84250746ca1ab60c75f41eaac8724d53d0b91214d53349434e9a89aa5e05f5149d89789e92b4ecf519a9085480fa9d9331ec4198e091554b94750f
private lemma k_a_19 : ClosedState 0 238 (0x23000c080000800000000000000000000, 0x8001c8070000000042400000000000000000) := k 9 18 0x48446c25444a0e6489781e97240843d87027b0e5bc7333e23641d770b951c8b0438464182d51d32c2444088d90f14327e398872c42a625610e5a89747423ccd2c414722c7d08f204b918e3d850c8eaee25661c236a19335dd070122bb86e8d866a229f95616a08d87a8e92212227e589ea65821c2320d350911420488d60879ea48889544a3a5e0e605d544911420a8a3a44491116224cd15927646c22433a2e922a8a423a8368910fa035ab606316d472442b6488e62e83688b11165c10959c415549f90a23a06146c8899a4848f21c44417420413cb35440b642a8e9781122d86b1b4cd264b903d13b2363b83592a08f18c18c9551c1841eaca14724421c0cabc922224cd08f02085d0924388f11236847966164b91d428e22246c872425c84850f3d48108f10f3d48e93e5a83b8488971cc02b8e68e9220e666aa60e60e64b97209546c46c242a9a6248821c2903c90e2251b3341163a8929225c89223611625cb90fc4744d48891d2e410e8ea364c9621251b48291b0164b91ac0da494751cc2545c8b15449ea5e07346d072bcd304bd8942482842428669820916488ad55c50c99a0e0d22442de849020a889f19c7b1a65ca5e908bb8c08e717c9d80f44587b21c0a23d93e2f4b90a193b55c155584a2a7616a34641c7b21d4723c14720e9d8f663a3a00ecc91ec0b502e2d9226990e0b922caa866a562f8204b90af1ac2e45b147095102648b18ce3d818c910ce458a994732d0704d56b2dea88326cb8d92a651d450a39350ed1d55415ea886caa62a2b7a629780ee6990e9fa360638ca05f19463a62488348c733403d16c8703112d0bc19a9d8ce3d8b308722cb943ca9
private lemma k_a_20 : ClosedState 0 238 (0x20000023000c000000800000000000000000000, 0x8001c8070080000042000000000000000000) := k 8 16 0x28e4f851833051a4631810626d991e49f2a428e9d8649ce0724bc9f0649ce0f64fa420ee1ae1050c43c9463182d86b85c8624193e1474ec7b48c23a4bc7b43c4140f561559276908ab8ab85487d684deaaa4ad1d16729a29a428308558513343346c90a255754441ed0f234262668c7063aa6153334658648889961884286310d8b1cc106319ae3f8222bfa8e057ace39a5e28e17151c9799218e5c93e27625e555210c9474ab26d5102bce7027c6b86e319062762bc7b0a2a762e62a65cda51ec9b02489f8ce4895664827e1894618101d5612c45291e1cd3b04d8e6978f611e234234a315b1ece703987f5449f9566685d48d15609d992bb83daae8389d8a9a5a87896a8e6385583384fc6b35c9f32d3517706321ea385c905039b2e0cebba3a558b3828d210794757739d43
private lemma k_a_21 : ClosedState 0 238 (0x23000d000000800000000000000000000, 0x2008001c8070080000042000000000000000000) := k 9 18 0x1fc2ad352122aa5341b43c85553f28e318439529a898a128d855a4243c3d413648850c632b53504fc6b0ab11c06aa89311653520a9186ba421220f66ba220731ed0f2c42c425e4dd1b21e988bd96f48420d112d40694d4ab2cc11b2c45a90e084922398812ac0144cd46c872644f827c9103b032b4a1295d3d415a4387b3346b962122558b54d411b21cb112f2ac4f82367a8919ae24266962088b1697890aae55858966a8846cab13ea18fe0910bc6689b9ae19a5586b95a46806535c3d8c65889f2a4cb0e709f2a63981a443a622aa4950946c1ec2a639824a32aba40936045a86318319220630d6398ae8ca4da6203d88b54c7309b4dccd0495612040a8996918c69b9ae5881cca51220831029aa7e2462461354ad6b55c5bca8a5e3f825e1f9221fc9b2ac24410e31821c7b1061d99a11b06911a918c619a3d8ca20a1942b249490a4643cd7204a93241521aeab9072645284d890890936224c90aa9470ce919329d89092501e48d1125188305dcd728c20aa8a8e41c9914a918c62c616318d37041483a4a0414dd2126d3b09eac648d4727c23419aa884941052126c46a760fe5dd534dcab31c1cc03f5b53122c4c483018c2ba764f84389f20c48c7b35c0c41455112150c0a2a88958a88c904f86252a4212f4852550c63424bd
private lemma k_a_22 : ClosedState 0 238 (0x400000023000c000000800000000000000000000, 0x2008001c8071080000042000000000000000000) := k 8 16 0x13b1cc13b0cc4ec732443c94a2c42ac0915447f1529182ae489569090f0632c228e1529d8f614718c8b0b78c60631ec4d8249a6a98e607544490890848c9091a2a53b096a1e4452f1ed3703f88d48c0311ec248ea2451108b474ab2c44bc48c9914a08f234549ce0e64395e1231494dcb108b2a2122469565999a09f1ec0b1a466b8ca09fa461224f9ae478732c40c61cc652b41b44d4910668ad544a18fe0ce0c48d2ac04bc57235231ecaf32c2da4682341641049b0cd4d53b1e47b13714a26ab184744d8a933452a760138c28e9111470a54dd2318c9900b658cd732d3702b211952049090892208f2529369d8208a112d44415a20a3a0912a52351c9f090a76066b0e9d92341c16d6fc3f4dcab31c23a84852a4223a0c20f25451124a84841d234848d06908b35c1a46ba8a0d748c01d80e0ca21ada5ed2300c12358418d5320c18ccb0e42bc5d23c1a414727ccb35cc72a4bd
private lemma k_a_23 : ClosedState 0 238 (0x8000200023000c000000800000000000000000000, 0x42008001c8071080000042000000000000000000) := k 8 14 0x31d8d02f5095049c8ea19a588aa831e002c1a82525550bd172a2a122921ae2f52b066ac25153b47425e8e85ea8a82863a72a88598a091d1d4588568b9031c588f6ab851af66b8cb93758d511fc104104408102518cb2b47aaf21c820463064a723282f52d174b10cb0630b921cbd09d8f621cc918410ea282c48f2366683183193227cc704b5830218fe1e49918c3d9962e58905e87b10e8e9050414892564c49b97a12b26e329922cd4502c4cd19647b1a31e0f6aa93731d510ba8ba9895443253918c7389c9550b50872b531256418b35eca9
private lemma k_a_24 : ClosedState 0 238 (0x8000000023000c000000800000000000000000000, 0x42028001c8071080000042000000000000000000) := k 9 17 0x4d53f09a9632aeb0a7613131c14a4d89f1ce9b8aa873a6e83821cd34fd2d01a6cca5a4d4b904f92216f0f69da5a425374ac15c2c42c44c99a2aa648bd2e421c65902978d18468794ac3349b16128a0f2044b3618ec8ac2515512da468584a2a6a172b69360cd17a1e80fc8102eaaa234c7324a94ec1ae1984a8a892d4c49aaee131286b7826cc71668282f48f2553b0cb41c2045ca5614d324172bb86e9793e09116215264827cd32d48102c5352f6cf867d5350c0bd63d5728a9d91e03f8851ec45a564ec2141389794a2c4d30138ea19411a2c84d43518c993344244899211a08a104a92f4b921c145194a917204bd0923418c369325c88f3341725488d2f4e74744dc2e6669360519321322c4cd17a968234aa9076ed1d4ec1111d23c98e0f51729685ea3a1b82f40c69b98e968348b79628ea7625a07b5647902553b4749799234c9b27c2c412d214489322c4b90b903a8592e4b108f294cd05ca3a444c905c952234bd21d0f0a919a01242b0cec19533349b03f02d8c652842842891264589720f22d420c1114ac9a8da244b92641a626cb52c4cd01e8c60c6122334992b425ab6867d49096b3ea1a3a26a4bcf52c4cb07f19a0912124452b0cd4d4b902543b4240764aa3a54860c524a1a724bc95a3a589921520a95140b171c6147488a560a94752d2f48710923a04622c17c7b054912306534490270b518c549724d99a03708cbd39d1b
private lemma k_a_25 : ClosedState 0 238 (0x23000c000000800000000000000000000, 0x842008001c8071080000042000000000000000000) := k 8 15 0x11115e0e646cc91661ea2bc5744dd0511d4d4c908d2f459a420f51fc5ea5a2462f4039aeab09922cd390210f56340ae3285d05c8b3474988ea2462f45992a235750f54b521184156ab85c8398f62ad2f01ec8941425e3a88d4d52113f14926e3f88e81ad2b4d48d48c27e11d4ec97aea3a81f44ec6bb0a5e47506a9aa2223a23a39810e3a8891cc41c8b4851b33411b0fcc910717909192f695854dc9884c4cd4ac0941dc1acab1ce66856da1574350988fa1aec18325314bc650b34153502e91623a658b325411b13e4388d956658b93d49110f1210f44741ec5197a32c8f01ea5e39d1b03285d0f4598cb204a9
private lemma k_a_26 : ClosedState 0 238 (0x400000023000c000010000000000000000000000, 0x8001c8070000000842000000000000000000) := k 9 16 0x10512353cb693e1210f225a5493e7a996036a224849b07b2cccd0d72f41ec2bc891420f601e49f53c5515e7a8a38a389f15e919ae6585799a0af444879a2069a76529662b808e88934c9133c9714f1214746b95e0d73349b02bd230a316626c7b1ce668578489ea5e82352334465a6e39817a3d5211e41ec5189191d33419415157ca39ae9199633ca91395641ea9d93513b19e0ba8ca5493e8ea86029ea39662bd3b1ec0ad1d4a339c1161ec9f15e2ccbd06b93e6583c8550f50839162cd1d2444749099a6781ec7399a364d15bc0771e48717a07b2f46895e032e04d5f27e2586335ca3a466584582447b4cc9d80750bd354ec2be242545354ec998f632d1d11d494cf54c0f6908888a315e9182a49f15e35cbd02224e56d29e6b8f51613352332c0f2919a29b91e08892a2846d11115108f2a28385445525d1d15e488484913d408747491087090a6e21d4f262578544911b27a996058d352b448a46136245110999960aa06a063116ba8eaa8891a428380e626aa896312d9721d1d3342a42422a51d24423a448952bc4842ea908484b4a3a478cb2a4f52f415c2563aa2208723523344ab
private lemma k_a_27 : ClosedState 0 238 (0x23000c080010000000000000000000000, 0x40008001c8070000000842000000000000000000) := k 9 17 0x9f3d44ac2bca98579162ad3b41c364a882728391e25c8b09734c3d4cb04790e2ee15e23c870b0aa24ba9e0910911ec5991e1225589755c15ea792509f2a2364ab0912cce74ec23c67d07157544af88394f13914f1ea8389711c55c53d0723cab0408ee39cb30569ea2bccb4cc54427c54ade15f26a9983d4b90ab0f52e58d5454f03f8a95bc6ca4a00470fc4b25cab5c5434bc4ec0c6097154489567a84a8815355103d8448af83f9ce1d8b32ad594cd2b48412f264af0951a622c9704c441c6f5453b13300f5652669aa763d81cd4332c0f69a94309ca8e0aa12412e2589f1ec59aa29d80f6a788e13215c3d8cb55d3358441c14951d3b2663d89d966b791e10723c5789704892e0da4f8334712bc7b05946525cd30488ae5997207f0552455112b2764585bd43276838c1899a6a1512445caae0150ec26a25aa29792e55a3a12b2720e60ed2d2bc4ac152b6a6a4b4cd12f2ee12b32a4a8525532569aa0e10e0ab2644a84955f23d0729eb284ac92a0eb781ec91011629a9e4b83d91e4381d83d91e83a8e8e824a4d59154c12a23a9aaa20eeb7a5e11611661c8716525d4f4c51b03aa9e0b7a9e41d754741d446c4bcab474244b912504bcab4ac9c933474244cd57c7f099afa19a5c85c829ebe9562e4550ab18c3b0a889113223ccd0584551ec5596a08b1968d8f23e88da5a9a8132438971665c84b8b346cd3444242334a99020471ec51c4d47b25c1fcb32e50f
private lemma k_a_28 : ClosedState 0 238 (0x23000d000010000000000000000000000, 0x40008001c8070080000842000000000000000000) := k 8 15 0x13e0811bc1ac1f48127c5593611126c22ca301fc23a6e4d9569880f206c4848127c439360c612324ab0902519ae0874d4ae82a477045a3643cad087a6aa79220ab46c9185582049bac69184fa1e9a82f64cd5f4dc1f5710ab2b487a4202055f27d63494f504dd2318c4789a9331432a29b85848111e9294703a83aac240a464f9ae6587a82ccf546c87835826e23956568b30479560ee59a3609b4bd0f4d429e919310558960774ac988eaa68264479850ed35444256b7979097ada0a33246ba6a09b35d0554411e558cb46d2133423648d3104da7207526d4d444d10548c635cbd
private lemma k_a_29 : ClosedState 0 238 (0x20000023000c000010000000000000000000000, 0x40008001c8071080000842000000000000000000) := k 8 15 0x4f820e0995e4bcab0a386f0d647832d991e40de5595e54854c328f21222bd210a6a3a0ee9099a11d1ecd10cd2e412b5651d015c6f1223c89b8e72bd210489963453923424248d2520a0578963b84848e93e6b9962b24948e97a334a906b8c91a2cc86882e5252b61216154f5d4551fd5f05d5054c49680fe1854d2544bc0c25e8b95d432d2d3d42ac55d312f282a4211e54c0e22b9561531c47b059a4627d4709b04c9662bc3189f58415cab53c28e4fa568e86689595d29a09b335651d423a4892a8886483d8ca26e9683d8cb1925487a92287aa21360f623a2791e15a23abe956156a981bc1524093eb0848d072accb05185493654c81066a0e5599213e3a40aa3f87395e908558b30ab166478738be8b25799a09127cd72e53504f80c95dc73564559ce4bd21051c319460da6593e2ad1d04749b17a32c9f43d43
private lemma k_a_30 : ClosedState 0 238 (0x8000000023000c000010000000000000000000000, 0x42008001c8071080000842000000000000000000) := k 8 17 0xa31966baba028c5999a1226baa282a6208f2a52d0cd13b02b8914ed5129695807b4ed81335310bd04d49b09a936e187f0715a4750a30c66b99a1812e46d0d32d52d04da762929185c94f4bd5d06ba6e11e2964b5374c426c5a826d512969ba56a6a220cd5341669b87a8d317a4f8334b921d2d0cb25a272ac81369ba9a98a5e87819a6993616a4b818c648b35442a232822ca31368282aa6a668b55841ec0a94c4a193e2ccbd03c8f628cd1048ca932c0a34d49d90e1464c5233341315b4a92f561091996a991e0da03f86d1d48707b12d21ca307f2cccd2e51d03785c90e8e84b86f0cd16a16d3345c89643936048cf50cc8709691d19a4391665848c6f2cd1b
private lemma k_a_31 : ClosedState 0 238 (0x23000c000010000000000000000000000, 0x842008001c8071080000842000000000000000000) := k 9 17 0x444d71372366485d47534426cb309b0caa3a53435d050a30974ec1c49f3d4bd046c7357427c65c9b41427c51a6a64823d4f12335c0bdafe9b92f27cf532d2109d9ea09f35c7a9962f52d09d9ea32c5e84d8d11962cd3906b9722da11d29a4a8b95d48297a26208728d2f0952accb09d91d28c55992908c20e21ae0b63fa0a057c9bac29d9591595eca300fa408b35849b9462ad574d496826aafa560b99611c55701dac24c5352929182d89595720e51a760de26a414870ee97a3a0e60e64788e91609d91e47456ac25e43109baf29684bd7d31a102b08b7af20e609b1cc8f047a3a4589a2c22b4314142b49d80b22048f2b4ab3d52109b11e12f474ae8474ab246b28ea1372a63d83a92b23a5592f1ce9aa220de56c26c7909b0ab1cc2ac4795e90a366684c42bd2b12c146439ae00de478c66ba4601f57c6b8102328d63e85d27c11b4d51d2accb0144872ac59465043c9089090f57c8eac24dc8104ad074749095615632d1b4d41dc9ba0a64843c23c09f0f59d11e32d7548410e5591b474f5043a3a8297a07d32c669665485e83fa220b34ec0f4136648bd155955341560af57c558aa234c908d3342426b8558254471ae2a88d32466869966c1830a5e5ad11e9b89b81553713146cc905184f9922a97226e4c42344fdbb3421a99ad582e466a560c96553165c6b1631491634dd5f056a62a68256cc97202a87a1c9234dc8db5605599232c66b2a0b919a9593757d970c914f26eac80f69193e6bb063f820e9b95348c4dd1113146d5b4d410e5584dd3515291824a4246c5989182ac7f1365694d3341328e9212f5050aea4216b1bd1d04743d2ac10e1ea5e6588e97229a4d415621cad484cd3d491
private lemma k_a_32 : ClosedState 0 238 (0x1023000c080000000000000000000000000, 0x8001c8070000010842000000000000000000) := k 9 16 0x12a0aa992488992ac25612b29ea0a4211d29e48a5e558448ae8aa0aa3549127c19a22485264b904fa3a0fa18e8486499a558669661410a7a5e4ad512664888b039ca494747492a564cc9793e2562564cd1d264424ae9425cabe063a12334ab09f1422564bd09099334b905994b1332c266a564e412a584cd0ac8ce5bd4f0ab15e83aea04baea9792157425e2f51d09f04f8991d46a9221564297217217a1062ccb9244af5542f415eb7aea3553d544710cb03ca3a0790eccd2d4244254cd2cc264558988cb8a789a39ddb066a9e21da70ec9297206492a0672bca12ac276544910479166697204ed752aa288a79554b46aaf25a8aa1512442acb484caa2668488b495133446c334ab08d9565784883e99a5cb8e338d51c40f648831c910a89221f4b92ac0912e49f07525c46c952d4634d410e334b50b92cc212488b5172172599421321614ec256439aa5e8474912d49f051c55551264b925c2b6bb80ce3d82c95b21c911510594bc9715b284b92bcd3
private lemma k_a_33 : ClosedState 0 238 (0x823000c080000000000000000000000000, 0x8101c8070000010842000000000000000000) := k 8 13 0x1ea2e5312720cd5549e852d4517298848a725982e45a85a90612265a624e49709f0ad13ed985f041af6172af8c712e4381023b9660911425998e25d3b025cc73d40952cd9922c4d418e569ea26a5caa2a582b4548d925c1dc07720583554b34bd210c70850f259827cd32d456412ea1a420aa8aa1ec971669797210e66a5a16a16a0ee59a8a0a90972d44f4b35146505308388e3d88304c8fe2662a24cd552923d88b25c28e339665c84c85492e0472a49f0ad09a8ad18c9706311a4f90609e95a468992ccc74741550f622c999724b8514f50f519aab8672cd2b
private lemma k_a_34 : ClosedState 0 238 (0x20023000c080000000000000000000000000, 0x8181c8070000010842000000000000000000) := k 9 16 0x474a784745d0a916a9a8ee10e1bc1531bc43a422482a6ba92a39a0e29e15a29e5784fca795a0912b46895ebbaa20912b4244b551c9704b95223a5a91e07d12d224a907f01c4cd2e4990164912e45e94201587f00a8561fc63026c89225491e11d01025cb2e54aa2a7850831c5a9528e82d6a7a5e5ca8e4b826a0dc711ac2a44885e4bc4ac968152908be0892a44c892bf8b59b353d070a9025aa2a792e578f61721724c82563391d25c12c8f0972e46495214124a4d57713539c14c152285351dc07d076438572fe0b9ceaf852c49092a96122adaee5bd0701529892b5f45d53caf22c09208125445a8626a388a93348282a4af17213f1ad770979720b22542595e73804688e5c8cb1044aa4226a4accd41c484a994f31d51073042541286908cd41d6f0348388f6a782d4ad18e739b255824413f12c6b0a63e8a12a428e9784081ac915dc4ac1091754f4bd472ca548979425c84249104891d21ca904499a096a8e33866922548a12e423a8389683353525a43a8e5a91e27e1122fa2eaa20de1530a61247b5fca7a0e0ee1d41315549113125e8e8d623a29aee579a603752c2624b48153c05d5ad4f050815240922265554bc1754f5dc7709112a0912a40726692a3d8a791e02545d0254251d44cb661983dad6a797719c11e9a8a49094e4c751cb3
private lemma k_a_35 : ClosedState 0 238 (0x2040023000c080000000000000000000000000, 0xa181c8070000010842000000000000000000) := k 7 15 0x2a49f02a4711740ce6995151c9a96608d15121c7b16f41c1222647b39c1640892b46321c5e8244468e20ba0655b43b0a6548b51323d84184695225e579a61522648b25c2422980ea9092f14c7b0424711b45a9064f805d6255128e978aca425997211626427a488a90541ac668b284bce70af41c510911d55912c152578de09daa259507324ab
private lemma k_a_36 : ClosedState 0 238 (0x40023000c080000000000000000000000000, 0x20a181c8070000010842000000000000000000) := k 9 18 0x6f2cc5581dc12a9e24abb8484b303099a2e5750215452a6398ab2bc8d027c0f31c3d41c42d4f5172a7aea3fabe0beaaec58af95e18e2f65c5832ee2aa0ca2f57b2ceba81ecc763c15ea2866972192558e215a2cc558fe15e15e2b555179161684dd8364e4a953c0e21fd8b03f98e0e2bba9e12e1c4554d597316118f7643953d474c41bc55ca6ab29eaa22be55c16aac82a4478995444899a2a24a8082cc98e0468aaaf9915840a663aa690a9e079122668af9529e9254d40e64b8428a90552d48f03198e25c5c8174b926411a31967018c8731c1471b4871325c92e06d21c5c93e0751fc4683354f03698e43aea4795a2be25c53c9f023cc71720f46308f12e3fa8e0f213e3faca5a90609992d1b5770266a896f1557755c0aa63820c3e98e33abe025a0aa66bba6a7395608f0912e49f051c9711e5c8c92a42e4ab22c08711a23ca92e407354c8f2d4d350c31c2a456aae0af1523d8ab32427a544550a199a4f56128a15123cc084955f2aab094555c154544545215854f4d431e212a491e09908d23cb331c10e4b89f098a963348f07905546114b4c4a91ecc758407b116d19675554551d3b0174cb2b421c2d4972bc192578b31332d54509e82f45ab2ebb85a92e17927aa39352cd45194006a4387638aa2488544999222647b1a604d4ad18c07238aa2438bd02648753c29e578995441225445d4cc7b026a329522655134c9702249716a3184b811cb985d53d471ec9f01ecaf2441749913e599720315ec13c66a660915f53d13d0599220e7145515ec19a348514cd5913d2f60a29984f4911332a53505415124457324ab4bc544145335512ca9a848852d6128aa8857aca3d836657a6a4585c88302ae35aca544831a64784ec9a99212d334b916a5589081ccad13247835823483334ab31d4309f0a907f0a91ec6996a1320cd2645490e5c811d532b48f51d07
private lemma k_a_37 : ClosedState 0 238 (0x100023000c080000000000000000000000000, 0xe181c8070000010842000000000000000000) := k 9 18 0x2aa04891a5789f14b5c426aafaaa5c8585510aa92d5645545444112d335352e44d427205f2a45aaaaac82a99255855496ab2082335352e4af53c5645645644e5412a6468564550c753c7f57c2ae5c857d4f2b4172a78545770b08aaa795a0afa9e56aaabf856a729a9ea1611fcbb94f4c42b46844d591296a789892d0494410bc8aa544834cc98ab22d65bc968aaab2a08ada6a5c84d49cb1e0b52ac20cc75dc5049682d431c5a90656aaa4e5070550c727c02a90663aaa0672adb31cc0b920c6593e11e6390eaf8638a995a0b527c2a24195a0b916a20956aa88285d2b2b8899a72a79ea03187f2b48f0bf95a15a122638b555422cc92accd50c49404f5853318b5bc023c136dca931cb383b8568a131cb309f0af4e4d30438ee45ab616f2ac45a860245675ad714f55f0b695d3d413e3249cabe9a94d0478ae08e398549351ec458d354c544388a908f0e617cab08d152458ad93d34d8b12d0811870ad13e2396622c2447b2341167a8e2b7a9e17f2ac2de54d712440d6559921ea9caae9d819cf52120574710fec695a0f52e457d4515912212d5acad0ab3258d53c0419724b85c8f52ad7150c26a5c826a3254f2e44b4f5204112579571021522b453ccd2ac2eaa297d0c596153c0e220c97514410b09120ce7a9311ac2444499a5cad613e1872e49750c057584b952d555442e459cf50ab08115f2acf50b098b2acaf15309aaaa2087399a5ca9e0b915eafa4a0584412e46695627d434cc0e63d898848895554b30489ce5589f5bd2f1810572cc0af4bc6759c15e504ab41c02e92a27d6b2cc0cd2cd45204234082a28a7812ca58f608a69a5e5784395a4b82982a4531ec4193e1225997217216b53c670aa8aeab81ad6b020a82c5a0e025a5e102a292d2e4599ce55aa202bc39c9720c39cb32e455c2bd5524a4b4ab56415e55a9a9982bc15a2cd6b12cab4f52b
private lemma k_a_38 : ClosedState 0 238 (0x23000c080000000000000000000000000, 0x1e181c8070000010842000000000000000000) := k 6 12 0x2ac285393d42445bd2f0638ee2b6594250c706b2fa9e9656444bd7713b0478f622d6f0c74f48d0feaf810eafa7627a979a6848478af1720d615e438f62ac27c55a564cd07
private lemma k_a_39 : ClosedState 0 238 (0x23000c000400000000000000000000000, 0x8001c8070080010842000000000000000000) := k 7 13 0x97a4612f48c8daaaa88e21560a307242856af69190f2a412321c4b95202ba6e06b23c2babe90850d5f49408888223d33484a385044842ea6663a46418919111ec9f35c2442de649594848d8144831612822c29091128c2241cc48aa24f4ab03112a5691a848245090570830c52121e0572669091b2ac125236cb8ae4382ad1b18108911ea0a4a27a56423c8da8a35d2109f0410ab0e42190623d312a4a5
private lemma k_a_40 : ClosedState 0 238 (0x23000c000040000000000000000000000, 0x8001c8070080410842000000000000000000) := k 6 11 0x25854a620ae48c8d956123156418548318a95cd310633d4a504fc99a6a05f10e98a36484889562222229f9461372acb333450c43d390a688d9315ec9b444d1
private lemma k_a_41 : ClosedState 0 238 (0x23000c000020000000000000000000000, 0x8001c8070080450842000000000000000000) := k 7 13 0x3d46f04f0910aa2a44c9ea15a849561322b49f04c523242a283383784dc672ad452625494a10948c8d8428991310989090f49113204d5331949b4ec7b08f13726c549ce52816b2954f48c4dd1b012e3f8832b44cd391042844f484ab31c22246c9b1052ac26ca53442be3f8a90854bc0458caaf8fe2a497854a763d84a89106048b1fc99a6e018ad64898e0ea14a9582a83a8e21a4ad4840fe5282c6338fe1c49144415d1b2accd
private lemma k_a_42 : ClosedState 0 238 (0x23000c000004000000000000000000000, 0x8001c8070080470842000000000000000000) := k 9 16 0x43a364583788b12e5284d4919221221fc2543f89714690828d3548cf50909431c40ce9b890aa250c7f424ab03f8d213748457d233d49f13b14342456c3187712510914a3a8395d40a332cd74f523026d3b21c26a4d82a83c8a7aa27a835c84a861ea99a8214f2866ba9a00ba8251a76af83a83f86b9126588348c9f0a89ea246848b793312527a9d90957c4d42863f8831041fc8753c5442a63f88d425372ad2100ce55a42848484ab3d51b31c2144944956f2a29080d63993e8784dc97a4213e87a6213e2424d83187621e12f19d7b1a521e24292a860410691543caea9aa6252825ea6a8227608b16d5056f2a2ba827d6f2b6ae8a082a6b789255aaa9089789797b26ca18358026139363f88b5bc1fd5b4942aa90824239aaaa8a4684890883808726cc757d2127c0438ea224c728d2335cc904c44d4989367398e2aa4c4137286af836a7e35a6a5584382ac710710410e2dcaaa4f55104590e07531ca30d88a21855944dcaa92b544672ad350991554c50948c26c21cc70918de27a4394a13622c2143f93312418c3f8b213628c11626d5d123554266aaa6a3a8451c4254478d255a4243ccd
private lemma k_a_43 : ClosedState 0 238 (0x23000c000000000000000000000000000, 0x8001c8070080474842000000000000000000) := k 9 17 0x82846a46494a30a326c26cad95120a0a50f651a46a281f49f03294643c41d2509f09f48d2135c28ccd2048d83d8544873242664189d8205513249b026e2d9363394a73806d8316d26ab0873873a660f60891ed5f4ed750ac88514a4d8cb19c9f04899620c53c2a84310551c244484890fa3d90e05b0921c81c81c864836ba8aa51a4610e082936aaa7607b21c047a0a48d5f20e3d8a34eca502829d9231ed5f105246b18242af9360f557ccb19c9f4941ec19a6489926c32457ce714f13551c57ce71ec57c4e54726c8746cc705f12b121246a78fe28a1214ec9b0b7a42668ce2de24452806748c90b0a32851415d8317c4fa564a83f88887e07e1fc4f8020408fe24a1f92207e5488e08221221246d6957c22248a763393614a44a6e092abe8d88da223029184a80865487f46c889362257904083888546c2149526c44aa24381fd0915f2ae2de9784255f05954d370f52a299a4229e0d609a020826258e20d61b8848ae3f8098388fe1770cbac625826358ce06758c0dc2587a37a6e0c9091335510552ae61d3521d23016304c671ac0aa828fe0c94842123a99aaf81cc7f4bd3703887f5e41c56521d1b0b192206d24aaf8335511c5092628899626e26c2768281d4a10a9a864eca5425250af8fe102504a9ade15202f53c5bc21abe4d8b793d2853b050813e9d8e62863fade4f5090a9545370294f557c7384d8f51541363d44b952a8a6690866833491212658529092843348480624899a28284a9e03fa7a2a29999aaf9060a95148491291819a9a94157c0ea739234dc0f56ac7f53c1361acaf9234dc0016ac7f53d511250a533426d055951b31cab
private theorem closed_a : ClosedState 0 238 (0x23000c000000000000000000000000000, 0x1c8070000000000000000000000000000) :=
  (br 143 (br 154 (br 142 k_a_0 (br 122 k_a_1 (br 102 k_a_2 k_a_3))) (br 84 (br 168 k_a_4 (br 182 k_a_5 k_a_6)) (br 70 k_a_7 (br 56 k_a_8 k_a_9)))) (br 73 (br 153 k_a_10 (br 103 k_a_11 (br 108 k_a_12 k_a_13))) (br 78 (br 141 k_a_14 (br 135 k_a_15 (br 136 k_a_16 k_a_17))) (br 83 (br 103 (br 70 k_a_18 k_a_19) (br 153 k_a_20 (br 108 k_a_21 (br 158 k_a_22 (br 163 (br 145 k_a_23 k_a_24) k_a_25))))) (br 88 (br 158 k_a_26 (br 103 k_a_27 (br 108 k_a_28 (br 153 k_a_29 (br 163 k_a_30 k_a_31))))) (br 103 (br 136 k_a_32 (br 135 k_a_33 (br 141 k_a_34 (br 142 (br 149 k_a_35 k_a_36) (br 144 k_a_37 k_a_38))))) (br 94 k_a_39 (br 90 k_a_40 (br 89 k_a_41 (br 86 k_a_42 k_a_43))))))))))

private lemma k_b_0 : ClosedState 0 238 (0x20143000c000000800000000000000000000, 0x3c8070000000000000000000000000000) := k 9 16 0x1410c74e41715b44851d2f42b457ce732d4313927e9282b45b8c757d550c706496e0f20f22848b12e5e82f46331c4101f866af61aa4196e1660508964589720cbd18e7a8192c196e31c9b0e717a5681263d4d519a5b85057b0548855ec5b28a5e912a38a6865a5e31a9b82a2448264931042dc812b4183104ad51c48a8215b05e926a995a0a12f463a8e0ad2f53f4a413f5ed4726e928c2a928f8325530e718c2bc9301ec8747c1965688f9252f4224af24c1dcb32a417b54c6315b36651c932341f41022cd4724cb70598af2a4d333c1666680c2b097a13263a8e0cf0892f459a8e3382ac6798e488308911420c626d2104dcab0fe318484ab15e4da8a649b213f05291aaa817a6cabe51d435dc93812d5b23e1aa06347d510d90860ba31a8614a69a8e24203f10a6c8cb2940630fea1925194c948c870594525512529fa4627e9795604bd5f294509b214a659ce12f59c1280764397a34d210439aa3247f2dcbb
private lemma k_b_1 : ClosedState 0 238 (0x20143000c000200000000000000000000000, 0x3c8070000000800000000000000000000) := k 9 16 0x24249c10621c7a9652dc18f32c6cace7385c56d1655153f091ac252d274a448c0d94a56739c24641a7ea88152285651fc6c96951c07723473b1a51c31c6c8a193f5fc5f4aea8e28e505634a4142ba82948724ec68a88325b55d40ab354f51cec69220a149c39c9114a1064398e9c854d5f0f51a29480deccabe91a8a1434a46783b9674bc9fa42ad8b08604b0b3293820565252a1829a4689b57c5dd4324e9f815a278fe03fb42ba8c68c758461143147644645751475c4914e525028ecf90ea18a38469b212a2f44eaa2153246b88b5b36af82e2a894759c179a6978244544cf1511226393a18e56ca506798e32ca19429c84684e86594234d3904da8ea1a4aa486c81b2528cf54c4941dc5ba72918a9a86af8488ada42177545230914e53f08ea8615a1b252a5227e92a8eaa8b6815a3254d484a4a5e0a391a1fd6d16e1772342b415a488af2a55116e908c296d4a5410930935444a4a88b9b1254a7e129166a393f49d1f
private lemma k_b_2 : ClosedState 0 238 (0x20143000c000000000000000000000000000, 0x3c8070000200800000000000000000000) := k 9 18 0x15e0830eca914f05784a529a200aab88e27a9526a822c4b95a29e5599627e0cea8a5ba8e15c484a2a86156ad850a4a5e815a68817c439526a96e0208dab8816963d2f28aa7a3a0aa29407d10e1da9e494b7166a397a0a992ea78e732c930449ea1560f67a87a8569cead828e9c8f69298e4e80d5244bd19aa884a490aa238832c6d0c94842f4912a41290e4a0af62d20c95a5971932e6bd8da19a325212dc2a417c8314728248449c4852f5d42dc55b465980a918cc71669493758c19297814a9498ea0aa63f82b46702f90628e15d51d2927ea78102419ce2dc4731c4dca099a3249d0978488a095a5597a00a08dacbb52359265681b4bd06d334832dc20c1527392f544cb2251f04e4c92a45681a4c71ce558a38a7a8a28e136a091d2929b831ce71969c89ca4ab189493709b1166384fc9c95a04855f0dea09392b48eb1e12f24a439920c92a456a8ea98a626e25e4a426e568823348103a93608e136949375b41292a44ea3e2f55151c2341522844e49d19c2c8fa26cb72cc2bc15aa39655ec4a428ea785d5b48d0488822ca8e8504ad12947448ada0cb1562bce705ea8e39c875eca90c9a3e53c2bce708faa62cd471930e70eec1a6ea883e89b14726e4bd8312f08fa5e0b69b95a03b4bd1d64c23e979255ccb724c10ebb8e7055aee4dc2cc57ada57c8d09baa24a49b0b31fc730af03396e1122ccaf2a40929522cd712444951d2f4d333c0e2638379272942440d14dc91544cf048a6e13749421d453240830712cd511363398e099544cb2ac13a6786686689b929544710137585211d4cd2355519257820ca092549c2ac8d2f4d9
private lemma k_b_3 : ClosedState 0 238 (0x40143000c000000000000000000000000000, 0x2003c8070000000000000000000000000000) := k 9 18 0x2a45e843812d3b24c04d624990bd224a5032a8a64ac217a0979265e8c9544510c7192166a892228601a45b48c7b06507908d18cc72f45bac21272f4525511442b429464ac20c74ec9bb024082b48f0b35449151c29e51cbd19614b02946167cab0812b4cb16e041ac20fa3c8a91846897a9785b83cac216e302b093d52c9ca6e0f20c68f22c24c8c2528ad1210598ca31c412a4a7038850c2d630af69784e5434dcab0a92bccb1272a204ba866356114f515211272a26897a44a520812dc5245c42f6779a29b93d55c296b58a9aae05aca34f57b246156a9a5e4ec94aa21562f466815e648cd5447116eb4826e4598e32c2524dcc714d0ad0c890623c914f43bd373240e64bcad32cab0688689225596603d94a254d109532426eab99a5b852c18e56a8e4f5512e2548fe08f2446882c615aa89de49c911a25582f4d12dc2bca899a0558e21563faa26591219232c54c9393d13d14440aa2011c3f2acc7244a747c5ec31c544ab2529e8738156b994b2f4224e75854305eaa212158410213ec799639ca4aa22a2a3a862a20c797aa8814a44ac2a28e617a35c0bd224611a2b98e72ac24e5e8d14a53d1292d249d254bc0439965252f50caa849c28c8f50c4bd491255554748c055aa64a5514bc296a88a3897aa252cd14f429ab194b02b56331d4749d1f2ec5141a2be95f54c2a6558655cc0930bd2a44f8ca0932f454a522ad7b13d5cca9a9e2ae52d250bd5240a91942b9661561575bc9eb260a95142c2b7a420e29c966bd8a38489561ce638548548d226c488c627a4a47358c2ae9e92954d370a495608d1cc55c55d8b1512c6a995612263a7a28e4f52917b09355c2a6ab92558d3747ccf
private lemma k_b_4 : ClosedState 0 238 (0x10000080143000c000000000000000000000000000, 0x6003c8070000000000000000000000000000) := k 7 13 0x4fc0b7574b331c4bc4fd235f44ecb19514dc18e2625e8b762c16618e5ba9e0c72853d51caa90604e91a1fc1ac19163d6f0d6b19552ac1fc9e94e6382cd510989532deb1825e49956b8a1604b88758c8914724cef2f43bcaf2444bca08112b89560a142c5b85d49117aa894b4c428c3bcae885acab594d4fcd105a5714bd8506c56b185535634f4bb
private lemma k_b_5 : ClosedState 0 238 (0x1080143000c000000000000000000000000000, 0x1000006003c8070000000000000000000000000000) := k 8 14 0x5983bc4caaa3a827e98ac616e0b3554f551c83068aa217a0a95f4b69ea3453f0a30cf2cd41014e6aada5f4f51a2a39762a219633c2a46a90e15e04931c688ce52aaa19e32c18e33ca9051d53104d521c262a98d2b68102aaa761512a6c6a82c295a0852cc31c99031c995547514b0995049e82a69e94f2969893f58c17a31cb70b733d4720c2ac5e8cb0bd0c71b4429061522f58b02349710a5e86790b31c262388a093d42ccb1cc2f40f25999e32caf03d03f889634490bd214a52b40931cc24d8b10419413a1e8be08d3d49e8d217a32ca50938de33c7320c59c54d4127a4c4af2ed6b08309189354c31d475ec2f41425e8c75ec4f5892dc4ec9ea1613f31cef494242a780f2398af5b4beaa213729ea88614a950498ae216764c50498b1a1515059b2ec06d20c3397a0d390e4197604b5ec2a24c57b53cb351d2f
private lemma k_b_6 : ClosedState 0 238 (0x180143000c000000000000000000000000000, 0x1000106003c8070000000000000000000000000000) := k 8 13 0x9d8e70bb065a824bc2f44bcc95cc930cd1965984b8e70cd02b97a14e6492601315ca35cc5049db06c582b54d0aba9a97851a7ebe9560cf1ceb685da1614b42c535514c42ec4982ecad14e56ccf4fc9d86353f25e0cd2343faa213b5dcaba161ce25ca92ac04190e39d7b2a41925684197685833cad192a890227e05044d2b58d0ad176aaa1605d91a5e824ccf17a56aa239aa617d54ca78508a895aa6829454aaa2a649cbb004491152a895aa0814d5b4b5b66a9839ca32a6c5a7e017ac68c929c35a1656a7663818eb892216624e558b7098ab62d6ac8b38ada5ea8b1a09107a84ab69855443aae20cb2bd552b460c4bc9d9460ee1fd5332537
private lemma k_b_7 : ClosedState 0 238 (0x480143000c000000000000000000000000000, 0x1000116003c8070000000000000000000000000000) := k 8 13 0x13d57431c51a7e52c33e2f85553127a4389885d8960cb29c4392626e4f4ab54c57451d311654fd2315d26297af61554c41aa31c8308715e64aae2f22e29897a0a94c421c3e9921654c4bd0a3a624f4c75ec27a50931624b70a5aba14b284644914ec0aab52568534ad142b9ac698828eae85495958d910ac989644914f50b0ab1522ba27aac98e2ec15a638a39764086484ed792b26384f5790a398eacb420bb31d81284029d7b27eb9a8e535654c52714d07e1531662b94a2dc07b54c63098a162dc244b893154c49d8320c23c0a15ec1b2443f92664854813b4209db42ac8c4a7a489312f4ef
private lemma k_b_8 : ClosedState 0 238 (0x400080143000c000000000000000000000000000, 0x1000156003c8070000000000000000000000000000) := k 8 16 0x2162fa5cd530aca821262ac3faa65684186790b5640852ad9126ea9ac6282aa8216638b725d470af0beb1248820c9115e0952f41462398e0a32f412cc70ab2cc7301fc448921e425294254af2b424e2484fd51057aa2a995a5db1a0c709d33c8302ad5320c2442446d15320dc52142a2a985455962c42da12b407f13a9896931c0e6c6842d8d20ccb265630c714b54c276c686d4931762bae290a2b4af07315e0ab84a5298e4caaa18e13a4dc4c90a282132488a52b5475ac0f42d2db8ae31a578b4815d890658e6b4b1a51dc102b43d635b116329624ec7831cef54d31018e558e63d58b1321760d92ec8902b4731fccb63551031c6595a2ed8d5054d050aba0ab15127589039ad61371cd670af0a98e62acbd0af14a648124ab32d570ab5a4ad0b3aa2574bb6341922ec9d51d2f
private lemma k_b_9 : ClosedState 0 238 (0x80143000c000000000000000000000000000, 0x1040156003c8070000000000000000000000000000) := k 9 16 0xa3aa6bf82455301d4af5ecb7ad65355d049ad60372b55355c39c13733c85ad655c9300a920c558370756b29ab681123d483156bfaaaa98a982ed5d1531aab6ad655c19e46a9ab9a7e16f2ac0892442a2ba96d234bd0f52dc0912a44eaba52cbb354056b26b695b5440c5b1a56b0aaba6e9789f85453f1cc59829e4dd852dac6820c6b5fcad02dcb317328cc751d2709914a0ab31c658ea0639462cd8529a02448954449d696158d2aa56a7615a10e5d815ed08c2274a90bc9aa274b70d13bc54c5553b2963321472765eaca106aa83badab582cca916e24616d2ca54a8e4ecc710b10b5c4b293b2ad7502ecbeaa6858ef5356305799234448c22cc90a0b1641af604a90226483664244a0830ada332aa850483594a907f0a3926689deab8bf8b583bb225fd570910fe3220bb2acad98e15a3447f5fc18b2b6b592297afa0fe3bd4d009691b2e56838848a16b9ada16b48ca38354a9afe55d650488a78aeb5afa15a12356ca7afa0ad9552444cafa638cd8aab6a62cd55d42ea3283c821c3199a979750af65c51ca9ae656adabd817631cad24468816629d472442aabe82dc811224996f2b46dcc59922b8558c70d518eb782e6b694d62d5310414731c910498960fe39811640afa438164c7244ad2658f54451c1a75ac73534a08738a394b28c0ab535631cd8f0a083a95ab681aa274b7216a3acabda4e08f14c54c2995628e2aa9d9460b184acb81c5550adaa2be9ea41851c9d15328ea8831c3697a505650935b56b0c6aa62a6b2831d47555574fd31
private lemma k_b_10 : ClosedState 0 238 (0x100143000c080000000000000000000000000, 0xe003c8070000000000000000000000000000) := k 7 12 0x53ca0945064a9e17a989554fc2440ceada9490b634ad10b3240bb584811560bd15ab8a52ad82b5a31512b6a98d34c44c43254d29692a5e2da49403f12eb3a5e39d8b145053ca90ed6b1ce368b58648b88ca2ad2f02dc412055960c2d65680d95fdab52cadab205bd931056b5040bd2444fae29796608d3d40408893d4ad192be96d5446c92954d37
private lemma k_b_11 : ClosedState 0 238 (0x100143000c000000000000000000000000000, 0xe003c8070080000000000000000000000000) := k 9 18 0x2bd5527e15632c738658e74c52f05acab03c97ab0a629382f4b98b090217a55a5e24e25e49d4328a91ab614234c246418ad32c2a43c97a1965982765e8cb5fc2dc5757f027d5d14a2b47909f285614dc2da568b703c95a514bd50c14a31c5ba6eaa94e1272942b4d70418a5142558614be93e294ad32c0b74dd6104ed6127d5d09f514bd22428a5e8a293f57c03d5b54349c16d4fca597a2c20f40a5b7a1e996c294550d2f2ed2900923aa7612665832c81334ad09298e0b3a86af9965d80931d4cd2b421c50cd70a9a864ed570224632b52f32c02b284d72ecab0a117613b2b45d8568ab4bc06ba463f8932b54f32c9f1611610ce912328ab514948515232d6af8153214d748c9daae1715b53f0791420a2afa2e8a1a46358ae8ae97d5fc48cd722435c4a52f27e49ab6097ae627d450a183148c258ce97624c911232762be47849c97aa2b68f209a50a621711aeba827d4325e2955d17504b93e2b571067c5d27c558ad35c9353c50c9da4a5e805d8a70d4a1102b09556342aa0c729c5ea7653d8d1340a7ae65e81fcd732c9da6215d0a30baba92225591035d9b2142fa4095ab0aa212f2b45d8a1056cc729c29c4c45098e55a7615aab8ea6481b4930c955c20d610ad06132406d22d232825e82aaab92666956049a9e5ea5231cb742c20415ebf93e0a735cc703aa4a28656c9f0a1a5e739761451290a750d5f1251452ba2eacda869782ce43b3601cac2afaaa1434bd2542c56ca1a4e5d94a044a162e820849c46ac234841912bf848c8d13f25e42c5cc42c91ac2cd848c85ae6bfa8627e66d252ec27c2464f89511c0955cc2244a94e2c24fa863181e44493e859ae5e815693ab613620c0840cc8f13655a1605d8fead8055584ce90a55a16508515432aa08b104509564a8b7807d584a788eada4e0212141f44a93e021584a51468597a6485783a81068596f2ac5799252889334d9
private lemma k_b_12 : ClosedState 0 238 (0x200143000d000000000000000000000000000, 0x1e003c8070000000000000000000000000000) := k 8 13 0x5e8bb23425e4ed89137276aa84bd7b585510a30508e226e319920ae5bca884f8a557c18d3f2ec5840c2b0897af23197aa184f8a50648bd50c9795605e90ea197685827e6898557428a5dabe42c29e5554526e4ed6b05eaba166a79550264c70af6ad51059a9e93a6e03097aa7a7e0ea0472ba5955b27d3b584145284bb01563485920cd12f5434a430e26e4fcab0ca5e82ac3297a344bb029d514dca18fe28a1752f4578bb54427e528a10bca8a5d4bd50c8d14318e25e14a9f97628e18e9f8224ab4bcbd42d490bb12942c54c2eca150d25
private lemma k_b_13 : ClosedState 0 238 (0x200343000c000000000000000000000000000, 0x1e003c8071000000000000000000000000000) := k 8 15 0xa31aa2ae5597a0bb584c706b84a9aa5b85597a2ed2f157013cd755d6150c02aeb087acd9a935c2757152427c2e2554bb152af8b895353c1553248b55d4315106394e2ee53ca497a177594a49552ed614fd4505196f2c21755957357c5c45ec4796125eb9a8e16e2e25249313aa78ba85ada335aaa82f65388f5cc63d61286a381462acbd63ca4a5e31ea7aa215a16e3f8750b2a8a5ac5257f57c2b42f56151d6309797a2b62eab285e84f85728c45b1e2c2cca8e0ad2ad4f49d31053c53d615453105ea7ea1853d651655ad454a42ae9785855d050ae62b53151c122cf8196c8aa63555750d25
private lemma k_b_14 : ClosedState 0 238 (0x200143000c000000000000000000000000000, 0x1e023c8071000000000000000000000000000) := k 9 15 0x1fd3106b8de18e2946490e9cabe02331c2f698a8693824d5b28628612a13e21d8f2a6af92f4c45849889fae6a289c8b0a5e2c228a46a7ea4aa22864fc16e2f4871752445942945849f10ec782856d6652700de418b33557558d311430a916eb1854a7e92816e7a893354284c71929c812a284b70f52a5311610b092698aaaa2a8e2be27293832c15ebd95357c93a6213f5cd4506393a0f25ea92a88479650b75740fe508bdaea0bb2855d56c5753715f0274f55ed652fa0e98665484596eab84f81aa7aaca5b57b065665271652fa15721c49b1e0bd2b57b5453107aaf62be50c3d450af65bd390bd96e50c2a4d082dc392747d0b718ec0aae35a2f654a7e92817c7a82f4b89ea5b87a8fe988ae8aeb0e1eabda6e2ae0f50fe98af6ada8a01948d31d8705b9593524489f9eabd822cb718eaba92a394e1a21a2354f501a43d93e22c579a2284bd02b4d757c2ac0ad13c9f28d3732c0ca35c2a29384ca8a988459425e8928208458630f63c83489fa4e1fc6d584c715f32ca705ed5b2a2a185453915b2aaa28a2a86af8262574a2b3a1254c4b0b025e83f85c5c7272a29eaa38b0820cbd0a13d5434fcbb13b04c8ad5855106a96e9c87a8ae9452f42f4bb166a38a88a1a8aa78a185b4a191a2a4bd4fc930791ea27268c185204578f624c9f35c3d416e519ae5d829e4fd812ac2723b8a14ecc727529
private lemma k_b_15 : ClosedState 0 238 (0x100800143000c000000000000000000000000000, 0x3e003c8070000000000000000000000000000) := k 7 11 0x16526e518d5059af62fa5756316556c5f4c2a6e63897943055854ae655ca115e648738388a12a4c74f40a19ae34d292dc890b725e14316c31cf50c72854709b98e2dd2929c5849e94709f31c13a2b8ab35c29418e9e9252dc35434c6393e0c72844496ea384f5830b198e55ad67a860c20c5094611a59ab61429e85f4a94c4e70912bcbb
private lemma k_b_16 : ClosedState 0 238 (0x10800143000c000000000000000000000000000, 0x1003e003c8070000000000000000000000000000) := k 8 14 0x604a885acf5594c7143057af64fcc918e9e8a1856c55d8d4bc36e6babe9e85184384fb324fd5b03557b2dc3dae60a363cbda86a394e0e75dc979bd13d1b158ca5856d9f50c9f147147286b195b64416558d4129612f09f57ca32862cd510a94f435431c2b94650d4763c50ca582c6b0a8652d3d01021d8c717cbb96e04758caf93e1632be5e8f521d4706a84b51c28d5f56d7b043a8e2b606315c21c73abe51ae60c620c1564195f28c5b49158c2a21aeb0b62a1a7e5d8bd85489d2ec2ec2dc4f0f664851c9e98f27eb183f85583f98b2ec730c928d810bb5cca10c093e0a3ac6a094b5ec54451b1e16158d3f1810e609e846b19735ec2d6b1a7e0a5aa251b1e3581b55f1a328ca72f50b
private lemma k_b_17 : ClosedState 0 238 (0x800143000c000000000000000000000000000, 0x1103e003c8070000000000000000000000000000) := k 9 17 0x2dc21cb486759951cbb05e8204492ec2ecd951d610b70ab96e2f5610b09563342ccc73654f0814dc085505830e6055b1a369121852daa085748951cb7051c2ad6320c9d31c042a8e688a098e6c96615d142688085610d91126884bd7b284bd03455d2c2a38b08d19469f97617f27c1ae5fcb59469f813eaeac2a398ead858c9db1a09d9b22256327c6b85f4b6ac254417a518689664f8d75fc05b93ab095ab5a6e0d527473869828c8914e10aca5b463c1e4d903c9b2225850410b7085652f46942c2544830adafe2bb0a05f1ce05e8de204ab5ac83594bb50d290388d920c0d32f456a8205160c13a52d8320ca114d2b62dc2244e86142505e863585432ad6b0519b21922ec9d0bd15d2dd294bc13aab8b58e634d0b6dcd7021c448d629cbd07509d11cc718912901222c9565e8c72b56b05658331c4ea9a13f63c56427eacb1e5cdb1584bb023c731a65e8284a31a65b85586f2b2639ae054aae4184fcab93b564a33258d0318b08925b8648bd0ad17d2c23587f31c5ad2942c2b263827c2149d9563589dab65e8688c72ccd905bad604196ea1ac21613162083646b90a27e2dc6b20cab0bd15f53420d6131cbb05196e29a50c54992041aae5358531c9d58c16e1925dac215727e0a72f45da86b091e1632c21695eccc97a04958cb096ea18a94a455c2c655d610419a2a6ab263a8e9e8075324ad16e858d90871922344484bd0b0a715e6c8fa25e4dd8518402893a6c98e0638caa397604e9b22768598e2dc51c9f976b09022862864ec18ea39435749eaf20b9a8e4ecc75645949e813aa3aba276b2af20d38f21463698eacb420539b242cc717a28e5db0228e4fc4f4a3b06062224a318d10b58c7301898e2f4b3584a1050c7357434e4dcc756451c286a3aba2ba5a42ad594f59124525
private lemma k_b_18 : ClosedState 0 238 (0x400143000c000000000000000000000000000, 0xbe003c8070000000000000000000000000000) := k 9 15 0xa38638c9584564b08638604b09422455d51ca707a9ae0af2244999614713f29c44af65e83d473873abe4e98e9485b81962f4630e6b1abe6780b331d7b26ca19b202e2be94eaf8ef54c3245842a45b8bd51ca71b2bd84c4a956c19e558a90648cf5cc738d92ec5243bd611614c4bd020c5dabea985d8bd5ecaf4fc13a3256104f5532e6c89221732dc81057ac205793ac892228416e0b3695a12848167c28e26e4a4a394616e2a4b35ecadaeeae84f56f09d0bb2942749f94920438ac227e19e48ae2b483656106cac26b8a680bb225972dc77ac2a3a969785485099215d2aec68ad05e9922cc63a8e53828cbd12f092658ed84e47b13e5398e94814255a866ca760d75bc35cac9632d2af8196c8aa6ab8244c90569522f5630bd5a42b405588e568e6638bd0286008e628ca70a98e663992ab82a6538ab3241563998e77a761462f69e82459f276a185e8324810c918e5085d8d22f5310c74f43554358c2a423cbd16e0a997a478c74f417a31d8f4ed5751c2ac2b4b71962c264835d7b2e62522746a8409762a45eb3e1763065185258320d77276ae84f4bb0ab2f40a360c9d17ab085d8bd0e2b8ad2978b98a9050d7f1316a55f13151c9797628e4bc4f5572dc244262bf94723c14aaf92f4a4bd52d0b
private lemma k_b_19 : ClosedState 0 238 (0x200000143000c000000000000000000000000000, 0xfe003c8070000000000000000000000000000) := k 6 11 0xd30d916f1ce0711d53725e5585395e054b0a5195a6583084fafe4e409b2a44dcab58c57ca30349325993a053932a89b226228c27e568ab5850b31c18d60d3d2ba0a55fc0d22855d28aa393e31a0935a53d2b4bd
private lemma k_b_20 : ClosedState 0 238 (0x343000c000000000000000000000000000, 0x200fe003c8070000000000000000000000000000) := k 7 13 0x13157c56c9e823d6b2fea784b8bb0d67797a0418ad5acbfa9e5b818d6714a3545683389e94a5e858cab04f8264970f26b9262ca4497a04589d35c63c9f594b753c2dc51418457cbb13eb298f2f4ef50c30eb28b2a864f400895a2ec730fa14f5f49e94ab08574a55fc1065184f4772ed6b2f4584568528bf9429893d31d3f0ad01b49325cd70572ec57c27eb0a8628aa786bab6ce8ad827d9d09f63d9f0a75eccb0bb3652f
private lemma k_b_21 : ClosedState 0 238 (0x143000c000000000000000000000000000, 0x200fe023c8070000000000000000000000000000) := k 9 18 0x3a8509ae1362cc136568d72ac27411233c633d4b758c1ea5b8cf52c1265e8126a093d2f46395a9f89e8bdaa20dab18d295152c14aaa839c5bac60d95754727c10aa889f931634ad05e9ea32cd76ac58c9f82c656af64fd7d163296c2851c9f0a135d5d60424cbe835d6b2f6aeb3ab0849805b5ed85604b308904c8a13d4d719e5b827ca90b32841361a4e71ea4e8a731c15a3f84f8ad2a4cb4e415607908d6318c544a3018c8913ab195339c26ca89b21530aabd84f83489f33d6327e15315352d610b7544a0b0a17b2c64f8d7575810af15609e2dc890c727416e2f5a30364ab1526383448919e39cb70892f56318c09b15e5689f33c2ac4f9b259b5601ce4faba59af6ceafe0aa91235c689ea07f0f439c225630b1b0a9c9566587a8d2ac2504544b1ada5ea861ce1cec687aa7227c3642b427419ca951c11a5083f95a7a8d933c699660ae1cc27c2a42654367cbd9560a14e4b301aaa25a40715ed512d21284f58315114f286c293d6f43d10a569960f21046885b441054882c695a04193e29c8505991a34c9714614a1b414e209320a295d5ec9fb3a39c8308903caf650d9d07928a7a93e082568ca0f50870fa4985494eb686754f514d5089125470508b494550c31e4f8a152c3655325c234af35cbd015d836ac63d6b0aeb1ea982b8a093f67434c5499610e738d956c5840eac797d54464d3f28a98821cad0a16940cb20468ad252d8528a0509472f4d74f5432ec27a4c44c59d2f427aa29ea2720a63064186a86115e498284f533c33c9d53c27c16d24cf55449ca6e18d5f428e7aa8a98af6151093614f50d50bd1a234d711aea781a6a39715f53152c28ace8bd9852960544a7b8eb893ea29ea39d432dd2f
private lemma k_b_22 : ClosedState 0 238 (0x60043000c000000400000000000000000000, 0x13c8070000000000000000000000000000) := k 7 11 0x2141858102ec6124418d1e4668c2b094e1391966696210a3020a194f185755c4cd053ca18c2ba86695a908a394329e0b153c30265aa6b88a38674b153d694e40a9136bd94324c5da8a9982bc4ccbd18e9086382c440996143224bd18e908c20aa8f232c63a424286041d1ea1071662c4930892accb0a2a425e8c72a529
private lemma k_b_23 : ClosedState 0 238 (0x20043000c040000400000000000000000000, 0x4013c8070000000000000000000000000000) := k 7 13 0x24c938b69c81a421ccb1ceb692729c4bc29250da32aa9a858555484166558af106a081272cc58a6a2a85891a0c92ac638b30ab1660d85992654ab615209b5149a9392cc1969a962a38b0857a8203653d395bcd912115d0b74bc1365c57b54c13a54abe9c85785e4a92866c85784896649831c9129d45031cab16ea483095e1562cc579b2149048b3a5255d4e4b158d3316316d24ebc89786c8935b451d275040b72b56d4851f
private lemma k_b_24 : ClosedState 0 238 (0x20043000c000000400000000000000000000, 0x4013c8070040000000000000000000000000) := k 9 17 0x24249820d5d13a1712a6aaa421929c90d4cc4a41125e8c94851f0908bd196549b20b096d0dd9d0429962f50712f554061174a90911529c8b0a4613927e308af93f5cd2156c2725554302f5372464289d51ca70739562ec0639663eabe045a724d4bb50c7f0ab13f0e750c499764681229cb020122a9a7243b0250555090b520a56d2a41554bc0635dd2341cbb0979767982a85912f12325eb08c264af20b32a42cc738cea7248d5f0598bd4dd6d26aa39b207603389ac094121415f1a6aaa82066409522aa26c2bcd105e9a64d49105e8d350448952498128525a110434c63922538094851524d4a18122129520e75049cabe50d5509a83d5e4181234a14e42beaa8bca6ea0b3a12f2144bd35286a49b21920c720410648ae25043306c5712824884a4ea66121554554a78338bb2140bb1fcb694210a689b2169174224049575552d2a090a364bd6741522beb3a0e0a16742f49313aa7b0217614210748c559063ccd913aa4a52a285885799231c18e64863a72ad830aa09354948383649c9425842dc2a5236055b2ec2f418e50856d452f4bb05ea82286495a30c2ab650c2c29294375c494af94f6f4370bc96156ca08a0a4a429b21614e427292a6a58a8e08313f1bc3d89fb12214d90b110a13a63820cd92f469a9e24683814ea39b2a1a520bd0bd574a91471694a4a09b28fa4e162196b08bc811cc72755d06993a29213a128688d287a27569161664d94d416e094588e216931a5982ac6315265818ca7136136588c6935284bb18e6ca520722525681e5352860355d450d6103d4d4d92ec18c554a916e5e84d49b9562dcc70930a9ab65d8266c68f22a52934d2102aa448994a4b70484611e44cc91048a8ec592704d0a730a1283cd4720e07f0870fc33abec098b5d4d92ec15a1474cca11665d8d914e63819c1991a1e406154c24d4b604a7a421c4cb4e4f5
private lemma k_b_25 : ClosedState 0 238 (0x60043000c000008000000000000000000000, 0x13c8070000000400000000000000000000) := k 8 13 0xec39b1e49a9e5252f059c9114b5552f2725d8a581c5454dc928a694909290752c5252f29e9c82dd392429bade12229297aa26789785b9510534a2b4e538a895359d5f0152669265156739d5505c52f5440762ad2f1e6cb8124b72c428abb99ea7829e548604cf26d7b07b0688bd5ec4f2dd37139495330a491219e3c84792f0a89554bca291214f4bc53d392c425e428678f256a4228a03b5549299e0a66582a699855493514bd03b01d849674b6a9e2669299e32c7105983a14f4cc9799e32d792a529
private lemma k_b_26 : ClosedState 0 238 (0x820043000c000008000000000000000000000, 0x4013c8070000000400000000000000000000) := k 6 10 0x5842450d2ec12f2c4bb1923442cc48d0d20e53d510f3083a723cccd10d20e5d8478a90da64aca6c848d074a41635444a53f13f504f30f32dd1f
private lemma k_b_27 : ClosedState 0 238 (0x20043000c000008000000000000000000000, 0x84013c8070000000400000000000000000000) := k 9 18 0x121234484b11d429a55486a7e05347d4126a7986795a08faf667841c17aa62969a82ac734dc919b20365511c4292368772c5390e72be9a89ba8299ac619e17a2a215a3cd694bc32c545814cca905e9063ccd90b11554a41972a5531668f8d901b9261b524c2a65e8cd20c3aaaa16e568554a89520a9644bd325330a99292f42ee4b99e3253f05889348d3748408395267aa60cf1b297aa219e17d59c0fab396e9785cc7b26e2dd5f0138ab12e4d8d32bea9a660f333c65a529c85e86c8224d30731047499e2581a69095133c19a1522cd2904887667b2e4b867a6e4982a56d1121a22f4550670c0a727999e03b5ed1f2dd411492720c91a69c891897af6a4a66139292999371334bccf4354f0a79491215541ccc913f25e484f354413f4d410a245494bc41d21544bb0678bb1929789790d4d49b8254738648b69f824c73aaa0d2ace4da929784345da7e918a4a6a15216724c919229baa209b94b26d39246b29b20bd39c2be54d2f27e41d0d083086952648d305ea5e0ce7992324c2dccf0bd951434bc9b2a782e2a8ace16eb98b98c08e75449cabe13f20ebd95f54c0ae97a3353f2e649a8234e91aaa0911070a74bcb29361425baf60b8a5e54d671cea888383cd674bd3552417a2fa679220a49650041eaf61269f83b325374cc2ec6587488305499e79a9e06c8e210a449061b939c6840114832f489574caa82ce9522655509905d97a2648513aa4a52a283a8798bd19690832d352725d824c91054aaa25e53c9baa29092504995209b9ce498ab5445899a1530bb3cc93132698091132aa926a29a20de65a661660979125b8b32a4156548ad32c0a992638ad208920caaaa2056a5e51555484bd1a29484cd5102c5554bc03654a6a9089489f85b4c8aa213315aa88b75552f12f4a5212f468a3e09491a254b10b39e61e69a82c42345b59d1c5554842ac4ca72668378548b12ac4c99609b4a40ce558b14d4d1364f5
private lemma k_b_28 : ClosedState 0 238 (0xa0043000c040000000000000000000000000, 0x13c8070000008400000000000000000000) := k 7 11 0xb615a278c08288ea24e6496208b12ec19a209bb1248827b0a09ebc856856aee0ab3644eac60f315a55b027a92754458d490ad16b2aa9782dc930572cc2b45983696e9781c4ad4fc575355b4106568598b73cd2750417f5dc244f35444bc5dd355542c42344887567412209112ebb8be599e62a2071204752b56d029697ada15615a5ba82aa8c953d21
private lemma k_b_29 : ClosedState 0 238 (0x20043000c0c0000000000000000000000000, 0x8013c8070000008400000000000000000000) := k 8 14 0xe6598b721a15b4fc598c70e716631d4716e4353707515d0b09491b58751c3655b4d42a2588d94842aa3186704d84cc9b244ab05549b364a93240d9274549e60aa95b104d929248966272102274549e60fa224152bd9266496ea282824cc9796e266b29261361125b8489562c54909c9360868ea0a2489364e83d851c7b1025980bc1f59124426c3ea8a484c92a409b325392c40be4d859a6e559b2a78192b2a8a18e15aa38b750409b9662dd5f28ea0854a1a9985484b96213656826cc903d93a04e2496208b2a44d9662acd90b304b9ce1dcb1525391490e726614526cd957c04e4d8e751d3558c089515650a785243b51c930a195a73a720a8aca498e74cc2a2a48e74bd1d
private lemma k_b_30 : ClosedState 0 238 (0x20043000c040000000000000000000000000, 0x8013c8070080008400000000000000000000) := k 9 15 0x1b45b13725e4984d82f6a4a3a498cb4e42ea0cb1b579272bda6a1274d424d390b1a6a474ab0a49266984e4b30a7a724d57b16c2c2b687987112f27e4d4ad3d48ea42a888e89a91d2441352b4f523a9080a2244ad264264165106a2aa228818c46ac203b2644690619c612dc06d21c0dab294924d1d01daf69a9620244b113926eb2a3a49992a394e1550e27a873947054d071ce558cb3d5350738cb58d390558de8e8348559492147380ab132a0945594850ab39d6314953c16648891a6a166a29ea4e848d552ba13f655350558b3605390a394d4e460426ec0ae21ce90aaa14755486aa28e855859cb9879b3e2f827844ace1b41924093a4d96e16e59a8a12154425cab07b2dc2ac279960798be20cb734d4f24c2faaa839d814d42b6c0a722be4dc50c86a72544302b8839d7b2de90839d972e6a8aaa8e859818cc7166c082cc8319215616e418c918432491544a0a8a53a66041c635149908704c91e21ce7020d4721c136a294e6495209b244458918ce032ab64342054f20ca908b11e0551c49b026d4f24e035390978caa293524419426c81274c909791a2a4cb2ac26c47824e549369c9210912424e4a707532cb114f26e0ae19c3b92213729e3395204f0f63880ea13467544b78979275cc109221021263289d2a4ab07507992649c09d634e4272458a9484b12ccd9
private lemma k_b_31 : ClosedState 0 238 (0x20043400c000000000000000000000000000, 0x13c8070040008400000000000000000000) := k 9 17 0x42a524d4d90a29b25082653523a489a2018c893cd2907d12704e4f32244190e14553ca384e4aaa42448b3155292a427426e33a8a49405690e155512a413ab889c83eb4213aa7943514a14a44a51f3541124c9a25b825211220c2faa25b95207f4e424e44a8a13a28a0fe9c9523089992302c89208956caa9521564a8ad4e430a5749d152929226a84a841cab0b35449134403b0ce548a151c49cab364bb08313729e20c53cb309d02ecb18be21d3547c2a54f54cab0a90631a520cbb036a6a26a11f20d291354cc9d04e4a115a9a9765580a920cbb54c8739c08d51ca912507b0c69493a0a90ad60c832ecb731c1211944697629c56800367c5f14f4a407d475292246c9520aaa664095a5586881d4d91a2558ad264cb1290498951847f1473644a45384dc7712ca901bc3c8be5489f8a6a6a1360921d432ac29482a83c97519525364bb0559760551d43cc7f050ac25da52689620ab1425d84bcab0aa9434cc93a3aa8824c710106498e22a87d54404a48735424c71554daaa21121652aa949373557151451c36aa1897aaaa8a3a1a60ce31c9fa6e50c1269f9435a5252a42ac4740e656aaa5152902ad4f26e97854d55153545330548354741b43995a94926050abe41d2924a0792341a4544872a450a7e0bb896488468e699894a8a5d84dc8b08e8f32a4ab0ba91a0ae91243a86122999762ccb107d13f06912ca91372dca7484bd
private lemma k_b_32 : ClosedState 0 238 (0x20043000c000000000000000000000000000, 0x13cc070040008400000000000000000000) := k 9 17 0x79ad613aae8458bb0bb3cc97a8e13528a5d879a8e14d0e751d350ab0d92f54147d690a7091969514a698e0c70c7284ab1ce5d831cd90bb39d474e4574192798e74d409f9762cd6b47c9c883a6ac081649d08faea5ccaf8caad2a09396142465d8a719129ea0ada0ab31c5e89184e9ce5d85d94e86aa202a44f48c979b247c1562a4d923e5382148b0a920c39cab2f424a8f811d3f06505d0da4484892a5381063b9ce324a908f2c4d902a46151427eb4a4a23e51d412f42542a44897a2a28f9aa17a6997609aa3e648d30282209765497a5b82747b0bb2b4152072204ab3642a42ac91049274bb20c26a51423d4756c4a54f48cc721c139494a197616e5385094320e948948bb1cea885982a45594e64821d2520e12f21c7999212924a58843952739760439527380be54ad65598e6c93615f4e42429181854f1529793902ce54a8a9392f2725d83c8a4a5e67aa20b883092e0a750c79484bd065a425885d8678c759453c4854328a5e952948192588691e419233c931512f4a951c0539924996228a2daa880ab5447133c1dcb10cf29ccb1ce5480585650a2448992f454aa2a290a0548bd29c674b14cc162548097214931e431ea18aaa66258672f463a52908fa05daa2448568f21332aaa8829e648d3594930679767395212f32473a424d84bcbd1270c94e45252f2ec5249781922c50729e9c8525554bc4e5375bccf04bc5699e5d893897927544bd02c4349929ca92a3805c4c1926ce973484b4aaa29e2e6aa90d544bd02b4cf2ec2ecbd39d332451d
private lemma k_b_33 : ClosedState 0 238 (0x100043000c000000100010000000000000000, 0x2013c8070000000000000000000000000000) := k 7 13 0xad35c27cc716e0c73d4cf01d4d949412f26ea5a4a4d5610658da05309e3684d55b0555bd610d56d09b14335d4d66452ca682dccf12935c112658b729443b0e3382c4a50350fa14a469b20bb35c7a8da14524a4685521413b584839ae0ab95d50ca09763259b031d3b26eb089da9ac68648cf3cdab0c719e3258722c21627c29cd731c2625648501348d49cd908d127364679361566b97615247c10713d0b26c56cd73253f
private lemma k_b_34 : ClosedState 0 238 (0x100043000c000000100000000080000000000, 0x2013c8070000000000010000000000000000) := k 9 16 0xc905dcbb18442c3255921419c2469f9412ec5682145d9922f463afe0a71b2638c94e52702b62685d2fe5d98e32426231aad9764a46103501764684a2ea19adeb085daf26ca8a23e23ec38538d931c5ea765280be588bb16e67894829d391766c829d391840e65d85d89f5fc8531c07b282515290c2368792f4f50448a70a791223d33127364c901d47b1669b8999566781cc2085e0ad27c9c8e223e0448ce21c9f15aa7945234cb2bc2dc0e261561052a72ae8a093913969417a49889154156e984e55b29e33a8a3085584496e2f46d4a4029a6a3887f32c5d85da520feb79b213104956f50c97b323c8a5819217ae2a183cc2b0fed581121597a3258722d0b35c2f457806d4fc459566481597ae482bcab02ed3f0f26385799e11f19cc96d475053a4e2ba116638bb1593250b1de19e1fc262494bb19e29d6f0578bb504a6b0a17a0e65d926308564c71920d71dc7ab3213929a128510a6ab654d250bb0c70d438a82da8ea1922f48963491
private lemma k_b_35 : ClosedState 0 238 (0x100043000c000000100000200000000000000, 0x2013c8070000000000010000080000000000) := k 8 12 0x72216588116a192f29420e4687f3d42bd271ae6c8634bb059a46378870750e2176308294bb07535c850670a70cec69225583652727e0912ac568a748c17629d750bb14e9fa664f85589391f2ece731c2466b88587149c468116859ae295710458931c458461d5d42c790859162ec2342a9ea36829e2ba26a16c69225e852802994a35cab1555b3641625284889b19c26caf1314fd3302589f13b31c11ea194f6ac50d9922c294174914fd0b324216a192f12f05390a98842d5f11f5d53b2940873645504594a2c48d2bccb
private lemma k_b_36 : ClosedState 0 238 (0x100043000c000000100000000000000000000, 0x2013c8070000000000010200080000000000) := k 9 17 0x47ccf1b20b348c14f4c53313147c9daea3384cd5f2621ae308b084db6a3a8539b20a5b0a26e1d46cab21f52713735c13e1534cc418ea1858d4c599021b1a09b6358b12357c83b0e3c80ce1ac910f2c6814a5d8bd6346109a9762ccd90a9a0e94826a5d8c966c2cc4184684ed2316612855604aeb1a5c5ab0ef0a793112291abe15a83b0e0bb19ec682465d8a7634610b33657522c0665d427c851065d8ac95a15a17429c8509c995034929220378ba48cbb14e30823420cda84a2ea534852ec568eac685856d26a2b653d454a420c4d826c851160de4197629cd94fc1341f43d85b8160044112a1263cdb70298930944aa0e01043b4bca6854af631c6109b09b6d4750bb23e33d790a19253245981fcc913331c59a9e39c8f9b2ba82443f8da0bd24c27c50c9284da9e55cc90d732cd90839333d4cf07a8f32451f5d45506b03687e488a306d0a919c2240fc339222a44b33ac6826c851466c85b47506489f2144e48d364104a719e63803692228d8d24c7124a5e817a0fa4e15b49ca294a35cbb06b94658a7e24a35c0588aa4f8a94cc1b51f3240954d4549b2224cb16e1b21b4c181a4378a28da2a55314c3d453c98af69999e57849d0b11f36410a538308852ec294429b263809da166b8f524c7106d2b4bd11f059067154d915b13b47c2450b4fc0d2528af2ecc908391f3d454caf33c8b2ac1e455815e558b10b449c2ad1f20e7a9b20bb5d410a29c5d9de09f42c9b0439b254a7e0d92ac2b4a504f26c2249122c1711ec55a661313bd1f2bcc907f09f99227ca901993e5d84f94e63825cd70859ae0931c4f51e42527a9520bb1ac449225e853c54b1a27e4cc9b04f8a1a6647cbb0790c2588234712f4f533c2ac2aca515e1ae2bc8932c8f
private lemma k_b_37 : ClosedState 0 238 (0x100043000c000200400000000000000000000, 0x2013c8070000000100000000000000000000) := k 8 16 0x5e894a7e05397950c41c50c9fade4a5553645cc4d5070aa8aab3eaf957143272ba916ada4613558419712d3f252aa819cd917a183584bcb36073102919295554342c0673657305d56f2166c9295552f065216061122448a92ac2c2448a94a441c27c20c4da5242c8fa7e2c2199584811e4d915b04948912ab99612acc90c693922c29d3f31c2f4d349c0a712a3084d2f4498af855a5e0c72f52756c1363983c854d8d4fcc71569984d4c70c715ea9a3e9883645ea6648c2a45548f83094e20c1849b3642b69390734c246af9969481229994e266738b731c1a454822d2313547c939b214e639567a85590709790715e3388b5e41941a640a5e41c2243ca46ad866d4326214157c336a1935584a290212722cab18e858124559122045543d5390585a50f54327e3c824827e41892b083d4694e4d94a4d714b1434bc8389794b1392a6989434cd1d
private lemma k_b_38 : ClosedState 0 238 (0x100043000d000000400000000000000000000, 0x2013c8070000200100000000000000000000) := k 8 13 0x5911220c3384f8f50858f26b9620f213e4685588f2a4af0670b38aa2a5352cc5b426e3caba55422c6b9275841640831953f28c42c42d450a786742d3b22c22c7f2ac26a2a95e0930952ac412a4c908108b085093a4a47d3b1ec2a61981ecc9104ab099abe05bc470fab08829193e538104c913e54816423c23d7519d392ccc707b1521e64e4b30a78a7b6e2b9561350b30d5610a721415f5756f4e42de1621aac21664284ed6f4e5ab0b3058ac21ab32458214215950c25585498e0194a3185612c53f099a722f2b095e6685e5730611075bc949ae4ec0c719cc90691121f561282022421082b099227e79a8a0ce14f50c8b04ec4722c22c690f24b89493e31cd742c2aa04791210af2a281047d1129d95208949413e33832420cd711c85ab613e94ac20ae8424284780e61088e448952bd7949cbd
private lemma k_b_39 : ClosedState 0 238 (0x100043000c000000400000000000000000000, 0x2013c8071000200100000000000000000000) := k 9 16 0x8f0ef4dc1371ce5489b5ec9a9560c20b8b4a3085799a448598cd18e4880c65e8cb4dc1751ec598ea638f213f31c69902538648cb0c90cd57c15e648cd1cc32c8154c15e668579969b9622da5649889f8af5fc54c2bc56a7e798224225792b55513b2a615e9b82a49308b1fc49c892acc907a892a4e0299565495e0af2acb722449ca72f426a5688332c153276488c92ac1ce558b71fcc747c584398aa8519021025595a1ae2c40e63c95a65823c7303390a28c1675d46713b4fc630ad075112428448d2458952ac5481eca713f23cb13240489561451dc731840e64889a49823d4f17517558435d5d4ec938ab8548855e421561514892f40ab99a408792b4214184c904edb51d47901355922c9129c47c7f31c31c31c770329125e855a3e5ba1601cc9d9264bd1d1ae6586b8cb0af0249166b97a4480f44920411624c07135cd311658834c8914e578ad32c05746532cd315e3880979a638ac2ae91229cbd085955153276c393f29c3f98e1ae161224bd23e5b8f207f12426abc8f502f5711454749f1e6c48e200a9125783d4890af32c599a631d392a42ba5381e4a70fe408a916115529c5742aa8eb1e47c8908f0aa882449525e82a48591229ccb21529
private lemma k_b_40 : ClosedState 0 238 (0x100043000c008001000000000000000000000, 0x2013c8070000000500000000000000000000) := k 7 13 0x3083652319c23e6787a9b214e2825d808f68491136999231843d4d919c10e5bda11e5751310e210626c20c204c93347a9b21361ce7aa529f81fd7f179137262be8bcaba2628e90a23a23a13757c8e9462b647c832a6bf82fe6491d4c4325915ac1242447141d8908e8be06e23a3385524414623ecd91e43815912c51192428738ba4daea1060e22184d8f210e2444d8220a321d292b551
private lemma k_b_41 : ClosedState 0 238 (0x100043000c000001000000004000000000000, 0x2013c8070008000500000000000000000000) := k 8 14 0x2f4538b104cc931b25589484d42fab6aa22a93e5889484a41c4b115434afe0fa1a4f3017d5125238a3a5e805f4bcb7166949a60a897a34c1b2ba8d367c23a5e8d349c5f2ecf509f9621842c430aa61161ea174648ad54415ab6a7e9b8498b7192a283d44c51d1c414556c999b29c95605885ccb31512c5b13cc7115a4099a08e896678d30cf05509b9e62599a58827cf51b233cbb1750d942ca89922b49b03022a9629885699a0b3162a99a613f0c0a7e0f8055895453132491
private lemma k_b_42 : ClosedState 0 238 (0x100043000c000001000010000000000000000, 0x2013c8070008000500000004000000000000) := k 7 11 0x2ad1f1b2668cf0613246704ed8b2de55867a6e1969486c849855a3e364cd06745d334cf13b32d8722c28c5883099201744290e6ca4e5da7e0c926c7a87a81622cc553cccd036597334cf1c424c4380933d4cd1229b867aa6089292b55109496e2ccce809321c489762cd9d174d3
private lemma k_b_43 : ClosedState 0 238 (0x100043000c000001000800000000000000000, 0x2013c8070008000500010004000000000000) := k 9 17 0x4e4324d58aaa7e2665782f471064a764c589544490bb09390754443091a7e3bcaf03e8c22248b6d40f61f53b27e0b31bc918e209156d390b42ae4c45d53354442c19a9aa0e2b24752750c2b6939314fc9cafa0891510b12f467a6248833d8708f8cf61c6709c9622b53f0c9372a899a079a768f9330ad33427ccb1767a841d51092abe9984ecbb84e8f95eb78308b119d24a4482ba6c8a2c889190b1311b219299858a4642d5f1510ad3343d4bb19e9f8504330ad334678c941c2eaa886699e8fb6a26247c2f42bcc919ebb864857b3a2ac1068f90b0c948d7730e43857855a663769d90b25c2ac668cf1928387988339c4911f08e8de19e5e82596226264aee2860a68f820d1f21617a325235dcc390e1554cc2bd1f2164b82244b8af2f4678c941c33c6688f9e620ce70b44fc91820c71122ac82f53f17913f5548fa6650cf5060533216af873a3e988919334757d54c0519e63887d11a588af15a11f3d457847c89244bd05893e474cb04a9624744d85699a6780a22c5514c4c94dc21c1771dd73050c892f464a4e41d5115b28607aab24d5892729b85e5372b69d85da0e6c83344da6e67829e4c5272442ec9b42d450068552343483687d0840b13d457996042aaa644212f467912041cb595e1097a19d174d319ebc81127a93e0862c410e1e84524d1d166027cbd2c4f515e658cf1c529
private lemma k_b_44 : ClosedState 0 238 (0x100043000c000001000000000000000000000, 0x2013c8070008000500810004000000000000) := k 8 14 0xad1b43e8420fa15a5a4a8ada19633d352aa20824e7a96e0f554464555087574bd0a89453d433a4f95e658514af33c8902251d15a5e8d300dab6a9e514af33c710a295e11d11f2ec459125e84d58934c085224514cf16257996bc806314c955e419233c95095244550418c61ec1ea2987986f0f62297a28a104564bcb1a4691227e1fc2165e9123e85653725e044af6578cd3641ea334d919ead8658bb4a42441922a8da0890046ac19c2a64182991236aeabd9352bd334e412abc81363589618c8915523a26209e1963586d22426cd95145a42aa3783785ec45554adb82ce9914a44104ccaf2f417a2085e8cf625512448501f4b108a7a85895e1623120b33ccb10d22a8798451b4cd04892609f2bcd90911ea02f9167a87a05f67445026e208a613caf214890fa0893d4cb2f416e8e869162678e205e8c95cc530bb49c32cf50ac97a3253b494ab
private lemma k_b_45 : ClosedState 0 238 (0x100043000c000004001000000000000000000, 0x2013c8070000001500000000000000000000) := k 7 11 0x5d4389390ab0498e20d61261457d5d4bd54418e17d0b2014cd20406aba97aa88220f533c11e4e49a916668678bd014c51544134cd22d312c423417a208590644812ac3344699e0af644073055751c4bd04433407324d752f44d54455433c3d43d457aaa5e85e8baa8912a086782f5312c42b2554bd22525
private lemma k_b_46 : ClosedState 0 238 (0x100043000c000004000001000000000000000, 0x2013c8070000001501000000000000000000) := k 8 14 0x1b51457502893e03311e4faeac68ba81361764387f31c3362883123d75544110124355b42c20e6b791eba86d2c402080a4696d635290545753d413b31c9baa2b68196458972c467811d35d5148c25258a762b226d0b50c0b711c9f1292c41623ccf50b32bccf4dd6115929a047aea665592da19233d8d1d431c1fcc917a2c20ca106288c931c21c6b87a0886354d042ac219e63aea3a84d84f89b14e63937095514c433aba8545753d4896c41dc5b81365393e638518a715504a55535c349ea2bc9f32c08705d8da94ada475610f504a88f2ec659ae11a57aaa112ac97a13603d13cab82148d13629d5509b166b69353d41434cc9bab22664dcb7474cf0a416e939070c70c73d457a660bd2bc7aa3e1532866b89b42d25
private lemma k_b_47 : ClosedState 0 238 (0x100043000c000004000000000000000000000, 0x2013c8070000001501001000000000000000) := k 9 16 0x23c1dc4505e49711e2c85154424612812d350c4289161616d416160c22d5753c24c47a76565850190490d218ada151144208558c7064248478930c42906915126a0dc51162d89920971964982181dc931cc04b1dc9315d3701d58327e21885916558e203199e26c9308f88f8525894602289a0f42ac3124c0f50f432c0d24c4d8fe0110323d44309310618946a880623aa3e02ad8528624c4f08715624c47aaea890b2c48b03d47f24c0fe4780c9263a8ce40811ea8a6e0b13bc5b80a09a09abc85b9eaaa820814434b620aa9a00a12e08e4785a09bb0aac94d0b210404d23c9bb0a555510e23a8ce80502044d0158508b08142c7aaaa1e8620b125c518920ef24c5385883242b29c49aa61291203aa3e1762dcd71964584d4c68ea2ed3f0811265d45640bd29c4b2ec66a7e0b723a0015548e8526b84a4859ae2583d4bd07a97a558e645827d2716e5791203a1551341a429c31102da82cb423a8b080eaaa449922c20b08c917a2292610b1462288698855412c39a166689b22cb11b415e248348ea10b26e12826c2684a678751441341361299e1081cccf01cd511c41bc388b72f413c8e99232caf053a6e1273625548ea6e2b8324348930c48f3342dc0de2ae3d44517a55aa208b2ac47a166b91218e0d63898d05d8a70743346488622d3f0bb08d0860930feaa91d334638bb2ac4f83f88f92664aa20b0aa266811f635b1545310c6a7e13e07f2ac6799a2cc7100472ac64a9ed69b533498aa2aa8324389164fd250639768e8ea16611619cc70f532d2920485
private lemma k_b_48 : ClosedState 0 238 (0x100043000c040000000000000000000000000, 0x2013c8070000005500000000000000000000) := k 9 16 0xca0aa10aa894626c16e498a707785211c8f0e6578418c70830fa5b8798112cc14f24e1064e55531cab099a720f31b425c771c422c612bcd906793719428c4d9020cf0aa99e39c7311e368772bc892341262a8539160ee578a192e0a71466489893b266498a8a46b78ad8458d74ec83813c3f88e99613122caf48c28c0c65189735d3b20ea88cf58448c9d81164fd4318c0c63a91a2463fade0d70738ea378449924d83781da6a4b850d510858e26b8c924c1611343684210b1363d835c6323c7d07b1d4a754c730a891211a0aa234891441f42cc7127249822c8925c5541160d55119eb094e03e9b247c8b08b0ee57835d890750620fa224210f31ae38ac2a891e1793648f826ccf2669f84d46d0ee57826c8b0f31c5511cc1b2b083e8895f4574d88d70b358551195371330b311e7981b5431645ac0c5230af1243642486c8b29c8ea0c20de3254d00e4c905935d4d0349c8fa2620e6598c18398a318c35c5910c1b40b2ab8fa14647a7e0aa13447c7d1664581e6a88fa11f1f4658da578e255836485a7e116016d2323c43805a278ca44aa2112859462a20e716c891664b820ea1aa24d84210e2344786c8cb2ac0575845501d1149301260e836a890b26c07e45803d32d511b2b0845956518478329124b82d9361082247705a47511a518974fc495340291d5552ba089136798d702ab4a0556541662ac556b4da89a2ba057155556e551023ca31512ccf30114430839461cc55544d73641547999eb0811e07abc96d15418c1954408b50d610aea6e50d513cc09d943584555451d6c471204b103a86933c0fa9880349310426667847d0b1f419c29aa8927214a701f26cc72ac03faaa8f9560ab4bc3cd1f33cb301fc6304489881a12473131205530738b255a9a07733d392c491
private lemma k_b_49 : ClosedState 0 238 (0x100043000c000010001000000000000000000, 0x2013c8070040005500000000000000000000) := k 7 12 0x979395746985545da7215d29a9da4a6481bcf523a6781bcaaa4a5e811ca7a9a0fa29a1669c87e17a29822c950ca248e60fe144a187d05cc7729e6483f90b33c5eade4781bc6505392608f134af3245d8bd2ac4e43a86500aaab91f65c77136648bd4dd31023c6512a6b8b30a78ca09a91e2246512a7a91d33c59
private lemma k_b_50 : ClosedState 0 238 (0x100043000c000010000000000000000000000, 0x2013c8070040005501000000000000000000) := k 9 17 0x59826e41d613d422caf33c11e495313242a64a51d05199213e10b0fe498a3154cb0932dcd70bb27639c9b01ec971766782a8d70d71fc5d9967a8ca0932ec59811e5d8753d42dd1d33c1cc498af32c8d015c1c57f3d412648d512166b99602a8424cc8f95e0650fc01e26c4523c7f32432494864929194b71f41bc0af35c7124c5388581ea2bca31163890b5bc25c1c49308eaa242d230679ea2bd6b5848f0d695e4cc15e22c7124cb5a6e06f05b45527d2358409391e22d6d2aa9184202a8d32bc930ae92614609257a464f8b086356163c2bc519ea1951d1c5292f417a0919565e8c949c870c908d12a2a6398325352ad330b717a94822455133474cf2bc24605b9a6b09022ad0b012669897584bd0932ed2935c1ae5d85799e4d8da07d32c678658998951ae07535c42c3c9a65d8cf17a39892902a98a887524a4e53705e8a617aa789b2ac0341ae5389b1b430a4d41263b83b91eba8ca3c89485e9e613623cbb23426c6984b84794e26ccf1923a82f5a50d713685816d084d7192d2aa23eac20d31b44d47982eccf11e2491a0ee2bc6984d99e3a8a892abc84b89513601508715524c551f40425792a5e84787a822d5121c3d09315e09548c28c1dc7f24d512166b9960cf4a4b71c45342a64a51d21c24c0f22523e86d24c0931fc6523c4a9963241dcb735c0a312e4d531494f516461026c650491d44a99212726c32c1fca69926b9020af2fab09551613242860f22bd4f35ccb19e04aa9e6b8087584651e44a9922f467b0208fb6238807935c8f1663888d584aa84089b07f254c9023c26a389263289535ccb19eb68aa13e21c02f24e3895e6b827c4d8af5840f221c9f164c909b82a2498f22bd4f2766b9963e8a880f23887f15c408fa0810aa5183887924c47815ea88e214f4dc7f1f45449535c26a5c420eb0aaa3a8266a19027999e23e24ea193308f4fcbb3d4d9
private lemma k_b_51 : ClosedState 0 238 (0x100043000c000400000000000000000000000, 0x2013c8070040015500000000000000000000) := k 9 16 0x45aa230833c5505187211611e1c81c8a20a351461585512144a84dcf50084d71ea4582e92e5384a4570a8b4a29e4dd4504d5d4732bc1615555109704310b2524589735c4a4af5143e95608b1453d40cf3d4af5d471025c390c42084a4d715e0b725c390af0949ae2bc4b6942109495e38ac215e2ea1765e4b888fb2a156baab22762ed5d3d5251b42aa545290a28a7a3aa880a88fa4e2382b813d5914f26e8e87d2acb72bc2ac2868eaa20aa8821885059f22c33a166b90a4484984996629c11e389253d423c8708f09f14e8e811c074710821c8b095518d2aa8ea52184af0a72166b90a099aa233a2bc154268578ae1cc710ba9492626214310e8591f544474aa850c650b8ac2918421752929c7d047529038aa23984a4570d31cc9708fa522aa4953f11f4dc23ab8a664795e1612a29b8ae8498634dc570632163982388d23ca70a193b58433d371550294752927c8903895e12f1ea67824c714cd1d0a88e2b692a3c85184195608b2ac57b4206b10655809353c151c413e9881cc931c413e53c150722eaea10b0d6388f51454c5896344d02de6ba164786b85051f0d742c8b2ac34caf22419e3887a86790b5148ea621310fa2a89daba4759104f8a351450442d6f2a64784181341127cc70830aa1260155543d44d10a448e255aeaa89220e20f25644102093e2ac174254410c2bf8ad91f634bb0b084788ead91f32419422c0aa8e2a28824a88f21413750c8b04ba8a28a20aa24482a24187715c08b2864bd0b24e3c86908b0f208b50c51551554d48e23e818c9301754322c3c91e10a21645956448aa8715550715f48512e4a93e1061372143c9120109122554318ca735c09f11e4489511c27c8f8891592540620a87d09793e4aaa2388b084f8451c429e4ec710d48d2bcd9
private lemma k_b_52 : ClosedState 0 238 (0x100043000c000000000000000000000000000, 0x2013c8070040415500000000000000000000) := k 8 16 0x8f02991e31aae89a3a815e8fb1215e3a8fa15e02111f554a69560ee554a695e4284e4391b4644065134856540ab1241109b14e10aca89a1f5890770a705db9a06ae6a6aa21562bc0af65c7703b8814cc9b494754c423a5d4aaa7218e09a1f44d9563a80ee5381353326c750dac688209ba6633c7313323e4781f4578a358433c4bc6c9ae2bc1841892b2e4a7e48b3a11f19e4882164419ea2835d0b19e10ac242856cd9036975155334e407d26e5853b04591eac92f49d252ac33c938554ab2bc6b96e047c911592bcab043ab6a2a4e055d992153309b50c4e507474bb2242a2474a712226c11210810b1048b10a6b89b3640d21f815489214910210a2ab64cd391b4ab04d82121421c892dc95
private lemma k_b_53 : ClosedState 0 238 (0xc00043000c000000000000000000000000000, 0x12013c8070000000000000000000000000000) := k 9 15 0x2a9aa02128565644302508b15e462c176c597a282244c70bb14e6a90d5a42ca409410bb16e04344d2ac134bb13f31c59b224886857d2c404283a5498e02535c6996230250af202eca32dc639ae34c1764087135431c29c58a8e3eac2ae93a2c20d56855f0a159431c15a63855992c881567a89131c649422ca98a6616e2b2af86aa760c73d431d3b51c2cc27c184b757c0b76d4a151d3d29c27a6b827aaf93b4cc16d47324599620638f2245592862b21734fcac93e192354f31ce9e82459b13f2b2afab613e14a648d702a5b30cc2dd8b0a095d274569aa0f2b09ea09b1e4489cea39769c85084d43c8672b2528b12040671d44085793e508b104d48314e5285e48514a508b15f42fa378a094ac595608127c0af564b093e50a1a14e0765585388704da7614d58d0b2aca104e8998a320427e488ba4f95209eab25d8a709b10e0a942c4d4215592c2c085843b634550a3b022cc7958c2049d0ab2c21562a4a34fca531c00eac64fc3d50431cb08b15a4122282238a9214282548dac081f46f1220911bcb1574bd033ab228e4f4bc831d5d1471e6ccab2c882bd5915f0a393b7455d0a921a27e63ad209a0fa8689998eacb224881955d055aba595392d2588162ae842d5d332d49951f42842859956561324d9
private lemma k_b_54 : ClosedState 0 238 (0x8000c3000c000000000000000000000000000, 0x52013c8070000000000000000000000000000) := k 9 16 0x274470910a7afe9a94115cc702eeb393f544ad9762c4730086ad976cd894817aa29762c56747543019b5603283591a5d87b0cd7304a8a75440d63d8bb58c6305d9ea044a7a584bb3640792ec359b22c4bd28c0d92a45398e0a53645397a4193e08b29c2b6b0857a8a5185e85685e8d604f535324b117aad818e48ab6999461333249b27c2f418c18c6b08f8fa2b4a30a8a7a4e4c911f3349d0a909ba6a4e4cd1a22f4b109f08626c13331c9119a3194e558474b10548ab4f44f48eace2c29a9920a8a663e86484d88f364a90c913e23ac295d29cc709494136411e6c8a75740b18c64fa66b397a3da7604f9223021021d8b08c61421525389127c589b2020cd9294568c66b813ead9615149e9aa5d85d95113b0bc93aae8d94f413a365610b29462ad374e431ea8a3a6481425d83c9b22c24e94a0a1574ba8284bb1b2ac855c770bb365512440254a4ab0ab2ecd731c1374e4a2a660af06f0c6518b08f69c9b266818158421c24962949b20bb3440bdab64f44b2ec53ab219d21450a5227a29c6cac2a297a9182b627ab193e12335cab14e6381064f85294694827c63ac65484f8c7514bd09a92202ad8b31c574a8a52a082858d08366d450a590e19d18c5e854b66b1a7e1429aace13635c2c6a09453646149d584052b064cd8d2c6ab85149d5953d13d26a2e64383655d2951f2ec1aa1360991569e935244c7162335512b413b544910a8922294a90ae93a14a5488f93b335353250b
private lemma k_b_55 : ClosedState 0 238 (0x800243000c000000000000000000000000000, 0x5201bc8070000000000000000000000000000) := k 9 16 0x28430aa893a2d20ee2859916969cc70638835741469d99a1566cac22c22f25848519a089122428d92f40ab5cc7331c6341562dc851b26b8a8922334c918104296e2f56151d4506893e276b1817a48ca327c4ec9aac64385e89d35d2903652908509a25244a8a5e85085ea8a6480b2a7e43a52141364a52f4067584d90574d75942c26ca6a4bd45324ab0669621512c26c84bc4bc732ad453249b0851612ac2a529042af657409b14a428cd59cae9122c25a42ad672f64ea8a13a06248b0f64eaae3ba6a5ba9e2a213f15131cab0d12ecd91592842e6285671510c71591dd670a1362b0b1a0a126c668b0b1a15b29ec0b366484882dc5ead60995cd575442b2c6ac26b8a78a1068cbd16e3eac2a3a8a0a8ace53ca90a90872f452cbb3652905095613a1422749f1aa5d834c9d2dd4d43430651806690e5b9e62b58b2ac0913240ad62453334ab17902b4ab1924885399acc9a731d350799b213f276b185d8b73cc7490e94a3e05886e42a9aa515571dc02b2ecd516331d1f0670ab354bd5441572ec5e9aa1aa6380d55cc9db1a0e24eda95842766a8b385192221cbd545452141342ec31d951540aa244d506997631d855742c213b215513554527418d2c65d8ad55c7484f85e863551354bb1692a26489985187b5acc7244252418a088f12ab494529425e648c726ca94f432447c28cbd21c3242ecd519131c1dc1e42586204fb6e1884b1ac5897a4886383b92202049f9924d81aa3fb1e6baca4293a06110ebd8b5848c8558427448cb9ad6146a6b0227eb294210e0ee488324851225d808e4c8a9214a72f54505389a17d134ab048946638a68ab0294ad14e5198ec685f45f43f2ac28cc75443cca88528b70a331d7529a0791f4558a705458f0d7434b726409b116c796e324ad5948533531
private lemma k_b_56 : ClosedState 0 238 (0x800443000c000000000000000000000000000, 0x5203bc8070000000000000000000000000000) := k 9 16 0x2dc39c0755749b284c70b70b290a284c700fa4f92257825e57a725099215e0b25b9a69993a1235442dd430a884d96eaf8a8a4614297a6603346a96e2cd652141122a4852f54729c2744c81364f84d4544aca9a4f9220a351c19ca892217f27caf264d12cc13e4c8132419ce04183e9c93e54820c3903fac69a820d8309935c17c29e9a9371fd635ac1512b29aac69195612209158cab2ccc70ae95b2f20895842c262545594adad6161515232ac0914cc9f1351b4af1810aeb22147564a29429c9352a4c90bf93e13f0a751c830d127c871ae0a351c6486883455b564a8922026e35a4639d7f27caf1230cca463d856ca7a46419aea297a6c89f891aa21292f4d1175039d75564b4a8a2a2a683b8192298662b21acab5ccc2a724885e89d35c097aba9c922204a502f4891a2a88698d11424d848c2eaa8b36a28345514740d912aa895b5648ea724882f4a1295430c9081023c49224bd0c7284850610af2844a4bd3642721a631c556149d5842ae5359b05eae6548b083448509aaea5490e1475d4a692235d5b26600aab9a462466897a48821d2302ac3923c59ae626ca90d718e4eaa229a142a385355b4bd394c44c42f55114519b4c4514aea8e0ba35551031dbb26d292a427e368b0a8a09b28454a520910c2a392f0a15154d3656d017a1f885544911ae252294204d70a502a5512b6a290a18e4eaee5b89989cab64a52f59cbb
private lemma k_b_57 : ClosedState 0 238 (0x840043000c000000000000000000000000000, 0x5207bc8070000000000000000000000000000) := k 7 15 0x312144a90a88324b3aa228a8a428544ab28a489760a9544042b32a2aa228834d51244a71620d12dc3240c2594b72140c22a4852f4a708938a3440bd1aea290a2440c909b2a54521451491664c7aa24e4bb0c79675449c962a184a4b094e0c915e9c9629b82f46896e15126655929057a72c2866af60a94a58f2c54f04cd992ac2c41672acbd18ea89522f207f3455903f8ab645513351f
private lemma k_b_58 : ClosedState 0 238 (0x880043000c000000000000000000000000000, 0x5607bc8070000000000000000000000000000) := k 9 14 0x21da128417631cab048a6e689b22ae04ec493458d3326caf21561222b24ecab36431c9d5a43cc7484ec2ec649e64889d53414d245332760bd1760a6b1ee39cf644910ab2bd63565510a909d0cd8e6b595602854b27ec698e73821c4e85acab1ce48aa218e5d4a882745398e1ce27453956c699a568b582f4a92142f40a3634ad16666a6e0912740915ac999762cd51354f30b9aa219a17328ccc9ce21cc751d41029ea8969624c91510a7aa2c499a0f314753d5103cd91544b499229a5d93a0a086d3d4ab16b14d66ce7157062a38ae8cd04e98124468ad228e4f42ed5d16b53d41039ca92ed5969c0ab16e739475457d31c244544cd09131c2f25ec47325374d42a2638578a8afe0a89eabf98e17f21cd52a4106558345470e72ed7f0b315d2a25d9e66ca5226a534106548ac879a9e5357d2ac16339ca38fe29cc70bd98f59463d4d0b30915f42dc2dd6b1e6bd8518476647f02b96e2aca763431c19f2accd18ebe8ada6e0c758c2fe3cd632965486385e9527a80299e66487398ec8afa0c888ea6b1648829eb295613a2c61e6a7956be99ac7839c559460c6946b59e69f82ec9a922018952274c709a9ea0c4cd6459954531
private lemma k_b_59 : ClosedState 0 238 (0x10800043000c000000000000000000000000000, 0x5e07bc8070000000000000000000000000000) := k 8 15 0x17b26a648c714527a272122638a899ac78244c766533031d452dd290428f55142f45bb322a2c784e9752720bd3d54509f16121d8f0850a296d584416654705bae62cabd86b8c918e9c9514f41aa0a9664bd18ea2a525384893d05cc912f57d04701e4bd192439522da0ad2f57d2458f0b715e9a808529d652ae4e81a457c951424286a952245870354f551c3d5335d435421cc70bd14a10e1426b8ab97a3458d06bab6585a921417aa88a881dd511849e9162bc910810923546393acc855c7709d152ad9294d545050afa58407f2a4d50d7192508af5ec2840f2529ae0f5244d5665392ec13d5842857b3242f46883246895e2f58f1370ee9aaa226626e51cf5334b1
private lemma k_b_60 : ClosedState 0 238 (0x400800043000c000000000000000000000000000, 0x105e07bc8070000000000000000000000000000) := k 8 12 0x179063ad6ac82ac9fab2b08798a1af2079956a18214a1565611654a59906b851a86b084bd7925217a156a1ac26c84bd7925254aba0a10509ea4e9ae0a15842c529048afa0b11b431ac26b8d52ec5642444e9422c26c9921221912c2b9965284c74e45b4ad96502f574266b2af60178c26b86643d53f184bb0f505cc612ec0c2cc96ea193a02bdb50bca1018cc92ac35cbd50cd95842dc1595ccb290a5d8634bb28e6c9a2a28224a72760a71762c4513642c4564a29b22c65e90e09797d63cbb06716b362ca94513718e2fa5ddd1018cab6c5956ac286e89455cc58ce8b1e6c8051b2aaead63a58b28a9d9220bd13a33829e4f956275ab09131a2be53c2dd89326799392c2b985e8d14ec0bb5f4129562758f2bd51
private lemma k_b_61 : ClosedState 0 238 (0x800043000c000000000000000000000000000, 0x4105e07bc8070000000000000000000000000000) := k 9 17 0x274063b06aeaf2066b0ab0aa26c8584d92760bb2763b858d893655156c30aab8e90798c1b024ed79161544d94dc0bd15e2a4a30b0ab22a4ab0b09e6599b205d9a2cc8e90f5035cbb3d40bb714ae8ee1762f4f5604a10bb34579081035d9956485081031ca16646a90a04390a3359951ca70b30afab227467365610d72c22c20ee0b0892c690e244bb266ccaa2ad82857904f8f335d611522f2584bd1791792c2ad8b0843891665512ed430312c3aba13f1f561135544d953d450af81a23e9b2aeac217a09d5855d4ec22c13a6b867413ecc97b3d4675fc74b0ea28b084d56135d510d702f2bf9524484fd612d66c97a1421560fab09b26382cc578c7364d153c31c294a895213e0bd27cd118e6ca6e02f4bb1a243aa20f56645e8bb515434a42a46c8b1054494956514d91ea5d8568b133428e5096e1332445284ed29057d3b2453327458420c548b358cd90a10abac6544d90528b11bcd70f5354bb0d09422bac886c8b109a9b22763c90e135364a5584c90d50295571dc1762a8509ae7a93a0d5284792dc27429c5b014a3293a598a898e6c8389ea66ab612935c0a7364d70c29b24898e1b20d9584b13340559121f4d9584c94dd39
private lemma k_b_62 : ClosedState 0 238 (0x100040043000c000000000000000000000000000, 0x92013c8070000000000000000000000000000) := k 9 16 0x3115e568a98730ef1dc4985247709b24cbb01330fcb118c133154631163285d4631de3683194a49956028ad8a663687d3bc1749b2bcc90ad10714e5298e36226641cbb0b32c4d30578bb5840691942e97621a0d4af24424c5d92a1292ec04a9262bd2f20e5d8b734c2bcc903d89f57c4cc839766394a01f45724d3712f2465d851c998ae0650faa98e61751948f32412eab81cd3326e5799e166276949a658833c649371cc2b29898e12f0c92bc73a7a2622c5651b432433c8f092a661ce5d8cf31d752b4790a51314bc4c416916c7913127a3b8834cc83976276598122738b150c1dc1575450d17b2acaf0739572ac91136998244e70ab21a578b702495e58a6e03688d24cab21a9799e1561072ac328328961a561423d9d0f4b10b10a896233cab07b23c4c50d2bc1263881f48f4c4f50498e20ca2be4796252996051d9d24a588e213728655829c8f156a998f21a9899207d0f64c87a86727c18b4c448a6641cbb0999ce6798e54812e988822440f663813263aa22884c922a384c45112210d0868f2225711c42ac5ccb29522a25683a94a98856922999262465ac12632d231494ec8f0550a30c41495ad2f24c5795604d014388154af5c45f55116914d2d22482ac4d1311b57d26401d54f286b8965674716c53302dc9315c09b1e4931961964c91ea396214921ab79470448e20ee588225632f650d6f0c751d3704bd7315155c930d68f221ac095e049a9e568af39d3316528651d0733ccd
private lemma k_b_63 : ClosedState 0 238 (0x100400043000c000000000000000000000000000, 0x96013c8070000000000000000000000000000) := k 9 17 0x54d3d1b20794f45d84dc673652320e16e4f40a1274b7196588588af3641e40e63c96203e87728c5596e0da1dcbb0a131c9d03b9624d4d948c1621620cb294bb21d470bb0649622ec7f48d0758c2c66380cf5bc9d0adac25c5292ed471472be13e548af0c70cf052d2914ec0810b16508639524e96e0af184cb4dc1424e8d703c8912945b81ccb1981284d9091354bb196918b1851d7509193aa4b021520ae965274bb0aca6a5799e067ac6af93531ca14ccf50a934a16ece96507f152af82958b05b8f26b831ca50911967a86a9ae5d85b81422b9266486591e58a8e1960d71925b8c707932ca705fd530f515eb88afac24e851d712b24899e9b820cbb0b114a648cb1a60ee2e624c9b1572bc1e42c62f66057f2e6a394326c57aca163063936b2a8eba81265d49b0f558ca9a8e55d492745cc55c1f423c69b2e3b8ad2bc57c0d4afe5cd652a649a8e4d80d55fd4704f87b51da9362b29593d4a9028e4f8f334cbb1470af1595c4a9abe50ccf09b2e66480ce1475d49d1fc54abe3bcc7245334c427413357c0f27aa8e4e93e2c22742a4a713f07109118c459622bc549b21311a431eac9a157c13a3a6bab229aa666482c4a51ea2660ad94a1466b962285291e40750a52c5351543d4a9364cb14101562b5a7245351de9985481847b13ea383bd754cca70af9522662842cd614d4d931d3b
private lemma k_b_64 : ClosedState 0 238 (0x100000043000c000000000000000000000000000, 0xd6013c8070000000000000000000000000000) := k 9 19 0xb309d0999371eca133d4f2bc11203b91a1fc3f08d174a10154634f45d581244a503f09129409f41c730ae509ea08927450819c8d05912918d430a12b69a94a0fe12201545160551615632c4d71310a48fe18c50cf52441225684893a6b9aa14555c5d4a2ae64f41566c8dca8e29250c27ab88194398fe18cd913a5d8a95140ad57c7f09327654a62528a486c877a7aa28548b29755444bc3bca74f5312bc2742944f49113a6c84fd6109d07b27c55ac602a2518f2229269896200d6b18faa896209fae63685d4f4af0518fe1e4ad35cc90569ae1652c4570af1922c48f051ca34ec7aa52045942a282521249a91aa295e1462ac2acaf1766b8184993d4d913b08f4c42aca29312bc15a9482ec8f4c4f52a4cb0499914c40b124c518af4dc26e4f4af0ee051c932c450afa2ca9ba6214e2644481dd8728545055ac22240e40ed7b284f5274d70a10a10be5481dc224550fa09b946948bb0c40925187b1fc9d35cd52dc2c247855d650ad11ebaa6258c1f42accb08f1472c2063194ad24c2c22995e988146b092601887128d6123c55cab4ed510a196115647822c3195a12632a6216e1ea514650b30598c64885853b2c48f04c9ea4ea8e5384d45702b95e5b8498f50f54dc24c2a4f54c4245492744ec2dc2dc3105b92620a6204c5512645295a2cc9129c1071f44495e1575cd31098ade9d9629985982a4ab1920da196558b3584156b1959544710a5156156649220b08fa4e80fe4e94632c4dcb358cb1364cd0a10988ee2762ac132598ab0ab16531244524cd4cc0992acd74a426418c988f208b26aa2818c4fa664f5312442f6af93f02947918c1e47b51c949ae02da6226231a8e6694e1520244630f653abe2a54506146520e488558b31c4cd151159276539ae6c81d47f0a90a957cab85981f8d928453a8a5282b5350c6252362122acabe528d535cbb31d23
private lemma k_b_65 : ClosedState 0 238 (0x20400043000c000000000000000000000000000, 0x10092013c8070000000000000000000000000000) := k 7 11 0x1470859560ee58992091294c71430a716601889e6780298e508189812c579031d35245693d428e0ab17ac89422c57900af23d91284324b15e4142c0a529d8588598c726c19232cb12bc4f45f49e8a9b62588a5b028e81fc5e9627aad2548548338c708907d112b18a48c72750b0c94d4a513609a94257813e4e8754d4b1017579252508479625d854814d814d4c70205632a4cb3d4d9
private lemma k_b_66 : ClosedState 0 238 (0x20040043000c000000000000000000000000000, 0x100d2013c8070000000000000000000000000000) := k 9 18 0x388c68a22643e91217a17926ca691264aa213d13d24c0d4bb3443445eae20a55c5691911534c4214214615d42a698b6206798e5580ab554a9aea12eb896724c2aa47c2e8aa8e2ba89891f534cf2cc54c0ea4783a88d1dc5986a2624f4a1a9a5d9a22a631a565990cf1c41dc644778d32ec6780831550d156498cf1c4434855d44c97a0970e2c582153d26227a6781cc253455317507f0c42eabe8ce6395a0afa6216724d3d54cb15449106584799e1fc7115514f4a4b1028ebf8cbaae36aaa4a5810be93d1442caa78538f357c2f221a4a872095574c419232c9305995e1f44d99e27a588e218d0f40fe9890a13d0941744ab1a0fe42bb24c81c4930931745949d90a2621a68692214f1572ad0d2bc2f4429eaba8638639360bd23caf2b55106984799e2ca448e225e29e29e4f4cf1c40cb7649326417414485047aaa2ca8695e061554915d5510082baaa2aa937605452a45445442ae5b8aa1e47f1310b71e40e62ae4dc573bc1de2b96e578299710aaace5c58b14f0b3aeaaaa8a0b71742ac991228685784b956325535442dcd324c11a5480f254aea2b4510790af2a4568a285521a2340dcaf2329522357515aa88e20b31c411e428a9023c536c4792b53102b454d312aaa886234c9133c0e22fa68aea0128fe4c816aeabc855ad21435d4c689b857b0205523c39aeabc80754f23eb4a9a2ca53429ab18d360431e47aea988bd815a4992ec58192abaf20d15353154d512c4156aa90d0a915a07b31c56932324738a20f234c2b451063b2e30a622ca30211e2ad755541a63c8af534a896210d0890b2ba8d31e49129ccd
private lemma k_b_67 : ClosedState 0 238 (0x20080043000c000000000000000000000000000, 0x100d6013c8070000000000000000000000000000) := k 9 15 0xaf3cc152aa82dca8ba208aea02bd9524c9113a1222b42ec79aea53460555234176166cf8e63f9ea04c88f24ccd0ad0c295ac585e87991a7a8af5453b05389d14f011a238d655a7666819aaa98333c739ead38574a91b13641555e55d0c91a29d95e04e9566384e8d933c12f1dc639b2689ea1322ce575812ee1ce192558bcb669d863c4b8e72ac545b358c55c52479aeaac8053155835e441d5953ccd54c5d42ac63aa25e40d1615512f2b183e88309793f13aa894953caf01526695a1776454d54429ab19775a4f55f53502746c95154cb7855d2f1b21572aca917d2a63249d53caf0c9a0e15d36454a6a0f31c454c244a993b64c2cd2f3542454d544f54f40f55957f16e1a27785957f16e0ee77b1a1412f65b8ef5d41c40fa5e8ab88131ca912315b246be8baab215933c4e8e20c8a9a55d6317d5d47f15b3bc9115b15703895aba94d2ac594ad815a3cc39132ba8b2afe5585fd8f31d7d13f2f69b8bf85fcad59419158c7f535533342f44c95729a12a2ea548b72acaf54531
private lemma k_b_68 : ClosedState 0 238 (0x20000043000c000000000000000000000000000, 0x100de013c8070000000000000000000000000000) := k 8 15 0x50c19e0f333c544bd2a42f4d953caf04e84f902838b11454c407127d5d1633644e8604810b3a0ea0a8a4c4a542c0bd0c23385d93aba80eea785e84caaa565475d435a86830aeaabaa2157252c089a93d574988b98d9041d492ec14e365752145d4b882846727eac92227e40b020ef1475cca7aea9889f9a2a294a27a13d19232ca90448bd1925489d5440b13444d494b66a895f3654f0689de29c0eea793d5dc27c32cbb17a8385e97f4dd4509b9560af96e3bd7f2eaa2a62578132a8a9e2921e613f2f6aa9495d45552f54404ea1aa783bc91525755c5450b2869caf21a595810b195ea2afe28a57c1cd035472b404e91e589662dc63a9eba82e6558559522ea3faa22dd574c42ea21a6454f02b54f5f555544079122648f30d424479932a4a6a6681629899a2ec155515291594f48d0d5098891514bd13133411a6a82c46f09bafe4bc9f32c262565452f41329899aaf9520d932c244d1149335353d523
private lemma k_b_69 : ClosedState 0 238 (0x400043000c000000000000000000000000000, 0x12092013c8070000000000000000000000000000) := k 7 10 0x23e478539aa5e88398eb8824cbd20e0b193e5e863a3e9dad22761562ec64864883976b181b45116223e5d8af98e7a85251f11f14729c5498e9daba4e829cc717a0a33245ea5e26a9182f53712948d6301b45127426cb106352320e949761762a4c73d426ab094904d46329c2aca931c2bcbd4ecd9
private lemma k_b_70 : ClosedState 0 238 (0x80043000c000000000000000000000000000, 0x120d2013c8070000000000000000000000000000) := k 9 15 0x411a26c86c85d95202b4ad8e655aa631ccd020eaa8956d418ec8ab6a9a76b48a7855cab27605895631d4f276c899a19a1c415a3894d6d4aa9eaa88548548ad31c15123ca91b21261526c8cf53caf0d908d14a3a8449533cc4ec54d752ca2fe2a6a793b554122a89655b4ad18d077b1ace8b9829cd954d5516d51cc73340338c247aea3342a64dccf0274912ecd517aa8812631c6695a19a57aa23882bc5daa615a29cc74d4f55042c416b2a43cc7499e2c54f2bc17a0a32d65e8c7544a916d16d2a29a9b27aa521230a891a6c8559525e82acd9152678488b59572a4c915101c55326aa892216d2342c53536435412639d6b2ae5e8c72a4f54f42541dcc90678bd55ca907100aca32f421cc72a4f50c9053c490bac48adaea2a8b993b01f44ab222d6bdaa6be82bccf1929a85d8318ad27aa98d1946ac9521561f4096558af2f415a51d531e66789d1c42765ac0955ecd127ad194606895abfaa636a2b6be9533cd0b05ecab15e6882dab5b1a5553d3bc911410ab5945957f010a55836926ed9a35fcb5af60c4aca274a90933bd5709a93a11e152559621524d4af1a30ad152b197331d750418a308310a24d7f0ab0a331d7501cafa7995a041aaa5b4c70ad0bab282f6abaca4e952047952344773bd8d0ab81e8858712ac6795a0fa6492204dd65114ad15e03eafa5bc9d26ebd95728c14e5183664188b2b55331d5133531
private lemma k_b_71 : ClosedState 0 238 (0x43000c000000000000000000000000000, 0x120da013c8070000000000000000000000000000) := k 8 17 0xc7033cc3976a2a622ba13e6384f9624c40852f4604d92ec26c2ed0731d452941072f49895e0712f44e9ae86805e8bb6b551234d719a0bd58431d5515508d04e895234d7544bb0548bb0852f5431372e20a718c57c8d5856f0ab0a93242ac5d85d91a0c90c765cab1c4d705e96f1c45495ea881ae6390d555473641222a45399204bcc92ac284274c9061106286509b25d86c97ab094a85a8a1e617a08d2ec495142c2021c9165c5d0e20bb214234d9585730a70639764690b525452940856ecab15a12214a6c9760429566c97a1b214e28c2daa895605754493151292978a895950c2742acd9584bb0488c60671856131c8d05399214e639de6b81a2a28d92ec2a4bd3d53d066a16031c64b326c9ae06cb2e66a16b085d82c26c93d3242acbb35c28c4982a48314e6c90b335514d41ea2785785acaf14a5481f44195e35cd92f4294234584d935c0a5524d93d4bb13b16135cc74a523
private theorem closed_b : ClosedState 0 238 (0x43000c000000000000000000000000000, 0x3c8070000000000000000000000000000) :=
  (br 132 (br 141 (br 83 k_b_0 (br 93 k_b_1 k_b_2)) (br 142 k_b_3 (br 143 (br 164 k_b_4 (br 148 k_b_5 (br 144 k_b_6 (br 146 k_b_7 (br 158 k_b_8 k_b_9))))) (br 144 (br 103 k_b_10 k_b_11) (br 145 (br 108 k_b_12 (br 133 k_b_13 k_b_14)) (br 147 (br 156 k_b_15 (br 152 k_b_16 k_b_17)) (br 146 k_b_18 (br 157 k_b_19 (br 133 k_b_20 k_b_21))))))))) (br 141 (br 82 (br 142 k_b_22 (br 102 k_b_23 k_b_24)) (br 87 (br 142 k_b_25 (br 147 k_b_26 k_b_27)) (br 102 (br 143 k_b_28 (br 103 k_b_29 k_b_30)) (br 122 k_b_31 k_b_32)))) (br 144 (br 80 (br 64 k_b_33 (br 43 k_b_34 (br 57 k_b_35 k_b_36))) (br 82 (br 93 k_b_37 (br 108 k_b_38 k_b_39)) (br 84 (br 99 k_b_40 (br 50 k_b_41 (br 64 k_b_42 (br 71 k_b_43 k_b_44)))) (br 86 (br 72 k_b_45 (br 60 k_b_46 k_b_47)) (br 102 k_b_48 (br 88 (br 72 k_b_49 k_b_50) (br 94 k_b_51 k_b_52))))))) (br 147 (br 146 k_b_53 (br 131 k_b_54 (br 133 k_b_55 (br 134 k_b_56 (br 142 k_b_57 (br 143 k_b_58 (br 152 k_b_59 (br 158 k_b_60 k_b_61)))))))) (br 156 (br 142 k_b_62 (br 146 k_b_63 k_b_64)) (br 153 (br 146 k_b_65 (br 142 k_b_66 (br 143 k_b_67 k_b_68))) (br 146 k_b_69 (br 143 k_b_70 k_b_71))))))))


theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro c hcent he0 hdisj havoid
  obtain ⟨hl, hr, hne, hwb⟩ := hcent
  rcases hdisj with hA | ⟨hA, hB⟩
  · refine use_word [(114, false), (123, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true), (113, false), (124, true), (128, false), (129, true)] closed_a (by decide +kernel) (by decide +kernel) havoid ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hr, hwb 0 (by decide), (bool_ne_eq_not (hne 0 (by decide))).trans (by rw [hwb 0 (by decide)]; rfl), hwb 1 (by decide), (bool_ne_eq_not (hne 1 (by decide))).trans (by rw [hwb 1 (by decide)]; rfl), hwb 2 (by decide), (bool_ne_eq_not (hne 2 (by decide))).trans (by rw [hwb 2 (by decide)]; rfl), hwb 3 (by decide), (bool_ne_eq_not (hne 3 (by decide))).trans (by rw [hwb 3 (by decide)]; rfl), he0, hA]
  · refine use_word [(114, false), (123, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true), (113, false), (124, true), (128, false), (129, false), (130, true)] closed_b (by decide +kernel) (by decide +kernel) havoid ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hr, hwb 0 (by decide), (bool_ne_eq_not (hne 0 (by decide))).trans (by rw [hwb 0 (by decide)]; rfl), hwb 1 (by decide), (bool_ne_eq_not (hne 1 (by decide))).trans (by rw [hwb 1 (by decide)]; rfl), hwb 2 (by decide), (bool_ne_eq_not (hne 2 (by decide))).trans (by rw [hwb 2 (by decide)]; rfl), hwb 3 (by decide), (bool_ne_eq_not (hne 3 (by decide))).trans (by rw [hwb 3 (by decide)]; rfl), he0, hA, hB]

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1.result
