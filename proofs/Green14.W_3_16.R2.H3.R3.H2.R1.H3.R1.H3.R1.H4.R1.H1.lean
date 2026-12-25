import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Lane-parallel unit propagation branching certificate (`reject3`) for
`Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H3.R1.H4.R1.H1` (i=4, w=3, extras=[(128, True)]).
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H1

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

private lemma k_H1_0 : ClosedState 0 238 (0xa13000c000000000080000000000000000, 0xc8070000000000000000000000000000) := k 8 15 0xe64199e03c89e31818d7f1ec224a30ba8a51229881d4a513e518299365698e19e28a5281611dd5b28e638d1029b4e2ae53d2b1571dcd30d120d27121050a424454f25e6b8514a99020a295320c8118e1599a5b818e4889b4c466814b244d518e989295740ee958a4a5e1a633c63a424a5450698c749c14e5284081dd450acb73352d0d30d3354638252a29aa344a508f92b28c1dc2dd572fe698d118e93814cc726d352d4484a189592935436422247cd513e488638d92953105198e29e4f44291f3541a6ab96e01d8575cc731460258ee6986cace52c2727d2704290225e4e8909110470c710290a8652c59d2f2942524e9aa6b97617605d89a909112044bc4d52702d46d1dc49afa4e84d89684b8931cc4e99a1762dc969aea982ecd70b0a4e688cf4a4b1
private lemma k_H1_1 : ClosedState 0 238 (0xa13000c000000000000000000000000000, 0xc8070000000000080000000000000000) := k 9 17 0x5684ecb51ec0f65a8ad29c1465686394e648568a3011ac653c2d01e42358c22247c9d53c0f2348590448e95146518eb88a21a66796e09329c54c8113a588a1933032c63a4249cc92a41020794a4a70a923ccb096881554cd2c42842742d09d1aa13a28458a9a2883c825a498ca204a913a2c52909d07913a9681049795228545264b7032926102508144952742a41b44b49d4d424c3192a588d52ecd705acbaa3e4bd310d72429481b25aa62888658a493a07533407b29ccd4ed530998f6286524a324263825e93a921622b665a7694a5a0938c66b93b049ca1aca54cc70d74a52d0c914324e63a420b7274051c6b8d23d94e3a98e66a7a0614840c6549b20d748423cd925a9386c9214c44b53b4d44bc908484cb05d8a731c5aa5ac1825a6596a31c990cb1762dc1812fa16b3e1ae40874a62b5a5214607732c6a96a9da8a5284849498e050d474f414e5183c8a34cca5a2202849f57d434849498e28a2423189095d28aaf875324242a1850831952a292933d310175290cc89e2424b4652c4bb12d11153c0ee4a5534cc1dd2f2dc4cc18ca9176639ae2621624f45bc5885b8b531d314444c488a5e0950950b40f2ba84eae22884a99e5b828eb1aa6588a54b408296a42668142b594b68c1b29a93d04c8b731d2d58c524264989b29982941749931c29e9e85153116125e9eabe18e4c8e60994d5335cd2709093d26a6484cc0c640882649522ba14a668d11870866796214a28c27cd12d53b26c2421329389391108b1270f51f29c47ca931c31c05518d45294678484ba97f47c97893890abe2424accf5140c727d2124eaea620a4ade52d31031c9f1aa98aba8881754509d12f35463a6214e27d271369a96a039853b26afa6206ba22408933544cc49d8329431ccf2ec098aea2a99615d4c43357d2742226689da4247d532c491
private lemma k_H1_2 : ClosedState 0 238 (0x100213000c000000000080000000000000000, 0x80c8070000000000000000000000000000) := k 8 14 0x33c57cc74c416a2eca299e27e145204214ab61ccb00e51f2ac4f98e48819c0844189559c10d5751456455855d2f4b49f862c53a7e27e338c382a8ee204b50812ad450a9881156c3a62658a18a1a7e0a35fd1f0abaa632a13560d5709eaea27a4c42157d43296a298e5285a8528cf09307111229cb109fa0a56aa63986589784bc93414529622dc23e9684b4b116eaa84ecb14155302e96aa2902096ace2188b13129a5f428a3388b53c9786c8cb57d8714325ec985a82d5c52942c456810c458a626d870d95dd594fcab13f0ad1562b89fabe6399a14f09f514b50204a513f2acd92ec0a3414a29022765599a2a20a55d452c2ea2eb069a92928cc749c16ea2858b2667c196588b70659622ec5bb3e16e16e458514b6aa69e85cc61cb8a8a27ab6aa696aae0cb0a167c2c5874c494abe32697a860abb025d85d962a58334b14ecd7
private lemma k_H1_3 : ClosedState 0 238 (0x100213000c000000001000000000000000000, 0x80c8070000000000080000000000000000) := k 8 15 0x1622d4cb19e135169414b11352b415a2c452a6a554b50cb0a713613f116828a533465962067a769a9552d44cc1dc53a625d8e60d732c17725c53a626785894a47aa610a2c419caa815d0c4850d29d8a6a3e5688f9626684c45292e0cd14a4b8668b5544310ae94d5bc6732c2846797655825e668a12144ec9f94a09d90a5582eaaf94a658d313133cb506791624e13f24c67952284d32ed4504cc194338e6af99626224e9aa3e2e603baaa82aae13f2accb09a8ae8f94a17315f24e299424f855ccd33cc7
private lemma k_H1_4 : ClosedState 0 238 (0x100213000c000000020000000000000000000, 0x80c8070000000001080000000000000000) := k 8 15 0x5b8c91530bb1c4b69ae0cf604a10d712e6c86b8cd19e9d83c816a1522d41f2de208831941b235c5297639a8a05692e6c8568c916e3382d5554b4ab252978648152c0885364410c7016ac39551054536402094a638cf54d2d4c42a69885aa8a04131cd933454c0da6692e0a733467aee9da7e05599231d810ad09f9562b4c916b0448a932452ac25d8b098e6c8568b505588264a76938458528a299214a4c4c719ec080de9897606333499850c9f055a8639a62638648544c92ac5d9ae152152a295d49cd90b105395215255827c772c4c9061c7329ccf4ed5f
private lemma k_H1_5 : ClosedState 0 238 (0x100213000c000000000000000000000000000, 0x80c8070000000021080000000000000000) := k 9 16 0x558bb0558c21e4b7010c4125e57c2544bc4f2ecab0979532ac9496e1566395204ec8f1426585146511e4f8c72a4224548310471832a4508ce29e2bea192722cab014279aae408ab2dcc901922dc554cd3512a09334c204559963246d0499962dc097154988ca1f5050ea3c9620931ec24c4ec1dccb08925c1d4a72c40428ee20ca7414ad54c22c588b503504987755c9696e2d5451940c928c4fc459622dd05053d3f25e58853d332dd5508fa5a0b525c25c95126aa825cb115a82aa60950832a44b4a32dc1262145d2d54520424eb096f018c95152648b116ec389892b23e24eac95f664095152648b76ac50c9e8192e18c6555450afa863cd6f10511a2a56161c67015a97a0a5346312f55551015a2c4935b50528a1922b4d90b6a0a5551f0b3ab265a7e2623165152f27e969560a704fd6b324a3224156548b525c2b48b31ccd020c398811dc0955d496ace33a8a23e3cc3ca4e0632523280853648314e208952ac414459026b8318bb0a78825580a718d3f2ec4fcab5141565158702b41b55d2d4ec0e21c8a99550b561ca70199562ecd74c4cb0065753640835d4352a41055d45cc850458ce6ca8a39832c4f9522c48f0d91960c61fc54b0e1e602c90a2a56719c53a7e15f50c21454a4e29c8b2acc9039b262aaa98af95750ca58a584d4ad27a9f828d3f2968fa6200c63c85d4f494a862aa99abe6b8175450c1aae51813e5da9699a4e6384184b95754c55d5f0ad0ab04ba9ea9959684276538c757d8715f1054edab15f09d99231dab161097b4a0c918e5582b2d290a5a8a60e54512f5544ed3d61c67041ac24c465cb0aaa14e0c90e2558a758474a8a2ae9ea7e08531c28a9f95754c55d3b0ab4bd2d3341333cc811560852842055735c47cc72dca5
private lemma k_H1_6 : ClosedState 0 238 (0x800213000c000000000080000000000000000, 0x10080c8070000000000000000000000000000) := k 9 17 0x13d5843657d2ac0921444b50d27c2524b44d1b25581dc9d129030a6a4c4948aa05255725e9a9291dc9d28c1b4ab3542564a5451455641312044c843481145174210ea6a94614529c4e93e6983385194a6696a21a1472d43ca5a0490562ae2aea494128c770d122c03355c77019494a8a538b60211dc7b0b520c1f0508b62ca2f8b284e061594a3a56c59a625a23e07f50497aceba811229d571dc8f9066685249d0772d42841470ac212d45249d28cd52dc13434821a9aa5a4f8254b52dc0b98ceb09575142044d452ac216a28d0d27c4fc08d59d632e633814a20c3b27eb3886559b20568955449113d26a26a292afaba0e626aaba8a4e81cd3517525ea48869292142569aa3e5a9aa09d16aa482d5354b413ab381dc20952275a716504ec596e03b96a53823d35135252a493a6a9a65d84a52d16a016e2d5351dd7d2743ccb0a5269816d3d25a669620a52ec27a5684c891225752c225a0bb2b45aaae585630ba87b59c2742d49905687d6ac0f45ab3a52ac63182ad630d91422988f0428a626c23056a0a2b659d833462d84b45b0ad11e26c850b396e2b4514bb1dd750b290a04c886548ab15a6cac21520bb2821e85b8074892ed45016c85294be828a6aadb0614a26a3b82921e8ee14d9d58d5728cc7
private lemma k_H1_7 : ClosedState 0 238 (0x800213000c000000001000000000000000000, 0x10080c8070000000000080000000000000000) := k 7 13 0x13d62cab0a5132116057354a329c0f64789f1325484d51f0364634145049a946bf9566384e8ad03cc772624355128a4080f3524d51aea28639b25283128f8d941415a274b193f0c4a32ac18ea48799b21b22921e66cb960593e5d8408a4a8a28a07935427cd35250d0771422641e4979aa34463a6a5a81762d477274b1
private lemma k_H1_8 : ClosedState 0 238 (0x800213000c000000020000000000000000000, 0x10080c8070000000001080000000000000000) := k 8 17 0x6b025eb0aea99a8a28a0a52ec588c63b86a8c72d41aa868354baaba4e82dcd504a8bb16e9e99231d4504ac9e9315d43f81a4bb15644992146528294a316e095324ab14e6682ea585450ab1fcc90b18c6639521455249896ab290a16e1494a416ab6a1a6882dd451632accd0990731469e84ca6204c8ab58c630e6ba898afe63a5a13216c16d6116104b53c4c4a30cd2626382793e648988a290d20ab0833533066902254f3145042a8a66ac209d4cc39a5e649561461614d4c904d57f4c4c72b4042214146329522340855ad45254c90c710510521545294bb0d109f2ecb536401684a4f9b216b2ec16b1dc45aba4e8ae9692a428c829b2648274d71aa5b8b5098afe639421621655840853356125e5589e9352b40b62ad3d2c4c91492d53b
private lemma k_H1_9 : ClosedState 0 238 (0x800213000c000000000000000000000000000, 0x10080c8070000000021080000000000000000) := k 9 16 0xa709889a0c623c9508509d8564ea0a558b10548fe0a12545895608d2924e9aa5d8102508d525a4284580eea2858a5a2483734c0ee27cd31492ad332744d409aa2932010a8a4c83289e92ab290a09934c79a5a266509525b82ed7304c88b58c6326663805a8294104e8ea9e94604143720c4a9465481ec469520ee6394e14127425ac783904189d574d910511f2c2415411514b4812b415241820cd923e4e810aa093d5148692a17518c8b32406119c952d4ab0a314520405628d6b27447c10ab0a8229e21545414344ab2dc4c49696266851ccd1830bb36427485010ca91766c84e90ad399928c524ab14b02964490a51afe13f296ad9493446ba520c756ca483197501cc8911e518e958420d4f5042963a56b12d292ba8afa5e98828cd51ae94a8a25219231d450614a331c2ac2e9a2968514638b74b4cd43428c2ac2dc5d1d2428638648c75a4a90d707b1460631e42c6428c18b651aea55cc74b416e2a49d00f24595a3a98e12d1a4648a92accd4f42fa3b85485d93aa286885198e9681e5611451565d811e1e57728cc716a6ca6a0ee0ab976648c721423c2aea299254814f23eab96e2b5410a0aea9899a18e18e5585b44fd450834d5612ecd9414a5
private lemma k_H1_10 : ClosedState 0 238 (0x4000213000c000000000000000000000000000, 0x90080c8070000000000000000000000000000) := k 8 14 0x9788889fa5668821d2b2d428c2d51106c97613d1468898e9fa6210d32c29651814ed38f221c1e451a7e8890d31c25e16a2ad0d32c28613251a1a63a8a0b490e4449496a12f2ac2b697a5265a765284e9850ab5b4b184e8b71a20558eac89629e84e8c70a705398e2c49b0538f29ea7e98852818ca52a415528a4294a08125c5399e5a854d6d2660813cc2b6448815140f24da62a3828eb3a8a9796e2aa1369f956868514b51432c40a733cb51450266c8902a9ac65b825c53aa658aae15a0f22040f321426912205450f35b4b709d2c5474ac2b44083b8a0aea32624d674fc1a721d5351c31c2fa962b60b520467cab54c116a98a331c18eba93a988528ab0c71475a4644a5a62106a8aa614d2ac62c1462ad3f296ba82ab7ac68f99a2660cd31d4716d4bc2c6998524525452da5b8548a52ed2f02649d09892622ca903cc651e42aaa29126696ea3a1a15613a5b8bb4a4d7
private lemma k_H1_11 : ClosedState 0 238 (0x213000c000000000000000000000000000, 0x490080c8070000000000000000000000000000) := k 9 17 0x53c9d3353d26a1751aaae84ea7a0acaf6baa9a2ea5040a765c750b11565a8d5574029cc71d55d21abaa9a06395d3349d4f55f0b899a0b516e4d94929a86a8e9880c926cb70b710d325472be9884e95921a0a392a5b85b8b5434156afa7a888519b266a5614a1526b82dc549aea792f4a426c668538638d52ec69c438d38a58e965c77010e6a8c765c775d4b51b21aa0c90d515663aba4e85a9b24d8364b5294136558b50558b11d40ab694752d4b2aba0c7192558b14f4cd4c41565a8175445592a25a8bb4c41812ea3b95214a0a7b8e0386ab0e9896a14a5da8a26216266a7a19aa6a560cb364077554d94c45a45445d4d90baada6442b2c394b2b4a7aba05ab2e888ba8eeaa8678c7415312444ec192568ba94d2ac54aa63cc2823a82aca095ab28205592d429e5681512b653dcd034ad162ba81141e5cd2b56d414aaa620c7162558a70538ea14f4c4b51315955d444cd47c1aa5a8539431872ec5a86aaba988043873214bb0af9d25a9961055acc7514a54a53f
private lemma k_H1_12 : ClosedState 0 238 (0xc13000c000000000000000000000000000, 0x20c8070000000000000000000000000000) := k 9 17 0x8d85a85349f2ed2f064b2e14d02d5652b25aba85094d05cc772cc5b99e1b264a5e11b31c364bb52c9b15919631c9684bd2d0979662e82d45b946688c711b256274c9514a5031c990ac8f22555f0c91769793e18e324b707915928e51860d4707957c9f0d11929794a12b1755649496a29c0d35655f2dc31c538638d52d453cb751c2ea0ab8ee519a25a8a5834464946b989699550cbb16e9790e0b3031ca12d456468966af93e06c90e5da5e48a4e23607f5b44c4292968cb18c1f8f624d2f010a9691b4bc7b0658b346c2152d24cb50a931c09b12b57c54cd3254b303f8a94bc102a9854a8e96812ca71669596a6785b4136cb84e48953cc706793659a5a04d912638a749c24c51ca1a5a0f2a482e8236b0b2a684810b4961654d095234545157292938ad83caae98a5e0a190e9692b002885a41a5ac395750cafa8a11b51460c20ca490e33d2d12d4ad6d54c204214b514a0ee15f1e44092a1871e4a549c04e43d25452aae3ba56ac96e04511204e86aba92a5b823649a8a549926684b4bb00c649811a3bada4d487294bb4bc5640adb6e518831dc54c288990518995d454c9d5cc930de8448794e46693aa4a5e0ca932099275714bc13a4ca6a9680552952d4bd292dcd7
private lemma k_H1_13 : ClosedState 0 238 (0x820413000c000000000000000000000000000, 0xa0c8070000000000000000000000000000) := k 7 10 0xd082cc9b0a919a5bacaa280cd21457a8a4ad5f03345790aa29492dd1d02964c8a52a4c702d8b290a18320c2a2c18c69699a414b751c2d41aab397605294e149224b715e668c920c51ca584e8a51452accd0b51366a8bb2cd2f
private lemma k_H1_14 : ClosedState 0 238 (0x20413000c000000000000000000000000000, 0x800a0c8070000000000000000000000000000) := k 9 17 0x9fada97b660a924c12a9993734c2d4d12dc0b21b49d12f20a549921362ec5a87980eca9132678b524c12a7984e899a0a504d31a25b8468234590da4e8a095264a9e10501412be48a5e4690e0978ee54a0a6582bc659526482bc853454529431c09b444c72ac07b4e4a909b09754c8895631c6996a0a94bc1b54109503a92a2d49b444af01a6318ab254b51491492d46391205592a2a53300ce1ca725257d081114b524c28e149445714cc9d2dc2a414a9c93357c4cc4e54f0389262153727ea08295390d302a52d2564396e25664a9e4fd5302946f14e2d49b09597533c2cc498f35ecaf9522562ca5e4b89514b4b751c51caf8b09530af57c9b1410af126b98bda925ba5ea280af0743e936c685246c9362a5450cb04d902c6a821b25242bc1265285d2a41a2c596e97832ca90cb2454104e8a51d5114e416e888559b2958a083b8b515e4d8a296e1b22dc294c705458b3129c8352d54709796a31c2a65a8c721d4f4b56d09696a15e79826e4d96612d1ec13622cd92cc5795203da8e5496a678578638a09114e495abe28202cd9f57cbd93688a6e558558a2a6e4acc958ccd0544a6aee5b95301acaf2dc19a579e6af849a8e09b0cb5a4b50b99522e619e32cb519abaaaa15324c5cc5249b152bd86594957d4529a97831d6509b05b93634d8d5242d56906690a1792d254812654af25c4cd5941c75aca5897b764d94f525454dc4bc1a6b290a05b99a9985784cccd4454f066a22a3aa25352b4745cc4e4c397d26c4886986c9362455f05b9364fc3255f4448e809c9655d55f26d3f015663aeaaf81e5712ca5ba9e133544a48594b8aeaa793747457c28a61c8716519d5155f67d5316d04092a2a565504cd0b31531535ec2bc5a89b966af93614157c57d4f2a65485a8a2854cb51e45499a28a648d52dd2f0324af1660ee53cbb3cc0bb19a4d8a95b52f52d31
private lemma k_H1_15 : ClosedState 0 238 (0x800413008c000000000000000000000000000, 0x20a0c8070000000000000000000000000000) := k 8 13 0xa1a728282da9aa0a10e2ad2f2a40c626c4490e5a80735649f15e4d813843902294a308e9392445a82b64f92225a4c9b214a308264949464e96625a10a4c81fca32d4b7344166af8294ab050c9b18c3996a4384389b23a51c1452a4598ba1662dd47252c18144a114aac94616320c10e3094626a04b58c8303e94a518358e65584fc9b1065d8a883644ea8e4c89c945294b304c9361465296e8285288e863027c5d2eca32a426c10eb18c65a84d8178ba25a52966a598e0108255854502544493627c8701b48d13a9a95e6c826c6302d238b328e84bcd94d4872a4c9
private lemma k_H1_16 : ClosedState 0 238 (0x8800413000c000000000000000000000000000, 0x20a0c80f0000000000000000000000000000) := k 8 17 0x5b4e4a4a661a25194a0cc9b2a294907b1565285780fe2ba8a51c6f15614b2e64f8af9392ad6d0aba7252d5b344b30a309b03f93628d4927c558294a3021c555cc1ac3fa5a0b2136c19b24f826cd915e559a20634b428c5390e08121412c25481364579566696a0968f2448968539062aca900ee52a8a4b4a3274294cc833855c7b136998a34e424812d0b42b94e1fca50631661ec9d12a3c818c41a5a2bca907f0b69455249693a4099a10a1365a8518a295e4b4890cca5a3f9a209b5d40870ee518f29c9aa5b85580ecab27419c094292b994608560cbea665b86f29409b4b48709f274489a20a91a21d8438a34fc15e558519522726880e44090e5a93e6c83c80875cd491dcb5354bb0770af5841062d212a5d89d5cd452a40425585b8ee0a528c515332bccd039ada0950ba388438ab5854502756151505364c9
private lemma k_H1_17 : ClosedState 0 238 (0x800413000c000000000000000000000000000, 0x8020a0c80f0000000000000000000000000000) := k 9 16 0x5084cd4b05d0d65198e29c3446a96a0365831e436505344b30af11d52c1d4488a54142543a85793a6983c829c7934c0a156479354b51330850a11ac4cd052a45a98e15e09b5d43c95264abe0f627454829cd32d42d4c7028c539b21b220a28c9f09b2644b4a531ca900c657c4f3649f14b31c0c64299a1426a96aa390e1630e6ac8ba8b5254514a882d4489b252559334062638bb08512a00fc67674b2b7e16a9c848a62ac83245d8ca18e2cc9105398e2cc4a9369a9b20a331c26cc928496ad655818e459120c60bc5149486b14e2baf64ac584a493905aa721a2a2b0620a12a0ee5a9451ac0a114482a8a44ab60d6959a60cd60c34430252ab64ac7f14e598a882bc4daea9a8a281149d1a2324af2ae8285794503b8d12bd0533533043859ae69a8474cd08e99a57a6615b21c13a2a59515f0835ecadaca0c9275354142be5cd610418d62ed5b564266b0a3aa28ad8950c0a8aac91d252a4819aa2b060334855954541419a34c8547494a8609b50d375dc12a294cd0a8a3a5142d4a8852a8a4c55705299a275492140d160c8512a0a30c720d830aeb063199a9681463ca721460f24d8a531c64942a38ae8a3882ab2a285a979151514a3a3a028c528fa6385151d35ca906312a66aca04aa0aa28254510a517328c3346b9a6828638d7265571dc344ba85b12a151316c18c607728d35252968072638c926ca15acb7
private lemma k_H1_18 : ClosedState 0 238 (0x20000413000c000000000000000000000000000, 0x820a0c8070000000000000000000000000000) := k 9 16 0x335754e42bc5d57b5254f03c8d2b3e5a85a851d71171272af99a29a51ca35d451c05d47931c6996a2bd5f27c79a969884bc2e84e9a231c9894a25e1121e42ce4a8cba5e548156cba5e5296e0a52acbb18e6b82545a82754712f097b16a7b0631851d8f09b2a2a99e65b8282408d12a25b85152f50cab0b518e28e5040fe408a90a7a5e51c631313cd972dca5334254135254d319a79835c990bb027af2a79454d52f2bd2d04bcc083c85da0a28d513449105590a28e4bd7505d4952dc2dc599a6156658c754412f5d4d71a616e2cc9b8254b708d32469ae657827d5f01dcaf5cd2f32d452a414f3cc9316e0350790429a9515d4a29a2156658c72d40ba0850e44096a2ea4a96e17557cab0528134a52a4c085b8a954561015c392dc558414a912a64aeaaa85849b897ae6578498ab32d450a50ab9532dc53cab545313351d0514c92bc19a354a51325a84d864ace17151caf80b38aa418fe88896a8ea784b816a2a4395d55147434ca394115ea299a16126c5344755713151cf328cb7023aa894f444a099a11d334519e615f13716e1f99aa99560579a6354b50d11aaa3816ab38f207995e698c92555f27d2b04147934c4bc4b42ed4b5dcb19ae0a399654a3a4c529
private lemma k_H1_19 : ClosedState 0 238 (0x413000c000000000000000000000000000, 0x20820a0c8070000000000000000000000000000) := k 9 15 0xaf0beab25351104db1a4d42d5294fc05ac994d54513560ca30b50e731d4b14b2ca5ac0a5292b19312d429e4c58b2dd53049815367c2b3ccb762c5554951ccd4b419a0cb2446c9411751414d49b4c5110344c7a9e5782786790609a922528b70a532cd703c96e1362dd590a55b4cd0564156ac95f5d57b05d9662bd6d26c33c3c8992dd31445391551355cc19327c27d7333c13a499a2a781662d4a35142a4429965285a85a4b8aa62a615304d93146cb96e0a92d42ee2d252481112c48a0a865ba9e0af0b73442dc18911204a504096e26cb50154712940aa598ba54ada6689f82a4cd2bc13f2a654821ca9112b994a5d85b427466926b585b4a35cc124a7842a8aa996e6ba5a978514a09520d319e988ac8aba8a444cd2d40e719e4d8a54c4bb0950b6acaa08334a8b1a0a5335650b6ab24bd754c43cc5b52f51433c0e22b832e1d99ecd98f3cd4f2bc0739a25a8978a9050ab24bc790a0a6a0392d44cb6a1e6e692a678c197602cd832a45a99e33607ec19a234d452bc14d2224f9a612f2b25799e05b4bab2e508992d4d54c4254364ab0772940f610e1eca7166678254d92acb500750e495564cf12f294af00725a8a55649795e09b1852944a8f28896e66a72067a22ba816e5054f44404399ec1951154605454d4af0429462bca50cf1561e607529c5999e18326ea99565a84c5650b7a9e4dd53057054aca54c22d4f61c5b4baaaea381675159353d412dc4fc33d112bccd4b52b
private lemma k_H1_20 : ClosedState 0 238 (0x813000c800000000000000000000000000, 0x60c8070000000000000000000000000000) := k 8 15 0x334b101e4a51aaa794b07914a9080ca6545553c0ae21d4f26652a5a5d843809d4f4a5131554cd196588ac8ac9260874d46f00fd6d4a424c1949b1bc12a6556706555320c77059dc354ca18c64394a03ca7252821c49aae4e9aa5da5e0810409521a64ea6a93850a5244403dab655ca32f62789e93511168c6304302183e29a0fab698f5bca300ed8f2ec64c5b4acb1e2aad1946146132a6906ad8515a34cc774bc16294829ad19465cc524222d18ee99841af69781262b8eea784984981f893136d18c69baee08150c9b81521f8a79774dc6505354f2665d850c872949d4b458c25ac889ca7a4854f1834cd2914904ea92eb84093d55c0611543112d222db89eaaeb69594bd53054a6a0d509d5153901f4a3275354bc2a64dc6504dcd354c9d4b42844bd2d0968ca1264095212f4b49d4a56b2dc08f21c49a4249c0f6518a713d2ca554cd01e52924ccb2c53b
private lemma k_H1_21 : ClosedState 0 238 (0x813000c050000000000000000000000000, 0x60c8070800000000000000000000000000) := k 7 12 0x9b0af8f6b1a668d88f84d9634cc9ba565b8958752c54d04446513b2b454aca18e15a2c5ad026c4e92a5b846cae8f2568b15d54d0238952dc4bca9515310b101ec5190ea3851a7693816e28d972743ca5e0b71525382b4274a929c2224e96e4d8a34ad3d057d4d46d21
private lemma k_H1_22 : ClosedState 0 238 (0x813000c040000400000000000000000000, 0x60c8070810000000000000000000000000) := k 8 13 0x57c734bc8f8664b8a369882da97a36908478a719607b1e44449d83449d4bca31965880fe3a8748c64e851c49c7527401b6349d4ec7b09793a4996609389593144463274b70939212dcc74f424e978568598f649c2deb182da3d8b308c93b065b8a992631826d4709796e31d1b09b07b1365b819b5cc795b4a754c8707b0a754c1523d8574dd3b4b40c64e87f04e87318c9d8f611e49826caf9274bc28c870488ca0a714631a864996a2422922ea14354d834b46309092d2044e90e5b840ca9090aa6564b731d45
private lemma k_H1_23 : ClosedState 0 238 (0x813000c040000000000000000000000000, 0x60c8070810000400000000000000000000) := k 9 17 0x1ec25a3daa654849849849aaa13624c852444441d81848508e4086989b1cc9505502fa5e25aa3a3631ca92cc0390e23a8969211bc4c4908712049b16d08daca236baa860ca549260e612150cc720cad047d592769c865c774c42b216134d3b4848891f5740ce9788193b4840e649a72a2829c8901cc6324c69a86090902499529696a12d29a0f612e38825c6922468a8a3283d84b42126c5984bd3112f1d232a4c4bca9a96a8a4dc810890a6a5a07b25c810973448513113329e08a634baa624e54d09b0b194f26d974b47946c08718d2d0a312e3e8444512541714b41ad5d26c4e446d2d25479018c934e40b521042aa65c42b2b2826d5d28abea720ae908a24484188903d90a4a8439464096a26219e96802a9692125c0a3b024c52d1e468a3612a4090614f2240fe96902498136408d1214b32b44ac69897aaa0ae28a32a7206515d3d03cb024f45349e90a8891a06319e96823641a5a4c51f001c83087011b025a583242318cf4b42363b896a9e9c93d54c4dc2f25a52d2042da96a36979520511e41495352d6146540c696829230a5a4e40ce9681a4114e41d53c98a9a0d2097ade3c8a965d3d2541dc28860c34d4d4b49c89c81f54f11296b86318204510930a2a3820444a5a4e54d65d45274b713111106301e4b746dad4c54d04c41e4b7534a3a360b753c9daa618315d374b44ac09375c794dc47a7a0b323447846c909a60fa5b8b324c0e25b8cf25c0e69b88f28c66423c4b12f0849b15449c2cc658de0a351c8715904da628d99e0d308126ccf09b21c146698f6aa825c4b1530a351c8707b10e26c4b99eb28ea23e46c2624ed2f23e9c84bd1b48424e0d321d1b4e44449da6209da7269a42ae810e24c4d9a639824e9c9120ca4d8974dc1d454d632628d8518cb23d2d2d4b1
private lemma k_H1_24 : ClosedState 0 238 (0x813000c000000400000000000000000000, 0x60c8070840000000000000000000000000) := k 9 14 0x4454727c1463096e638a799616a6a810e6387f44495813e21d5f44497a724853d043a220ba29653da735465818ed3a9655cd902dc9f31d214d40438b74f4c751d2d013621c4fa5e5196a10a5b8224489760a70b3b6e5d90e25e5196a1421694f49890a274b735408a4d89488d80e5489680ba50a42af93e14313528d2d02a97317496a422a68d96e63859863853d2157c9f050c650ae4984d4770de27cbb0732cd2f32c2be4289d06309d21ca914e64a8a16e13eac81b26893e0f22a4b751c2a46ca5e14629c36431c64851d61364a4abe4f80a63ca7233a638ba9a25b81922ed612742625a9aa97a6a09f2d4214b712f098aae428a135407357c9f1491425b98e03b90e27cbb14e64a8a13e25297828c4d96a5b8bb12905685b912274a351cc74b5270c3a6a2521469aa8a12d28c01ea6a3d89f28cb50a31020552741846c8ba2c47b04cca32749f2ccd10444812cc53c11e59894962549434b416649b0e6580ee3284d88f27c194cb2a41e414e32cd94f4ad3253b
private lemma k_H1_25 : ClosedState 0 238 (0x813000c000000020000000000000000000, 0x60c8070840000400000000000000000000) := k 9 14 0x1ec1026989e98edc863a5214b4f42729eab20a4a8a50a6a1a631d2957c09931c2be9e9922c54721c042b3a348284bb28ea298e13357cc92dc1352524089d3441731cd5f3252f013aba85da8a978548b151c2564a9210f2097a92a293a5b9920a90b51849903a96a2a40ea5a82484b29c7b096a060589389e8794cca1abe4f81391a4792b45a84283c9420451e4b51ac2d461050a7a16a7493a5b98e26e04731d4b23612f26ebd8264c7102a592b6cc44418e9692951c1a918d4b4dc11b63c18d6b65d2b58c65c2dc58a6e28e29a5652131c61cc7a36a1897805892aafa5652d4d1550a15152f46c1d2a391114346cc75cccf0871622cc0ca09e4796a14e2c44a4bb0b12cd5f27c2a41e4549622565d99e69a621291291ecd313e09534c008b02968da2447333c0f258808e378772c44f8f603d8f258824e4a44751c9f34411c11c3b90219510423830eb189e0ad1c5771dc7333cb307907907327c1e4cf3644e82869ea4e26a26e5146511e9092f2a427a5489d2c4c904a48f0e64f82e849c771ec274871330650e6498328791525389b9624f8554e9264d32d53b
private lemma k_H1_26 : ClosedState 0 238 (0x813000c000000000000000000000000000, 0x60c8070840000420000000000000000000) := k 9 18 0x12f1ec4ec4eca4a8a2a257c5d54902d47b57d4f26e9a85981a22555926aaf9762c53d026e3b96a9d8c74849f0a717631c23c5992f046ccb2d4599261bc990499a658834d11063aba51c9a869a220638a650a4209e94e4ea56af865a5e16612134cb54ec9f0a112f2565a83b97629628e8f85aa2263834c3fa9a16697a3613e31c1740aa1fd4b1acb53545dc978534b32b53733d310d304e8ad4bcd50286a89aa5689f33c11b256a299e1262ec4f895ab20ad2ed2f354b5023e4195a284cf0b5222a398e0a712e3184a9a65882ecc918e1a61dc344b7068a5e5d8c74e4988ad93b4a428c5240a48ee0fabe5b947014d1f51c1aa324774bca302925dabe4f8e6b985a82857551d630ad0a489934c584d52d458a7604ea72544b70ac96a2c53b4ad350568bb3240852a54731c0c727468a925b857c9f0ad1766484286485655f25e0f8ee5b851d5b31c490d31a25886486a9761921760bb5cc73106af93eb3a7a139564a5847d632b60770635657357cb70b4ab62be60d3d14b4d42c2ad94b4a54701d4539a64f85699225258a76ae827c5b96a2ec2d45b9a227205aa725fd5b2c668a5211f04c5632da4e8d926405b56c8f27d4731d2d49c87
private lemma k_H1_27 : ClosedState 0 238 (0x21013000c000000000000000000000000000, 0xe0c8070000000000000000000000000000) := k 9 16 0x2dca485a949282b1a6615605d5532ac9b2d42ca3a8162a79365aac6122322bdada9c833c5d55f11a55805526c9518ecb84aaf65b848853c9b11a9c857c469561510a890a25d852ea4a96e99ac60754e56d5341335453703c81e6c596a0bca9ac5a66cb810e5a902c496ea782acc75b52d0a68d91d411a57d4d25ab184684cd91041a5615f4cc9b5d4cd05b975255390b5a724dc97aaa02348533457d51292999395742ec5449b07992f16a668cf2dd2d53caf05889d5d40be8c765cb7031cb763cbdabe0f28faea66809533c55abe4dc9b36431c07326ccf19658825e3e9622949112f29625e27eaf8296da8f2b8aea5a8528272afa5e52c9b3655502b6cb99a5b83349d0cd5340ab31c9b0ba99a5ba9e0558f326d9154c33d4b57c2442442c42a65a9222bd971dc15324c678ee2042ac79abe4da7e19a8faba19e2dc0a996a668c765d4f4b531018e9b83f8cb4bd490c783cae2a782dd2f55575067a5619e97aa25a8c793702bc5ba9e52c795c4048936a7a660952dc2455f4c403258525448a562565953157c12ac194b4dd8109b91ac6a9a08d58402bc7925448aea6554f4cc16eaf92f28e52d2b54412f2dd2b0f30a516f2c69babe16a14a4d88d4bd8d524cd06793616b26c1b5812f26885a86996e2fe60ccf4ac0a69a231c594cd65cb696e14b2d55153c196a38334b72a2a7a5e12b2c429a669672dd374b51d
private lemma k_H1_28 : ClosedState 0 238 (0x1033000c000000000000000000000000000, 0x20e0c8070000000000000000000000000000) := k 8 14 0xa8828db500feafa6e558cf2cc5899a10a276578578b108d1365599aa681513249b14a9da6a05a8b334c9b0cb19e058a6e698cf4ecaf13b09b9626995133419a588af35d2d0648b526c3240911c4469561924ea9e57813325a558cf2cc294af0ac94a58a7a66a5e026d75564b50930912ac136ba93525a5a8af95ea793d1510a899a2d55f0b555c23d474ec2c4408a8854d4f4b4ab4bc16a16a344cf15f25e668c92ad2b4740931566689998ebd8096962a9a7e4dc9596a2bc13e9b96669818eba96a0c918e558639662d4d94d531
private lemma k_H1_29 : ClosedState 0 238 (0x4001013000c000000000000000000000000000, 0x20e2c8070000000000000000000000000000) := k 9 16 0x29e16e5b4f3334988a782dcf327e2ec534d162cab0a39620b553cab9a22da14a2dd570b753ccd0204b717634d654c553024c8e96a2747f0e219a35c0a693a2a6d3a9e51ccd04d87f51c3354f27a638d765cb706693a28e1269faa669853c8eaa69aa6627e26a55c0b532d3553d530a893618925627ead96a69ade9d83353d1512aa05a99a2ed510669025bb165581968e93b55414ab6a7a0c9ad258814a5599a35cb70971751a235d1d4d54f54d2f0570cd0cf47457ac615e9582bcd108e94a638b294d1712a6266258af58c25414d331362bd4f14d2e2665313359703347f2e25a85793a009347465334b10d7285650b15541f40ae0ab8a23a4c57715b2aa3996ad982965a96204daca5a85889d58ccd0748cd1dd3165c0cd2c4508334b114219aca162aab4a6988e8d70a3825cd3b2ea5a3a35d810b562430a184b51b228e594b1b0205799e31cb562555179535350af0498f211e4099a0ab0a78f25b99a4a8668c72741f49954537
private lemma k_H1_30 : ClosedState 0 238 (0x100001013000c000000000000000000000000000, 0x4020e2c8070000000000000000000000000000) := k 8 15 0xb54d40389b22d4ab13aa795e09311a3f84a96e0fe2dc46aba668ae95506845f5992f6a795b5d429559055ab20ba8fe3a8d557d5d0639362554d4cc0b7a7eacaaa9b85a8a69369da6206892a26e52b3226ec28a989f95633d632da055ab20d95955357c1764da7e9880871f4cd2c45d47505b99a2ec334275315d426266aca4aa9a19e1aa9da6a9584985f4ab4cc1221b2a796d2ec659ae1561730af5f4a9956a782bc2292a0832ac9ba9e5b5853340e72ec669360f25ba620a51625d8b702de9fabe4d8b74c42a6558d54ec0b768ca30d14dcaf5540bb2454f02ec9d53caf4d52f
private lemma k_H1_31 : ClosedState 0 238 (0x1013000c000000000000000000000000000, 0x104020e2c8070000000000000000000000000000) := k 9 18 0x57c2beac9ae276aa9350154912aa5a89e8354b54d49b02deaf936ae85e55d4d53b1354dd3109d95e12a11a578b133401a24a88d2ad59262578ba96266a7a9581c4a699a06c96a9885d53124457a6a8f827535019729d7557cab0468a5635590ab01a57500e4a96e12a0b357cab162ac853d5315f2dd63534cd015611c952a25b99a1970a5b165f5513355d0af4d51f0c70558c7176afaea04e82f66393f29e4d8b72ac79abeba99a04dabe4e8334c713e3cc3347f1d409b31c9f16e19613e63b2a04f89d53c9fabeba827cc898e5f426ca7b6a1962be63b2a0e8b9813e9f84fa96af936d296a09d8d626c9d3555d04286489107925428e0c72ad5f26c753340c72ac79abe6caeaa6a620254ab3654f01b2648bb0c9176be93aa795e053cab35c9d9b20d7294048956c292aa885c4a8a9eba99a9ea5e0af828e52c9f26d611e40931e40723c86d0eab092b26cd119609f24cd301e44a936294d11a631d35031c7952c057d9953c7931c69ab29888f87d0aa12263823d6134d5103169b9a632da50c7196a8ad25a85886348d2140ab53c8faea4a826ed296a2946342bc4dca3b4a5a82ac8d01115e52895615810a396a09514a0eb0ab4852ca38f2049af64d8b753c9591f5d5591750b153416a294795c53108d1852941e414f296af9362dca507925448aea9e82ac9501fc812acb5544cd47533
private lemma k_H1_32 : ClosedState 0 238 (0x20053000c000000400000000000000000000, 0x1e0c8070000000000000000000000000000) := k 8 16 0x64815f4fd6d58412f5d54f0ce84d8b75d52f5b54100ea8e1616c42c2ba9555054f4e4cd0a98c92ac31c0996615e15e658c918e548161674a491a141674a7952979295b40cd2cc5541671dd5526ece9491bc152a990e9785981dc2aa5852f266539766c84695e79abe2be10a508cd00f6afa92429a25b82ac9faa619aafa86a2815eb099a31c3cc1023cc0bb1cdc55ccd929e9782ccd951d450106668c753cafb360c73646350431d2949c31c32463aaa12f32c638558af0931474a42a52f32c6390a18e48a8a2661814cd75029e979275ccaf0a1a6665a8a05bb029ba92668668296b9a5e4cc6495e25229e2c25148d4bccb4851d
private lemma k_H1_33 : ClosedState 0 238 (0x60013000c000000400000000000000000000, 0x1e4c8070000000000000000000000000000) := k 8 18 0x7b2dcb12d40c61647912210e24cb10872b40eaa784855f50c214b52ac2be3d89989b927184539563cc10a478a924cb3131026b2e50c21429e318b328649c6100129d450b896ab29314b428a2d8969452d5492dc145152469274bc798b72bccd06694e08511a3d8872bc1d20338c622ce95148504d8c224ccd0aa9311c4429525599226e10a093abe319126683182a43349b1169692951c8704b5211041845399a5598e0514870de9792957c514a381dc3b03b8ca54d4f28e498978b0a8a53cab2a405d8c6439262524cd5f12912924d4750ccb
private lemma k_H1_34 : ClosedState 0 238 (0x20013000c000000400000000000000000000, 0x41e4c8070000000000000000000000000000) := k 9 18 0x55ace3125256d0ab32e0b514d4f54c4bc9c821c648c72ac5ba9e13926e55ac6a084e54f16d4bd210a4a72504076548b706f481876548b74e42ac5ba824a54f2bc24224c79936018c8526cab09990a5babe0854842ace953c2a51f04e4a78a61731dc3255f3121d8812a40b33345dada0648e66cabe4d82d4cd2dd2f00871844d9562dd7531a66a824a5310a902dd4904394eb2a8e5044bc1e6438ab65c2aaba807ebaa72c495250d4f0a1a9e0f32cc0ca2e813a725a83644e90e63a8e29e51c0e2498870fc2b4598a726c0c65a96e9785bcd95056d33434a9785889534416752433ebaa729785392f2826c99a08751cc749c2dc2aa6685ba3ea9a629683b81fc9b2ac334b70c72922626c46e4d0aaa342909560a7364f34e43340ab365554e533038ab390e25581292093302cb8438438b995f75c37032cab16ecbaaadc859c87685390c90ab33e66a621432ec2be50c8712e5584b4c72dd2153c10e31a56cab1e690a7e2be16d24c4689b334658584cd1961922dd711555f5730a79275f426d71016e1c8ba33549206d08668c90aa9535c41aa5db2ab9866a06cb8a98b5a9ebca6224e19a242242aa9495b493b422dab8a5a10e0b316a668cb36417457cb396b07266a92196818a785a85799a34465b32262d889982dcaf95563499b922ce57da12d2a482a6eb86e3322ead0aaace865a06bea729782dc99031c65b72b0b4619a34e4395f0dc3343343f095936179684b8aaab6831c8549d2d51c53c4a89d12216e0b75c46309321dd70b70d9031d972ac5d8b753c1b243ac24ddbd0742d2af81031cd5f4bc8716101c95657c9b0890c25b841a4e6681562bcc95a4e92144cc9c843857d33272ba8156afa664dd8333419927ece90357c5ba5e049996549d2aaa8229e2ac242a9818d672dca390e085184174a90bb156a199601dcb52844c90e6a8d14a545
private lemma k_H1_35 : ClosedState 0 238 (0x20013000c000008000000000000000000000, 0x1e0c8070000000400000000000000000000) := k 9 15 0xa6858858865a8a22afa01aca92151d29a6488e97318320c14d334648b559c670934dd6b09b0378f60da3449333419a46996065a064cc6f0b10a912a26c26d0327e668bb24cab07300fd4557c8d1750555540ce558438aa10e42a8a137515052a413a13aa891a49c59085344c9028a4746f2cc659a24ca5e0f21263691d0931a65d83b808a364309523795625e4fc2a4418504a95dc870d9a7e4b926668514a6a5e24e4cd0509789e0a9116a890ea0825e46897952a2a42649e605856b34d3f23e05090a13227e5491229a4bc915ac4b17d0a13241521d92643857cb31a60d31c42cc490532ac370ae29a1cc10557cb5892378ee9b84287b0850f6988cd0a911a6481129f8b5a6e5485a81322d8da4d8e64994e12126266895afa0d60aa1c4bb8a7b1e08915a548b51144c8760a6559264b99e08714d126235212144c49d141142274499521633cc8b01e49b1dc29e58c8b0a7a664d9e61e611a248548958921521d8c21ac8308901a43b2243c92a22c933340c78ee249362642be0f6c183ba662483b20c12aa285a857076a791f03b1569785aad6499a23360418d21f4931761d89d03b91a1064a8990770ec24c9d3cc04a84b2ec770f624ad62c24c404921d450989451dc68a9a5055b00923ba663d812c771065da9e04192aa6a56af81521a4951242742b8b39051242da8a23a5aa4e07703b87a4aa9a5053734c0548ee4a876053c492a44c8ee45822d4f26c1dc3d81dd4d2824dc0ee4746b4ad5f04c8951dc1ec3b53cd304f025e2f912bd88b0ec9333cb7
private lemma k_H1_36 : ClosedState 0 238 (0x20013000c040000002000000000000000000, 0x1e0c8070000008400000000000000000000) := k 9 18 0xad075c374142dd554bc1d40b50eaed96b4bca0aaa23e0eaa3aba9c841415a82a9a9f812ea694b414234272ce9032e63b8398ab26d554bd210aa826d4909b52cb54bc04209776c3b01d4876e4b88aa5aa8e9683255506caaa998a88a5aaa97831858a7e16e99a9a2ce2e63cd050b115a02ac6796ad0ae63655505bae6aeaa60c384e5a8588ad415470274b72543da9a9c84e4a490e0659525a8b1090ada15a16e2a856876a8aee1cd2f03cc6790e5a93351c1434ccb71a6a6a5a0cb2ac18c8292d09b11f4149699e32cad1372dd4153c26e678be8468a954c25424233952649561772dab9961022505235490a692a2a406e6795b5cc54d492caa784bd2d2ca9b82544ea5aa396e0a716e2a52f0b71e6a38bd82ea678b753d5304d8a95f42dda14bd3909693953c1565489696e97a425a856d4101b8820ab0dc515340ce55881009e6884d584a4af62aab68be978136798dea3966a28d681f404f2149b13a4a96e0aa5882dc9b2ba56cb295aa791f16b0ba92d2b416cb753c192548ad4fc2aa4b4a947d4114b099b66aa94505ad5515d27eb2b221710b5174a6a8a02eb666984baf6aaa420b297361c8767d4f0aa95210e5ba3ea9803b33cb316e2e853d970319361dd6b5f416e5a84890a1521522dcb5067aa24aafa1363aaaa0d92ea5549b5352f4c416e33d2d0b385954328ebc9492d416eb396b4842c454c16a679535dc8712e1752d49096e988969734cd4f0ba94e0b0a8a4cd210c90c953ca3b12548568b317d2ac1522b50332479aa2087266b395505dcb0a8a28a99b2e29ec4ae60bdae653a925ba5e179147604c6af652c02b8b6c0af616e112204b50b72cd455945942cd6b14359d2d4dd1d
private lemma k_H1_37 : ClosedState 0 238 (0x20013000c040080000000000000000000000, 0x1e0c8070000008402000000000000000000) := k 9 15 0x95534274894e4a0821cb5009c792d49b0b5254272828952747711d0ad12aa08a08bd85aa8a5551d4dc12aa28a8829d675151d4ac06312e6798e28a4a812a3ca3a5aa6225e4cc5443ccc09454dc634a2a5e0958d6c694549d1d01c8514610d6408c92544ea621751854152485059c9551408125c449d7366bb80ee308a725444ad68e80f4c726609521418ecb8d2b182384a8a969428244826e4292a2d43f65c112ceaa2a285146505516d6d51c06316cb504cca6b2e6255526e8e8b981ed672d612a4dd97225454bc26c45812e0eb2e13a2b48506116d4d04da9a0678f64a85592e0b5a5631c63051d6318c7b26dd90e42a64bc430039e61122a54508931d4706518e12a0790849b4742554933c8753c10a22c9513a14e1494ad4725e5a8b591d011241b4e43a8e63a4e968b185a9e61411ac37a661632244b85a89091225da502a52d282448a762c13154c9796a1126390e418a38a98c63cc8b0458956fc25425e989216940503b91a25c392cd1f
private lemma k_H1_38 : ClosedState 0 238 (0x20013000c040000000000000000000000000, 0x1e0c8070000088402000000000000000000) := k 9 17 0x47cad01069795a4394e02d94e32cb50818f614e1551d4828de598cb4bc2240a6969361392428f92d2ccf32c41924481084b4d920418c6c80f48f08751c9093140c7b018ca710e6c80ba3288f29c8b090a8a4149b324a90468451210773650517c10a408409b206f364a90852349b01249b51c950958ba5396612108b2a51f0488ea8192d2c42cc0ea63818e3a89892d205652140f21bc3aa9a6c93656811d16c57d031473647b2a412d2a48f0890ea21ca734cb533c2b4364429362740724880c64890a5682149b2d458b1a11f3cc81a7e13a25427e9389b2b45881c454922638548ae945194196a291d41414c5692abe89083a88550423ea092f4b423e49cb1a824850529ac78de12f4b415a4d8a969c127266a0aba1521524d88b13a9684c54f26690ae60b12a44c55f15b49c2a51f1bc114af8a795f26c1627995f49d8d0b514d5444bc79b4e0ca2540caae9454c45352120a24e196308b1475730a9093aca3288ea0a15a4a8de0afa061f8274489662d4d9196c6afa2662665255329a24e2cc65849d5f31d410b513f07123e4382992ea7a420aeaa6535654c58f0ad04795a2b65989f96293826c9113a6382b45a9e62920e4b34dd6b2040631442623a8e24583191e0e6006533c4718c11c438d62487131c40c812149b05f5454bc10a4da9a021c8526c93a8a08526d4d5041ac53a3a08526d2125406353545015d1240126d4d06c936a2a8209b3650527408b58422c65071255452aa0b0a824854520a6c838a3e548b1324ab
private lemma k_H1_39 : ClosedState 0 238 (0x60013000c000000000000000000000000000, 0x1e0c8070040008400000000000000000000) := k 9 18 0x1325a824e3b9622d4f302dc790794852d0b32a40771e454a5a5899e0ab0b71e42dc854b41ec26e259565485b96a6384bc98a06165126a8863808f13c748c64483392a558bb01946341424e415652924a88d2dd4521440d21324254149254b118e3685b8ab12d2c4b53440da26cb116e02d9363ccb105492a1064c96e050d7728e9693153c932d412609353c97aee54826c7905a5214b412a968765496e04911e29612a1263c8761290848f17414f4b43b11e1c95209795a4991204952c979325a816aa782d84d51d2d2c4cf0a383c85b8ab2154f26296826c5d0b715408f53c632ca428132a3a5a8195207b33c2656701125baa640d4f484b531c2869684b46d2b44b4988969432be3f8d32d4cb08d17624e5e4ab0c7042a5649d4515125e49d692a40aa95629d0307f32d2f484c921c33c2accb02549334c6590212631c24c9799e3c84b4b705d03b2cc4b4b733c1d2678b703288a4c85fc7b0ab1041880c6178392244785988210e10aca428132a3a5a8198e035abe204ab32ca90b51522922a42d2548b54b416e4995f0b74dd2134c0698761954716e9699e58811c8906b0211691c4952ac162818224ab32d2112b0d629e388a2853a564c50308b32ca932424c6594504a8f212f554b54b4d11f42a66786784bccf1dc33c6996a2c54f02d55533c1a6598b14ac0b14854f4c5030a39262a2534156548a89a22be58aaa978af831d5129aa7a626582cc55aa232a0cf4bc5554b51438a42ad25a8b152491
private lemma k_H1_40 : ClosedState 0 238 (0x20013000c000000000000000000000000000, 0x41e0c8070040008400000000000000000000) := k 9 17 0x5754b06786854f27e4996a2e60a913a74a9e0a965474a7ea285d8a79a60a793f34c3f8ee678a787f2ad5554c033c7765d511fc0fa1023b99e2be0beb99965484e8a88fe0b996a2eccf19654a8a9784dd7d1370c706a8aa1bd7d31eaf8a995f26ea18fe13a57c588b334d4d0550cf192ba82ec6486496eba92a16e33d210429921972f2a792b0c0942a599e0558b14aca73cc162509492dd5f26e06d6cc162324935544854514b121296a28428d955429650abaaf86480ba9694933c33c2d4c898721c933a41925b8ab15f33d2153d530c719e53c28a638cf57c2cc9682ec5ba9e0a73655f5d49504b54f27e67a96a085bccf03299e29e64aea3541371dc5d8b733c0be93a558b725440ca93240a990a49b2e2f2545493554505899e0ba07d54c8192a2c4c91972926aaaa978498e906389d3a497a8a949361493546482d4688bb4bd3909d02f00d2224c918ca592ab290a0bb4bcd95043a529055842a9e5440a092a79a9e52d6b14158c0ba5aada688c705893269a5a0b7156949415740b3254224c90f32a5450c918e50859859956053af61569f992265452726ca0a1620b396e698c74a43a541097a72009918d75255652144bcd95041831e65dcb734c1432848331d2951410a6a812a429aa364bb0950bb1566c8a132451c51ca090663a0a0b51292825b9a608f8569d24ca8e63a5a4384e5470d516a0b34bd390d95054504c9b20993442acbb04295663a8217609931cd94e50524527
private lemma k_H1_41 : ClosedState 0 238 (0x2040033000c000000000000000000000000000, 0x21e0c8070000000000000000000000000000) := k 7 9 0x3593b19e1a619e34d430cd164b505299219a5a866966398598cd0871a2334b526a14e28c334b30d119a5aa8a408598b10b51623e8548b52bc2ea4b4b53442944ed670294ad15eb38ce29ccd0909670710a1aa221a5e4ec87324ab
private lemma k_H1_42 : ClosedState 0 238 (0x40033000c000000000000000000000000000, 0x2021e0c8070000000000000000000000000000) := k 9 17 0x4999e39cad0678ab5d419e568ab5454f16316554547023c9333c6580ceaf9965582be4f8f214a6689105295328e3184fad6548a7067067294ab31c2ae52c9099a58a7a0c701b56123c6390eab94b02b47916161cb9aea52c584585970a90b14f409f2b4c765d75296af833cb118e02590e678e765c54da155d21054855b2eaf8194584b518e548ab53d454d433c28cc70cf156024d7554c555456842aa67b2e19eb7a424c42ad5153c2d42d56f09f06790628c8719a6388151d2d026d2d2d450cb10479162ac2fe55c912cc2c41ec3e8912a4b515e67857c7b14524c15a3880f65a8b323ca933c53cab15728e292af96266822c568ab15e9082ad510951212b458a86668b082429aac21515854520453cab2a4c90a91a22960a38731e56133c4c96a19e24c2d4484b4ac2409622bcd34ec156294b509696a588aa94d0a70a915aa58f21525180c64195212103a84f26d751e4b557c27c1843d8a3294e70b39ce1514855f2acc70a38338af51413632840a9613651aa25480ad31c9f0672ad5f1ce126aba4264815a2bcc91612c49315f2accd0b114518eaf8046ace908ceaf95665a662ea0b8a869696a0334631e4a7196031926668cf1965685884b8a733c25ccb2d406103bb3242992173224cd2bc1226785299a5aa8a398324a70909920b32a5550cd2d5611351660e219a59aa2a290209b0a9324484ad5d41222cc970224873246586695a218334689660a921cc919d510b503d952335510668e203da7a0e95226d450649129095e16a29e17950ca8a8a62ccb0a296f50ca899a33d2d2ad2f0cd1220cd122558fe12618ea38638a795133433c49a9698853cab4bc2a2a9a6654854855ccf18e5a832c63aa696a6a055a5e4d5512351f
private lemma k_H1_43 : ClosedState 0 238 (0x940013000c000000000000000000000000000, 0x21e2c8070000000000000000000000000000) := k 7 12 0xa314a1ae33428cc72dc4dc52857c79a6626e544668a55ac1925d854545205732dc102b0a5e3b8558558a51625b84f8b702a47d136b99566481e64d956668166af93e2dcd32bc2ac1562b48916251821ca305b50ca7266014a2ba9657ac230ea2828647992a899a16a2c2589a69d84385505b8ba2155101faea0598c2ba8aa22ca50a18aa087585512d431c3f810231d8318c12a2a54518e4386394a5d823c61176578b7324e7
private lemma k_H1_44 : ClosedState 0 238 (0x2140013000c000000000000000000000000000, 0x821e2c8070000000000000000000000000000) := k 7 12 0xaf146798458f61120c0a5aa28ca1854b4812dc5443481c4610bd8c27495e2864dd2d2ac2d4b10850b71531463ba5e051487156c39165453b0a7045a8a5d8106329365b9ce08d1cc1125b9565799202148d16e9b8ae1e61761526483cd2d2dd452523284d89115e5599e04092a5b829e5b89f514a901dd53254b10a8a5a0cf55c5453b1dc15caf2d4d3
private lemma k_H1_45 : ClosedState 0 238 (0x8140013000c000000000000000000000000000, 0x2821e2c8070000000000000000000000000000) := k 8 15 0x2b8871e4106a7922043aa639821d4326e9693b2b415e558652a41dc4d52d2765885b821454ae64983c9514ec156448a90af957254468b16c4154338524383f82ad872a47d055855b0e3385541fa6e3c94a0235735147304dae65595e6480a7a5a329521e44094a0954b454824c439363c9620a29611842ac85224408328ab102548518948811e4b12dc26c5580caab96e2aca31512a4276558732bcc935c2d46482ac1565a8b75157324c0812dc1025b91a188b5a76a884cd5105ba8a54d4f05ba8a0204b716acaaaaa9a86143554b4a6e96826c11a26c891d2a28e62acaf3341cc1563e82aca935c0fa5a8cd192188398184599522d481155511352a216a2da624a90a28512ad5153c15229613cb5176a283425447361d5350d2d04694a33c29e46a521ae0a958457d55224ab2bccb
private lemma k_H1_46 : ClosedState 0 238 (0x140013000c000000000000000000000000000, 0xa821e2c8070000000000000000000000000000) := k 9 14 0x79853ad6177544a5869aa6b08b098105390ab7a861562daa9a6212d54c948678b795150c24d4d25c334678a88a8b0e52c870679361d224cd31dd770c90ce19e3352d15eb382c45799a14318c54493324d753c15e2d41a6458678c91e452aa63981e56128a4084d416a2b55321c6699e1261266594a162043116a88af2a4c923d5700a794a219525582946795218cb532c14654992738528548ba94a638c90af05a54d5bd2d0b50a9143294c71927383b82dd4d4b5530d70d30c8a6aa8ac25353b53c09111eba8ce18e0552a4429ae4f835c9f067054ac25bd733025588f2bc2042d4112ba94a1f4c7019ca55d4cb39c0cb192578d35853b57c0ee1b56126203e8549aea882341dc932c41dcb734d612042949d83253b1ec7391e03a905294649ce63aae99815f14d615ec2aa2ee14d615ed4529619a324414b708b18b2445799e0b322c08b33467b065ac930ee79aae1432a45849ea6a0498b7b5645ac215f2a49ead264846852ca7b1254845a8666859833d352c404d86210ac25a9a69d83cda5079ad630a5c55729ea28136a1b2a2942d6cb812e2eae24d8668c705adbb26d432259d0a93a55514f0638cf65cb716b0b5953675b314f624d35a52d0598b52a41f44b44594a0aa8ba9696a6384583988f2bcc939d37
private lemma k_H1_47 : ClosedState 0 238 (0x840013000c010000000000000000000000000, 0x121e2c8070000000000000000000000000000) := k 8 14 0xd21957508f05505d1e43e98e2ad5113b0b28958bac18860b739d4701949b12a738af2ec2a29d8af29c3fa8a2ca0ce3f8b08c704790e2bcbb54407d0f65594a1594140862bd5113b22cab16e4482a54311e0952dc2f60724a832952b99ce10261d4926c2241cc9b29427a8295e5d80a32ac73ad6a19331fd452145d42ac1474acbdad6b284bca55d56904cc7f1144bd8d2eaac8c5816eb29022ad6101e47f2b44498ea88255650af13b15e5485791a3081dcb715e448558771fd450528c214a2c5692a22a21564bc5b94620d45524cd
private lemma k_H1_48 : ClosedState 0 238 (0x840013000c000000000000000000000000000, 0x121e2c8070010000000000000000000000000) := k 9 17 0x57a8a4f829446a8a598a3815a3c91eac827c05b0ee4f90e40823c450c239cab5855101dc89061122077194a50d575514b50b10ad0ab302ba96a1e52d0458558bb5449101dd7522c0896648b21407b614a314716e3ca5a5285587494326e29647c6654321c102b28c09691e4a54b4ad039d7f13358c790e707f1e53d1b307909f0c47f0312ad510b09ce09b0771f56b266a8a8a29613726ab194b47c1463a5992cea1839cbb1471fd4f4b4a913709b50c2d814a3f9ce04cce71fd5f5647904d5592ceb1852d492cea190e5a98e01843a9662bd3b1ec05698e31a8e4bc8713712d2d42441843f9025984495e7983cd690890a334474a8a12a224748ac83f0a33cd3715c3ccb48146ab94f6355925a2a214aa4ac210a08b6fc7f266a290214918c28a528a941409b18c51a8e50c8731cb708d0a511a308468fe27a544750490b721407e2c231c855442d456a5a3585a80ec8511e11a2188b62c2b45a90e3f81669590a3a9021891244ec228e22a235816638a5a3f9522760ce0cea490a133544a4a3e4895625a03a8a55a4f32b41345795615e07723d7503baea6353d0102ca96ac6a92b096266828e1367987b1843a96a03bab20ae10e298ea5a85484296a0852d4f32ec9f01947d08d2bca9021c81564b5051428c812546b03c8ca5399a5b86685e5650b55a466a6e25a9496269811e4487929408f4f4a4ac22acb1022440a8a428329290328cc9675948515ea281995148519455aa229e4dd2d2a42d6408790571021e4a50810f246812d5147719455952668948a919a5896e0204652525b804eb3ad629e2bd2f2aca90a92c4bb0a395212d5acab31cd7
private lemma k_H1_49 : ClosedState 0 238 (0x6040013000c000000000000000000000000000, 0x921e2c8070000000000000000000000000000) := k 7 12 0x4294a2b45883cd5728e28a1c10ec51d735a4102b2a625c5972dc0c8aa64082fe8f9025596ea881844dccd0f25b89b00daa2ace7389aa6e47d8114b5240b29025b92a2d426479544d10b1051c872c42d251d912dc8105aa8e1664c82a402d0724a88533575194b751427c29a3a4cd2dd3734c2a65b85b85a8fa26c0a7aeaa98f32dc21cbb5146513704ab02545352accf
private lemma k_H1_50 : ClosedState 0 238 (0x40c0013000c000000000000000000000000000, 0x2921e2c8070000000000000000000000000000) := k 8 14 0xa5839d4b31c0faa394b33c4bc558529652aa66817673ac65acc7094ac65cccf6242a418558d373341522ae66ac6638554b50c89550b5a9ab493720416553ca68ca5599a25219a21d532e667822c22c7f112668a99d263b2e25212958ca993129263ada5b8554a90852d426614b6d498aca5682acb72d4594aa952668262262da96a296b2aa62ac8715ea88d38c28c2ac617f2c4254a505a8678c767cc9aea3cc8760412f33c9510ea8aa60c08f2688c74dd35
private lemma k_H1_51 : ClosedState 0 238 (0x4040013000c000000000000000000000000000, 0x29a1e2c8070000000000000000000000000000) := k 9 16 0x16694a8e55c2a615a2c4d155c27c94a8ea18558548a99a6b48594b696a5a5292a2a7854834d5353ca3a6215151cab81796656f1692ce5cd7f08f5d41622558f5354707398eabaaa031c990a6bfaaa53431ca9aae988bf8c898529a5156f2ce2ce1432ea5cd47276aa8a2a6a0b7334c7a9abc82c6a986b8d32dd554c4162198102589261623cc9f65c0cc03734da71aecb96eb4866aa2a7a6605a4812accd18e18e10266ac608104b3cc4cdad0a992a7499acb82a67499a2c607f39d4b09315613ccd0e904da764999e18e171335632dd892a41520da2d49b0cf2bcb10a906d2c45a8af52c1024a8534811651c4b11526680fa548cd6642dc58a9e749a60b133c0e6c099a14b664a9831d83296dd9361792c4a68369326881575e4da99a26d650b299aa695aa1831d630b5a9614b5aca1aceb2828e52c1f2654505789b58ca78072cf9521b5652aabc863855d832ce5a85a8daa4a6a9b8a48b8a6e0810f2569752d40a32d431e43976a18da0e61622a4210a9514c6818c9a9472d458812553026d532e6c98265b8fa0ab5cc9d95e13554c0a8a86524b5514650329262a65ba524399e28609309aaa8a4a9ec58534b714916a5582ea5aa8639aa62d2554214204524b719e4a8a95442242e244ace1551024296aa1a8a2aa2d25acb72869b99a15e0f21430a34dc6506b2a6559520792545499a2525896e0388da588224a98e229e329525d9ae16a0a50a5334810892aca926a1452d24a4a91455454f0b50b54d549052853ca914a5585256729613cb55142a25258754d4332d2f
private lemma k_H1_52 : ClosedState 0 238 (0x40013000c000000000000000000000000000, 0x4921e2c8070000000000000000000000000000) := k 9 15 0x18e0baafa04f1d58b2ac2ad533441430e27485d32c0a332cab06105f57f554958fa294b30498ee5d9a2a286382ac469961966383989b13b04322419ca52ac1ce4996e0ab0e226c8914a57992a290a069b0a4282945b8c75e50517529e18eaba7a1ae31c47c51c6715ebd84088f34d5508526a20aa984c83c8a3946b091e17603d14c4c88d32c35c24c4ad7b2dcc92ac1f44d827c4c92226d7531d51028ea88af24cb70e703e9ce2c29d8ca1732bc57d3b2ac1435e4b0aa2409920bb1941ce51ca51ae33819cab1920c91845d94a2f248ac608d3245d8558bb2441921e8faa880864b95625e58423d3d57ca795e65824cb7166698af8a795609758c08f5d4a51611f461021477294bb39cc7514a90a51621ce5a42ad75018a5e2c4911511f4a90278b10d6488fe28a5d4544791621322c49108105baaa5656909f16ea28fa0ca276479366985584780e41080f59d644810ea3e89b58403555426d612a6478a18e707f0d456956ba82242445286abaa8a68813e264e705b94a27d591e4c72d431c1fc4788f98e2a80f6ab96e3cc4ec43010a47cc707723eba98d55cb7155630b50a79522b4c9055d6128a4085198e5b81264b8e21644ac810b72a41ccc9049a9e07562c1ad7d47caf86255aa20a526e3982dc4f04182f07468ace1512e6afa5655847cf323caf009bb3aaa94d5a4812c426e328564534acad254557204b734ccd
private lemma k_H1_53 : ClosedState 0 238 (0x80013000c040000000000000000000000000, 0x61e0c8070000000000000000000000000000) := k 9 16 0x1470a69560e267aa2009d53cf3534a9b2e5b80af414c924c5d4ab14d2a65baa299818e488952ac324ae95a28e13b5b44ed550ad04b892c69512eab2a0a574a94fc2d6558f30ab064956568b10a88810f256855922ac82dc4eaeaa3a0a938112a895e105056a0a554ab0a32bd511c40a55d45784995a828baaaa5489b88d0a92a2aa846a9a81855454d972dc0912ae82aa2ac93b4cc10a5b879828d655ac2ce4fc015d4ab0458b598e5b8ac8488ad5446642a251b164dd6b042b16ba95682a4ea084682bd37266ac81124cc9895aac815693ad69d96a2964ec24cca98502045488d6b4ab4bc0a94c57d54d51057a6e4cc15abf96b08d4fc4ec0932044895a18a62b68a88a9a6e15e99afaac8a98b5a764cd5d41465c26297959675550ab0bba762a64bc2ac2bd3f25e82ada468545332dd4d4842ac2aca895a068a82559515d413b2ac2aca913b2c5651940799569383e8792dd592765a85ec12a55ae6a7826e678559e65bab2019d732d6be9372ad2f276aa82ca3a9562341542ac9b92a5ba9a9c826eb482aab49214fd4f026e1fb3e645654c55325e067cb1b024c5471892ca9f94b54c204295893729780dca55056d0a3ae608b08b67c2d25748164d5353c4dc1162744498e2ae3faa615328e31a9ab1855427479162a68baa8251c24c15d54c8120c084ab53c62c194c88e90c714d4cd812d2a9820d5326ea3ac6cb85585554954c58c1022759f2c6a9a8e0a9295415b4b7013aa99413cc25425c4e89558d4d2dc13358c26eb2a62a98a7a82534ab08509314e5a8a992a2a4cf544041b064396e16b2dc0a35ad8b2ad4149d2d
private lemma k_H1_54 : ClosedState 0 238 (0x80013000c000008000000000000000000000, 0x61e0c8070040000000000000000000000000) := k 8 19 0x5485548448455a061e6999920e62ac9499e32c15a4c4818bb1a2be89a941135016ec196b254cf0cf32c59cbb5545ad894e42e69a9314cc2a4324b762c5ad6f2ac054a724b4f30234493cd6333c4d4d14a43cc8f53c2ac26a9c93f4a42ac909333242d60a7aba94a6a5352109a85745aa6ab3a529c99e1355441394a535154d14ec0535f4f3026eaca428283cc0a7b12798a655afa9a9920a30589463882d46488e9d95601d9465a83b86b5acb734527
private lemma k_H1_55 : ClosedState 0 238 (0x80013000c000000000000000000000000000, 0x61e0c8070040008000000000000000000000) := k 9 16 0x13a799aa5d8b328c1d4176519aa9c92102744a9e66a8b50b50519669b9a20508a895b0c4a30a104709e519ce5598e9a86a84fca885083aa6aba82c69f94f4d4a0ad65598e13736454541345050ad02b44b31d052aa1760205592b4ab31c2b4cb1fc24267819ebd8beaa2a7aaa574a902c55333c63824c5ac630c719e5486393aae8678bb18e32d5102acad564d94fc54c3225555302b95a9b99e0a995a2a4810f60508631cd731a72a6a795663a429a82acd516a0ac93563c14282858d3f29e9a9415acab31d274c42b44e4818fe156162678c717f2ea18f39c16a41aa635455051aa238a7e056906678568b531d214d40b1204cf0391026395219204d27405d28da72a25a8c4836ae603c946d396a2dd3935415a51828d732c67398e0a318eb69214a42820b55fc9ca52688c90b50a70a75ccbb16e6a858cb71aa1462fa28d8f13960ce731d5d0638e939c51cad93b17503e87a0ae298a75fc5dae60b75fd9328c14f5f535252b1898862cab1aab993b3cd0505fc2cec1ac652d29344112418a314b1464c8146bf9027398e96a4e4381f49690531c11e638cb0c707d10218e325971dc604c48b753d5520a54810e6caae1b29f8ba854c0d4e716e638c915c41a429a831d2114136403f28cd52fa064afab695936415616a79851a8e6a8264b728e39cc74e42d6638c94853502dca3166948ab17615639c0852242dc5690e39ca351cc74b527065952098a42648d141454c34418127ed396a6aa72485354eca5
private lemma k_H1_56 : ClosedState 0 238 (0x2000013000c000000000000000000000000000, 0xe1e0c8070000000000000000000000000000) := k 8 15 0x15f19a1612a6545370a51432a2648cf2ad3b2520529ce15e979535cc2d64488d09b10e9381a5610ab214a514b16f0aa528234730b72acaf4bc2a24d8650ac8825583995e9d853c2aa860554bc9b54cc90a315e10e15e7994a29e5bc21551095152648979272cc2a43e89b030a5e565832bcab07715e5b99a0b517697859897a624d825e1b96b54412f2a4c94fccd0544cda065595e6789d84f8b304692915caf176678669532525b9a6a282c4cf06456b2b219233d2f0c92a6afa624d86486784d992558514cf4a4af0489612ac17d29e4ed952ac95064956156598b7514cd53426c544cd13734c4dc28a5a54f26e668a554c4fc16e4a8ad3342acaf5352d
private lemma k_H1_57 : ClosedState 0 238 (0x33000c000000000000000000000000000, 0x20e1e0c8070000000000000000000000000000) := k 8 16 0x2bc2c45793e09b32455aa639c0c7295392620cb90e668d71ce18e29e668d74f49c825aca94553d3154c0ac99a558ad53c2c4e753424c6780a90d59505cd5d2f6a99452444da6235d4f1c11160b12a4d757d3550c08f4f4a294a0ce0cea795606b8c0abe55d614d42bd45324162a784785588f57c545573341ce0824a8739125595e678161334b515e678b081225a8cd54c732c4d34ec4c42be9a93e26255828ab0abe0af1aeafa6a057ac257d3528a9d80f66b8a54d4aaaa66484d8538ac956a98528c90a294a324ab15128649a766682761f96a03b96a2cd3b1ec136244a115909b4ecb527cd34dc0971661562cd2d514a5059c972acaf0c3855aea988a294a036a8a398ab2bcc903caa65140b553c14d2c2a79ce449565799e0892341042bb9e2be53c2a42bccf65d51032cab5441cc104ab2bd55081152065a8626c810438c224ca92ac50ccf16d2c52d0558af5554d3352f
private lemma k_H1_58 : ClosedState 0 238 (0x400800013000c000000000000000000000000000, 0x20e1e2c8070000000000000000000000000000) := k 6 13 0x4f812cab0ad11605b08e478ab2bca5334156654a503995e2ad4532414a35c1063487515a648b75840a9043b52568d22945983646b8d25dac2478648b34dc57c1b2af93e1425b809255ae67398e9a8276579a631d29
private lemma k_H1_59 : ClosedState 0 238 (0x800013000c000000000000000000000000000, 0x4020e1e2c8070000000000000000000000000000) := k 9 16 0xa884f808e4284b2accd2d41390e753da731c31c6682c4cd18e5aa6eac82a8c710a9482fab98af8af2a26c9762962a252d310bb16e2c2548a16e4d09921b21b24084284a96a2cc5795666861430ac09362ae1e6ce912b58ba8b99121ce0c1b3a68ccb9066c936a184285580fcaf16e6491a16e31c648639b215e55ccd29400e842cab062be4096ab082d4a1007773473102b9abe4f82256b0832e6af956adab200990a5a8af029c9f8ce5a82a49c9b25794a1b229c28c2e6ad8e657860c22454ac2219566489b81516669a761432dc27cd318e94a8a057284306418a89e64bca90831421422a4b70b715697820427e5446b10eaf97d584087294af0a954545364bb0a78550791522c48703e86d2a4d70c8a7653ca891e0a916224956b082ed3129e0184732bc5b8922a2306418bd95b61cb995215e2a42bc5486a52ac23a54502b82ad832bca34dcc90d909b142af815b1cd730732666cabe4f827226ecc8f25096e0558e62cd7309f94ab0899a9e4dce731c09b1ecb503c94201023b8fab0a7616126e9d8ea29cb5050abe5d93e0815cc2a4d715e5b9a69a8092439521572944dc2862b8c21e4a135c28428626ca14bc50c09aa7e408ab584a515b2a4d90a934cbb0a884c5514bd8b022cb695a2bd3b1831b2044aba4d4434ecab01dc5b53b21cad0792c4815842ba2bae28acb3a4285cca10f355d75042abe0c695e35c85564184328af15652ac2a282dca30b70b73cd592be0a9514aea769b9921a65983b8af14527e4c49b9e61020a32b45284096e798ab5642c2408368579b255a5e1522b423c4dd8509b95ea294a079aba5b5612c418c11ab089fb4e23858834ab650d392ad3b3342d65b89893707f294e70285772dc53c9b85d89c9665289b95273a6a145053d395d4792841735d4bf9424f8598439521664cca539d5f053d812852931d05
private lemma k_H1_60 : ClosedState 0 238 (0x8000013000c000200000000000000000000000, 0x28e1e2c8070000000000000000000000000000) := k 8 13 0x2c26c8cf2ac1b424c7991a0cf192559522854500f8328814b45784095f04daeaa7829e0d465156baa8602ad952e29f8af5cd613641ce338428d91cc55992a294a07728653cb70810af06510a2448914209353c952aca901535d57329e585451941c42dc590832a40e2968c655807753c8555406332c874fc81294294295770204792941dc55922b682a636a6aac9626b8aa935056d6d4d4aaa7e15a325510d7065cada6ab68b9aaa9f82d53529aa890216f57ca889f88614a338488a50d91ae508c91cc19613635c430ce9f902a2804f14c1949514eb9bae2e6bb8e72ad31
private lemma k_H1_61 : ClosedState 0 238 (0x8000013000c000000000000000000000000000, 0x28e1e2c8070000200000000000000000000000) := k 9 18 0x554b30b315ab09020572cd3704d98719c19427ea292d2244880c2b0a8a4b4a312d2ccb51052b41ccaf29412e29857d3726c50c4e42553f2a26c80c29d926020463166c38ce10a9f9b2a292d2d40fe1c434a5a1028295a0c21643483a825a1c8e260c95364266308439265495e55840855d5529a4980da4d956578a78a92869696220a4b41a425c891524dc6500bc8d16a29a2aaae26e18320d452da9690208d24c1fc690439261fca912d204ab0558815cc152c99331375dcb685cca9142a2a5a077142428a9895544224409371955735cb709f9ae09699a35c93166a9866835c93166a98e607935d2902b95e5b41026c8a74d4548578b31bc073102c3828c1da6aab8ae43841453ca1a8a328588b51cc9329403c946295612041622cca515e9493e0b7a7e2cc5f29e27614f1c40c42b5b73643f99a0e657ace044962295430a50b0a7ea19511c44c45284fc4315ea2899a6a0ca969526b81314fc9118c2447f29c1c42865453f07c872ac1023b94f0558aa966a283b94f4c4a539ccb0a79562fa9b8a193707313e112409361fd611752a22a254d6d4c41564d8364ab1521265b9ae0295612acd9051902ab99a0429522dcab2bd55026c1e4b116eb0902021c8527c4a9362dcab53415629e1572056d2a424c5595e6b826c9515a15ead8be85baa6cba629a82143f93613f35c6681a828c4f86ab08851942f6338432aca90d719a5b82884158328c0a65489b2ac26c1b44f91a3995ea29920ab3241941e4b10772cce70411922c53b0555530e72765984ec770399371561f85d39cb10a9a9e65a624884689884b8620970c4234552140912048324d5114514d26253d7b0b7b56a184a88d0558e625c52c430931558b0a6b726ad5f54428a49821ca932456a7e6c93b0b70b30ae208b6853495514834b4cd0570948ae09b4dc2d5b31ccb305ed451ccf32bccf
private lemma k_H1_62 : ClosedState 0 238 (0x20000013000c000000000000000000000000000, 0xa8e1e2c8070000000000000000000000000000) := k 9 15 0x14d06992629a5baa612612615cb70f3023c315f50529aa8832d554fd590f31560ce0cb4a49b93e19234c156648d35dcb704687208d23cc939d4f2bc156648b70ab0775d4a19610448c61764d83249b1a6578cb55424426c52ac29a95d57c56caa95d54c4f479809b4d5436042c2c095e0a731c26c31cb9872194ab0558a9324f33655f0f31532dd571532529baee076082339510af26e3021e44d4a6ac2658c727c0465ccaf135252bb96e1994b426c25ad3a6a34c930baa5a5baa6a79ae0c71d416eaf8489ce5a82bd991ce09c94f2d55f5d479aaa1575d4be8489812b218ebe80e627e4e4332944d98ebaabe8285b83263385b8cd0cabe9560a101d49f284915d4c757caba9a12d15f0bb19219a9a4a85c54f2be2fe9faaa2aa535050daaba05ba9ebfaaa5aaa698823caf0644694cab029fac29a854826a9faee4d8af5442bc5485593f0ca9915849694a08d11eb095e9a82a4d715ea899615e1922ee55aa26685a89a93905a9261ec812c45849f34d3b
private lemma k_H1_63 : ClosedState 0 238 (0x80000013000c000000000000000000000000000, 0x2a8e1e2c8070000000000000000000000000000) := k 9 16 0xaf8519e60b357c57cf32941529d89d94a0d74ecf324c2aa5a8548574b48282cc19cce8e21a4d95642945155912d2a2c98a1b0e0732cc51ade9d95608926a6b85448526c3647f0a18a18b0b5645857c2b5453b0a70432ad5302946babeb0a6a5486684d8cd22c174792c426a9d81696ac8b4eca5055b0a6695a1354ec4d58309db064995e648a98af026a1753b24c334f32c40498ba9d9362765793e5a82bc2d458a764f966698414a91561522b4b30792c42842a4410790850ca23ca91566482f23022a8da9a9629d85981dca915a02e9a6a78545352b4b509b0ee13b1dc738ae58a62488aa94f0568da0b316269ad60a722cc94ec2d42d54515f555590599b28299a2f600be1ec911169a8aa092468ae08d6cc732cc11a0f2334b116a3984d43901d5592244b8962b9a65799e0e710408914a2b95728473abe13528c34d870c95bc5149a92956c0508c20f25a8ae9a9295ecaf2dc2a2a9850c9a89aa6235da11041351396658107b55d3104135c3645681ae9a84d5815153f26c2baac8aca8a45a862a65acb357cc7
private lemma k_H1_64 : ClosedState 0 238 (0x13000c000000000000000000000000000, 0xaa8e1e2c8070000000000000000000000000000) := k 9 15 0x338630e74d429e7383880d952ab826a4b55353c27a56cb308b54d5f2aec384d55f4fca50479221353169f95f2acd7052a8a07329468d3f28c5995e0610c64780a754c79abe458568f2c388289895b57d3f0458afa8655857c8f15f1614fd450a290aae84fd614d4a935c24c1053f02a4d70852ad6f08b0652a4a757c9b03b91a2a404fd9b17357c8d5849ea8a398ab2bcc906bae632a5cc136b6a0a2a216f5b48d53561079a0a9880f65395211e5785bcb491e1310af5856d41421c3da8a5284785856d414ae96214314eb7951046ab628653a8a16a10a9e931574ab57c2c408f116588ad294cb00aea8926c586545a90e3064baa60751624b8d75bcab09311e57a9e022d052c40fa7988f2bc8d007d452a64081ec4994a15e6491e54aae6685988113d2a4388af8ab16225a0408aaae96a16a325452a43899a04132426aa99621922a2738988c91621312cc8b0799922cd5161d5f0398f32c53f26c4d43cc4903245a9e6a28e62acaf33c27e4489e8469521cccf196026d355853f02ba4b48f14e54895334145224732bccf1310b0a6a14ea2abe09b4a54f27cb50950b510c41428c4b8b53344dac20b5012a624882558726d531cc2d435c678b5155292c4334578b109f0a2ac22d69e93133d5f2ccd3
private theorem closed_H1 : ClosedState 0 238 (0x13000c000000000000000000000000000, 0xc8070000000000000000000000000000) :=
  (br 133 (br 135 (br 67 k_H1_0 k_H1_1) (br 144 (br 67 k_H1_2 (br 72 k_H1_3 (br 77 k_H1_4 k_H1_5))) (br 147 (br 67 k_H1_6 (br 72 k_H1_7 (br 77 k_H1_8 k_H1_9))) (br 150 k_H1_10 k_H1_11)))) (br 134 (br 135 k_H1_12 (br 141 (br 147 k_H1_13 k_H1_14) (br 147 (br 115 k_H1_15 (br 151 k_H1_16 k_H1_17)) (br 153 k_H1_18 k_H1_19)))) (br 135 (br 107 k_H1_20 (br 102 (br 100 k_H1_21 (br 82 k_H1_22 k_H1_23)) (br 82 k_H1_24 (br 77 k_H1_25 k_H1_26)))) (br 136 (br 141 k_H1_27 (br 129 k_H1_28 (br 150 k_H1_29 (br 156 k_H1_30 k_H1_31)))) (br 141 (br 82 (br 130 k_H1_32 (br 142 k_H1_33 k_H1_34)) (br 87 k_H1_35 (br 102 (br 73 k_H1_36 (br 91 k_H1_37 k_H1_38)) (br 142 k_H1_39 k_H1_40)))) (br 142 (br 129 (br 149 k_H1_41 k_H1_42) (br 144 (br 147 k_H1_43 (br 149 k_H1_44 (br 151 k_H1_45 k_H1_46))) (br 147 (br 100 k_H1_47 k_H1_48) (br 150 (br 149 k_H1_49 (br 143 k_H1_50 k_H1_51)) k_H1_52)))) (br 143 (br 102 k_H1_53 (br 87 k_H1_54 k_H1_55)) (br 149 k_H1_56 (br 129 k_H1_57 (br 147 (br 158 k_H1_58 k_H1_59) (br 151 (br 93 k_H1_60 k_H1_61) (br 153 k_H1_62 (br 155 k_H1_63 k_H1_64)))))))))))))


theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro c hcent he0 havoid
  obtain ⟨hl, hr, hne, hwb⟩ := hcent
  refine use_word [(114, false), (123, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true), (113, false), (124, true), (128, true)] closed_H1 (by decide +kernel) (by decide +kernel) havoid ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [hl, hr, hwb 0 (by decide), (bool_ne_eq_not (hne 0 (by decide))).trans (by rw [hwb 0 (by decide)]; rfl), hwb 1 (by decide), (bool_ne_eq_not (hne 1 (by decide))).trans (by rw [hwb 1 (by decide)]; rfl), hwb 2 (by decide), (bool_ne_eq_not (hne 2 (by decide))).trans (by rw [hwb 2 (by decide)]; rfl), hwb 3 (by decide), (bool_ne_eq_not (hne 3 (by decide))).trans (by rw [hwb 3 (by decide)]; rfl), he0]

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H1.result
