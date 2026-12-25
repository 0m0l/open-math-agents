import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Lane-parallel unit propagation branching certificate (`reject3`) for
`Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H3.R1.H2` (central index `i = 4`, word `w = 4`).
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H2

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

private lemma k4_4_0 : ClosedState 0 238 (0xd0010120800000000000000000000000, 0x2806c000000000000000000000000000) := k 9 18 0xea5084e51f147254a70a4a8657c00ea33a3e4a962ab8a748c47c29d094ac8d91612507544c12a929131e4459420bd12a3c93e049aa24f52301985e8984387b02897a2349b055044c8b076a395b0bc20c43254498e61261262b82d087098a8a4f8129265e849489a8e5444991a3c962246139226a491b27c1229291b11b1312f44a94213e588f2859a609a95922c3c93e02a0d49300f44b19c3c8878832ac4991a06721c4582251f1e424c3d13d0871262251f043a72858a592304487a05b4d45544c246b4a1a8a8fa16242c4f427c7501d58d4e5250f4224262588e62a91a5081122624593e3e9726384d88980c47513e538236a08024d92207e11f23622d4711c01946f0e249a8e2388727c0de8994e24a04a2163a8651b41d491034c670e64780bd3d22c5528428a3a92504390b1d40cea288a3084946d01f9162a94224cb106713624cb9234bb10901988a9d6438932441640c747c5daaa3a844d6311f31c758454f48d0a3a3e43c950056269150d42260a85d9431a6aa8054351e475069a6e3292207b1d43aca712b0eb47c838f24a84ac7502a2baaaa4dd1f4f48d27c2444684547324c43ca72accd048cbb01e85303d0cd231d443922086a2a29c7528411f4548900f50b35475005239a5625826a43942096288ce0e60e63a88b1061e84549c87a0731d4a11b4b10350e2033a462a8508da589564a847c87334af
private lemma k4_4_1 : ClosedState 0 238 (0xd0110020800000000000000000000000, 0x2806c100000000000000000000000000) := k 9 14 0x23e7590e24c29c296458bb24c9f09f28c5592214e06142c5393e2aca900aa4988b28c0a18ea8f92924cc7284050a3643d2916347cc709493e66912092a3e44848d1b14e8595223e0551c420c7503d224c701a93624a4484b4891163a9525897a0859123c88684da16a080da5d8b146c1ce8d8eb47c2ed0b14c2ec28e94a362368582241b4bb1628d8246b797628e8da1628648d1f494059d512ae919768f89189346d4f1bc594ad91f0731820f25191f24c284b145c11266824460a3e758919762bca729402ad3d47ca922412d0b4a9156678930890af8db33c61c4b43d27ca9020d871829689e9995a4b109115228ca11d44b45750b04b4911726089092b15950ca09312a51b091a2e12d50d1f0449528d98e21a13e8f9d69284b54317909f53c929d612d29c92a1a2860b119eaf923494a0a369a87584c4a3a36858b10a092943cc1093033a820791123bac60ee8da165194a3e813945cb12162a89493108b91b4a421d2d262a3846c8b14eb183284b4c74350f13d1592a29c83052d26287830850b6686891a16aa8ea12331c25a4e54315927275a3e2820e757457d4314f0cf5252d282a38a0a568d8ac9410cf55c51c8baba8685040c20270577146710d67256b194616229caf42d250a30a315e1463352913d2a28f912024906548c11172bcb10cd0370594a4a324c13d334790af244a72948d
private lemma k4_4_2 : ClosedState 0 238 (0x8d0010028800000000000000000000000, 0x2816c100000000000000000000000000) := k 7 13 0xbd011a44a4a5489358c13d28a468a32a449812342c8d28c0e617a3c94249813d5756348ca70a126d551d414a11a548ca15207e5884948d1160a5b3e1f82be85a464a55d1d42a4834f42c4234a54c47d024a3e857d2329c8d02522c67009b0fd255840c423e1f43d19d552340a709e87eb09652947924c752853911b08b96213d45d1f52c9f
private lemma k4_4_3 : ClosedState 0 238 (0x8d0010220800000000000000000000000, 0x2816c108000000000000000000000000) := k 7 15 0x46c8b812a9ca2e0ea4e523236508c109ba2e42444c48c898fa24644c8b92a1632446d4f407e4c52103e8398610fa4a84897a1e245aa600e89a4a0832722269291b55c46caf45d47050a2e0751547d1172124a9b25882848b07112636539057d171651b4a406d1e4a505091a26e528284791465e89c92a12251c6d494272528a15050b
private lemma k4_4_4 : ClosedState 0 238 (0x8d0010020800000000000000000000000, 0x2816c308000000000000000000000000) := k 9 16 0x2b49082a82b5554dd1713121a02b92a0ea51c9f03705649a568b82b89348cd909caa60a2a82a3a1618524a3382c82722ca16a9853a6e8994b4842424682b58701d53957d25282858504509260a72353d04694e86889a166ca5612504945703e468934f41f455457d3d4953919d033afe59c8d16f24d4142c15c5542553d21a469b29181f444ace0fa112434951090b2a2a5627a02913d8f14124a95a1694ac609317a918053b0e2e41118c934ac28e548c105dc0fb569e93917727244c2848693945c24d094ac246e8a626c848d2b14d4f41529e849a728b85480dc5889f224254d94f56b47c2824a8d5098ad68f91733d4b22c29c6c821c7308d043545114538e64a863554788164a70d90a75450d09e8a0a8a94a4a14d5551f58c086386b584d4d5886ada5654c21c8f823e468d522cd909ca4a58811a11a248d54ac6329d63056a5203e0ad1241bc4585a46828555354d90a90ab2541eca52c55748c28c25691a4a1452ba9288a08d10e95830e95a8248d2512b091aba9288a0294671d40aa80a9594719c8d10e3180f94653ac68595e09309506f2b56f2166c8cf0aba4656c27c2b49891224d2b1732c6a48abb329484c4ad4d444d210678a30c10c11424a8948892b4f109339d4904ac953c4112a482924a8a5605350b14ad5f51c28c2f2b196f22418458c27c750d654a1603592254830451ca95e4ad33d410c08e612251c16342c6791a2954124654a8a9285144f9420d94ad49067a8a92a122920cf425410a317357c91a520a3b02948cf49517022c7330451851d9d1562b648d67242448308505292623e92542c1462a4ad125244cf5751b
private lemma k4_4_5 : ClosedState 0 238 (0x40d0010020800000004000000000000000, 0x82816c100000000000000000000000000) := k 9 17 0x3705c6092924c0c23062189312b15a1b84684e8b9b20ce1042585d094a923189f0b22a252c8492a2562343345493e2ac9116f08a87713c252a486e9b8928a72dea39260430d6338e720d631232560a351c42428c2d84f90e8b891931574d90aea2a1174544ab06091454c115258828d4d0cf95a2848724d4b22c2845883a8949420961622841704e4a8ad2442c445c5ba964548b0610949623654b14105729d153041135043654b2862d85ac6b11550c4c5132569b8678a7534a908312629c09e19c53a866794613727c538ab055d3727c5bca71564a82ad2926a5482529b9265699a878589290a49732ce94a1e08345d1f04a49f1295ac2e2aa92d4951f09290e8ba8614729698851c8ba964d51f05754326aaaa4a89858c830a588a87a4604689b51ca30508524a310e4685ad8726d4719c10eb1896a8e4fa166389693511709148c96a7a04318426e8b9252c40cf87ea0925254609268a89182c5654b4989b213d0ea91896896aaa9ba166980ea2c56320c29c4f496ad64954308d10e1826782795d2c407350cb58ee53a6e14a12d42445452aba5882b55f29d2313508492d57ca74aceb
private lemma k4_4_6 : ClosedState 0 238 (0x40d0010020800000200000000000000000, 0x82816c100000000004000000000000000) := k 9 15 0x33a29c2baa59414c40bb55caea8e9284f4b104f4b15ac31ac61252346684d55525a75a8604f57531d5544c4a49e82a8751632b45e82dcd91472a65da7a4a56b52d1f0c384b4162a894539d7f0e75dcbb15f28d63049a82a582bca73ad2b0455130a4afe94a9622622ab1a8630e95a1e04da968f828c5056152d2b2522522a68f83d8519b229d2b12b44c69b4a15352c4ad131a60335132a6a5a3e054a7a5054b21e95820c69a9694af21788f887a5629694843d2b252dd82a4488ca14e4ab4a2d8a1913089a4a4b495af62860cf84e9ea3e2ae968305614ad4b12b11f0bb4ad131a6c390e8b82845198e0f21eca70568ea0652b45e92207518eb1823e4d8ad45d4b05792226256aae4682c46ca961728a92abc8a585b8a75fc4d51f25607b0de4a82ec15abc94e5753d1772aea094b23425412a9e94b2343d9aa28a5eac60182b48d16e0de2dcb108d1225d8a70ad0b5a7a514a091a0ea6a8a297ab182b55d08b95d4f498a96162355350234b117abfa8a12aa0af2228bf91f05685d9cebf95f52c2864d51f0910ad234bb55c29ceb21d23
private lemma k4_4_7 : ClosedState 0 238 (0x40d0010020800800000000000000000000, 0x82816c100000000204000000000000000) := k 8 18 0xc72942946a81d64f99a0431ac2994a19a6a8ee0d216e2c8a91cc0af164a51e49106302d6258521a43d0638bb15c6d89a194568ce02a463134298ce578184a51621221252d0548bd194568861232ec18e919d60a1164a319c12425633ab18ce0b248a4628caf1bc0c60b2ce83189b92b48d451563382eca5152308f615e12c3d80b18c65789a194a919c2a42c8dc89614c911dc152b083081ec2ba4644cb117a2c8f24682943989580fa46a2891a2ab1895822a678ea0f25e819c790de46ac651894828e2ba8a95858c9f0e68f858ca18ee2a295a467584dd3111322aa180518069aaceb1a460d915d2b43c95095818c7948d6307312314ceb14716348cbb21c1e44accd0b7a8e0752540950d4690ea568a158ca3096ac60e611abca262aa25a878226b190f1e49f50c58d2331c93
private lemma k4_4_8 : ClosedState 0 238 (0x50d0010020800000000000000000000000, 0x82816c100000800204000000000000000) := k 7 12 0xa306c8934dca0a1e9482ed29034cb15ad3745c12d4a56347c5cc9b91f1512c41795549ba6a26a9492d36420c0c12946521c18448a965da462ce43c0790d990621b068784f9466c860d3525245c1820a11ccd90dd0f24c02c9068b9225da5613725694811743c9f1464a8a10a32b4d904a9a631cb150c0831944894a12d26a29650d294ac12a2f52948c8f96233ceb
private lemma k4_4_9 : ClosedState 0 238 (0x840d0010020800000000000000000000000, 0x182816c100000800204000000000000000) := k 9 17 0x1b22265082ed2b6ec11355cbb093106638a5852d3d28a91852cbb4ac191132562daf205912355cbb0a131c5790e4dc0862349f0698358da31cbb12652846839a1e31ca9015721c651365d843926528aa9622c817a4693e04185e468bd2a45889a18313c0a18aea5a6e4ac4a4a48a219e27c58aaa878278471266992a0b129434824d7d254b918412a5184783198201f9823294a2b427a32826af208d1bc3d873164912ec1b463825a4689a2b5d10ad0578bb28e4185e936db82e12509564cc08e627a5d9156741ac25619817d4b48dc50a9af655d890d306d0f29183587906c23c4a8062b8b760cb10588ad2442bc5692a28cd911333c450418ca25412d34c89aa608f9622ec8311ea58234bb4ac4503c8b0856a8655c73039a1e2f92612a2442b4959264188f01f828c468ae2dd8323e4185791e1dc4508f8588510d24884a946418a594323c5b63c34c44d570a8976036a2659d3d48c94a9610f13d52cbb12695af21620b15c49113e0328da30e22aa28c1164a507309114a3695a0da4f9760d354c9595e18330ea598e43889858aaa146a5834c608b150ca5a1e9b86e0c708d3645d852573051976b3a5212d1265da3e4dd4b10f09121e6c8244d318e58823ea598e28c9348c0a59768fa7a0b134d3744c53
private lemma k4_4_10 : ClosedState 0 238 (0x40d0010020800000000000000000000000, 0x8182816c100000800204000000000000000) := k 9 15 0x8a91a2a427a0ea8a90b48c0c998f7346d2ed2b08794a235291941760dc25648dad0f2328e729459052a4642c21c305290a342c9312933c95033a522de638ac8ad13d2948aa8e28e29698a26286027a2a3a82440ea20c11295712ed670bb31d230544eb0a515241811a1d46759ca395e5d85d9269584d4a31d69b8de0255355551f12948c9b8368750a39492ec5795a00f4bb09c752345ea5a10b246a0848d41042d632ae4aab2a18554a0ac69ba2a02c55905091a2556751c9ba160b78d323452a16918234bb03a8195672ec8d0af2550b4ad4509b8248919822465489a468106258af28c5d95aae82ed2b07b1768585899e11f1cc44cbb19eab85c85d8b11552e48d0b11765283a8b12f515019c9b1560aa5681ccb11348d14aae82445895a1352d1140b915a4687a1532ae91819479142305411630a5142a0a6e28251d2945447c4c5131cc51c11a20d4742c10b51d2d2528f97629822ab288aa8217154c505654b46517d0ca2e4bd0250a0b522089b82c4835540de60a82bc8558a294a22a2f2a09452a419c4997a3291a0b194626e69a2a55c9518525
private lemma k4_4_11 : ClosedState 0 238 (0x600d0010020800000000000000000000000, 0x482816c100000000000000000000000000) := k 8 13 0x2b8fa2f5230234448cebc809687a6a26a9191b53c0fa354d906c9aa28e3ea6a0fa8da82b081dd0f24247c06f1e419c8b03e9b21474e4baa6a17551d1b50453ac25092a1532346a81d4671223e88906d25423c2ec37833891354a10a30a5ac64f8b08a6ae6a38fa14b28c6992a9a84784f86394e1a6588fa15244a421232ec0538ce1d47d1126382a6469425da9e8fa7a28e0639731f5473c411a5da460b09e23e82ed551472aa4a86d8fa60851c8f2940394f454c8d12aba942a08244aa94750455c78813e2a9822f5555e54301f8528aa9181faaa9ca4a26a1461354848d93e0512c29aa1e3e8638bb02351f2469e84aa6a4589a90f0a927c7d53c1e248d3d494b9
private lemma k4_4_12 : ClosedState 0 238 (0x10200d0010020800000000000000000000000, 0x4482816c100000000000000000000000000) := k 8 15 0x69814a1386913e3398e2622628d81c4270d227cc747c0a327cc70a58ad22c2f24f98e8f9261312a46080ab93ed9b2603f2541242893e26d6b03c8c127c4b51c859a60a551c0ae3c47d17a4f85931c1729a93146cb104714b05958c670f124ab7823d3d08f95a9c84e5254c5570650692345298e0ad51c15522d571a69e93945cbb0a395204689345d4b23651845d472eccf12b26e13d3340f8259263e85913529e112b185549f5bcbb078846aaa9e84484f56f55411ac383486730e9ea82a392331ca7
private lemma k4_4_13 : ClosedState 0 238 (0x200d0010020800000000000000000000000, 0x104482816c100000000000000000000000000) := k 9 15 0x5f49591f0cd0b10a367c18428c668b2c487e03e3545892323e6caaa24618e2ed1f11751c0751e447cd935445ca55b44ac8faca14648c216216c3a566c91f5541168f82ca089b295a925084aca3036495946b18ce1552968f92b22cad0244b134c58c29d6f03e83e88964cd30ceaaab1aba02feb08faaeac60b114e3eade9c80d50da499226c8d98568a55c4bb52d231171e21e45485387d1472247505454f1f46700eab18fa9c9570d904f99a2a46ca2e2e245c2d256abea7a964582b46691618d2aaab80ea468cd22c23444aa2a5a2e272539768f816b29d6328c2ed510bb02448b3642aa459768ba9695a7a0a1151554d90bb058aaab18d3063ade0568b96755558d5d0379b2a5a7a08b2ec36410e45976a7828d5105256305753cd943ca74ac28634cbc9720bb28418158cb4a8ea4a828d814a5d93953d1f4d44f46c8468d52ec01791aa391f364254b15ac1bb554d91552c404f98e2a53d1b25885199e033a7250cc742d5d1f427aa385082a5475d49e9b20295b34f4bb19e2b29aa9635614a29656a7aae824ca11528da8215157c09f5bc5ad3951c28c54a6e4ad0f10f01c41c5872f2b7a1e4e54731ca74c40795c4a483c547246bc8fa1792b23e8ad4d416242cc71a6a193104a8284930ad21d8751c14610ec38a198e858cf5542c62b828663ade858a1a3e9182ed4719ea0a721a60893c407521c4fb2669a8e0a61f414a3a9262251f0afa3e2621172a6a093951c08b57ca0b969e91a11f21c4f48b15256976ab84ac0de0c9420d0a864ad5f2c41b69a85483eac6a099ea38a49310294bb4d44d53157d1f46d25
private lemma k4_4_14 : ClosedState 0 238 (0xa000d0010020800000000000000000000000, 0x2482816c100000000000000000000000000) := k 7 13 0x2c66bc6732e5b906a984a54b24c14d58d290a50a52b4a4a5a4c47d04585b21c13e20d4319c6f0638a9976be8c8826a588a15f4c392a098aa6be95a7881cd4914716354d3505d565292b882c6cd916a3a8617698abe2b208b63433a634755c553044ace121614b3aca0af91241831d8d58c2b468cbb54d490152cf95954c1525889360d715b54705d4c895f594a4ae2a18a4a6296a4a14d4a429250d5f4ad09
private lemma k4_4_15 : ClosedState 0 238 (0x8000d0010020808000000000000000000000, 0x22482816c100000000000000000000000000) := k 7 13 0x14708a0f151ca72123182f22aa142968c653ac695821cbb05491a29445858b06419d6095b26aa8af93754419545c84857cc1b2a0952c45da4a424874e49a892a6eab89c8452f22a64f49ca4a4256f0bc94e15701388b255594e45653d11511504f4e5674dd2558d23
private lemma k4_4_16 : ClosedState 0 238 (0x8000d0010020a00000000000000000000000, 0x22482816c100008000000000000000000000) := k 8 13 0x11711756ca396f01225694a09cb7e69cad59408b4f496b166054745ca6a9642c13917d23456a4a96808318c6f3c54f2be14a10967d3d0a4a720a55253d26a568538468a54e484942149116379729589482aa468cd5ac8b0ad14284a960af929294568f608927c04fa8e9691a9290918ceb58c1121775d492aae4b54f0055554b42340ce21d4f1bd3152c10e0452d08ba96544a512d08ba96544a514f093112a8b3a1e85c54b1a53d08482b4874955b010e25a4a56ae29c806d32aab8d196319c738de29d4f14f27292a6a918918488484a5aaa468cf5ac0aa2e245a96055cad1aab88c152d2d02cecfae29ea568b82b42b549033ac6a3a5a0b194a5652d2624d52349553
private lemma k4_4_17 : ClosedState 0 238 (0x8000d0010020800000000000000000000000, 0x22482816c100208000000000000000000000) := k 9 16 0x6088328606739c6155748c50d5f0b18ca1955f4954a41f4254a115a0ca454ba9520932b44f99a12d242568b9305170ad1361a45e89f075019d852553d09e9e248856982588182489620fa1475d4952a4cf018c11a9e93909c9545cd95ac0a1554650548439b29e92a8489c841ab257c0c64f82a94208356494a9e45827d3d051ca11d44fb0608912d2e58320c20c1d52d54d1713516328e9e82ac13e4184f9265883293522a54827c892953d1f40c2528539520932c45285648d136548fa2c613d0f5472252506b06b10e3c88b0671b314729ab88ab27c11a538ea3183383e8a71d47328410607a4f91211649972a18989472f61434b44a4890a38f249ac603caaa9c851c9c8ea2ca51c9f4b5251550934e50942c126a58224a9126b1808719ca114eaa8ea07e0294f4988fa13d1f4711950d919c06d24d711d4a14e52331c06d1a48905e91233c8b10e08b4944a50904f05699e33ad6212a58122a796295822d250bd19a0b92f4469520a91144595a109172494a9122529120ea0cb9e23e8b5916a79092c467ac641818437848a1222c89027a488a91f419c8b53c8496233c4942a45684794a02bac60182f27c152a791a4484586391a0794aca504d56f2f6aa92d27ca719e2185e4a702855525a458448a731d250116588a757cad4247312503e98e22c22c9508315aad91233c6350c14a152cfa4a0f639c13109ce707b0aa3e8738dea79092c41220716dc8b18e198230488ce18e2982358c31d9304318eb794e16345466811a4189b2a46688b25424a5e88d1a48948ceb
private lemma k4_4_18 : ClosedState 0 238 (0x40010d0010020800000000000000000000000, 0x82482816c100000000000000000000000000) := k 7 10 0x19cb182f452abe59ca31350cf0cf564949d606b4e50b4dc57c2ec112518bb57c25a528bd5950b13d16357d294ac14f2aea293509591242d4357c73a3609caae1421425e824ca12554516d256a1a520a10a12944aa8a50c4e53742d23
private lemma k4_4_19 : ClosedState 0 238 (0x40020d0010020800000000000000000000000, 0x82582816c100000000000000000000000000) := k 9 20 0xa094512d167514a0aa60bb5041763382ed7334d6753c11203a8c64695ea0823c4f489142469760a50ca468c718458c58cc7004e9888f5649e91a294bb02943291a5d8c296863818caf2a411e468a52ed21054d9d2aaa093d454136a082349b2c60ee0961ac8734c0de2b946b7854825a821061454b4508652341529695d2b4bb028c6b09c4c45056d09f14234af601f57b27c435bcd301ac83054b465bd532f696a3633826c4b4a50751f4870b18c60c11f4a32344b42a45886994a2f545224c759c45429c0ea29caf18e468b18528a134c8703698e49a821391d441abe0a134d5556c50428257c8d0a12b4bb029417a46ae65549f04e3381e4b11dcd353d4702b2b9aee53c15220c7d15a0a159ca7a2a5145c52d4f425ab3a824e56302ed4513956cc708aa82b3ade0ad59d1b48c4e40c6538871d44b44b54727c0a524c751150235631bd2d2aa4fade07d1123a83c96b27c51cb283384f03391a63abe09eace5252d06f45541025a1ca92bbaaab1946058952338c72c614620c0de5c4a4ac606767d6f50428254a5aa3a36a1808d18d7758c07d5dc1d46704987e53ac6518112478930a094710e378615bc0d221c6706329d632341940635146f284a52ed2b09c8fa13e2aa4e57b03eaba4e5872c537
private lemma k4_4_20 : ClosedState 0 238 (0x40800d0010020800000000000000000000000, 0x82782816c100000000000000000000000000) := k 7 14 0x8aaaa2aa4f48a8a0a52ab98e13908755d470498b105727251c755ed15141272272bda520a14e455c1421f8508ae3a89151c61c4dc28263955272bd851d4164c7545411559c6d036ace46976a99a603a853c75126a3a2a0912a455cad33c56cbb5042cea3828646a8e588a09292ed5f020c578bb59d474b51b0588bb4f41434e5290a09832bc1391548d2ed1555c53c4545da8250d1b48c2825152911b2ed2b
private lemma k4_4_21 : ClosedState 0 238 (0x40000d0010020800000000000000000000000, 0x8a782816c100000000000000000000000000) := k 9 18 0x14329ead833eb2a8653d6301e237ac65182ceb194a284eb1b6a0869811233c6358ca19d636d4702ba528bd5dc7519e0872722241cc518ea1622e4831f4229a61392aedfa8636d5301e96758c14c4f4b193959cc781acbb18eb88ca1222722ce14c6d0bb31d3d2845c84882aead976548c109c8da0555dc0aa0c4b38ea2c4011bc0623394e0d645942106157514bb22426e50c832e48d163014d391d4489422e4bd1390354dcad86983b85888959c6f0548ea2c44567c2ae106b195e0ea2945e9d6b992a07515c1d448b42051ac63a89320c7d48c2be171242a9a5ab3847821c8f53c2bea28a49454b5672341263688b2b4116498a3857d4706b58d410738da22d2b26246835808e328c21d46d0832a4a556c0958452248d51456c2ed7d09509aa56c39e211a26a6982b246af2a184d593143256e5829b06258639b6af81142aace08302732672c8708ab39435c4565214b5472c416558d430ae855c835855f51c2554514929e29e26a50cf10db5044d52358c39d2b0f104ad4928acf845b0615d21d6757c09550cadb3ea0a8e44858d5717533612a256a08e75f54729e49821cc713e2ce142638b98d32824f8509164682348b2b4bb4a40a997159ca39ce2b653d235141535e5570b88c0a8e31ab7b3ead811a254a15d4aca9ea08a080ea1bd991812ea27c5090ea0a8ea1a2a28e1122e55f01cc652a54105043988aab82a455aaeb1860d430548eaada8e3e82dc7d02dca9504a2ae215228c2c4519e20671431d446952a0a8e4a85cd792862ae0398faad81cd4750d790a94c5411434b4ad33d1b
private lemma k4_4_22 : ClosedState 0 238 (0xd0010020800000000000000000000000, 0x482482816c100000000000000000000000000) := k 9 17 0x11e20c28e969261b2286948fa12d24c219162861cc5187394722424c20d8712951cd90508890b227c930751471cc2849322c30976a08578bb09e94e2ed5f0509512ec14b4d4a085a535282568a1554d948c5b426e5b4b2ac2508b196128606559428d432b6af85cc5188719c5ba960c1946a5a6e9ea521654a42b4a4abe5051b42413e8484f5612ca4982249e8c60630e61448d13e2b84a82b4630a115aa486e15c9328e6c850d490cd224142194a8aca35e07d4f57911ec484983716e4f9b213d027284d91525891625a25ac185049c95a2e4a302448719456caa91a35428c11a478849429e9295840a5285090471090da50a7ac98b38568a52853952cbb06ca820a09262dcd952452458413d6528aa58c1850d8313d5f4a41472ec6cada96a368b808b25535246578910a795a4c428452ca2a2e1f4570730b91ab0c22b81b2a46689156c4256f01f44f30415a3999a0ae5192614d25467c0a56128418134eb1a9256857a625385456117258a5204258533450405963cd51629c812222cb1655355549504894e0f22bc352d22341162bd3904592a9a90958424457a925089c811ca74d41169a92d524504286bc9654d555095109006a081dc32aca94ada568284790185832dc8b15e989b214a2ce9184696728c524142529454a42853925a8b9768780750670ee46aee53ac604f88319c294bb827c8919d0905dc930dea7a5259f0fc11a3395a53ac6518a3815c6f2120318ce4694e518294cf86e0848651bcad172c3828256844942b38ce0224670c24688718ca758c2460c129456a823782b4874256f2ec4c49b84c46726e1654a41523ca62a78fa139292bb89c82254128ab38ce09f106b59414dd0906702a53159c2524a88958ca18c617a15a4694624ca743d0b
private lemma k4_4_23 : ClosedState 0 238 (0xd0010100a00000000000000000000000, 0x2806c020000000000000000000000000) := k 9 17 0xca3d89b13e1661a429c4f8f622c2723d8870379664986912409a0c63d95e089926a080214e27c650a2a564548681055100eaa29e818a1aaa827d751943d1d413d4ac8695e15f21a16627d7d1951f15428257824d4126c6d26410e8f85543d03d9060e249a5607b07a41a1a578256329264f80571c4931745040126c9109e891a72af825627c55264d50538ab12c116598aa1b422c4b852c9caaa48c9b1252ac48ca724408b2647b0710d61e84f46a93236972044c9715692abe2163ad552c43f0d527a4940daa881b5514f49293224a488a588fad22f298818a4a11323e9e832809c750ca4c85d4949114b0d54c492972a48d224618412e388256aa9231c43d9660ea174236a39aa4d8ab2445c926051d3d216018ce08d8ea3d849c1a6b0a7ab18ce22d2500c86bb1e1781055724a23c5d027a920d35244951327c4f4ab19c19c2642e802602cc70ca4c96637831c288ba399162a82b61da8a0188891d5411271810629cac25f41d45893d58d251b416604d34c311d427a928ba48942468139194ab13e8f80caaa88990d504b30328e25592611f1541540a475021d410a46b01ad5b0ec8f08a88f10eb485a53d22a1e8e25780e28fa2a22a2688f8af1d4a70006155494d46927c9903a926226053aea3aa3e9e81951f4248d3342cc21674a4a4ac0824948996627c097505131152cc08e2189f16685ae609149495aca3a88d820d3144c5040e68d826c110b285a62425732340e602c822a88188c21f8aa81360c2538de08aa234a6209757d3906855513148c4113524a1132344394eaf8ea0a757c9147c1941944891611605d24c6503513e488e60731a614c9311e3a847842c8b05f24c4f8ca12e348498db2447b284b5
private lemma k4_4_24 : ClosedState 0 238 (0xd0010300800000000000000000000000, 0x2806c020200000000000000000000000) := k 9 16 0x2aa2463c89292358421a534a887abc97a012ac25e9420ae02915c8989508b9132d56521c4c84f80aa4386703b23c7309b8ce4b9420a1494b52f409910e4a84d8a12d5252bc7503ca2e05d1d4ad846d731424a8515612725ea4a0892f45ca1a49816aa08afa72a38aea6e0a10d289817ab8a2a9290f4bc23416a3d8992bc23c154a112a5ea4625e8d825477022d2f2624f97a02d91e244bd19a578a496508aa5e4c4bd067234a122407e15e2655d02728a95d5fc3f11ea3a4a1551d41422643f245231232628d92610f24a0458ce979312f42622f8fa50825e4897a578d68582aa48c674541268a8fa27a4683388301dc45942338aa184254041b028a9362547509ca2a126858e2137091a8ab89394542550b19cbd0848ce15d5849ca2a25e1429ca165a89b92f08591b19c41a8e2e69e91a928a38878a8a36b9848d0f236aba6226231e48d25236011a35ae6a293954c85917236a384184a95ea8a0e27a0451169891b51c10e22c7904d8895ccab8fa0970ec3992a234a100961bc8b25422c9b174bd44cb1
private lemma k4_4_25 : ClosedState 0 238 (0xd0010140800000000000000000000000, 0x2806c220200000000000000000000000) := k 7 13 0x3aa4e17a9184b8ab04892e2969a91b24d1304b89f2cc12e2bcb322427c11656d2326e59891845922559268f823e9192b2ac22a8684d49baa208b0d6a889bab29c89183c8439222346b156a1827c2985d54450d391cd1f3aca717304582e6868ea499322564a95e014e24db95d48d1323a83c829c3b22c4992a12a0ee4585548b1d449808d1956309156d551ad390994351f09191f1e44884ac8f8ce1758d08f8671d448aca4542250d2f50b
private lemma k4_4_26 : ClosedState 0 238 (0xd0010100808000000000000000000000, 0x2806c260200000000000000000000000) := k 9 16 0xab22c554e49280549302291e24cab03592e758f203f23c4d84b9d63a96203aa4a28812e3a845554be87a21a0969284b88a08a91e858eb1d479024d0b1d63c8da4489b8eb1451d62360f23aae2928aa81e4b3224272389268f841cbfaaa1155547109caaa0a84e4b305d24c7942c9100f5511094f4b109cb2a85823c7511209b09b2f4438931d408719c350475048945442449d0b1d653822ca1067154b14942ac2463ac48d0f4e45245ea4e85842cb146d31058d550b11269191b2ac48c49a161510b922c55a4675a3e00ce39ade91a3e24e09e9880ec931569ca168392a05985089766487075a725ea4a09b2f40f623d1521d0b0758db21c0d24584583a9067597a5382a62e8f621249469027292a2a0e82c84951524435023ead9662e84d455d654dce913479027a164540a64dc2696610b1e48314e2e8164790e6478ea0831749524c1744789b12b23e758399b6008d3923e4581a84d24d0b11f3ac24cdb1e40e61b63b8ba4a9625a81151e44549924cb309910e13148c418ea16309ca711f13d08fab69ca4613d4e53724c24c272554752641e426475284b311f2464dc9b42cd5
private lemma k4_4_27 : ClosedState 0 238 (0xd0010108800000000000000000000000, 0x2806c260208000000000000000000000) := k 8 14 0xb307527c24c8582f91f05d44d1528410e22c4fa3e1562cc2642cd572ca2f823e55a6a2694206a4996203891619c9f1325c84951f10b10b2cc750558ce1e4a70598ab14b01d4b33ad550fc26a3e24cb10318da2aa2e81ac8b055a4a1e8558eb1546728423e75891a4a5c91a12516f16298926050d2542c24cb3049a1612659aaa3a8a593e8f84d8a101fa4649c42c0fd3928e3a83a8b101d53524e3085b5cc8324c5d09f14213e116509d6042c8711a8f8ea4d8ce1667496a0ce126216458972cc4f844c9313d11f4e50b03c91324c1ac1263c8ea5987a1162a94222a0b32268f8c58208ea859260a142ca72d4d5
private lemma k4_4_28 : ClosedState 0 238 (0xd0010100800000000000000000000000, 0x2806c268208000000000000000000000) := k 9 17 0x3a8b913e4c8434448ea5081428a90949421c1d44fa860f61623383a93e3989b47c9502243d9322e413e4c8b91dc14eaa8d28f91a09210e0ea21c610da1ac1d44f847c9503b4dcb114e398539063397a01d4992cc4fa3e1565084255524609f14e0751f4730a6a192347c23e53a564a85551f05989f47c7506b09eaaa15f1ac55a868f94e14e6791a0550e652c9f1562aa0e6508ab19c10e1cca1174bd24428414e9182c5572a207e265395551f026c710ee4884d89f2c41622f9423e89c89c93147c1629781e87549515042d4325692a1a03a89147d3911b4c40ceb2a56af82984951f0b1aaa858ce143284588ba22a38a465e884885a6206e13d50c5347c42c1152a2a381421e86119c9750d1f55442c1d5250b1053a723389147c10e8fa569192a4584787484bcb597a47d3115526e9293e04698b15ceb17a4d846c9f1422f427c1d64d97a0ce1365e89f2852508712e27c10e4b89f3ac09f184eb0bd1aa209368fa2a16636c22c8da2623613952c9ba2626d1f093a821311422554b02e8a2939168592612611315547c8792722c49a1624642419c12eafaaa5951f3ac49c959b622641c55c04325c499b63b80ce4da361268997aa8849826c831260aa8963c87763c19d9d2f50b0eb13929646d7d2ea8fa6216124c05d36ca111323649a8e07309f1341f9d68fa6a07324675821e0f81d44950c8faa211643d3944d15091a3621693a4a5882468591505553110949493a1612319d152f44dc29827d470bd13eb98e60438f622d5f08d10e2ba468f9d604e26d0f29c12e92853809710543554122a18f607631e68d431cceb1668f82363d9b644c9333cb5
private lemma k4_4_29 : ClosedState 0 238 (0x200000d0010800800000000000000000000000, 0x2806c120000000000000000000000000) := k 9 19 0x2b423e23e84889a826c956050a1258c9316610908912ab1a1a1324e42343a8990a3926a0a96899b25183049302554128c126284a3224ab04ca820952645e83689524413944d5b0b724c8b08d2a4ab36414a3084c8a115a6c8424a11d24c4a942d0f08710f14164cb092628e10b4f54102beb1a825589322c8b8ca0ce1c407a50891594242bcafa0732243281263d86b22444c498e22448b04593224cb30489326d8aa0e603281f3641b8552644791628c755544b443d2f1491d29c822d395853512110b212968116244a11269c92105246342d2d58c48451af69284981ac379223881c4450de06319c0a7a5a31a3e1f8e72641943880ae06d6f2645046f16416c15c2f8c201cb324c7b14f09321a42c4bd411840e70fc498c228c9915107b1262a83d8868b9120738c22647b25e4394a086885b0aa78de1262851704895a28424c109144a1089a724b4ad0d6b194b04f43c8b039c491b2458c615a304db0358a201395a268f603093212d2b450a922681bd1f0a4ac65448b2e4630ab1426d8116244ad142269662a821e28c6326c1b29695a1954b4a11823aaaa0a145c2850f042c9922421643c5514a50a92a285250b10b5142ce85a5a0a14e43228590d4b56f097a1210b4249ca92054cad18d0b4b5634948d05184c4490c23182f8b24490d07515128211f24d310a88aa1254922444d0d2641bc0b230822eb1842d6b5bd2d18c89932063224a32e45b41bc216968932264c8a32e4c1354bb
private lemma k4_4_30 : ClosedState 0 238 (0xd0010a00800000000000000000000000, 0x2000002806c120000000000000000000000000) := k 8 16 0xed1313e09b90b27c5b926037842a58454614dc22a4989928cd930403e16c2a90e00c8e64389f1344a48488b9252624589924c3a9422161dc2525189924cb908994626c45c11552ca994606e48a6e0bb1344e49922e89842c45c16a265d831c8b24d2505ed1324a4c82788392645a62508216a4885a5a3884f84f89a8684bcd90929261d49f1664a9820369765097246826c9311709521222e2550d2254b1370730508ea92a8644d1504586e24a38811312e329164489328424a2e9668582168693127cd92f40890934dd1752c0c2488790bd10f0a6508ea1372f46b0a384354b21e3d88f5044948793210d252a58de49a1625e08589e8da25c991ec4d94224a43c859265d89b88692559410b434792f414ca1454a51131731d41175cd370b2a6ea192614204fa8e4989c91325ea4a4a28206b51c9ba4a43d2d04c94724d2142c64c4c86b02845baaa89850a2a9792d3647d
private lemma k4_4_31 : ClosedState 0 238 (0x20d0010800800000000000000000000000, 0x2000002806c320000000000000000000000000) := k 9 17 0x652b44f92604b4a515a2c89f24c4d9820249064d95212925e4f84995a17a3042545e95612924c0a65244d2344a9420ca023425554b28ca254972b4d91150264490ce468bd12a4189091f44ca922c2728f92f15544c24a49851d2d0934e51f09c97f54d13059a8297af619347c2aa31a5e10ea3ac60ea1ec23e0deb28ca12e3a926242242a0a26a58868930a49474b45653947c978a9a2615302b45322c264835ad1f08b0364375040aa50aaa33a5e04596b14d8751d6304344d2cc24a4c92f09895325e31aaa57d1f28e050966aaa26b78364a092922a8684d8418935551f0554754c51352c8d09688f92152c47c13d1ed1f5e40968c634a3eb59724c825ebd932599aa23e09b1bc0da3d9325081b62ca96147504a58a64994a5d8438134a113e4582a49913931e509560438ce22ca129224a10d4bc8fac650d2d0269160a121a44cd92645caaa318174a91825985982862e916508b924c48428475026484a3e508b95540710ba9c94225a5c84b48d0564294b4a91423a80c6969522e46b494495151f40ea139242b1a7a928093176c396314d470455db16c25a9291358d4303a8b35bc4b5634bd4107724a10e2cc44a8651d5f11f09928408f9315e55326444d4124d4b2941b404b87947d551094b4992cc1264c94a11f264a135426c0da3892614222a19c3c84b45d2852508908927d5d22c495092f4c705da5221209b50d2f2529b84581126384a9b2a1a5e16b50d2d4c50f
private lemma k4_4_32 : ClosedState 0 238 (0xd0010800800000000000000000000000, 0x2000202806c320000000000000000000000000) := k 9 19 0x24c98a521630a0926869314a54b08491522421a468a52ed2f10d0911822a50f4dc50c67a0e1162cc1252964b98227a4944949e845d392aeaa94b50cc724c47c9884c8a127210d264508c14bc98aaa1422be1425554155caea4a0e61b454c8b9261171944948b8aa5084c8505252620595044c5b31d44792609311758c552854711709924a01b4991d575154459262a64e427292ac650a7a28e4f44f44c49eaae4e52547cad0244f149455c9e93504ca6224a979e227a2728ba961f810c8b89e9350f49900188c221b0e929514e4f108b84e54722ede83a0860b20c245cb31d412a42a090f24c0da9e80ea235572c649897154a12941172e49904c84c8a3aea2aa624989c89c84843f08715713d52c592e459af24ca3e6a97602f43c2aa51d6328c2644587509e91613d4d55d2b4bb075031d2f2ad6b155049845574ad0a394614622d79254991750a109baaa5689555c2355d505310a59162aa5da3e45cd90991210ad21a494908f612a1b22a4990950498f29ea2e4854b28c0a92aa4ca6249458c1b2ae92154c4848ba962724951f2b40b22cc991466a97600f24aaeaa59328799e11a4849a89b8364774bc9a8fa0952849e90d04a9262e62864dd6128412ab9a1a9a812a49a7a90a820a12be2b6a093951c28c142a092633d430f111a2aa504754bd2545513
private lemma k4_4_33 : ClosedState 0 238 (0xd0110080800000000000000000000000, 0x2806c920000000000000000000000000) := k 8 14 0x752a40ea9b94e8f857ca0a6a0a32452946c08b29c7542c4b48690707b07611f07b0ea499762a5350499761651d4146498774d54106753c6f0909468ba360590ea8f88d8a1a3e4c9d608d8eaa4a165682be42ceb47c8d9170a593747c172608eb4a423675a5a3288d90b0a38ea0ca48952182588b949443449c4dca189b92d58d1f3ac1461623a89151c3ac55828c5f24cad46d351f44b48b88b8aa10d4b48b84c428d2d46c43457d1f3ac2be8fa16ba8ea0858d25182728f89a23642c772a451c36ca92c420cb94948d
private lemma k4_4_34 : ClosedState 0 238 (0xd0110008800000000000000000000000, 0x2806c9a0000000000000000000000000) := k 8 16 0x4189b0458491365ea5214726c50c83815b39c6160d4721e28628612774d63034a86a393e43ca30832ac59a524984944d47d11a55962094a820ea20d4703d8ea0471d43d92628e52c8347c0aa0f49914b2fe21c264b31d5312d4bb0519321060835d475055962aa91a14101e8756353102a4871623a83d83290e0b2419320e650a3e1268797604ca624a4932ccb504952913947cab1465e8494ab12928c7d48c08d0fa96ad652c176a892948c0fa2347507d04386e27c832d405751c9c9062720d24e54308358d2d038a729194e06b1254b4a5a8e4483a832897048c632648312321cb52ed1f12d0af11a2852909492d50c989628d9d602f1e444846c83a6a2369296229c24ca5841841aa209351d2509f14215f51cb150d1b0236484935052941cb508688da8e4f4b1234db
private lemma k4_4_35 : ClosedState 0 238 (0xd0110001800000000000000000000000, 0x2806c9a8000000000000000000000000) := k 9 16 0x5b5474b45593615605caa2518b348c0752b5412461471254d4b0ac62c2a18a492b52ca305a93e2cc9b07711655a3626e4ac256494b508b256524ad1228d81f4a543415aa0a0e6da522462524848b08b049c8d28c28c56a52a48d213e49448c3f0a5092a86218b60b208d4a411b5048d495491a42945695e358a08594a6a82958097594ad5040e2a08b296d1f4a51430b2afe9b92b2d52904b8504a31bca54340ea09f46c2923aa4e4684f94aa09234949342c25c4888584da8e4687d10b15947d7901f43aa8e5aae205104ac91136458771f4134752d4584ae91a9485a8ab015aa7adaa191f0db28a92a3626e87851c9b45d2d0ab02f96a16a92a3641d350a50da1294b47d0aaa4a46a1a58824c8b09303491e2454f02292204b45924d4909a3a916568a084889314c19424d4f0a35046f294bb08697628c23e528498af09796a458a093727d290a0a4e5152514125e90a16051c7724537246027d474b54315148d1f029a3e2bd0b3aca7
private lemma k4_4_36 : ClosedState 0 238 (0xd0110000800000000000000000000000, 0x2806c9a9000000000000000000000000) := k 9 17 0xa5a622569684ad2d15f4954701d4692565a82b5350ad0ad16a9a9214ac1061410ec932d52551cbb12d0ab8248de85d1f450a824b46924c12b24a3a8912d45297616a578589d6948a08b295a11b25c24a4b9761760974951b594b50a2a4a093a4a45a7216a1373ac45a5246c95aca2524f5732843029789e92b50414a2b4891765982ed470a513d25656a824dc932bc03a8d2284bb15e5684b8bb035abe5794aa4a16036ab2955154b54ac9782e65aaa208daae5a8ad2ec24d0b4c44c42569b8af5442d4bb4b404196209e25c934dc03b5cc934c4b504996a57a5287829d3714942c0fa9b89ba4e0269629ba5a4ac9112722c28403b51d2514e528858a72b4af01152b50487824e4c88b24c0ca24549284ad2ed0d08d852c45a42030a52a0a36252939265aa0e1560a892758ca590616a22c22c5a9ce0daafa3e43cbb022445c879269494612955c28c53829c9914a9e92939c272ad89ea9e14b4f49cad68f90f2ec126949669189c93d09596a04a528ad4a4146aa93d48424e43c97093a7a4acbb5cc4a416356d2b48414d2652b12b20e9484c82cca549d3d21ab9822449a5616320d2f63c11695aca5780764f89952c4e52308309913ea589e93948cbb09b94314c931568f8468931560a2a72484751552341d48922c1d42cc7907511634822c750b31e454a7209c9471d5072569096a5ea1617a1292f4a7176132106139106b1a6e2729194e17352c10e3186d48cbb47c24614ec7a522729b848d4543411613c830b529ea5852d3d2729182d5394dd1f42ceb0282ad82ca8e95873a3e5d8a890709592f5451f4845042f4750a302b58b56c11a3489117c41a8608d1a448a9247c930c7a8245c504518eb4ac28c59a0e1d68f91216a1ce45822c9114aa48164b50b558d1f2ed2946ccd
private lemma k4_4_37 : ClosedState 0 238 (0x8d0012000800000000000000000000000, 0x2816c920000000000000000000000000) := k 8 15 0x4f85699e60810b61cb7a828d80ba2b51b2b6a0811b1a4ad1cc4599e0ba254b155c1f40cf1d44b8d256aca14b26ea3846c9ba4a0ad5052142c0ad46c93a82948252b180de26a828d95a6798221607d42c0390663d93e528c15044955531c254236858504614a4a50750fa03b20c952d4d324c51c46d0b1090930ea4aa520ea2362e8a7039a8e50c34c9314e12b26e34c9314e3d8ad4a444c46d252628596a09f42c08993124a8592927c7d11a38889875174c701f5292245395250804789c922285411bc53aca3284a48b1d40a149c4c51b5140c71a69892b44d552342562ae5753144c093a7a4a4ad142328755947d09887920c4d897929236458a191326210b236458459325682c821646d4d1ec9128449c9f50428449c49d4b2aa4fa1214319ca7254d9
private lemma k4_4_38 : ClosedState 0 238 (0x200008d0010000800000000000000000000000, 0x2816e920000000000000000000000000) := k 8 14 0xf146c26e5780ea234478965791b47cb311f1292265194e13d17a9384f537016ca755491818718c41b6aaa89e85a83e91916b196f2bd0b051d6f2bc4841462ad833c473a36084a924d4b31568f84d84347d11f2b4ab16658824ca32265384987894129210d097a4692a8a4856f2bc0519262c2484af504afa4a4352742cc113921a04a591504af059517032a2e2653d26246c8b44c930992261414242553146c9b19f16528a8b9091414c450427a4e555067c9519a20a8ab186ad450868b19264ab22a5a461170a8aaa595634e44e42824aa969ea260508ad4e498a82859466c821ab195e009e2d4995bc9395e85926028a3aa6221a27932858504989b28d93609924e57848c7502656f2c6579262251f2ccd5
private lemma k4_4_39 : ClosedState 0 238 (0x8d0010200800000000000000000000000, 0x2000002816e920000000000000000000000000) := k 9 17 0x49444d574e41ec45c928fa24aab9260f61572344aaa657808b12aa9a4a44c670971d44948d892909604b985954b090aaa5cd252363384d84aaae1e4712f44844184947d24493019c254714944c8b554caf51c45c4dc4dd172364189103a93948c8d95ea884489c93d4bc0b5aaa9782f4453260532c57b51c9709b95e1660f21261e8611c4bd0933045aaba04f16154c2c25b47564c162aaaf69b9134e5250b2a9624a1252545ca5e1069897a2f60b4a8e5ad7b2c69795e908282268282b79371ec33b1e5785152f26e5e89e89eae218f2bc494bd554910b501ec33932c795e058b069297a9ca4624a51d1b42c2729e8338459069882aaa2a121161164a845835aa6b184aae29e875016f0c61547d12aaa942a0a729182853d05c54b4f49105150d27208d087126488752845b896a5a6e8b91b36424a1725b93219a51855c8304a96a2e499028e4a8ea6094626c930899171164c88991b2c41323e96e6c99e15e12a56d431370054949e8a290d212a18a093d0b39462bc9087880a97a16488c392f0a093d2841d45889349523045c84ac250a869c81acab97b45c5242243389e14950c162af9691d424aaf9228b82f58115f224254d959d1b51d29
private lemma k4_4_40 : ClosedState 0 238 (0x28d0010000800000000000000000000000, 0x2000002816eb20000000000000000000000000) := k 9 18 0x6b0a6a7a13e24e4f49c8ea1ad4b236458b308d01f007d23021b2aaa8ea2249911a458459662acaf097a4224e4a50d2f4122a092723e1474bc01bd792b4af0912c649a824dd2700da2a5795bc0935e46b58d4146c194468955152508d08d162458459260931e2b193e15e23649d4928656a52056d6505ccc7af2568952bd2550521304137265230a349c46c24e4b83795e4980faae93209f49c89a82518ba89f03a86c56b2ba56a2615a8d8b5a3ea59169882bab19160a158c1528d851a4e56a82948226aa95a091927584a11132aa56a829c9b211f52424466826445ac657a7a07525493857a7a90807126475296aaa626a830e988fa044d8724c7903796a459421560d628c8d0a58d629c9b0a117a156328b522c670711251f41f405d24c4cb0e3c84695e508564a9a960a8ade9893d4bc2a61134bca9ade52d3121a4f5230499422c44349eaa24e51f08d25e4e42245aaba9284484e4710fa9889ca4a90aaa3a84e494851a82b180d244ace15528245ac69789091f02384f58c504711824981328693d49c24d2128c4c51352c089916b1a5e59d4327cc70494c124406f09cad28c009c6f2b460a8212a4c94622cd90671490831391342dabe0a95ac09892a339065aa9646c8b47ccf
private lemma k4_4_41 : ClosedState 0 238 (0x8d0010000800000000000000000000000, 0x2000202816eb20000000000000000000000000) := k 8 14 0x66849824e4594e6684988331d29155122099282aa8aa2624dc4c486aaa14b5fd751d427a1164689350452d17254d903894e14b0d42c55520c2b4c119a55831c6aa3e0ad3048f9260a10571f45298e58966056851d791f56328660814345d4933489014745d4925450c505492b52908d0a1a824fa626c824478a4a2d40b2255412b459412a568cd5246904aa524c4d933c1493352912924c24a6096212204d57d1f33cb3067a4a05351f4c5712864f833c6ca8239d4726c19e92822cc119a5689f2ad1b04984c8c1544c7024c24db952caea464bc51c8d8c70518ea13d504ad24c20c52d5526d3105055548c9882468ba96518504c726d393642f64585452f0d948cc729c02d4990d9126c3aa69892152c0ad61c365475040d928c6957d1b33d13
private lemma k4_4_42 : ClosedState 0 238 (0x40d0010200800000000000000000000000, 0x82816c920000000000000000000000000) := k 9 15 0x5781ccb133c2540593648d2f45c94603ca5242c89162528588af24c0ce254b11b208aaa613628ceb4dc3651333c15e9b92614504597a8a9134bc96a16aa84684494a19e4a8529260454892f49712a0931aa4a842c6c92a5e94611723422e5e8cd254af019c8d0731f49b03d15f09282a2088919c3d92a5885881435cd154945310b07a22a6c8fa50aaa3a80755e44d0fa2553d1230114975152515911696a160468955149aa462b229ea8a5a6c848c89ab21374b5510950d583b1ac890468d249a5207b1641aa8b97a25422ebc845d792522c96212952ca115e6c889825e41ace3389289787759c8742d6309183ea5a9e84f523091a8a928a5a5a858515230a11551f45ea5a6cae24888988996e22ea88a5a2a25a22ea19b213d454928a59374b50b03ea7a24a4bd150a29152269789788b4b50b085a5a6caaa22604dd8312d4b1d62b8a5813ccfa969b9261674a40951414956719c09a1e98e9791342d63042d2d06ca1644d154bc988a781423aa5e85a4ab893e19e50407d116a7a6a8a8162a8a2e53d2d25e1414b40a0af64da2e8a818e849153652f50c2ce448b102824a517604a115e8a81ec25e1d8732c45792a6ca46091aba5047d11689a1e15e06d28449a9e12eb9913014c9111250816644a4a57821637a8a498ba089246578a119c0da499820da07327c4989a0931224185985993624c4d093224b10af2e406e2e8c115e5280da29884ace3381789493d1ed172848d08d042c910c22c8892942bcb935414a2bc93334bb
private lemma k4_4_43 : ClosedState 0 238 (0x40d0012000800000004000000000000000, 0x82816cb20000000000000000000000000) := k 7 14 0xee5699e07321e3b96209495a4b88a83083684f15cb115629e56a1e498858194ad13e026eaa8cab59292b450a964b822c7b0ba12a454b104ca964f8a4895aca56a1e16229c1d48489594eb289549cd90a3ae61734a4132b9a5e879270595474b45544b4a0a8e09b18d6f4bd4301321555d0d94552f24aaa8162a3a5e87a26053a8e3383389927d0b31c4b4a5849d4916728696a1614a25a56849ca1162488679829b84b4914aceb
private lemma k4_4_44 : ClosedState 0 238 (0x40d0012000800000000000000000000000, 0x82816cb20000000004000000000000000) := k 9 18 0x3ac60829d490638d60418f62457310b4acbb0bb18e53a5a2d83a8990f209f0663081b5412120f6c29325d92628e244638c10750a752404e4881548310e2565cc7b02a932339761326383c8bb16260a5a2d83d899099020d85264650be5d822aa08c2424c124c26ea084389329c8495e2c81844545598e49833859873504af2241474aca984ca16578244368ba264bb03697629c1762a83a8f22e98e5083489910b06749c0a751d370a5a865cd0b4b49712524e4585d41d44bd4f14e9693209949c264972442268789490f52c8b36425237833d3d2641b4289622c64489492708b29e29d2d097a5a25a95aaa25a2a645a1e6c842d2503a9321bc5503686f42c8b284bb092aba49c51d2b0931762ba22cd954c4aceb2bc26a228858de0771944d46f09311e928da0ca529825689e94709b8b495126445ad65050b05d8cf106a393743c2ec27a6caae0a98a9b2a3a96221650d690859b2a4885ac621652ca1a8e96818c990aaa92bc8458365492828994b51d0f037214e32889912bc9322c4d915e8aa5e0454d95e45154926484820c3048b212a58eb5fc45496a862c629a514994dd270a09221cc2bc5d896a162a80d2b4a5a3a820d791792c209a224452c42bc5d942137134c1514176538612952b011e2c8aa508654592c40b2588a10568a149c89889a1eba8ea14e52a620a15541d52d1571594b4b1095a5a5381d4ad16267815951c752ec308554a392b2ec4ba8a26eae89693749d0b05044d30452a2a9291a092a265881ec5b0ad22c9308a845aae4b83c88995322c12f4a495a9684a1e182256286caa1229d2736425eb1927043c43c1f11e8a93225e45aa60633644246c9291cd2b2bc4948a8a28b1a5214a8aa6e2969392b3ac95
private lemma k4_4_45 : ClosedState 0 238 (0x40d0210000800000000000000000000000, 0x82816eb20000000000000000000000000) := k 9 16 0x2e92d52c0a14944b5471d451cb783e8670f63193ea1850ca5aaa1622e42e4671151753d25203d51d2507522a0ce5084f8539065c852d632a47d05d0ce0a78aa9694b2ec4f94a1122523a8672f51f01148d2c45e82c48d17ab18538234b10928ba5eaaa3a89686512e2244382825594558ccd91a5da4614a14e10e2f4528ea2ed470a39692f2468a526427c7b49c23e091ad25554f0e7505151d426e39d2324e12217d53c3d05b9164aa5217a08f27c52a9e07a4ca3e23e85912053c3b5bd2301cec1a56a28a794319d51d292f44d49e84889194319c48c9a932a889ba4e8f8a891f24ea494e132256aa85383f48c1414ac5152726423e23eb1886489ce5d99a1460a351cb89220692346693e034a4a1c95a09f2449584956725649d47093a5a2bd0b092860c731360871f4668d62b4430ad14d4312d2862129ba468f94e0b605553548c5987e16d1f08d15a5797614a1344b49aa3e13548caf2c4c10a2a4a4b416241825c4f4694b4ad4dc0c12b446a5a938b989280672ed675cc835ac2a42c4264538ad3345d906b184c89aaaa4b449d6b022cb9182aa9374954347ccf
private lemma k4_4_46 : ClosedState 0 238 (0x200040d0010000800000000000000000000000, 0x82836eb20000000000000000000000000) := k 9 18 0x42c27a968b5932096a8e8591329ca302702685395ec391a0f60611948302aa7a54422e9e94761c270598ca2e43d0a3852c6102aac65b55128ec384e13e29c4d4a890961c4f4a3ae21e89a0670da5c83194e10619446826c6313e3386d13427a9694b16d1f02d96d13412d25e4686d18cb92bc14629ab887a4993225a54445c7b0670a894b264488f625a4f48302a29e94b4b45b15ec384e26a2bd2f294bb0b786053714e45c731452a56309922ea58264550bca5ea28468424a5a3e5085352726408d10c989325492a12928a8483c94e5e89a8a3073073425430348aa92222d0952cad2ac063264830488ca09b264164b120d4503193607b116318831340538c620d8709c8935412632864cb084f49929ebf90628e53a6a0ce22c1323294eaa95a5d85fc8ba9612a5a404caf2499aa2b50f2a29a88794b4c513025aa39760d528d2714d091937235455e49929e859b2187187544bb00a4bb2640da2a4690ea56822c0c8424611cc3a92a21e544990878a8b26bc85a50f29c8487a145550ab1e4d923e2c60af62c3642aa4c87394a5d85395eb1aa221650d2702657124c64c26a55a120930dca1a2e6c848cab47d4b4f412f246559b20b195eaa93742c0208521791340aaaa3a932294bb514048afe9aaa20932ac20cbb52c1654254b43d2905d9460bb194488ad5946749a85bd0b05cc4d264bb5148490f2bc2c617f17d4b026a8ea297673a826681e58b05db161586d051a522ec48d0b5cc26ea285049a97628a58aa2151504a6a520b7a825da8e57818c26ade0875c4b4b0652c0ca2441841947b0e65288d2ec114b15441271ac5dad628ab882ed6b5440b4578bb5050b4b459409b1949911a6a8234bb156a68488ad10904bd79554b0a264aa6a12a948268234859464aa8a6c8a58a394b4b452d2905daa249d3547cc1
private lemma k4_4_47 : ClosedState 0 238 (0x60d0010000800000000000000000000000, 0x2000082836eb20000000000000000000000000) := k 9 18 0x48c03189e9693222d4b03f11e2b264c75025a9e9495fd712b248a4e04e14e46826d730a5a7a49d1f054c630da0aa51c4d5ad2d2640994b45b294bb048c8aaf24c82645912a28e25a47d631761e8ae8925395e07e25aa58af08b029834afe458ab49c24e013afe4dd272c6a48d2518528ad2bc6b04b88b1f42683e829296a4e928952b425a504a308d2c64593e49824651c930f65184b54928e5152729c1941321948709122c5044b5250552e48d1bc354114528969aa4380943295a4588d1b408a1545908724419414cad14eb181b4ad5c47b2ecc104dd3d1374a56509912f05752f24eb1a7a51d7f26e578978578264bb18722d4b04ca96565274f51f0a2897a524597a668174a713214b44c9b0a517a1b9294669323549302f4c9a4eaf849d7f17f50d2d12d52ca314328222a22a89a5e1152845ea4a47c1624c82c49749453a5aaa8284a31362ee26452ca1030e508ea29d1326c1a359c08913d6f50d2d226454a351c671430b7a2a9791f08d11624e24ea48b9a8e1471460fa4dadea1a4a1162a4a74b40338c605b154a35ac8b12d22a23466932a584957f0a3126b788a84684994a9693151c0be9682957f4a54b0690138ce50a5ea093e028a978895cc518c696822432ac6498a10548b94b42c40963a8369722c51f0fc19c09618c8b1b427c28c4f8aa2a46f2845040ba4592308b49d6328e4991a04d1790b31342da3e0b1a7abc9264c9aa334bb31c4c40609aa1528a946152152a5936ae8fa0a384d4bc98afe50c286a5828c7507527cc712d1751d4bf976b580568a21faee21d4b53c8b048d4b04aa2aa2a5e23e514a4a4e34a24e44c8d4c425c28644c9752c1470d6224d50751f52d13749c4c51328c0ce106468d54b4919272ec09694b5248d0fa63936b582b53113148c355270aa94d4bc93a2aae821c8b12f2ed4f264d9025ab38ce3491313d2be15f5249b95a9384b4a7a3e145495272eccf
private lemma k4_4_48 : ClosedState 0 238 (0x240d0010000800000000000000000000000, 0x2000282836eb20000000000000000000000000) := k 9 17 0x4f40a8aaea09261512ea585734d497a2a058c934f44b9168f855d23054d4b2469e89e9154bd1f2ec15722c08b26c5da1ebaa5e0a7a869185da5e8a854c9b0a3a965d858ca30b752d2305da2a55d2f22e9e850d0f16f5d42d6265751d5310269322a44541535ec9b0a72ad0f048d792654b25443cad4d4d9045926026450af6879266c822ea59b20932829a92f454a301342641f84d1654b4f49a822c993641542b88724cbb35411a22d47092926285151470bd1d4d90508a52346697605b22c28c550368d92ec4989a1462c89e8a105da5e0d28f8aa050b0e97854aea3a8918142b494122d2f45457525234058aa22d92621e5583c9363e887824d512eca52643644985088a9462cc8b0518d923e4c88f94a5d8264509164d9aa14722c0da50852ca10c3a8e548fa14b264d514a4d866d2f03d11a335230aba7a2ae97a3e11a5097608b3341f4b112f16350ca702b2ecab19c17a5385555147c22a518b30494a728c59ad624a4d487af64589293d047d4761d350919b22ae8fa5e5d84f5710355714f51f014d734553552c5d31c54404caae49a2aa0812abc9b22c20b1932b99268a814a5daa28fa6a1792926c821e5da92505572ba0a68b2aa85354f26abc9414552f062c2d926a588a853ac65182c69aa2a87a6e097a3eab8a1a2a929821251ec0b2aa97614124c51d3143ccf
private lemma k4_4_49 : ClosedState 0 238 (0x40d0010000800000000000000000000000, 0x2002282836eb20000000000000000000000000) := k 9 17 0x5698231c2f02949509314abe99a44820ca198e03d9262dccd18e9494e29628a07e2bc950e71f54108b08358cd50a1a1e63824493305150a892d0a2a5e4d5792ba4c88b01451ad7f5aca5ac64189e943012d7f52d5501aca70a7554b3afe4dd632440a2178bf95523422cb394326e5e95a6c8424b98f612507e438738f69784554f51417329e9e8aa82696353ca5a3e9782c48315153d452342825152506508f87e5c94a1414a4ad30429e0872a4164b15fd450a2a2a0c62a499065284a714b0968ca9e852d4f1554253505f1d4ad364112538305350591d4ad13d06320c0c23185929c134af05928c990639ce1065794a14522420c20d7f23e1792666829c5a4a89322453d0179329884f4a715e0230268652346318ebc845883041a6abc9411141346c85e4c84c99a15e52a5e1352e41ec4594e609aa5d82b49304554128a469760f623e4484592611f21c20c2f9265d99a050aaa3a8928504a2a4a468cd2ecc70c712645406115e4c89a224bb354b30610ca04d24c4b492976468bc896a1e3e84589a9254a4ad0b1a7a06d5a44f459d4b5e5350bc9732ec50ca28a5a7aaa82644d09e932305794548d022c8315a4c80834f49891f10c9910f29d6b0a1a6a5150925428a84819c7929cbd36427a5749904aa528484dd29115504ae9260991b4252bf9165d83390f1765399a09929466824d4b09e93547d6302a563234bb20c2828a810c8306c932054a759d0f31cab
private lemma k4_4_50 : ClosedState 0 238 (0x10200d0010000800000000000000000000000, 0x482816c920000000000000000000000000) := k 9 16 0x24a6d88909c98e1174f45645c55507d4f49ca8e698c12c41463346dac619a33d6d06514a14614e488b11f428c58ccd1b656a7a26a0ca1f4d519e5c8294bb04d4a08fa3898e0ea2b4cf49414e518bb0a5a8e0a7555351250752b54126e608db05a8a51d4262a58a5ac629810cbb14e518a7a366382feaa95a21633a2183e8895453d335730c10c127a4e4c7066a7a2e49704f49c8e2638c12c416a14a6d82347130525018e3559d58c4308b9630eaaa94b22d3d04c98e04c9165c9aa9882b48b4e4bb55c93019c9913514b058d4f19c594f4b92ec24a9c842c7d4f40670751c47d2c431e61c8d2e42eaa38a9ade0c2926a3aae9885ac2ae988fa588b54e49aaaa04d88b5ac990338fa5a82c5550458932c4548fa132528d54f4085b0e9e8fa9ca966382628d95217b1644d49eabe52cbb33c22e03887722d1726e4d5552b407552c8b17611618e498a71f40a55943d0bb1a48905b54b22c954f4cd14b092976056abe5daaa4dd353051f12b26e0b14c42c53734c22a498a735409c8ea2725351f0538b155429c9f02241122c7551c7109f3553131cbd
private lemma k4_4_51 : ClosedState 0 238 (0x600d0010000800000000000000000000000, 0x100482816c920000000000000000000000000) := k 9 15 0xbb61c670a7b0e2e2ab9169789c81548d5d5230468b5604063ae65a8bd66407d6d45563d2f34c19934c26458a5e47c750a082ea87a826858f2a69184c89bb421796e4a085d579272dab1e9791a6c89a84992323e5a8a085e5731692ea879234d44d410f4d58722d3931c0ca1553523e26e26e2f6a08b1a729191b2342729191b1f4d905547d5042243e83a8bb2d5350b296a8d9a6b089a87513517d0cea829a91f4e4d90aca861a610f2966c83a9a6a1af20a324c21e4c8c1364364cd1a6a085982823647736c29cab43c2f41711650b284d304dd6321ebc9469789c89747d5525448c594071084c71aa5082ad5f26e8fa6a0a7022cc7284bb4bc0fa608cf09ba464bc595442ec14629a1ec4da1e12e5dae65949303055f2ed1f4d5790c102f4c71828793748c1125e8284c49512b2c3853a9a112575430bb53cc70bb3052f554b9018e5e9572deaa95d5c42aeaa8638d35654f078aca15731c518d3554147614aeabe48d5950c5642d45eaa61a691a7200751b31c1841943087936c4e4cf2d40bb1c57507d58c33e1b6468911c44aaae609261122ea4e49b02349955c1b454a720312357531ca150525031c7d11e9a9250cf80624d88d112c38ce638a38b49321352652f171494d328456c26c698a31f434c950910a12ed8f09954c141234990488ce3eaba1521411950915058f234a10912723e86992a918284d5051ac64aa6a6c824cdb06c9b60528ee6d8a096663846828489364bb4bd57052ccd22c52c2642de52c6766c9b0538d919cab166638a39230a114b246638cf2342c6449aa0a894e2cd87334bb47d3d
private lemma k4_4_52 : ClosedState 0 238 (0x40200d0010000800000000000000000000000, 0x104482816c920000000000000000000000000) := k 8 15 0x5d93d262b982e4d314358c1f49785388d2e4554ad1a449a920712468580e297a166997a2a60a3aca78885aaab1842c7501aa3e5388f85e916bd81c54714745c10b5ac8b10b54ca7aaa1652854161c4f429423ea3858aa6c39e210b048c8b67d1f0fd5501c543294594a15056331c0ce50853c91a163a851c919425d9a60599760a324cb5162aa99e9c8af85048706d8d3285472ec15aba85d8a09822be5ca926782ed350a4a6a26a4c57533c78a3e8d845c3b9a618e54c2d45e42d8833c40b6a1aaa3b8488970e208b25436d9304f9b646c4309915c7709909701c8b9426982726d8c13c49351c15646811a4598e34ca10711310a1504c71b64986084f8ad2340d43c4295410f14e4db0713049302a816a824e4470ae0990e622cb5141234c70b534ca151c1411a64687895a6d85298e9e9761492ec11b25c9350c0872ecc693929410e20cbb2d42c64e51709351d55022c932c69c94348cc747d57
private lemma k4_4_53 : ClosedState 0 238 (0x1000200d0010000800000000000000000000000, 0x504482816c920000000000000000000000000) := k 9 17 0x5891b43c21e5a851c972ec9315115228e4f408b5054723649976ab8071184a51425da920b09422e40b1142c3916aa8fa28229ca5093047c85b42aa9165e82847911f4d448c3e8891510f2b785d9725280fc16245972285552342a24980aa8f2a99261dc75284b5264154142aa8ea1b623e0ab61ca1172aa8fa04d8872643f0449760365594214e3b94a17609b47c7d04d8ea5096a33822c7527a11617752d4942c284529765198e11b12e22d7d16b5b45b428c99025dd70542968791b5f49e86eca828c9915707911687b7aba8264b786e18e1845442541d0ad5bc990a303895a28916ba8ea0f2151234650670508ea4b84bd5107552ca314b1392963884bca9a7224607e4da96c7863cbda720ea3b64ba968591609b43ca75ac0e22b48d0bd15a458094c71622b47d57421656812e45843976568a155d415540a75bc2654b43c8d8458a591b5045395a9a9b20cf8c21b4991720d924ca108794623e14b264528e25d831ca703ea726c82645553907552cc726c2242245c8b204d9122e4991b4bb61c670639422543642728585eaa61122645aaf66390f57442c144d952c0499722d49913e5daae4582e4931410285416f5792de6c816a5d9328fa366a8a484a89913d55c2aa4f427abca8eab8ee2f4b10528b5284bb03540e6588a32556b22c12f554a8a721624190f0a582b9422c547176bc80fa519aaae9320b722455ca594225541364d30b90d515a3482b44dc0b631a9646cb5025c590ecbb5cc93028d47176152097146aa8fa12e2a4235ac36c54aba4c85694b17946d4107729cd914b15305d96aa592e0bb57d1b47ccf
private lemma k4_4_54 : ClosedState 0 238 (0x10000200d0010000800000000000000000000000, 0x10504482816c920000000000000000000000000) := k 9 16 0x194041a3e3648d11f0aa4c99a0d3154b155461427c59027d551641a54923430a5a549264d501568fa96638d329426a9791709747c47c34c51b1216233c5510f045a9e5888584dc698eeb594612b5ac4ac97aa243ca73642826c8544d90a342d2f22e47c975540559b23554b22c45c6c866895891ad66cac65180ce4c88b9232c4d934d3d25451c08d61c51cf131c3c4d547c16347d7d2da9185b4b29b295829cb518118163c2825a8bd48c95a160791870ab1e44587e63a3e2de4ac4bc9aa3e10b26a8f92b22c10b1652169585bd0b48ca317633828c2512212f23e788bb09c28916b18bd9410a0863a165bd8f4bcd3365550a3a5e10b5552b09792b08d1c4d904d98e0d531c3a89a01f4f165415589554b12641aa6c858d8f31ca75ac5c42d2788364d308d2ed8f2a697a9e11634d174f419c6c8d503a83383922cd906c9aaa7863853d8722ca74bc28c26a5394f3646da5608b47c95a2ea49421b219a21e6ca5e47c24c5ecbb061d1f24d57047c3732a4a826aa797629e2ed0b10f4bc9591761cd90bd97643cdb22c12642cd902648b1228f89301943a916aa9b20a78d24392f36c6797616524c2f4216a084a94e95885a4628e8b9b233ca358cad
private lemma k4_4_55 : ClosedState 0 238 (0x200d0010000800000000000000000000000, 0x110504482816c920000000000000000000000000) := k 9 16 0x9185d823e2e98e36cb546c2d251cbb1652fe1b2a3a8214146c91a1e246ae95a2ca47c31c8794217605cc959762c54b46c9192616a2ac1822caa28faf25c8608a897621e19d544a592a15d5bcad3640b193729c4dd93151674d943c64d4b4ac0a8826ca75bc9516f2b50f169574d94bc18e5d87d12a8faaa0a9b0ea38538d95bc176538d95442ec15a334d943ca5a560cd2ed1f12f050ac65a54704988751c28e568af92f0dc8b0c26c83655f0a3136a399e0a12c65d5470b90c119a3b828e4994a334bb03294210e4a8cd3642e51f5e49946d490cd19e13e23e4bd630cd08baaa41b0e638d31850fa051b6e0bb47d8522e4699a11f234b101d49133535063a3e12f615492948903e8b194a638d32e41171dc0af96f29c8599a9592f58ca32541461b269a8e027ca393245c9b15663837844828575155172ec02acb109c41aaa3e82648592a2accd14712a6c9168f8224cd045d892fe498ab00dc7d2824c85e49545ca303546545cbb3652b0b8845aa6638d51170cd1632ea4996f6e40b75ac8b08326c5da3e0d21512d656d17255ab3652352c28ea58b7828cad099354d94bc18eb18114ad0a307d264d53652357418eb48554c71dc12a6d8ab3640ab1aa449b208b06f1d48d14a5097645c24c0555a517117224bb031245c9351d4b0cd22eaa98e1566c8224bb3551f55d3d
private lemma k4_4_56 : ClosedState 0 238 (0xd0210040800000000000000000000000, 0x2482816c920000000000000000000000000) := k 7 11 0x1f8ce53830e5389f19c47aaa12e14e3388f244548b2829c9114a9a8234a714a13e020c3f2943d29c6711e9e9120a75d43c5352720a719ea8859a420754bc91a2a16a067544974e55503c54329c1562f26ac7329c670678ea47a7a4a81669793755449c236be87a0ab135611630b555d554d427c45822c831630e69094e9e8358a19ab29c27a5956b02daaa9696d47553d634e4ad
private lemma k4_4_57 : ClosedState 0 238 (0xd0210080800000000000000000000000, 0x2482816c960000000000000000000000000) := k 8 12 0x13103d89b5ad6704791a3b82a45591a254458c612a12a4583695a2ae4d412a2aa4a2b4b50a3916131554b50632b469019c8b2d45b02b83e1ec19c4e4775ac22c4c867cb9147254b508b2c42ecad55d630134952d42b404d19c952d45d84e15a0b915b25456aae1a35ac972d4775cc8317b04b8a968c631550a713d2c4548fa08d1643e96a45826d7b0548b91f429c29c651725a82e57d027ac6132ababe0aaaa92a4582a48b18c4d012e5a8a968c630555252d413d554b19065c8a922c6917709a96a305550b51729684a4950fa292968b1853b3eaa8c9a6ec78ab8788a4a6a4a41b8df845aee33ac608da169293d5c5a31dd43
private lemma k4_4_58 : ClosedState 0 238 (0xd0210000800000000000000000000000, 0x2482816c9e0000000000000000000000000) := k 9 17 0xad48c48c8b1712cc04f8c29693749427cb91ac09f51c5692224e4d45292a0a3a4e9282695a1320c219d8116942449494a4e252a888609515a3b8a6a185454326e9194e0da0e6328b9097a4a4681b421cb34945395a5d8398098614d40b21d41663989aaa812c750670e6aaa5a4d4ad2c40831165c819c4581ec990ce22c492e4608ca07a04c8974c47103d284b11823aaaa04bc3d5549e94214e2aa4c9728a8a385655550c4853d13d02ec2542453842555272bd98f0f42c2848aa508a193d156548c149413929e1162d83f6555508b04d27c0894d44d07e53a7a10e1cc21c18c39a8e07514c31a723380e22654318c9f2842f218c9f03494e4197224a0234a758c8313e3d85d2a42e4c11f41ac14e2e8e61ce1ac1bd075431cc6708d0e21643a829d3d292508234a712d1d5254e40c61ac711251cc1c43986b22425c25c65053a7a5248900887e07e319723d81844f48909187e38a4a439760fa51c1ce928b916c1cc339424f94a1310672e48d020d731ec6093e0612642341315cd231063d972284bb01746118292822ae08438ee28e4e527494650438ba264a11d4176509625a8284448ea0b125c2249b20c1620d24588d28429cb9097a2a448ce04193e2854f09891620c4c48929c142116858ea07922c1843c90653873891aaa58c89494712f4c7
private lemma k4_4_59 : ClosedState 0 238 (0x20d0010000800000000000000000000000, 0x2482836c920000000000000000000000000) := k 9 19 0x4b817a4b9262ccb50a104a9323a84c82a88d2e44a92626caf0a71b514b4f407b10629ada309320b614e11b4c49ea5e4c9120ca0b510c5293209e46820c9902565a8551a49914e3d843a5e3184c8da5c97613607d29c1acab1369c8a188b029c9316214a2c53d1f40a64988b28539164086b79430389622d48b022c2848d14a928b557c5ed232cc0f6b295924c28416a2bd6b5bcc385a868ca114ea187b24c04c13221ade25a4e57b2cc14e264b107d2d48b55450c2d4589161315e40bd92e8da5a92926a38ea0a1172aa82aa968c628e54d3d2920a109d3949415318c5b1252124994a13204e5252649319429614b5cd310a592318d2f2e47b019c9ca4a3290e5a829c9902d86926489354bb16f09b1569680b50f5632d6458ab14c5bc0990bc33a8e61c10e5a825a52d734bc8d2ec2aa97956b18c60b7a5aa194b10912d4947124c9f31c162458254b124449c8d952098a4e46c8b2d40fc388b915216727a52d2d27213929254d2d2961f8494631a4ad05ca9614b2b420cb94c49c96a0b52644d9aa5d99e0a594326e968a1a5214f4a484a92584ad12708b19330a3885b4ad1591c49309b18d2cc54c07d54d8d124935242e28da869692326e9284946b061cb529296896a4a4984dd2924a919726082a69898e18e2bd790a1a924a5090f112ea784c4ad14b0a11312341c4bd31d550a3a9646c9522c07529e14929e989124c819471285551492624a425612e1549918c52cb1916aa95a0c600ce9691b4c4712649b354bb01691548d4b4116a492a849566c82bd39025452afa0b514a5d8ac95eb6822d63097b2a5d89ba96aaa72286286b0a5256819c8b029d552345498e49c08b5ac64551212b1828eb5b0e9385ad8752c8902a48b52c14c33a4e4a83c410eaaa72424bb04197630e45a9608b28e564f149cad4f4cd
private lemma k4_4_60 : ClosedState 0 238 (0x2000d0010000800000000000000000000000, 0x2682836c920000000000000000000000000) := k 9 17 0x3544b4b712d2bd4913105a97352c9292d5649793e0968734c4509b205b2e4c14ac0fa5084957d30e63829e2d56d2e430467a4a96820cb952d470508b21315ac8b0aba6a16d1e2a394933d250a495a1162520874b54726a60a4a285630b524ab984f84f88d0a122d6307115a4942b41c4569b211a678cd22c02347522c712b4508b20e20e24c84c91663aa62981646c8cd59c0991ec6731c57c334116338de1b273ad611a132638264b93547b58c11a15f19c9916400586710c2793216a4d91a1366a98e08d1aa4c9b23355320c30ea39350611252341ecb531c2b4cd12b14d2a6055d7354d7131c67a6214958d2952c5b41472656314b5b44ad3153c51c4c4a498e12e1b4cf4952d06696a494f124cbb0ad12a18e2548309504ac9a9b231c83286bc9321422ca5343052b25ea49214243041291ccc118eb1860858abe021952488ac98225a63ac6a1a4a5582ed31149304524cd04d0525431431769aa4a4899e03359158d2914905a88318233d5349535003f264712ecd519e9885884948912555d63256a1abe25e5242a611a5da92928292a1a4a11a5d85484d44d2ecad33c1632345a9766384482d52b4c4d54b4b3
private lemma k4_4_61 : ClosedState 0 238 (0xd0010000800000000000000000000000, 0x22682836c920000000000000000000000000) := k 9 18 0x224cd04592660a4e2be04b2549a92924c26429c524534a192a33a4e2c649caf36413549cad304ab0154308c64481448b021202ac6c88c6508b113d12d2645884f4a5906164154128208848ce2bc9912f2ac63554ad090853a5a19c990a7084892245490a74f4296969350b397b296a8834a5a9885b5511510b584e9684316c14e318ce9e9324481322356316415e4c8b1aa211758c0f620c990c993234aa69680f64c82244d27d6303d93226d5352c631265c9aa2124a412129c4f9e229619158ca5aaa46819c3891a52823c432453d010c8494a2ac3f0458c616f21c734bc116132438c61af18c369063380d44d05952c57d2723cad3341ec4bc9a8a5894a924d47307b24cad304bb05ad551d41d45699a12607124c4d4893340950e249a6a6095e1260f624a45c9322a04e5255ec9917b13225c8b050af64daaa3a89281ed2555c8331c03f10e6c8cd55c0aa09c8ce4c92a2f4d919a578538d915714b4f44bcaba4a4198e5582964e4752640c64c91213956c52c5553d18c08a916328e23994213152c4f456c56c538ca09956c7522c4e42fa4694e2caaa4d4ad09a9315cc0862384f04f5251944bc4c5713365c87e4c82c8670e60650e23d8494711cc3f21c13d0f4c687e0a8a5e3393244807e3193207a09e13968c3f0364c8f64984541729692553d2f0b918d4b42e45ad2d58c2ad4b4f40a11620a11946847526453ad6495554c41c41b4549429c91a0c20ce25a11526465032932268f60a91a4832e41cca12d4c706f15714f4b49904bd51017aa2989324484987b030af24c8604672342ce33819c8d112aa823427a4d5792646758c630544672648b8da5c9aa06759c495570439720654949695a3553505552d2e54b30416b58d5129616d03ab2aaaa722969e9352b4cd2ed23
private lemma k4_4_62 : ClosedState 0 238 (0xd0010120000000020000000000000000, 0x2806c000800000000000000000000000) := k 9 18 0x2cc4341b4429622068595e10e24a8a846976a083a5450a58ea86917031c9321407a5792aa8804e9aace09123c21c9b12695849a6206b46c2bc142a28d55045fcaba6a2ae98a1a0932ce093235592c4434e949443445d4b20695ab610e08d544aeace15f046aaab3a563a50304d88d54427675a56495174f4bb0338b195521cbb09519a1592546690e10a588d52bd0b059c871625782ecb12145e8126cf857aae52d55091049962428a12ec2bd634351548c2362c45b93e2b424698845c91a7686885a565784ed231234c42c52b1593a4bb08d9172c446c22e58a1a3a4a113663a1e05d96242d31024c8da0ea383b84f557272a384f5392ae9b8a3a368582bc8da161629d97692810ea3886850d394953723658a2e0588852845ca6a07f13e58855571282282ba89d93758c058b56a3a6e505392542dc4ec2169bac24e4b121525454d300547d2c425646d0b0912468a99a12323611e03f2c4678da1123c84f144142588cf19c952bcab
private lemma k4_4_63 : ClosedState 0 238 (0xd0010820000000020000000000000000, 0x2806c100800000000000000000000000) := k 9 17 0x1761f47f07f2541124094611a28c9f1565c82e49f14b2dc5580c71bc891b25581a422a878f107c6f24c21e2ad4b2dc85043c370f11fc5708940c43cab04a56319c93254092a7a36c411ac5182169ea4a2141f04480c9266386c95603f1e2359763385988194b2ec8b23422e08b58d0d1ac22e8a92d43c11f4f4893c4d52a422c24ca910721e454a3048a1a1722524950d45c1229289285d4ed0b045c85a1a9485ca4a0545634ed0d03788752d1f05d42d2d23452c988e943c0e922c92a7673976037886aae5da760378872ec51a5a4689d81ba2e22aa19a65984a445826ec1a2e69a9614b43d032dc22404f2a46f43cab2942040fa1a82b27c4980dc5728c11f1048d00e86f4542a50b1d423e6a8a52244ec932cc52c1128ba065b8548550951463f97200ce1b46f1169e8ba52892842d2526228c5d234bb08491218e499565081167489694281842c7943c4ec3c89113120e4481e4224734dc15526e3f8754ed2545409f142a39374950b34c0e928a3a8a5926455290a59034b51f31c4348593b03090e10b2944d9a62852d10d23e7390f2ecbd
private lemma k4_4_64 : ClosedState 0 238 (0xd0110020000000020000000000000000, 0x2806c900800000000000000000000000) := k 8 15 0x989290934844c48682625154b27694a1e1294b41bcab82764f5890a4b148c9580aba965296e9183f861d3b31ce747c176958262ad9769185b8ad98e94a1e0dda561520a50ccbb48cb740d6b22c2aa8581e44fa1e32a44857a164a82ec498de055a5227a5d8de448858f2528518858934a40de5297650856c3794a08d2ac5d826e819212bc8d8de0d63ea1654a8209f58c2ba4b5731369d896a5648c0b1564a1a464dc2a69e858d47292759434b4908284eb08948d5747c1467384992d052a4273824ca517aad976142176738c68a294158d234a42ec2925654728696a3e8d85d8b326e0ab8a323654a825580feb19460851fc294872ed2342d2512308794a285290214b91422452924c5640870dca31363a81bcaf11e428152479d611e5189c98e91859d3728e0a318ea8a721472bc63a528784e5472525096215e1d625a06d214a343cb133d17
private lemma k4_4_65 : ClosedState 0 238 (0x8d0010020000000020000000000000000, 0x2816c900800000000000000000000000) := k 9 21 0x125058a129594b092ac64389c892aae5789589582b46f0fa98a360a958c495451092366c8639269485185195a2bd0b5042b616247c2246686c9520b21acb10dd4b22c06f2b4364425252c42165897ab18588082588aeaf853d3d03a95201f0ae379621525b9b21851535ad3d2728fa964584eca0ac61415c4515292a42ea989b28d8fe0d92346a88593710b1629c844aba92828207ca90dc4a42254156c2c58713947c8b08588a12a2450922e12558c2a43a881564ba84889c88507c5c96211666858a423786cd5b2163d8216468fe0f213922ccd3646355c08d16ea09352b42aea093b58d1b2bc28413d514d961ca58214b10af0328822e49311f224a907909d939214b128416260c5728d630af0a147c1f44f4a1084abe52ca32c55531c01bcd91629c8cd55c27292ac65784942823eafe0674f56758c0b114a2b525212b194b15ca321d2312304309da4a42c1f091a4a5048719eb1801fd474f55329e8f82a4370d92b61b2c391f1fd2352c8b047d234940d62a50b04aa7a9182c4bf91f48c8b0ab96215d14406710c892a53b09496295a4ab195e1494a42a531012251cad55cb1a521312a458cbe95e8fa4a1290988de8595aa080752b46691224d295751b0a58b59161574f4514ae93923447c854953b058b0e52c2242a49305d08b2c4a1146b1a46639e203ea6e09b1371fc554af51d251251934dd172c40a9a723f95749415e15eb1a4aa3a1618321c45ca3a42a5824a588bd1251252c45c90e1e2504af51d1b34c13d4d4909232c43269195e0b148c8f98e0504918a2448934a412227d4142c3c51f46cab06712234c05c8a2518a919a8d8d322425291828e51a4a8d827255d4703f86751d21236a99a65889492547ce7
private lemma k4_4_66 : ClosedState 0 238 (0x40d0010020000000024000000000000000, 0x82816c900800000000000000000000000) := k 8 18 0x1225b8aaa5a0958b6918a12a40b65b99a2462ac5c8750b0a52454b100954dc7f4a4930ab454cd03f88b27c67831a3f8954a49892d2c402760c1aa962629196e6ca1e094aba544b108ba7667848c45424a1bc2e9622b45c8fe0c2438ce15d2c4e759c09d8fe91896915494545092c46c8cf4dd6300d89f0b08ce3f8872c414248cb13654b28c2460fe558b32841fc21eae9b25488b8b185450f12558d6110445c26ab1a462996212314cb931c0fe08b2c449a5a22aa094212925a588589154dc58c152b1a124b51f2567381fcb915513542421c63a2e095b1a2b91658824d1f2b5233ac22e8a8849150aea2a92845414d2d24ac1a2e5889b94b2dc1552c4532e4d3
private lemma k4_4_67 : ClosedState 0 238 (0x40d0010020000000220000000000000000, 0x82816c900800000004000000000000000) := k 8 16 0xa181442557f2b6a5a524b41421ac5d0b893d2a2b59622126c82b53d09e98e306a3ad606b2ed415fc2d6588cf50c2b62c42844f98ebf8295652ba282b086c95aab887887ad6a3a521854a5150598698e756ca1aae1434b5474953b0a0ab61b704f4ad2ec244d96954b028d3d25258808a33ac65d9cebf82a50f0cd2ec2c40ad2dca90b12343bac2ad847a86ab8b582b86f4a416ec5aa216e18eb58d5aba6cabe91814217d5728ea58eb02b9622866c816e578c72c421e578c73655b15311e0b161c45494aaead976918286ab95f48c69a4a0a395760cb10472ec1a62a53d5fd2d45c2bc43cb7027687b068b85b8e757c42422e878e756d7f0e751cb10a5a2e2b613d28233ac652d7f28e5da561512b25883f8d60429621ad4b27a5084f4b709b31c4ac63823d3d1714b54b0a5a7a9d94345c52c50c9d89d83e94a1228692a460918cfad6b19760bd1fc0a94f56b2c4eb39d1f
private lemma k4_4_68 : ClosedState 0 238 (0x50d0010020000000020000000000000000, 0x82816c900800000204000000000000000) := k 8 18 0x638968bca5613752cab85acaba96d582caab9430a4ae82542915a218ab8fec184eca1aca4f4aeab615d0a5aea5753b22e9e8d69484f4eb18e8f84889eaaa0955545949a8478954f591135512c40510d642942157151142334732544895e2dc0c2aa80e2b295d4a4a290a08f1c4cd2c409f4dc7f10e52c1363f89493e878af2b4d909aa464b42849183652d24643d2b45c25a0a88b90e0228e72b45890e2bc21cb724427a358429625084a4919ce31ca30b723d7f023c6712d2825082452924a73a7625214b2b41149b4d49d92d48c05bafe5854b1d691a56256146a5a1eb3854d4b010ac3ac69d9ce0aaa5aa5a468f9761222ec06eb198e13522e4b4d9087ac62b52923eab808758caeafa5cc9114d16227666804c4fb261fc339b287858803e3b9621b9a69b92611e2b4cf
private lemma k4_4_69 : ClosedState 0 238 (0x40d0010020000000020000000000000000, 0x182816c900800000204000000000000000) := k 9 15 0x5992266809158ccd13d2346512a548518438ae95159cab90f2ec34c1234f448d4b5fc1425283195a2a5672ec67a5a29612610e5d8244710b2ca94a09319e9d849a6e2ae85aca9482bd370430234711523a86b1765782a4bb12633a4603894a2a450ae62c62fe8790b585294540fe14a2e82fe4894a4397642d2b1bc50c0cf59ca38ee1956304ad5b216b394703b962afa8a12b51c51c51d671a6858578eb47d2d058caf9a69d82c53b2be918558eb4dd5d0b905da4650d6703a8cf2bc6992a08595e34c7715a588db55c12a3c826cbb2442442448d04790a28a5e89a254b10489760910f22c96252848d63058ac696811a589762bd572b4574525a508ab02aa97222811559ca3115254eb019e9695d59c48c8faea758af93734d8715b28e1566042c4850b89625da5a26e0a3a7648caf19eb98a0ac28a84dca2a461290a559d3b34d5d58c02359d3525889a3b834c7913b14a2058158426a919375cc2ecad55c53011414c4d8ea2c91a25458c1ceaaa8a063a4642d7355c0bb42c8f8b29697a12d214409720558fe31cbd12a548c29282bd2924a15e2925043645dae21385288551405e5286554b276568519411d69586e04fa963ada50eb0d52bc4f8e217552c8714d2d087021d47454eb4dc3aca085441669e8ba5d85d58731c5ccba815a5199e27d6b3ac5ac5f5471495554b051c9daa2504eb4ad2d2340d92459313b10e5d84780ba4889b1144ac338b393d252ba84b4ad55c8708123cbb52c0b3aeaa5852aae5d85d9460a92c425652cab84e5d91e11f2c427627a22ace5d95e75824d5113d47c52cabaaa63a4622a1512ec554a8a2a9d8585155041621155cd5128a9d94b4dc2c25d54b4a42949b8544b1514a0a56038aaa16b565374ec95a5a8780f4b113724a1b85884fa7652dd30645512c413d0a5510578ea052a897945443cd94dc2763ad5549494b060870b3aa657a5a4a4bb34d17
private lemma k4_4_70 : ClosedState 0 238 (0x8800d0010020000000020000000000000000, 0x482816c900800000000000000000000000) := k 8 13 0x1390489d6a5827a1e86d2c43582d2a9a062da4f54b0459d695b9218352cd94b42725781e81eb0609eb06c3a960670a10ccaf0af302a394f0a8a7a1c32ec57aaaa9854a9681857ceb4ad2d23440c114225032a41942969eaf25d82c4eb00dc8d10a509252ec8f0478d92444b424406f57c195710f4a504503388a9695a9e809368ccd8ce244ad4e4bb21c16b2353d2b204559d550cf8c392d57c9ba7a4e50302c583585572bc4b49e80c65d9420aa49aaa1424953931d23
private lemma k4_4_71 : ClosedState 0 238 (0x8010d0010020000000020000000000000000, 0x8482816c900800000000000000000000000) := k 7 12 0x1d629a2aa57ca687a1d657c8587590b6cc5303e8f20571d4b11fd2d0c712b252a59372ac16617ab1814a9e8244b12b42c4a158cbb4ec1f413c9115211e2cc21c9097617a638a90d41529c821c5995a5da7a17a2a4613ac04848b54d5f2d29da3673812b2d20fac2568b68bf82c92a285554e4019c870fd552b52d02c5594e4a193b49523
private lemma k4_4_72 : ClosedState 0 238 (0x8000d0010020000000020000000000000000, 0x8582816c900800000000000000000000000) := k 9 15 0x338870a90429623380e20c81987a5d90e46832e4f84291eab859c8f1363384880ca5692226cbb21cf102ed6719c02c42b06e5dace338fe02343d52c3269e825a56a7a4c50302ceca87a5291552d87052a624d5572ec8748c4f4246c3a5603186ec39d6738568b114a1292064e4c7152244a11150588b915c43a060a915ceb0439421524f89b31cf102c48f1368184f4a111a0532844daaa63a462c615a0f219cb10ea759ce3e83584296214a9e807e0c65789f51c4709e8c66391a00f25415a4a85497a08192a1f9623f8408818de098b2635e8187e3f81547f27c470a594200db0e02f30e75a8e172a5b064f98e2a60bfa52d3a965b9e2081b0a37825aa5a0655c254256449034f5972dc0f25098e918285392420142c7abe138ce149294508611bc4f09b05089b61d3b31c4c42b21551f44aae2484b103fa72568b34f4142b181383f2c405d1fc3a84ec191a759ce16214a9e8a38670a11366391a18361c2541ac7f11e33852c1545728406b2e58327cc706392952cb73c412d58cd3a960ce0de15c7f16eab82aa2b94263a46063d3d48c67026d834ecc707d033b060ad58d3d07d12a309621520c1b3ab192d4f4893ace753c8b03e82bcbb2953d08d98e2ecb106f2ae0438c6b19762928d8ab856563236a39d650c8d0224c750cab011d6b19b1af5f42c20fd3d61d6351c948a48594a4a8e96861d472929a856a628d8a788a98e11b52446c33d6351c29e9093931d872aa9d875825a3ea7a63a867882bcac85da9e9e89e9435d45640650952bc63b4aac8b0aaab18555673ad390a7ab22aa035ae2a994f4f56313929e50ceb4b42ec598be8b095953caaa6a11556458a7250d5748c2729182c5470ad244135276baaa65da3616615a4885c98e1234f443976759ce08a1614e5231210318fe162ab854a2a91ac60ad0872cc9108d01a86e37862c31ac61633c413d23115672bceb4dd25
private lemma k4_4_73 : ClosedState 0 238 (0x40020d0010020000000020000000000000000, 0x80482816c900800000000000000000000000) := k 8 13 0x6b2be0de2ce8a9392845546146d815ca19462bc8d51c09ea764ac7f2a41fc468a1956c080fea383fa5646976b3a5a02ac468ce51a7a27a09eace518af61c8748c0ee3f85884b56728c12d29e114a52ec8712d1624f8af51c29e10e2bd530af27d471470b1112ae82c53d2b29ca6ec39a615d4ec17327cb1172a3848c290a2ae64ec4e5370d351c451472b64dc6f2bc21c19eb38574ec0a109d8b51cbb55c0a955cab0428a51bc3e828c57a922eaa08b39735648d0a3276152ab9569681424885093eb8830ab3a5a57d4734c12a176a294355c50d6748d1b
private lemma k4_4_74 : ClosedState 0 238 (0x40010d0010020000000020000000000000000, 0x80682816c900800000000000000000000000) := k 6 11 0x14f0ce2bca54ec1ce34d6729ead815a176ac9894ec95a7a58827650d37246b189b9454ac2241f44a8a210a5096232e246ab93724c0ceb3976948cf
private lemma k4_4_75 : ClosedState 0 238 (0x40000d0010020000000020000000000000000, 0x80782816c900800000000000000000000000) := k 9 15 0xbb0eb31c09b114bb1d62a6564584ce9734f40671ac855056359c284cb83c945286b98a1abaab831cd30599a615d2c49098ec38114bb09f1590a27382ec4519cd3056dbf0e768c450c21215c45db0e758294bb13d1fc2c4cf04313e0a31d6918fe162678eeb1ace1e2284528aa8f107948d5d55c24261c2bd635cc58c11ec3a424a4f10b1187484e751d3b02885c8ad8de54ac605946f2a5634ec27a2ad21282058b3a6047f15e91827d3b36ca194615e2e47389098516315e2a5610af17a4dace022ace578a09669e9d606855d51d2128228e28ec98b38c594f61d3906105896e3eac6a982e45905e8b951c9dace4f4eb015ca30e64388f50cd34dc2ec2ed3b2560b3ab24e53b256a385d84eca1a2a1574f4bb5049b9420aca7653c2569e97614f64d293ac17631c505751732bd150af1622552955d230485471474f4b108902c886588228abace5d95e14130e8a98e27217315c5548715ea3825a5290e02290e2bca54f4bb04eca15045044dca0a721362955d28ac3a2aa9831cb109316622a2c45993e22a2c4c764d43010d47454454750a513e31d3b3acd345c2345c4d30e721c15c4b478ace4ac0a7ab29691a14a7385048d3c5210359672940a287ab388f4b48d0ad3c48751c5149a83b8518960a3176298c592b61c256468a15f4e702a5612545c5432561614d495b0e788b394f12b058c5759c6dada564a2ae22ce15f0feb3aca90a5aa396216365c51cb194516328a4a834d4715d28a358568ae43ace1e26d85182b5653c43c412d5f34c28a4d56348cb10548a3aea15753d912c46d9260f119c0fe27651d5d28a468a12c411eaf8a2ace519769489d839d45282cd85cd5329e18f2445da76505710a196213b48c246548a1505571571e2b3ac630e2fa7885d8af505474551b
private lemma k4_4_76 : ClosedState 0 238 (0xd0010020000000020000000000000000, 0x480482816c900800000000000000000000000) := k 9 15 0xab0a38ce3ac6f46c01b96e3385c8b71fd4b43ca9095236424cd030a820a092a3788b43c584584a10a14f50910f28a1d6a5a2e0908adace51c6f0c2a0a064488188b03e89543c9305953743c8b93e066a724a866a3621eb195e07d2b43c840d3d11221256a46015c5b0fea58f25096e0952a44dc6f0508f212919a879234dd092acd906513d0aaa9e605471e246805cd6319d675046f17f22d230a391a3c4242378615051b023c59c32a13abe43a5a4689e828246a7ab394f05091e0a52e45690ea5a468b8a082c29495a91a12050a5251a1e5d82345ba4209c96ec1a1e0989371fc5448748c4d43c4d92a21553645496719139c6f030b061765b916878968f146d4f05095136423650850aca515290a1046a8eaaa5a14210e23d2314708f15e918a13ad3d45c10f36443d5155452c9088b9429ea12588246c38d591e338056aaa53d6b25284b069b8a882c5511f42ac28e96867c8f05194a2848759c2b452a42378668c2a0a0604b48d246212518ab19c7f0a30f12465d828a51a5a15aa094f61c8758d0b
private lemma k4_4_77 : ClosedState 0 238 (0xd0010120000100400000000000000000, 0x2806c000800000020000000000000000) := k 7 12 0x16253a464588589c8ab21e5880963387f4e41022f8898964294e2ccc71610621134e47508b0fe20e226638638aa43a8e13d09544cab0c710e24cb1007a3f8914e5252cd0b34c15727292a2602aa7a46c6706706311f27a2a86922c4d98e22653a460ab962085913154b119c7f13e698246aa8a3a8a9890d43cbb
private lemma k4_4_78 : ClosedState 0 238 (0xd0010020000100400000020008000000, 0x2806c100800000020000000000000000) := k 8 16 0x1663f8598ab5040af47c6c8fe0ce5880ce8f962174bb052cad3640934a54b21e5d8898d734c75a9e1b22b444c359762cd4122c46c3c49305781fac21662e40f42cc555842cc65164428fe0b087a27c4997a3a851cf1225150489160fe02723186d59d371fc4488257a3e11b28c16d132ec14719c8b1560851fc1cc8728c1fcbb021c5919c24611b624b4af2c52502c47122c2528a85da0611f27a8a826865494165953c4310af01aa1a8c62c8751fc16426e148ea1c4358ce0f60822680f8951aa3885922c3d03f8752bc4b4bb1564880ce2c88b2bc588ab214a718313b1623a47b019d3715ca306c8eb2c44e49584e561256c0811a8a578449660e65140310a41281204c5728c870d3042a5a22c5708b146339ae0752bc6c8bb27d17
private lemma k4_4_79 : ClosedState 0 238 (0xd0010020000100400080000008000000, 0x2806c100800000020000020000000000) := k 9 17 0x21e2a457857b2e2682cd1f1b23f896896a8e18e2bd29017a729196223e27a2e82bd1f2c4bb10321e44c8d8103272b49e28f92b236dc84b51f22a44d7d0899761526ca9a0fe1ce45847c8997643c24c4dc7f11eca89e92d6257712d5f52305d8661e227ab194318c03f8aa2a5b715c46d0724c0c722c5515259a5216b4c49685288561447c9eaaa13947c9ea2a9da9e13720e3f8119ce176638a293d12b5849c88fa62bb84e51f1394557d10d11328c57857a3e095a36788e72ec226b0a2aa388388d99b5244e44e59b5f44f421c154b35f40bd7339c4e42244e55b28a0089e93916d23083a7a9ba5208b15e008c88a2b0e7892d0518b21613c4311522c207f0d4168588620a45505d2a56b0008520ba11b2ec550c4514a9624b31454dd3b4945544f42147110eb484ad6b18951d4911f21a948434bb12628c06618d1f176578ba91e2fa43a46028d692aadba06206578579d69b8958e943d1708902ae4e5252aa8983a946a382e844d252a40b4914f41161ac5d56cbb0a913f2360a91225d8b34957501b4428829295e8a825a568ba97620e57b0e15b4ac04a188595853936541
private lemma k4_4_80 : ClosedState 0 238 (0xd0010020000100400000000008000000, 0x2806c100800000020080020000000000) := k 9 18 0x10a6385185b2f45880e22d98e0b618e329562f4310a31262528f90f02f1a91948180d65d8c74f458a3e43c3101947f1228f90f0352d01d8d210702d0f40d4788622c8c60631c4256318ea1663d8b602c90e0c63fb524881c4570ba4295e00c8ea008286869034f428d2b0bc0b227c3d0148ea1fca922448c9e85183a88531d39095a4a12531c55a269fa0e1131ac01912289862198ca3381c42a843c5d8da1545700e23687553c5e4890bc4e50719c931070751295fc5703f0ae2f9460368572ec7b03985515c63c1b58911f54c2ec56a82074a964ad612d2948ce17c9309302da82176498ce0ad2a45d8b315ca335c05b0aa214590a58d644c6d0968ce54976042b6e2b9620710da2a4bb2e48f025a460bb584588e91ec0ce18c5728caf0af125019a8e818518b30f4429621472c4569b2017a338730f42cc556040122487012c31a8e4a48708f9127483a92a4fa2e0b915e2c88d852ca91d62bd6b0a9246a7a3e12563415a758c74f40aea58e90389ae27d172821720fe918e7495290638a39ae20a2a49828c48a063ac0b42c90f2bc1c40ce2b89f214c702687a2a4bd29c1c435850555059294ad0238c628caf36435a8382b83654541d47107034c7587a15452ac2555391641395844143c3647595a58819d1f023a3e4953d01544103587151c6c8ca9e8ba0311394953d22a07b0cc358e228229d4d44c0a29e8638af104569625d91613e07518c4e40d22d9121946703107a4594e23e23e4342448b29c244930a9224b3044a8e015427062639463a831c4143cb104b48b2826c8eb075a3e2c52514a5682364352514e949152ac1a63f8b12e47d
private lemma k4_4_81 : ClosedState 0 238 (0xd0010020000100400080020000000000, 0x2806c100800000020000000008000000) := k 8 13 0x11349444c1fcb11b444c5890a13e0d72b6788e74941cc4fa2e2a812c20ac259c0b31543682ec6d0aa9c8f14947f0b30e6438354428625394601a8b2175250588894dc16245537246929411b41b41342e8db0c43890a11f2c45d847cb110716347c8a8fe25a5da4a2a95e0fe2141fc5389f2ec23695891a2e05b0ce1894e57829e2c8aa214ad36415a6c86caaa0bb15e8aa4a0da0da1583685e0a307e3a8a709c1104982f2ec6907f0539465d82a95a2f42d02c82e8596a4a712d03f08e138518b21ae24c6d13e5d8bd0c491
private lemma k4_4_82 : ClosedState 0 238 (0xd0010020000100400000020000000000, 0x2806c100800000020080000008000000) := k 9 19 0x28c0f8d305694624c5f0a319c23e0da588e90bc162428ae00702502e178352c1ae62b8da086a2a3a80fc29364951cc0b11d2178671b42c93607e074a6ec18868e618c5728caf03a8d9019c890eab382a9622c83a96618caf1550bd51406bb061e8ce1cc5728c4d90e0751b2578851764f821cb313606b8aa2161e9663f85890a09b0bc1d40761e91243842c7308a87a09eac63683690a5888595a2cd390b33c47f11535ca300a2398670f4428ae0442ce438c09464f401f59d390b1a463ac871d28f8fe12a16127a9c8da0aa1b4592c426eb0843a8a0751b47302c89f0f4f1224af03c4af1740551641b43111b3c47f0550da579620f11fc4fa260ce1631ce0f8fe5197603b1d427c5986a0341684989e8871fc3104d86a0b46908983faee5d80ea8a889976bb82e1790f15253d1d28f82210e02f0d418a2a2c922928588ab0b11561883f83f87a2141462ec7f0558e20bb2cc7f2442ac850c40750f47f00e218a7a5d8ab2440d4b404e07a598b603b2148703d8b63f807a0ac590ea3f8c65782586901c43d254af0592c40960c4a32f4558ce5385c85c8af16416675816d252bd1f05189161c0f42c8912bc28cbd29c0c40da0eb0f40a92ab09554e4226a382b9463ac6707f09ea3e434eb2b4b10569460bd29c3f9d649835c4b54f282aa83294a25647c45d0d2bc1b49c851c8714e338a787f2b4b136440c47d4b05710329c358ba0fe2bcb10a70a7535132ec8b09111207528c4882e47c5843c579022d4f065504d91d6aa8a52b40a34947f0458a30ec872c403d28c48a4a55834c8b2e47d
private lemma k4_4_83 : ClosedState 0 238 (0xd0010020000900400080000000000000, 0x2806c100800000020000020008000000) := k 8 12 0x28c1fc9492531c5e812c3285d0209522d80d4158c63f98e2f43104704a1b22d8328590961222d8654411464283e12b28c5d82682a51f216788d91fc0b1105672142ea5553d244314b40208622580f80d4410c4590d23f8bc88aa4a07654858816438896918db3641649116c2c20c457214af0a306c83224459006408a4644c3303528c5b025041c190ca6c8910d40e21a8622582582f02f08c4989a0b14f4162b982c433126958160bd0cc6511c2540b61642ba061d64fcb7a46198230ec67
private lemma k4_4_84 : ClosedState 0 238 (0xd0010020000100400080000000000000, 0x2806c100800800020000020008000000) := k 9 17 0x27c548af1340aa2693909547c47c94a2a3f82a8e70590ce638af2c40474f51f01286b4f45d057a3e4acb12ec292246aa98e0498662c8652ec056499221620d25484f98e24423e46d131ae5d8960d922c1742f9521552b4910d72ec3f023cbb1622cc5d08709b1121a80d4368ea2943106d9ae168b617603da460f60f6d5a061982319c1b47f12c0d2548898d731c236898d72ec5700ad0d4d943c1e294a3616719d0b4ac22c5d89147c5349ca262c87618e2ec31c5d90a112548958230a948c969b224612b236a298d4c494847cf1455790259762b402e3f8672a41763f88b154290a91f44d01660d2c68fe1acb917a2b4a9083962454c7073a3e1ce95846c5744cbb1054f04b0188ba4982094623642c2f236c7f0db36444a560fe868e92bc0a31758715724646d1302086915c17451851ace33a5612b44cd72ec09410b21e6c8bb4ac04ae1a46aa85794a5680822b81347f0c42db0e3acb35042769e874a364344482cceb021d23236578eb1fc2a48947c0232e4598ca10413b48c9b97a139104af0a92cc7505992a2823c51327a4988945409c91b1fcad28c020a8248d872a45c98e0bb88aaf29e8db1fc2a4892bd0b09c96745422ac68ba21a4549e88582089b4ec91ace13d23d2b28c2fa256c3a8e29e9d88a8428ce22d411392ae91a265d83680aa1fc3985ea38ce0f12be438ea039ace614f109348c10b21a49a4624644cf131c46c599ce23cbb04107e1760b225841042cbb5e49886a20e42d3951410412c5149f8829c83e86a3f946020a72b189589c8bb0cd2305928caf2c52513d0ba5149c89da2a24a41c74a520bb52c9ca561751d29484aa2a8d86c8a309da3e0ae0ae2e97657815422d9b2ec50d3931c0bc8aa214672ec5491e9181f8410bb4f448d1f09eafe2d65a4a0a564954514b35c1762251f40d2d0548a340c23ceb11f04542947d0327e57a6e0948aeb38a39874346b8e943d17
private lemma k4_4_85 : ClosedState 0 238 (0xd0010020000100404000000000000000, 0x2806c100800000020080020008000000) := k 8 16 0xce11519ca30a30c62aa05b03118c351250ad3f1fc00ea1a8961e9469c851912194670788620f48b29c0551d4a315207f1462452914ebb81463f89142c20629abba5a5385a0f12441fc6b9528f80821ea720fe2262d81d52534cd731cb308903d122859150a91574f43c41a69c87a0411fc44952b088583c58d4a549042c6389a9caaa92819cc729cab13f13f296a38039a722943d2553d08fa724a5151391390c71467886292ac20110a311618a720859461a631d074e43d03f88b53c254a73655511f0310838ea1e804b6253d41c5555452ad25881fc1542062aa9e4584ac65504d90b13ac4f41132169c91b28c1660b952b0949058946aaa4a294ad07f1521528381fc93194b9
private lemma k4_4_86 : ClosedState 0 238 (0xd0010020000100400000000000000000, 0x2806c100800000024080020008000000) := k 9 15 0x2d8b251812d612aa4a40d6a0a4a6384895603486b0f47f2f4244035056208fe0411ac8531c0d628c750f65880d61e94606b12c7f2f431005d3d28c0ea31d3d2ec0c61782ec3d0bb2a44110e3f81fd3d05d8ca598ab244149105671b64282cc6510b07b0d6548d916c488638bb1464283e06b28c12c1643a87a3647f03fa7a2924a4b31564881a968b7806a1e88110424631c3d0622685183104120e1e8b231806a1342c8c61e8d20ea5e418d2503881f8fe318354918c61b6598f60764387a041174134348fe23ca902545908f1c4630f66c8b60388b24383a8fe4880ae0c4751642e90a5780ea1021d5235840123e0c73a42de45485a4a1460e22057f26e8682943d12274a7a0aab225883f81d45592a2c4014f52b0bc01d4c75bca31621462c414a4087b0eac080222a6c87a08117426952448918578919e29e825844d4f047c1912c34ac663806a25b0657a722261a94ac89a6e22678a7e8382ec6b09292331c5da262546519c27a1722bc594944950d0950ad48c31d2d00fc6b4542bc955ac3c415e31d231ce3189696692a3e12563415a758c74f421ea58e90b095b35c1ac9f45c2b454a8217202f1fd231ce92a521474f42265c82384d2cc6502c98e28e6b8828a92609140c7581fc0be3887f0bc8387a05713e2f8a5214c703d8b243caf03486389a1e8a92f4a712b20e47c0a21283589192d53c24632a82aa85044707e5295a23e07603b2145f15e5398e6c8929452aa24a2fa49449515584aaa720949a628c871150e94f42ee5a53d41c2f13624a21a9e82aa9291334c51a0e26d4705514e14f14e059d6059154a34ac6702d87a2563a42f1368781547f03fa3e434eb08f90753c3f9b25696216b22e8f85fd4b14b2068f9254f447c169154013a3eb1806528822aa244651150e24da7a2e846d4f14e1392ae9e824c65454b303d8661ac7144c0ae1234948f85e6380bc6d0ce3f8494572bcb12ec8b
private lemma k4_4_87 : ClosedState 0 238 (0xd0010020002000400000000000000000, 0x2806c000800100020000000000000000) := k 9 17 0x1229185c848a4646d130a935c4346b84848d8a6c38588ad057d1320e1722686a9189c9074855515417c16c2986a10c06998e21d3942c6b05324ca5035c41d952949305492a0352241ac35c330890b59b08963c25a0d46b00324d952950b0630671343299e24612a48c8da2635d155042728585512327a8a83a4cd1233042164984a9b20a512a8584c4893648a95227a454cd0e930587272a08c212b2a455c12b2a456af2a094905898208654a7e3f86788391510c0ecb113f22642c8aac615a1e295a36518b182a452a72338549ae6380f40d47342c8a9a603288942c8a9a628c2362184f865246639520ce18e18e138331944a85743f0664988929406d9d29c8ce09a4896221627cc118406114a2a53919c568638af03b8359523046715a85848a2a3f89485546101a8fa3a58f129216958ce1361f4910c1146569622760d72a428cad5041fc57a6e0c11f45c9e26782b44b22445017c2c4771ccc1027c6710eb180e74ec91a1a46d2907d1128aa7e51821cb1112698256338912c46795e29a4a0214711dc4a84287f2b40f221503294d907d01e448a7a3e8489d281874a1e6682d821aa090f35c7906ba621b63e8388ca338194308748e24288591f1e43f97a0748824283a41c44b0fa9c8ce588cd31ca710b1311254e46703fa160fe114b110b0c748c8fa7a6682622a89191b25413e338914950b34cd1
private lemma k4_4_88 : ClosedState 0 238 (0xd0010320000000400000000000000000, 0x2806c000802100020000000000000000) := k 6 8 0x2ba4e5252365e93e09297a4389312512546c9f2ec44c14744c818ce438a38590aaa4a3f9260c20da5d87926cb1
private lemma k4_4_89 : ClosedState 0 238 (0xd0010a20000000400000000000000000, 0x2806c100802100020000000000000000) := k 6 11 0xf24488b9291134c40ca30a4a5d80bb52c85a5214696a1a08f1263584a96607d454a31769298210e1bc24a8a90b27c03a90e8a93e4d97a1291fc24a0023581789d95315c194671ec42c872ec1bc4588524c19c89294b9
private lemma k4_4_90 : ClosedState 0 238 (0x8d0010220000000400000000000000000, 0x2806c900802100020000000000000000) := k 7 13 0xb24aaaa9c8911230554e448c1444c47d0e29c8ce0fa48a7a08da4a49853c92aa64580f889853d2124aa99161724949b21c54c22c28c458fe2de55c674948d9ce0aaa4a2291b2bd4712117a12524cb107505bcbb8b24a8914e4b305e8b107c1d42269b8aba469c96643828c52a72638236588b94940892c45ca4a2295e8582949508da9e21a8b962304d907f126162136348b212a13727a869229182553942d29
private lemma k4_4_91 : ClosedState 0 238 (0xd0010220000000400000000000000000, 0x82806c900802100020000000000000000) := k 9 19 0x2e42544485889c8ce1d47d1791155301b90e27d430af17628a0338aa2c8616040b24845649086ac09122aa5647d2c40588955ccaaab2484892f42543298209519cb94ec07726c2f4a315e3a84e5552ba9d894a869f82b8588bd1641622f5551d40ce29447861c9b115672ed230a32de0599622e555176b38aeaae0a98c74e55f16f2aead96704396209121ca553d2309312203191231c8711e528298a51764f85e85eace5182e4452bd470a31622e428c2282bc8957496a8e02a92a588bd4e53742c0de2ec89055059224b10588ce254b90bb13f45494825ac4a8e0d612d29448a8e5d89ba2aa985888950c87033893146a3851c670931d5152526385d89d9432f4254c127d170931152944eca497210e0a516243a5210e85b360a32f45c85756729415e3a8242528b11645e976cb802f1d45d8a6c581a55f59d6102557515359c871414854f51d1b0339762542cca30590ce52885818351c2f22cb102b962272236a394b2ec9b01125ca8e33815749490abe48d3d0590e2a09392eca507d1125189121c07d2c48b02e5792723390e1160de3e8589125186c9366380dc3a8b245416419c08820a72459620870a63e88928c488fe17a0ea608554bd1828583288d8bd14a449764fa26022af2544b101f4b148c9492558c09a5880b22982b8e70592bc9b03b2542a2269225880762990b28c12a8a90b2c4bd554750858c149414a8a82ccc114a94851a5ab188b86ca5abf93e2461235fd5d02295751413658a769282c56705159b29454c9b21c21c9f45c0e252a825d85184a496916ba8969155643642bc4fca0aaa4c58b09500056b22cb156c4c4a0ace91823d231b22c54308a94148d1343d0d
private lemma k4_4_92 : ClosedState 0 238 (0xd0090020000000400000000000000000, 0x2806c200802100020000000000000000) := k 9 17 0x588b348c6ba2a0b123c26c670a522a3a4c7023d8b2be8f9d6a7858854a5211e12d5d49311216604924c4f87b0dc2944283e1393ac2a24b53127a91859a76b7810e5c8ad58c672ec3a42ed2b43c47d1520ea78de23e054a468f8fe1531cc29628c531fc63887839a763b82b423146090a968382462987352d1f19c3b8c709c1469d88690727a47c4351548ca38de58827c2e826c4113b2561f8272c50d14b01514b47c879625697612348419c346338a63ac638ac8671d631c93052c9c8ce569768f8958499d28789e83c53d1f51553c09e9512c427abf976918588ad4a50d0b13a483aba458252519620229629d896a565d8a284492151c0ad564b094551cb113b28e0a32b4a393b58405e498bb524255454a51b048d8731c7582ed231593ad2d13b48425aa3874a925851b47c2ec0b28681d4a3254bd059b0e5d42ec9ca4628e8d962049895584751760c8822ac8a2a529d91b3051502465885292627d1b3040afa8e8da5251a0e9282d83f8c61d666804e3aa464583a50f029a1a25287a8e0754351528c246458548cd43c08b4c51f0919162a50d3ac02d1d658c7543487891a0e5196209191696845825a4a547214a31528681ae518914a50f09d9468395a27607f4b44580c51f10d58c878c611f30e9e92110d2302b40c4634ed0d21e5197612d4348a81229d92b43422c4349147ceb0256438c216f57c9194a2a51f0a9434bb2cca7
private lemma k4_4_93 : ClosedState 0 238 (0x8000d1010020000000400000000000000000, 0x280ec200802100020000000000000000) := k 8 13 0xce12a818c74f49689884f89b19c3f84c4a908595a2f49f0548c1254b31368186a91501856726c4890e1366b97615719ceb1bc13d262a592d2b41491040ab0a14b5e4ac9954f427a54547056a066baea4a833c7125a4281ae1f4a915331e5ca7a8a82b29893d2b46144ac9884c44102ac2afa0b1b729e89ea42ba92a2140952e454a7a8aa9e4584a4951150549aa4485984aca38ce1d4af2553d04e43d2bc272242638bb1c4bd1529889e8524454b44b48500f4af1523380e2ba87a4592a5694e0a3b0e64521026e75ac6a389485da2650d5722abc89e851d3126eab828eafa768dac21762bc2625f40fe89abe8d88da5a56831c892e54909187d584584ad4e525
private lemma k4_4_94 : ClosedState 0 238 (0xd1010020000000400000000000000000, 0x8000280ec200802100020000000000000000) := k 9 17 0x57a7e28a2729f9374a50b027aa08de15e4f4a307f0b958c8b2b44c53948c5d49084386cb1a30e057a82ba95d5fc9f4c51b1370338b329c112548b14545e4954f42428a8ad044976159254ad0954e53d48c31c2b48782bac395a2cca918e53850424c458fe04d254a72b4d900e22a41a95aba8ea5da622624851b44c40c8385d85892a2262385488992a9e92d042d4515128ac195f4f44f4ad48c40d47098a1643d4d0a285992a1663ea7a28a1f428a10b654d52bc9517d0e25ea6212d214ad5ac2c685843c89b0abe85494d1071075453d13d484d504fc44a7a4c50b13143d455e4a702a445a6226294afa4b417a2ed315154f04e4ad42c3342066695e2b53d041ca72bc2a4bb3540de254a9515414ac2a40a3a42bc9454f4b114527e9481825199e9d828a9c96211229c2c4af18e94a4616228e6784eca18bb2c456c50d4733c1f421cad4a55d04397619e0872b4bb3045ca92112252548c15051b046cc11724f83388913f31c11b1b91d4db5849096202a457a7e4dcdb584c109daba1d6b0972a382429eaea242ae854889172918a0a365da2a30e2b42ea236b08892a419c5382c90e5681e9725d8a79791875849c96214614731c569520ca0b30555e4a4aba2f2909722b4bb12105d87d172ae9570a918e9faf20fa15d0c4575b961c1523a8bb62c55cb3584b14f42440652a5412ec18b4fd610635612a54151d1544d2502cc29c954f41165684fcad18e5380e2568ea5da6212227e54857cad0a9aba5c89ca8e5da4a898898569314a50f05d8505a90a31f44a9822e525454d7
private lemma k4_4_95 : ClosedState 0 238 (0x80d0010020000000400000000000000000, 0x290ec200802100020000000000000000) := k 9 19 0x3654d28217650416233d4505693b33d414dd1704ac2a24acb156cbb515230a8a262468b80fc56a161461d215ec1a161620db56cb795a6c8bb554a69454ad39029c5b31c28d0b022ce6aa2588152ae9162a2539b28684e431e42aa226cc734414e1762c5793643640a32b463b4a5e40d561c675bc1035858729a9c94e0451462a4ad176a085d9a2a385cc5308b2c429cc70a71a25d812a3b9626caa289814aae9d213e31cd146c22c29ca302be5e8b160ca705046f16729d7d29a5482d65194e57a1612355413e1984a8fe22c8695a0e6579b21b228c364519ae5da56988286b783ca169882ed510025ad698b065194e85a561b203094eb1981176a885189888bab29da8e8682aa429462a432aaa8a791751cb10aa9472de9d91b33ce94b45242e442d7d2542a41bc24c8b52c2eca34c42ba22c578b128c54417234aba1d4c709b17a2540a76ec3286a0b96ec28c578b91a4955d452a9201a8aebe80d429c8594b6957d295373a40597358510a1623a41a115c351510a91a49cb0a4a88b94100d59f45c5254f6141414c435654a55f414e668950350a72244aa62a2a561461d228c8b13b2565245444ac5449da46539416ec4ec95b421a8568610955d46943529026d552e4554ac82ce53aa25153f0a72baa18b089b5050d0950b3a860b91a54b43413f5e55513b282dd850d7d2823485053b27ec3a468b82ce9f827c518a91a445c45d672b61aa964ed0d4a515
private lemma k4_4_96 : ClosedState 0 238 (0x20000d0010028000000400000000000000000, 0x80290ec200802100020000000000000000) := k 8 15 0x14e03f86a5381c50728cb119a24a5281f4790e93340c3abe50ca712605e51a620fa6c96208a8fa3a4a7146548838e90ca5e8af19c1c43e89894e146194749521a26683a4710ca5e821a3887d41c4481887111517c3480fa83a7a1033a48aae6668b980c21250d226ae875a62d09625385e80e22597a538b324c21651936aa8ea05d0aaabe8b93122410e459721120a791645d3d2625ca2614a1665484f442d632aaaf86d22405924cb103289b66d3d2625ca4a0051c4208528ca24a09b21c58ab61620b22087acd82f458aeaaaa1a0b91624989b344bb
private lemma k4_4_97 : ClosedState 0 238 (0x20000d0010020000000c00000000000000000, 0x80290ec208802100020000000000000000) := k 8 15 0xaf962077494af0209462bc5907f02c9622cca311f2bc166538588b328c4342c89519a5782551525a60aaa3a858854a1a1462bd0b04dc5710ec195f0a91820a7acec1829d512aab98c628c14614936338578b21a225a061532a452815557c59152c288184f4a72bd452c42bcb90930952c4c13ac1d68f8af962a5a5613606913628d6719c051b9a3697519d1703382359c13d15c438ce29d0d0a72a68a83685184d84f44328d870a994624dab19c2be958c388657a2e758a9815c612cc06519d132425485844110d0b91629288a57aae13629e2a69e93947c04daaab390e34253a568186352546cbb
private lemma k4_4_98 : ClosedState 0 238 (0x20000d0010020000000408001000000000000, 0x80290ec208802100820000000000000000) := k 6 9 0xec954acc106b2ec1f41acbd1765481944495205da625755f20e5e94e0499251944497625629e8fa0646cb30598a73a41d428c60a4a4547d06c91630410e458a719c07c5d254b1
private lemma k4_4_99 : ClosedState 0 238 (0x20000d0010020000000408080000000000000, 0x80290ec208802100820001000000000000) := k 8 14 0x12a588af05e92a0a0aaa494951d2b082cca719459029c7925449859d070b14f4350533ac1975dcc39622bc054876b59622f447caf58483a723a8254b107d2a40acc104595215e2f4a704a86a1623e94624c670b112a125254af0b117a538960e906c92a3a539296588b91652b03490e1390f4950b103d0ae93d0f4a7204a301955505383213121aaa87a4a8b2224349b20a724a20812c6b28c0570a418c4113409a208ca4a95204ec8b47ca9304ad1670318a3029601abea78baa82b38494868c6ab95a438204448c6053d1f1052d0412bca917a334a705985995208256aae2b97603a4592c45794e1760b24382a8852c4ad0931f491
private lemma k4_4_100 : ClosedState 0 238 (0x20000d0010020000000408000000000000000, 0x80290ec208802100820081000000000000) := k 9 17 0x24c254224ad2bc12c1d835962272568c128c02a9622a49512204d2a418c3a90e5695e1292c40ce41d632368589ca2a5181622095a1390b34f4ad146438672ec450579620ad17c5795233408e1642688205907c5f15e1385782f8af2a46688a0a919a958ba15219a5781946b0491041a4af065244ad024420a5a548952cc13f42c8f90d20e3497a1f80ce21ab38a34acaf0270690ea9582e83a8a0b52958218ee5781380f41884e11976b1824a9c84e5634b56716f057aceb192b43421ab3a2a75827aafa1a10d28d0b07489b9552568684958f44d5f115104b105689baaa4ad0d2bc02141f28c66a1644d5f2f53f12c33486847d2b2b65780c441020ace0e9104b328c254124ad2bd630359520a94348a95e2f53f0af0a793d272b5a3e3a50318c0b62c85f0448b22544505912c07a9280f8afa5a2bc5912a5687499a19a41cbd21ca701ecb12b42a44a817cb112a568ae02c4594e49510314f47ca995a13925423e928952b42b4a361c8714f02758c7588fb4e05f1659705992a0ce164ad0b33a43f0db84e21a2b45ea7e11f0e96957740c6313f0b121c7b29c0c611d9f1930590632559f58c5dc1649db0e5180be0acad1826c91f52c8da0e2822c489815a3594e1f85dcabb3e498ee458548cd017c339462543b021a7e25603e0b45928c4b12615224c572c4146338751226081e83580f9465483645508704914f52c7524a1584592b40d552b422c24d2b2e47d
private lemma k4_4_101 : ClosedState 0 238 (0x20000d0010020100000480000000000000000, 0x80290ec208802100828000000000000000) := k 5 8 0x1552154b01e9169e83689592d52c9893625608fa063683d4f41bd31294bb
private lemma k4_4_102 : ClosedState 0 238 (0x20000d0010020000000480000000000008000, 0x80290ec208902100828000000000000000) := k 8 14 0x4d91628cb10039460cd22c15c179465882c4a32cc20e4a95e2c8434b116614a578588af146aa8748d14e491056c8509cabe819162164f429d0d03d41c61d2528c0a08e21bc590d2538892bc03d364570aaa7e1469b96260840ca708b04d8665888947ceb2b41d628cad0a890a1311315449eb12685550ada62155450a318292962055334894ac24a308a312213d282928d11bc26c158db8ae57d4f01a54f4c422d39018c675bc42a4a019cb12b45902cabe448378e2528308378710bd116d0882182116345b72ea2b93604285e569220de51b0e1130654948694a25a2264340675a45555492a7a2eaa084955f4e4ad08928d1715b05753c03dab2458568bd4b5870ad19a57ac61a20908b2528bd4b419a2c95eb7800d6311f57ceb29cbb
private lemma k4_4_103 : ClosedState 0 238 (0x20000d0010020000000480000000000000000, 0x80290ec208902100828000000000008000) := k 9 16 0x944e48697a25406f0228c259c6b136928892eca5021a282aa8ea20e359166c819d3d092a7207122d3d57c14155c8b104bb2b40272a25d86211f27eaf90722ca70254d11990b3a2e22d832fae287b2c428c28c2541302e08cb115e2c8494b10b12bc342588c106095e2cc950b10b12bca708b26d551d428c294af0a315e14a2a851a6258a560369a21c4b10185251943894a0308b21c4a529c14a4347128cbb0891461362ec0cc3194633804c12962082157554510318f61d42900686205e3d86b04cbb00d092962344510ac8b022c68a724356325a03103104c1465884a15e118a61a5850b10a71a5250b10e25290a568ae1252f41b245829611a1a224bb0748e26096209c8b21252bcae8ea588bd29c0892bc2bd3916409b434591311c42bc892eca50bb0bb1128b85d83495e4280ae298b226c5d8ce067082178077625612c4214710942c46084e02f0ea3886c8bb2c42ecc104c47c1c4ab8672ec0bc3d0340e2578064595a176159282098274340568ee1c404e134ad162e395e334a715f2ec5915f3a491124036ace5297608915ca304889b3ac0f41b46f0a505044554ca5aea14a2b55f45c0d15443129cbb04503688a0608f21b44515d1703101122c8ae17cb11e4a728d6f02544896206b2c4ad45c08b236299621165693602b517114112714b118903256b062b9460631bc14554ca58ae0a37346d052c4e5890ccad146afa2e5d8ce09c92a244b10ad15c24442cad2ec1d42c4c107106f22cbb2cd570869b205e51874850d0d256a28952c422cc14fc3b
private lemma k4_4_104 : ClosedState 0 238 (0x20000d0010020000800400000000000000000, 0x80290ec2088021008a8000000000000000) := k 9 17 0xc6113054159055174ecafaea2620cd47c899a202a86aa221a23e4343d4b447c1c318c6713928d6b0ac88a70c15a8691528c47c869769d8958a885552b15147d3d28a8b8aaa1aaf8428913561390cc5b11f2ed5b2bc13961d1310d065010c651ec4b0d2548256218de488ba12d0488670dc8b00aa3eb3a7a4846b01153d344cd0588f204e04ebf916012c6f4ad9712d016b383c8282568bd4ac4341c8a86543d12a2aa9ca26b7842d5500a12a568459620ad0b2348cd2ec6714509586712c570ae9414f42555144c15a2c53d1b28383192b42d8728c13d162aa86a038aba9e966092aaa24a12a2b585332aca7213d2555147c282c38ac9d513d61c34aba0a90154504d14a255514341d407c9509117686814cd947d1504b0ce18c11a1657ac619a044c3357c7b2c4568859150a901707e12a10a094434431bc2546712d5f0825682164341f61cb128c18c9282a52b434af4fc27612a568af4f43569e9294ac2c4e901a2af8c25885482a52b122588ad02b496ace9d92b2ed3d12b17694a1a04599a091344bb15e9e93113d0af0d124ab18b1adeaa857cb196f255592869c829422cb16752d47c15e2f52509117686a2a7585156b05f54f6dc57010c6f1552a231ace13d252b397750427aad84aaa2c395e272163564aa82b45d4155acc1a9e9e829458aa215927ac3a7298a3e19a294244b117a7484f5a10459622ec5734503
private lemma k4_4_105 : ClosedState 0 238 (0x20000d0010020000000400000000000000000, 0x80290ec2088029008a8000000000000000) := k 8 13 0x338ae1723d96222412a338838368ce18c9b026c4a896588891dc1e47b11415a3a8225032169581d444a16838548092269523050b07712a2e4b112b22406658976928de03a886318528710c63d82c86328c24452852891164268548910bb1b2ca886b1eaf82c4670c61ec9b10306a0b30bc21ade3b8c18339370675bc5728c45095a1a12b04b21a4ad675bc57058aae4ac5445555f4f42a2b7a762069ba3e276276122aa84daa29e88d89d92b2069e941272b39763788181c49115a13940c0a4eb1bc4da3e0ea19c15c3185b26d8314d1704c5570268c612a46c3356cc19b2043066ad841d1f1bc2542e45915cb10528b210347d172ec8b
private lemma k4_4_106 : ClosedState 0 238 (0x20d0010020000000400000000000000000, 0x20080290ec200802100020000000000000000) := k 8 13 0x529120ad0f45286a1552b43ea7295828628e50d9b1bd0347c03528c5dac61529fa1a13908915a9e85182bd6b2ce8193f4c52b0555631512243ea7a05459d51c9ba0610321cbb4c51f13b28e151164588ad152518b34358702a29e9312952b09e94a86a820ad1cc11ea39520872944d824c5994a0db24ca90a91724f8de195564aa8fa051c5b2a401f51c6f24d6329cc70224a91729e8a08611a1147564a0a422083f8478cf19c6396215925614708ec5b0eb18a98e609cabe8f82b56f4acb321cbb09b0a52b25547d0590870a6bd861c6f58c1d51b2b40d4c385487309d92b2ec8d86618e2dabe4dc8928c2a40c6c38c12b48681d455d3d2b4022b98b32245c8de1632b4a72bd25
private lemma k4_4_107 : ClosedState 0 238 (0xd0010020000000400000000000000000, 0x200a0290ec200802100020000000000000000) := k 9 20 0x14f302a384c49ea8e504a7098a8e58a5614928c5440d46542245cb0e5d85885a5872eceb1b752d3d15f0a393d2ec6cadea4a562a25241529e8ea075a8e15f0eb625514ac19c3aa7a588a7554e91670474f42e6a399e0ac95a2e53d5ac2ec57818328cb15649ca8e31205db36a98a0a42ba9454f53b14514951d2b4951709f27231ca7864c3f0a51bd5f26e0af06e37829c6f0a721c4b1470aca8e9294f18c1161054725206f51c9ba425ec9358c2622c411cb184f9534c53d51c0b1b0a0af14c5db363785646315560c2929ead613d2956361d4729c16c27a379815acbd82ec2b29e84f46f05e1395e14a63ad62b24e57b57c51c4f55f54c224162578c160cbda6e8b82ea176a4a8ebd8a394d6bc5341552b2bd96351ca6b0e2d8121554a49760ea5995a0bb08731d3d2941a92d2ba9594f4a957d4f40c0449668bade1535bc1164855f2a6b197614e27a24d173ac182c382b4a70524908de27d871930a7162c391653d6b2cea385254f57d034ac2c45ec3d1472a614a08653abe6380e92c56957c4f474ad681a8614a2be5646f15f07f05d8c151c671030568ca399ae31d6b22c0ad1ccc10630d719c4797631c22467a0618e5d49345d4b47c4dc5542a251abe9582f56302c49b03a8ae569462cd590a894698a7606f0feaf80a8b318716318eaf93728d3b0a33ac0f5435ac13d57d2b0564a3aa2b189e819946afa762be51c2fe98b0e10a50ceb0b1a96296a1a3e4fc2a6b49314ad6b22c27aac9510cf13e29d6b0a916252435c5253d4a464d5152c2cc36ea29755653b0bb02b9762bc16229d9f57d514ad1709e89a27a14945c9597627a36ca7294a2a821452829d8176305a11841b6ac962a391f4950d0d90d952405daea568b921c55c57c6f0fa98a3e0a953c194753a415723cb3976286146a98568c1504ac82b23795f53d4733c044ace3a4875251f4951b
private lemma k4_4_108 : ClosedState 0 238 (0xd0010020100100004000000000000000, 0x2806c000800000420000000000000000) := k 7 12 0x15213ea783c46500f48710a32a9e16e09f195252a427c8b47c1ae4389f04f8d6135226494c721c654547f12d08b069ac29292d6c41ec18e21c8b06721517039c9f21e638d353d69041cc71a6a782a85d494f12c410e27cc70144550a50f4c71d64581e92528c93
private lemma k4_4_109 : ClosedState 0 238 (0xd0010020002100004000000000000000, 0x2806c000900000420000000000000000) := k 8 18 0xa683905a538948214448d6037434930f42144d835848c2d85304c8711303d29c810858424da723384281fc8558c1ac22a9f8096a08f11fc5886a0fe288262160f10d52522a11a262828184fca5a262993e00d4471cc369261120f11cc8110a539ae6380b642a161131b51504d51b21a9488da164552500be399262c5292168494613919c2464ed3912d13144c9ea822366886ba128585552504f8daa0a2a6981251342fa164547f13d11550401b89616d6558d25224a9
private lemma k4_4_110 : ClosedState 0 238 (0xd0010020004100004000000000000000, 0x2806c000902000420000000000000000) := k 7 12 0x52a7a03e1631ac07a529629ea3e14159410e3188693e0ae4d90a0fe2364b418c1c835d4125a2094a4385880f90a389166c837826c6f1fc18c2f85889490b18c1548b1fc93042c0e4d918c154b359422c24c44a522821d4d90ec871025181ac8993e16103aa52b69124088f80cc891b23596e5481bc3f9262dc91
private lemma k4_4_111 : ClosedState 0 238 (0xd0010020000100004000000000000000, 0x2806c000906000420000000000000000) := k 9 18 0x3aa1603d2163a8ce1bc13c3981045708e2d9360260671ac4da0602b84d2246ca9a42c6327c06316c1041e87922415c6d90a5289688792d028c4b08e1e8a942c03d12c1d1c46707122c8113d04706f50487a260d68193e0d601a9b21883d1cc018c471943514a6b89f1e49329c2540fe24c6312a949150630d623e4547b0208236a092518c4f8721a51523e3f833814f29a318694fc7f13540d3d04a8d68a91f29ca904fa2e226a0895a4601c8f2a08072244448f21ac6310e0d64fa7e3f8122a5a8248d1b09890d1ae3c91343cd908708a90e3f8898226a5a8211b24ce75349f01cd4d24d0f31c4f44dcbc8494d721e2083c8ae3f81aec9ac24481746321a12d45cd7048c8da823f87b44cd934cb708b9d636c494958d7224102518db00576952921a54ac618e125424eb4e424a84863a2e9688ba069e94e0e625a6b848c8d90e0438a64f8fe04087a3a8e66981fc398928aa3a9462a44249142c10eb493525210e1d631d3d1469283283aa460d69a91b44c13e3a8914351504892a08b3ac07c07cf103d0e62a47531d3d0c744d1f2cc09e4988704a94e05319c9f2144b49e84f8b2926a784394e3f824c5705a1361d412c454a384dd3d4ec571253c49f0136a39a28990d43c7f07f0ce398878d903d8da4f90a6980c485025a6a25a1383b21c29c4a44f4410d3344874e421c2f264cd30898e953d0314c1fc438d60e20de03515c258e242c6d03d1e49327c1a608209f0f42114c01625827c949090f423e4243d094531a23f90e07887a339123a84288943cc703a83a48943cc703f90a1363783f83d24c6d03a90e5994601f31c0fe2894628e29c3640f4d315c3d839c0f9d61a61b20f44102a84225a20aca0d69aa720531041e21d8aa14a1a11052d1e2a9a8e43817c9aabe388ce0571b44f418e1e84d19c3590e0531442a9151c49f22cb1
private lemma k4_4_112 : ClosedState 0 238 (0xd0010020000100040000000008000000, 0x2806c000800000424000000000000000) := k 9 15 0x20e5184951321e63843c86a5a11627221a968e731c14caf4944dcd12c40633a4a51252c41254b4739620b4ac6748b127d472ec1d25287393e0de0940e415e2dc5105ac689a0572bc5d8ea3f815c4e43c47521c4b47393e6383a8918da5d84381d52314c51d032bcb11370e72ae40d35022cb116e3c8ab873a36b0889a9a98896a120f144d4922426e39d3925a03e12358c09d3925a258d60b12269ca6253a3e2d222e306a282457d296a0a462465a41530da35a4652d414d44d45541553960c2ca9a95515526a10324657a72438244d1255671392aaa5a3e1610af146c196202b8ab2bd230f12820181d6578ab4e53700d4750a25886895e2441d4a321d6749413e2acc715226a116638a96dc27c5b81463585548c9bb6e2b85549d961494a69e28988b91f2aa28e929ae8a82468682ad0d5a42ed615144dd4905256f1650ab5a50d2469591b4d436c11629c87095a6ab291544c2dc63a0e117524d750427e1434ad095a44554d0b2a1208b84a9588f9235f45942ba2a9c88fa9a04b53c11354d4f22c12360c89b0e504a74d56104588793f29d6128298b6210f2469589ca3e08aa2691848d41045d8f595390a72b69aa560bb48d1f58412322653ade0a748d1f4c59536440c43c8baca0a6a7e50ca707391629d4f22eb0848c87ad69888a8225671b6958434a71127482256741d4108ba8a5040e637819821c6353c98b2a25850cb115651828e26ec1ac2525812e52500fa9628243c08952d8514abea562ca4ad0712b28653407f5f52b286b485b81543a8420422c87109c16241c571445a47b5941622782b4559b22ed6929a9a80f94a86848d7d2c25952542529
private lemma k4_4_113 : ClosedState 0 238 (0xd0010020000100040000020000000000, 0x2806c000800000424000000008000000) := k 9 20 0x2be15e26e14e39a1640d8301554dca6a3e3f95e29c5589f8758e61a2819621562c49559c2c42462169f94e2c4c709f1566988f9172ed1311f1222ec47caf3a4364db11f10964450444c57d1f22e48d3926a25610e8fa5aaa840d4f0b12265384e50b3453105590e2c414f29c5898e2ed131b69289c85057304c29c5d9027486a12a08158414a8f842d614ad951a2818644b134c2445d85d8ab31c2acd744c4245384dd036441d4538688a72c403b2c4af1564aace10e156a08569a245d131b62588f884b220345672969c97147c83837a26aa82c4449a22ce53a621b6a486abf8338ad06f2aa5888983793e09f4fc16348c1919ca70a72acc708f8fe091a6e6896204e2563994e5783a41901706628847c8d9d2408b12ec1622ecd122e698558b0962035a1e4b4810e927c5897620611b4d48fa2663826812c732c46d95e22611744cb134c1f05104b5414349a87202ace95043913429c2b509109434d900c434c510f2689094d45552d2c444c8688990d6a421a57a6e1a29d9234543221e8268af17622a1eac2948120a722e9c92d083ab64d496a1211f4d42468f858a0eaa81629ba3ec29a229636c2ca9ca26a480186388195e9c92d3a4355a429c21a10351ca72bc164624d92b48704247f03aa8e578da11716b4947531c4596224621228e04e5387f4b4739760fe0fe5d95a4088595651801200c873643644893628c0e60512d64246d1fc4394603990e5ac6722cb101442390e3f895896881a6ea39621034dc3443450d08749567454af07498e2b67383a54125a528518578c74b4b12ed530b4a5a4c41764585da2eca88591505296b59458aee292057b1a2a85900529494b9
private lemma k4_4_114 : ClosedState 0 238 (0xd0010020000100040080000000000000, 0x2806c000800000424000020008000000) := k 9 16 0x2ec57a122525ad251040d94ac8384620e1a8e209e1031042361d50b12c191ac8115615e0538fe578d92042ac2bc4131c13740c9195e6890e01341906a4389f1fc364364a72ac5c92a22a08b18e138950cc09a1e40909512c7304ad35585030ad18e5183455b12a15e31c2306d03f8da8f88f93122a68a0612b20e04843895963206578bb12c7305386210b1046d28d672c404595a04ab64a48a8438588ad0d45c86614a15a1a8b910f23e0ad5250d20eb183aa863188a9350ab0559b231d6907c2ac3540c2b421c1294ac8381258ad2398504568824ac1526ca0e51a9629e262ca843c9c90d4ac8daca0c71b2588524c729c504bb51c32a6c840db12a45da3e24a0928ce638bb4e450415a2c47f4e428228c6cafa435312469fa1629a24a534f1455131230b610d2bc40c39cc71465880e84352d16cbb51c2922462d97612516ca915e8f89191f0bb0814ac8fa7203995ea09374950b16528a236594a4a4a06210e3585f52551d414a4e909f0c7146588a701cc51a5646caf0a32c4162a191b31d0b1070519622b52b0ab1095851b364db
private lemma k4_4_115 : ClosedState 0 238 (0xd0010020000100040000000000000000, 0x2806c000800000424080020008000000) := k 9 17 0x2860554544b15c15434c4b03a89611751c859a64398e0960ce22e9b90f1cc4dc9591b09588da6227692b065884352b23674a161235841d45890e1370a99a648c7521c14512d61033aa603a9a639b069c96292a2a03a866588c183f85a49c8961ecb10b1255671033a53747caf09195e1120929691fc44a26434d301a627c674948696257a2a5b8455532260f61d442d0f1a64088984349887b1cc24a1883b1fcd301d91e9196221e033a8e589a64f97607542c47c4083d9625d8912b41d4c185886890eb38589d20c760c49486ace15206712c813a42305d0a50d12042e8d617c10e8f92b0b13a5690358ae2521ae8aad20486881642f8f61b62d82d956ca80b62b87519c2fafe1aa0615e03aa06578ab21c12c688893a41372bcd109b9a231c6c896588e60332160968a98e24416431c4c4d90558fe24a63b562596907c364b488f8b498e2ec40c130c708d3922a24a48c0a95a50318e398b290d15211f5a48798e2d281826b18408638389b20262466390f6ac4b117246b4a7e33818e2b87a22a268638d907c23e9a9150c71b2ca86a3ca260734ac04a12b12c6d8ea04a24a3aa8e05912d292040ec0ea2584dd831cc590ba4395e1021023998e00c4571ccc72c4a329c081a3e56c35c03ea3a26a0809c393c48708727cad06898e10d31e1d26388f15c2f022ac18584510e219a8e4382a61d90e23ceb015428866a381781342885e2081386d1ac571ce6384e48711e6c8ce0d91464395a0238d15fd47069ad20493e588ad848c2f3a48980bc570f658815eb185e5282bc510ae14a0c6bf83e4f97617616217681843cbb16289ad20ae10e1766c8438d6b481204e5194e0af15c2882bc9b27c014a5031c6715c2882b45703918ca50f6a98a32248b
private lemma k4_4_116 : ClosedState 0 238 (0xd0010020100104000000000000000000, 0x2806c000800000464000000000000000) := k 5 7 0x6f1160f611e22c6f2a493024c650a94946f0585153c48b1fc06f1548b95e0a38aa1b4f122cb1
private lemma k4_4_117 : ClosedState 0 238 (0xd0010020010104000000000000000000, 0x2806c000900000464000000000000000) := k 8 12 0x7a06e4982a9564380449f0d12122a82168d9153443d03892623c13d53c931bc1c4a73647f09a87a04a0f459139019825872c0a6a1395f4066338a61bd251372468b8aa087a564946d0d314e3882c806453039272688aa24a36a6a0d315448c4e45549453afa3f80421fa2e2a61442c8ae0a98a623e818ae0ce14c2620c8a50a4108e61e8848848e66c8ea0399a22a91e578a9878841cd354d3902a9e209c8769184f51f3c4eb05502c83e4381443f15301e8b20f90e39d4734c670af43c8b
private lemma k4_4_118 : ClosedState 0 238 (0xd0010020000104000000000000000000, 0x2806c000910000464000000000000000) := k 9 23 0x21d030841151fc5390e27ceb2441eca905322a6980298591047929c8128c5549583425387a3653104ad1707887a8f94e26e27e53a169e845c6f1174fc24698a1e8684ac4b139042d531fc511642e800b0a410a561a85105311729c730a73547507511f22a3f81a20c8d651ca72441a608f8db5f4214947f15434c9e8b393d47c0e63a82141c2168390d09cd921c0190a43d01bd6d01bdad065611e47501a8551bc2069c9574dc78819c6243534406256b2c6258ce9e802083d5acb18ce2585b4f4190a32cc790aa858fe00d53d19c4701906a2c857006a4e44b18c2c8fe081a2e9b90f1cc03f0410a38821ac7512d3d06447c2aa625372469e86a3387a53843c7312321e8b81046703d0671044b10d2122c88b88391721e958b18b187a4251f0d40f14ac7309ca73648101481cc53020a4a47d3d45475045d391ac5d4750878ae26236c754ac2ae91a3e6c828aca86a0670338ae355632bea295b0204751611e46c8ce2f26a4914dc21a8aa829e94e528076ca8fe1ac01483b1bd6318c81a7a1660dc216a09091bc710f124a0c685831849468a164546f1fc1bcd90d41fc1a6319b22993e57840d3d0338f20de5180ce478de549260134790daa08de6c8348389b20421134ac16d033647929cab012620a2a07908f1fd6742cd31370fe03a8ce3984b29c01642d94eb8853a623a8320a70fe3a9663c83f8e7154a305310b1d43ac788fe4897a0eb1a63c854848c7895e2a51f0699a28a8fe1e2020a063380e441075a7a348f21fca929cb7
private lemma k4_4_119 : ClosedState 0 238 (0xd0010220000500000000000000000000, 0x2806c000800004464000000000000000) := k 7 13 0x328948bb4944e5070588f201e9623c87531c0f22e9ae10735c92912057a522ed3d2440b26c88da5211245458a4a4348745c1472c45e8ea20e0f66b9120bb49483a121482ed0d05da1a04da6ea591b41c1629ba268b82ec0702cc7521c4248903997648a7a0f65ca4a298448b91761762e53d10704fa4a41c6d09e8aa41c892c40892c45c8b60874f4b344c8b
private lemma k4_4_120 : ClosedState 0 238 (0xd0010020008500000000000000000000, 0x2806c200800004464000000000000000) := k 8 17 0x22a2cc8193f0164732044480412da818ae164811472247906b0c628e8192227e6c94e30214e42c29c8580e9c8584bca7a8aa4a0b34e50910310b09d9d642d1512922a8692b20e9e81124f8f21b4e910919b0ecdb5041652245890e0b198351ca9a0614729d0b4f428ea495306f0408870f44894e8580b6b7a7a2b51723695845c8591f54c54c9d89593b45c8f8ab8c742d3d49416229c730eb0ba2c4bb4352d03685922c47823e455531530d56721c4344ac4ac6717610729c13c8a90b495632bea283c8858524948689ca0ead810e23d170dc2445d916a988696920622a40d532c2a0a7a9182c52b1293a50f
private lemma k4_4_121 : ClosedState 0 238 (0xd0010020000500000000000000000000, 0x2806c200808004464000000000000000) := k 9 17 0x2b424cb316e0868561ccb329c3788686d1120368ce58821c4fa3e568b94f405ca0633a467491615602991229cb71130875fcab52424c2062c90e26208fa2e9ea0646cb7037844c1f5850f236558f203693e107194872b48b36424a43c6b1b20d62261e89e82c89f91319c59450d1f4b487a723c89290f1cca704f4a719c05929c22620e0dc0785e338a69c816207d610a71661622983588e9ea720c80bd090839134e4878de06e4191ac1fa722989e3c82f46f14728243ca71cc9303a88114c212298559471bc550ab1626c82f435cab24c6c89c89692315cb11e42c44240ca9e89e8f2929134e47321c1ac45414e358538e61e92636410f0bc4545b2c45e8da05e03314c35c5d0f47900f21787a1cca72048b03648487a1622a8ce11608486e1bd6f13c818f227a1624f46721e399126380da3a80bc6d1024589b31c0ce9e81ec4089e9161e89153c3a55b29c126298408931cc2cc8b07302053d2cc8b154049a3ea78de22c6d0e9244e701e8ca116116378715fc0c716e29a263a5530328750e64982e91212203587b5a43d0732446502b05e369164253d5042c2434b112921a7491343c2e28f8328911022e28f88f9094953d00623192200f806b191624a1b140c95a3e0f62250b35c0e64988931c16cb74f45d03691607b24c5993e2dcb14b4bb
private lemma k4_4_122 : ClosedState 0 238 (0xd0010020004100000000000000000000, 0x2806c000800404464000000000000000) := k 9 16 0x378438298421642887a03fa6eb28310e70739160a87a0621690211321ab18578bb1468582ca9e8d68f804116418a8e3f825a3c4590623f8e72ecb11b41fc4882c46d0673654f09ea5641d090bb3443507f1162464f401f2c47f0871c4488de6c852c86a5207106d0850d3644acbb42415e489a20498ce2163590e06c9563586c90e3f82ec7f1220de24602d47c89a7aa79161b23ac47cb1048afa16a121262c5171c40931ac399160d612d2f208962849120224499769aa7a34aaa0588a324c7f04989f0bc8b09e82bd1f226299e20111ac28c9e962849120d722c13c7f01f01c9e228d292164392205e10e91803fb0ab2a7a9ca6e34a4a2a83644344a5695951f20e08b4e425a0c1aeabca968f8a0a1a41d650bb1b29aa7a0819769a84983f90b2a40a3926208ae03324c5e9ae2dcbb5940422566b9262dcd944c08ba4613d09489a8226a154252b284a1084f412a262360629ab621c9b245813522c3103209aa7a09a1382469aa7a2f916109b20fe759224382826c91625641c8589f2a4db1940b221c09b2c4190d54f09b10e848102208368d92c47f0890ce6b9760398aa0551fc48cd959c87044a4a6d95e0fe0de07f1bd472ec1bc07e0e620a4a3fa160aa9432cc1cc592c40be4a43b24c10e849122a83f800307415c4f0941cc551648707f2c4d90d90399b249810e3f881424290c4a30449090dc22640841c8986b20449a7a28c6f2a475
private lemma k4_4_123 : ClosedState 0 238 (0xd0010020400100000000000000000000, 0x2806c000804404464000000000000000) := k 9 19 0x4b47911b51421c25a4394625a698ea0d313416423c731d41d428d391b52504b50f24c448788224753a4a91160f20870f29287a25a3c40c42a4670f24983c91e3a9465381123a9252c4434929d225a4c4435450869174b44b52b0e946c7511b19410d58d2d1ce92a8e5d851c4f8ea1ce51c9d80da74a5a3c4930278da4d8fe0aa155155231e24788909d93e06d025a724c4790fe2983c87329c930988a601914c14c6753c04241906a9693119c5324c14c7f21c0f413121c3faa63c9126384481fc6f1ac24c53c12d251bc539d211b1e5132a426e1fc4f9d601a9267584b5531ac3ac7952c435132442a41e8b916504e4bc98e2ed6552c898ca0128e65d8b902c52d21aa9aaa2a9168f8588748748b10055e471122c2811617634c3d1372a5795946503f88f19cb58258839468b886a120b11d22588b850d0d424a35943a43a44b51475043843a121b848c9b8ea1946f02506904a1e81e4871632c2498bb1623a94607f194b94952900560aaaa91858414c2945d2903c9a62440fe21c5311603c90e29829936b386995503aa7eb0aea5185140941fc45862b08c1a72369629289c89b95501f4e54b008f5a53b26e14aaa494b147c0530555509baaa4e51f13b00aaaa4e5234944951b44c12534c87055a3e899ae8a80bb59ca316292821d6109ca462720b321c4f8962e4d301e82b8ea438c728c5da4a298788449621d25483c84ac2587a0621e47521c0f23a91e518478892eca704c47548c1263f82a833ace4389292344cd33450b
private lemma k4_4_124 : ClosedState 0 238 (0xd0010020000100000000000000000000, 0x2806c000c04404464000000000000000) := k 8 15 0x6b24c1b80c84992313947d1329c45410e1b9b2087a265489129c6896e0c71a689825a639ae27d3d2cc13d26a899525c841c8910216116919ca902a50b19c459265384540e63d82a47b10e1b9b229d171a25b809111e1b86f45c459b200d4674f48110e5395e0a915e2584b4c71466b9661265c8ba1b216747c34d1721c21a8a8d927c10e24d150d142cb30811265c80d613e299b28b96e2a84f84989f1bc0411310d4630b0a721472467889623e399021fc6707308fa2628c672a4041c1d12c584410f46703440644b0821e8f119c930fe1894e0a721c44814e8fa5a14ea098e18e1263795234cb30a722a0a751ca08960fe26e3651754c0d147d1503390223c19c4888f17407a398eb21ca7021d6318e53a169e84551714e11736404142c86a7a51ca74aca32bc75
private lemma k4_4_125 : ClosedState 0 238 (0xd0010020002800000000000000000000, 0x2806c000800100420000000000000000) := k 8 17 0x1792a668c11e41370822466692a294d921406f1364a89f3641a46b2440771a2037554d9254cd12905bccd25414c2695a294d921445412b3345892a2b4d912b3c49108984dd293350d1d2608ce044a26122568b136443406a4a88595a95915334730890911123180ce6ca5626e8aa2610d0466080fa328e93048f1222252304399a07499a304911123182b4c103e88a22a242b193e23ccd11501319cd944c15a608d90488c666a469f8fe12a067254ad12104dd0f4a4909d20252bcac6a4a6e8f887813f08990b19c79163245734f49515a7882443fa2643d494accd0f106692a2c50f13728207929456a624551312b0b115a788b180ce48a92c3a6e8f9b207d1020ca26c73122569828188789f0852240410388620741924c4ec9f21425a87923224bd00891051321aa08f203890aa080c63e8308f64d8934e46704c4d944d0f2943a44d89f304c7
private lemma k4_4_126 : ClosedState 0 238 (0xd0010120002000000000000000000000, 0x2806c000800900420000000000000000) := k 7 11 0x9b126588b906b10b1e4122338e64a849406721c7948c8da162368a97a10e15a23c47c911fc21a8a91f24c1fc21a4ac7923c45423e3f88f1e49f2c4cd03c91e13154421e3baee09148c13e1a84887e8588fa2a4489b90f33c0ce3b80c8aa88f8cf604511540dc3d2c4952bc24cc7
private lemma k4_4_127 : ClosedState 0 238 (0x10d0010020002000000000000000000000, 0x2806c100800900420000000000000000) := k 8 15 0x14a9da7a146146a584f8ad4ec1460fea593b58d3f020a6e1cead8668950cf58458d374ec0c75853b36d0f4a415a43d2901fcad21e949260b11828782aa3f8b74d49695a6ca462764dc2be4ed2d048a864e52302c53934d3742c19748c4f537244146358931629c8ad4a44ec28c85a6e67a4a05494b2a29b85496e36c4101fd3d2a45791221e4dc4b41551f4669462bd374f414633537544b109fa1a21a1264786e11c4fc87819c8f13ebb8ee2dcd909fa5a50412907d58cad9262147f10f23c770252c194648d3f4dd0b4ac4f45689592624249439c46d5709115aad9454a421a3e8288d3255512c42828d99e838085a7a3ea72338a48929ce8d89b95e8f8638448448fa1261f4679462568795210a21e4944a54b1294aca32b4d7
private lemma k4_4_128 : ClosedState 0 238 (0x40000d0010020002000000000000400000000, 0x102806c100800900420000000000000000) := k 8 13 0xc709694a2a53919c5682bc910af23c0852a53903e9522f4910a32b50b0914547f047a6e1d20fe48804a56338ad0c480fa78b1e9c8154952446701c9465690e15521a9584a87d06f0731f45eaf24884395a2884ecf10f141c31d1f07d09aa864fc28d070912728f9e29491512cb10a9172048a7e518504a918258d1b1f424424427e5191b50428d372a45c92a0378278d614c85141254a32b4cf129028acaa369490b0398548fe5b85e90eb185e4ac962aa9220fe21628219ee2a364fca32b489
private lemma k4_4_129 : ClosedState 0 238 (0x40000d0010020002000000000000000000000, 0x102806c100800900420000000400000000) := k 9 19 0x24407e588cf19c2e2678e6548488733043042455709a952a0860a9211324654a7e3f816233d29434574aaa2a12b4a507033d3f4a43c467a260390a216c770912251513d0774b4a0a16b189693b24600cc03634ad1414ad2922a33d1b28c1623045ca160b935c4fa2a698594890430963f81fc6b2c42a409f1fca91629c8ce06b294d731c3a415e4f8369224483b8892a45c8554f111f2142681dca318e34c27c11e4f94631c48b2a0a84acb1a6e22a698c75941624291509f11211f584ae90a2c2564654d428c0221e83910a9688a80848957d41594a901fc4093e518d32e40fe489823e851858ccf0850ce5791b2a42465784389f34cb12541b40ce2452326e9491f2f412a194910328215291043c8ce24493163224a50318fe11b1fcc110703fa16b18678948cf7151b28cad1bc1fc09b1fc252c46083f828847959252258932c41363c9523041509694631c07907b0d4210d2a0847c354b4a90a30a308906a54a5a5c88d90b3056504dc9f12654831c9f224224912f41f4748224d31465e85197242848846c27d0b22a5e8b934c23c0f22257d10c22abe97213e5e9464a84e4671ae0638ca9c8214d318e6b89124c4494a3081446718e23eb184389f46c28c0d31f45693e42827c7d0aa2149107d15a4d81cc489a60bea46288412bc952c40858fa51816c8512a5884297a4f81461dac610a254b117a48842ca32b48908a89f90e39ca306731c9304dcad182518af33c53
private lemma k4_4_130 : ClosedState 0 238 (0xd0010020002000000000000000000000, 0x400102806c100800900420000000000000000) := k 9 18 0xca9483fa5612b24c4a4899b24a825232a1a0cf1e4448488534931e444a960ee19c9b254a9048a1a1944a83289503298e1981e47118c4344a8654a44351524c41c6b8a493d42c8a9120ca1ae4a9b2528328e906b294c113506908f1350d044820abeb288786733ce908903a4890dc8387e19c11343474a1e244cf0498ce0b63b91e036d7d6747935c95027a1e8352549121e14625686831c47b2ae58838694615f423d9b03b93935c47b8a0786384210b35c21c6ba0e18ea4a5212a8a9260e943c4886b874a1e8591522444c6b84781042391e898d7254d929442c126b286787a21633c690cf244a301fc69122898489ae6c95a04991e4a824d2912326a8aa1a0a542ce9334093434a51350870fe958858cf434ad3046f0a90c729421a4885690a08f28c1071e4d731ca512a498b281e4d72940ce4383293e35c6b09e9521ae2b4a522415a225650c597130eb290a3fa1611211420e3790a2523a44b48d8ca2360e42363188d8ce2292a25a9a95211e5549a9826785285dc2a25553748491a7a8986d850c6b4d41fc1fd0f48d0d45402a469594c290a29529049a1e05a48a461950d622891864c554853515504f9554d45510d17242aa204d56148d0f04dd3527d3d0914351509e85185190e56a461554fc69a628589899e8981465692612215a2a48514a8588d99e8384c51b2260cf44c4856530a4288594a74827a8985c9134d51505bc41c6b01f94a2e49319e9d94610d294c74a4d75747d
private lemma k4_4_131 : ClosedState 0 238 (0xd0010320000000000000000000000000, 0x2806c000802100420000000000000000) := k 8 12 0x4e49509551c245230aaa464089285549ba4a24a8d97a4f82449f2cc089a8e3f97a2262628d851c75012d471dc854949f022d3144c91812544c8da8ebe8a210b20e91885a4aaa92a010525236a38ce22e12a9293e4996204d47f2c49b03263e8cd6dc4aa6a4f827cb101371fc752c49b00ee3a9622245727cbd0588246b390e2dcaf19c4f92a9281f44980ae4289b2ba0993e588b94351508d83f88726c7502914927c4991224421c5e89b15e0e206a1c49f2c48508d93e09148d0d334bb
private lemma k4_4_132 : ClosedState 0 238 (0xd0010a20000000000000000000000000, 0x2806c100802100420000000000000000) := k 8 14 0x21c24c21444a2a0954950b27c04521285915254b304947908993729e43895454751131174a444d152241431849322a0931850b2f414118425a2bea08de0de40c8791644a620d6149504711171950d06b042d2d19461494bb04c50310f3641e51522422622c65019c8b22e899125d96e5284b4611222ba1468a8911f406b1365d84545da964994a12608b90e5d893294bd434023d0b1d449a4a1268694a0a194b4a4930931e28a9462261d44dc67d25242859664a9821251fc0848b0458650438ce38832a2a42c9308b10a44822685886892a7a4a51721c13b49517032abe5a51321e4589290d24cbb29445c40845c892941f422e9b83b93b494930892951528cb9
private lemma k4_4_133 : ClosedState 0 238 (0x8d0010220000000000000000000000000, 0x2806c900802100420000000000000000) := k 8 15 0xda8d6246aa810e3e82ae38aaa4aa723383e89504490e12a578d604847f1f5790fc9112308915525439691a1a48845c954e5510670a244c2a69091b53c22c2423e8f10f11441f47954c8da4a05548b54d212361362aa2729baa646d2502552124aaa96945c8700ceb5916a991b15f0910f11d4116238511fc26c4988b19d53494e703581ac870a54944554caf51c0ec378185534940588bd4e4590b11024892a5984282254719c2f41020892a2147528c49406154d2328252817a0f8b9494a09461254e412a9c8b224a489664389c98e24246c48c8d88d9622e5250294b11729288a57a1611712322e6a92a0a7a7a1d49ca4626e8b91b2c45b84dd23304d909292a02f4891269289b9414356324422415e448be962928b946c2540de1262bd2358c9142d29
private lemma k4_4_134 : ClosedState 0 238 (0x40d0010220000000000000000000000000, 0x82806c900802100420000000000000000) := k 9 14 0x22e334af01fc1518422c4284395f1f4a3045c611cc952c408b8b28a89528c28c0fe8a9365897a1462bc564a882468baf29e962042962305233642c48581dcb12169180ad092829483b8438af4a52558c2c40b258a2e42c0bc8790f53d25a5890b48c1623ba4ab892211545c2c460a5a1372c432617a3b9468aa4a06f015a6e8488b4a417a5189d88b2c52d09ba2a42d2558c2a29d82a23ad172c485a5a22e8984ed174557f02c54b0a89629d90b4b414685a4ab893e1172f426c7503889b2f45890a13602945c27a9684f4410a5411c410e2cc358c222e388ca2e4a50bd2f20c14b4710b207106f1aca5093252668ca48824523024d5b48c89916276035a7a528c14b494a2e409760b14c44d56315507f5853f131282b3826d4156c4d42ed415fc2c46c8ad86455b2a2849414a409556c8b16b2b61622ece748c9aa2a17316b27d3745c13658a5a9d88b88b89e0c794623d2326a8a8d950c4d4116a8a6205455d22c1b54148d1544d0f
private lemma k4_4_135 : ClosedState 0 238 (0x200d0010220000000000000000000000000, 0x482806c900802100420000000000000000) := k 9 19 0x262a397a3044f45e8c127c0890cd472a21362bec18338250cc45c48cb32629e80b2338de0ce5caa24384f4892dca50750fa085494a30338272909315ac3f22c95022cf149491029936007c95122d991612a4d86607d26c5d8964385cc3c5554944953127c29643c8b1211734949894607d4949f31c1b92247909b02e94610e52a8e03ba463f89192528c528ea02942aa422865e531574928ae3c49f0430929e23f8b72447d007ea7a4214329e57d710615b4b0a4a7892a07524406a5e478a424499a9e817f2f22b93e4e55d033aaaa463a8a54f405fcbc8ae4faba3e88b8910751f4dca7a4489892a08b4c44c42424c58751c671765caa25880fa518a512a14a0b719c954841f413e3e94a255354f428c08b1fc10a6388728c4f8fa0522aa7892a5889182cc75176a094a13f2764497a928255550aeac29a85853507d1363425884494aa38ce14a5d9728a82cc378488fa9e82cc7d4e44e4a0813e13e2455d1f4b11769e8b94841625047d4c457423c4face112638554bd0b928c504af94a1556a4b151c2c44e48705893e2447753c25423ca514691a4a8582622624496e304a5146045c674f47d0378fe22c952c4d9
private lemma k4_4_136 : ClosedState 0 238 (0xd0010220000000000000000000000000, 0x2482806c900802100420000000000000000) := k 9 18 0x16f59d2d2945790e4ec53c1ec26c8715ea993b4f40795c47d12a0b227c6382b82243ea5a25a5955521c0ce498a331d531570f2a1a8e58812a9ca46272a1a5214613e0a626e0ce9d9231fc2462b90e0ce1821547528c1e49313b27c7d091afa0ec1d44f9e214719c29254b102cd411d45889485504ed37141674af51c504bb2241d40a6644b11263c8fa0c211216edc8f2644652942fa338126158ea0a393e13e52b6e2b86d224bd04a45744ed214dc4dd1751c672e51508509f5bc1124f84f49f0b117a518ce1dd6715d55c4e410e9cabe1595bcabab614a1769eace04a90e5884394aa7a4607d24c4a84b42ce9694131c121164892ec8701946b0c6608b923ca504b5d72c40654b4a0b823093d27c0fa588bd1720892c45e8b959ca303bab603b912588b9114af51c28c122af9622e427c59c450b10529622f48957496a8e02cd5f1f4b117a9ca6e85828d0b1232ec1224484f53942c48cbb29442c5d9822760851fc4f92326e85842c24427c7d4f563176448952c509059a7617a1624fa163a64ec342308c2ace9694117d03e8f2af89095f09dac24a8853c4484cba5a588a0a2a0c18b67384a8164a304559c8957ca0a52a38136d584889f66c8905f56721c2621530dc30afa4848716244851c872e4a5026c6521c852ed1b
private lemma k4_4_137 : ClosedState 0 238 (0xd0090020000000000000000800000000, 0x2806c200802100420000000000000000) := k 9 21 0x2f44f8a90c72cc15d48d0d06094a92820e4395a08b2b44d8fa022cb7254a906708690e4595a2cd4102cca915a869074242b5254a41828d84f98e152043b3e46c8b1593acad05495a5ba128f92610d3a41c41c41acad52c25a54d1f0ad58c48d5743427a91a2a43d6b04b27a15a15274891a1a4548791609594a2a50d1854109cade08a0ad14aad91f21c126a3a428d8b38b79d2869154944a40ea2457548c1ac4d8498252cf916214870911acad47c23643848d6f08746c6511f43525424bb094ab63a42b627abfa460f2948e903387594a22851020a3e4ec27eaf9534ad6302294a25427ea58eb54c530770294bb17f1d68f8ce31c330338b60da0c70cc1194a22807619823114512dc03a4150522e863b8a0520cee2808ba2b8842867684450e21980884637a4601bcbb48c95a1a41cb35ac8b029645827aa59165d95a1d64aa3e02155b09a9524a8a21e52913d47c2e28f9294b50d4242466088682124388548d6f2ec22c4998e9296209199a8691502450d4ec2764fa3e21a47c12b47c9b92621a454b307d9f09e89e82b07357cb117a2dd0d4fceb039823e458854ec3758c4ec48d0d01ed6707691a3eb797602a53148ce90a19522ed0d00b14fc73116bca522ed2b43ca7015524a1f916589220bb2c45c9361222564a82444a96202f43f5ac9b17654aa63984a8588b926c2129f840a1e5384d87892a14e26c4a8a583a8278de139165884fca713643815266a3e408460a709c1164d823c8b136244270de5883351f2044348c2b422a3a4b11f418214b22c8da3e56822cad0ad4348396224603a916164ad47cbb4242ec22c2ec872b418231c5da465888391b27d2505d95209510d335292b54124c7f
private lemma k4_4_138 : ClosedState 0 238 (0xd0090020000000000000010000000000, 0x2806c200802100420000000800000000) := k 9 17 0x7482a56550414656a4a8d80bcb713e8790912b0ad1729282b43a8fa2caa092543412a5d54129e8782b5410c19464851b256838166869523050924c2a42a407d27cad0a92e4eb0a931d4f07595a2e5250a917a1525acad09695a2e4eb01d65692292a361526391209327c424a91fd1f1312560a34ed251254340488a33c5871594b52546c46d0f14f0a314746c31d0d49421e2450d4252904f8484951723790953c1f4b489cad642448c4b44c5230e6b590952c8b03e8cd24c5498e1213046390946d1f027e5fc755ac8b04a95228d07094a1a495090668a79093ac8b47d3d048a3e41c12a2251f12b43c4841223ac9547c4b498a1a0b687ad61234355d22c09a86a12a89620a31c41d244952026ce947c4ac91813152d5326c4889f47c87ad65748b2125e84f8a333416f48c25249a964e51f08691b24d4106506b54c47c48c4b49ca3e46c871624983883a9624d8a922cad2ec0588bb0bb53c8b4f51f09189d8a893d27e91ad645862ca95050d01d4a313e5e84fc63a7646cb149515
private lemma k4_4_139 : ClosedState 0 238 (0xd0090020000000000000200000000000, 0x2806c200802100420000010800000000) := k 9 16 0x9f15421c26c2a9163a8868f25885d8b90c71164f8424bb29c890349360da4788b112548388848b122a869220a943413518e598b947c8908785ad3d47c224591d24584488f90d4b52521258875822a4389136e3684548490e2457548c4352b21e5d8488908eb2465d8c129ca50929620b729422a8f90d2c4eb0b10a711f0a74acb1115294eb22c1d40eb47c74aaa27e929620fe12147ceb21e5398211223e1d64c4a72dc11f1e29187a589520b31123a89194e5192a10f00221a47c165514b405957c890f4bb16e051d4328ca712b21a424bb09191b4946ba2a5e819d230eb24427cbb18e02991292838a1a5196205d94e22c8905889513432a1a06f51c2c42c44547ce92a4254135434bb494b92142f408b18e8f96214a5da7a09f1fc2125384f8a3554c117a4a84ad6b12308fabe15d3ac4d0850d6389622dc10cbb29c4a491a121762dd4143414e86863a3e46ce933426c1521728f91229ca511f075952294a72dc04e0cc2624255314c242ca845a7a116988b93ac294c72368f81847526a45426229848b2209119da51e4122c381743aad645835a1296a1a27e2361bc7892228610948c8da7e5185298e92822c4287a0639168f90f236969d25884d4a906395226d1f2047d
private lemma k4_4_140 : ClosedState 0 238 (0xd0090020000000000004000000000000, 0x2806c200802100420000210800000000) := k 9 19 0x1724f89b1520a910d334ad1662e4930ad0ad1727583e98e03ac8b4f4ad4242b45ca4a14f2dc1252445494a1162a4bd1727585487502a4eb24ca193e63892a364481d654a4604f48d916a995a0c64fa1215a27d251fd1f109084a0e0cd2b50d58c0ad16e66a1a256839161470ad1669ea1a0912941d4484cd1525e84849530410e29e66a720af916244874b4ad47ceb066a1a8794e09694a4853b04fa120d63a52d24a07f0f45e41529a9456855b049aa6a885485046d2953d48c22c10e539b715c14a4d8ad1b52b4340d63a49291226a4e424a9d813e3388b12454a7a29e54535644102b18a39353ac54ca3a960871b5234b427a4482963588903b3a56b22c2924494ed294a06f21a494bd172428358358a4912528a888929ccd014e4588558d090934e407104987a40a7a2b29aa5a0a74ad390294b91bc24c91a12a590e08110e244a514e3595a8f818274a5611f21c09b54d47485251254251b066a1a28209b13ea89294aca49d28797607d47c0fc4989f4340c71f44aa3e14b5042452308b47d0d0bb494a505b8bb4f424448c8f96e31d0d33411b2952530515
private lemma k4_4_141 : ClosedState 0 238 (0xd0090020000000000080000000000000, 0x2806c200802100420004210800000000) := k 9 19 0x4fc7f2b412b4344ad072f424a5195aa384f8928e946c35d0912b0ad1728da0e0fa1d241c951522fa5942141542154b19abe807c3d4d5a706ba963342110f0c1152248668763a842492afa504692b424a1e97218e5992621e42415286835d3b256879072f42540c158c634fc2868692528cad16653a5213524646d0701162c9469192b43443ce9063829c45a764fd2d2568684b4c3a4a8d84ed0d23687a8e08b03ca7643d0943492819a87a1a49428e4ad0d21e21a84b6e2b82d29da7e46d070574b2a36929e29482ea918949231e408b4ec9194a2b52d4342a452ca341d3d2c40968e2989d209353c294e94ac022cad5fc14653ace96822a4a9d83f822cad136ad84daa2045a964b4ad06d2953d48c1624948b0ae059104568b91b52b4340a5182a09d224615a2f5290a351d2546c23656827a969254ec5045d55b2a291a1a8497616232658cbdb3e0ad0919623046161d4f2d606314a2a4890cd29c4341312243e8f25484e50909353c8b10d244b105287522cb3014d5524a4a9820a4a9e1fcc12e4eb04b50952c9585254f0a90ad152a78a718c39ac60911523188492604b53127ac3a9e1672b50952c4aceb0a914e10a1ec13c3304d90e31aceb7a46135276528162b1916569665d89d8a1a4a8da3e1d64dc05448922ceb2c45da7a0a31225881d4b112260830458a8e0a315d5525418e2ecb114a44a4a0b34dc135252588bd43c55cbb12291823e588ae0590e2588b31e4a0a761165054b4342ec24d4b35d15
private lemma k4_4_142 : ClosedState 0 238 (0xd0090020000000000000000000000000, 0x2806c200802100420084210800000000) := k 8 13 0x83a7a5b9522f412a5180d2084b71664a95221a27ccd24c2542a50d05498e3ad4f0a549413e5285289b2dc18e5b87497a548548c72cc890a91363fa3e12b25425247d2b2465486694a12b4348784250d20e94866a3e5e8c10b7a5202bade0dd1f3acb329c1090a53510732214652a6214612151d1b0c747c84a4a1072569a80eb18e1e94a8f9094f446c8f92b494890425351f4294458a34c4710a90a908b4c4850458526681154727a11f64419da5584294291f44a42945e9460ce14cc70a73ac5902283f08b146c394e42471434b102c4eb47c1d6548a50528b22523e9621d65985397a8683acb30950913acbd051c9191b4fca32c42440b29d923254c149515
private lemma k4_4_143 : ClosedState 0 238 (0xd1010020000000001000000000000000, 0x280ec200802100420000000000000000) := k 8 14 0x16619ea0827c11e3a91619526a8f9235442ba3a9914a4b13342cc107674891071141262455515424289a2a588fa19a11654824c40895a0666828cd72a4b30b711f334116379aa5782dccd0758af3346aa7210353d3502f50b4e42bd3d4ac29c5ea2a0e20af33c859aa90aaa4a80c28a8fe29c1150192a6585b91d4a31410a2599261ec40831c5b91201d5613049316e4a87d2a428e47d6124222a56c4545550722c0478ce3f89f2a45749146c116a39432c6518a384fa3e41cc71f4b149423e30e10d7d554003281a56b594e5192a2c25341262dd6129a638af040ca59ae5b835c452cc9510724a2cc7d2a531
private lemma k4_4_144 : ClosedState 0 238 (0xd1010020000000000000010000000000, 0x280ec200802100421000000000000000) := k 9 22 0x135130b707f2cc9510f26215a3044c49aa3612a21656a420952b4304931aa91a0e0952a4139584ada1603390e0f657a1643d552b4254c14ac0b3262449520bb24c2366c90b21c4f95a8989e82063f92a2b5212360892a44a8911211622546d93e09f1664a8851fc2542b447976244874ac13eab840c8993e0632ec26d0359c0b92545893e17240c8f51c670b30b340c26c4797643a3e15a2561762b51f40c8791535c13127c4da3631d0753c6f0aa9260d52544496622642cad06a92a18219a1b4224914f4b107f12a5c8215552b54f0d51151aa89aba3e80a65884095e04340c7f0214a933c19a8193e3384c42d81fd5f65cd3a060ad40d4b2dc1cc0b19526792a818bb35c63a3e02c4ad4e457c6554b4f51f03f8ad16e9ea420d947d3144c09eaa6a5a3e48c24258a268384fd0313e11f2268188e2266b9074ac0fe27c05492a27c478460cd031630b6318ce02712a27c6705692a26c4fb0e4381665484495a2e50306710e5d9ae12352cb718e8f84a51b09148d070a593f4f420616ea5a7a0bd5649da728f89c8ad0a3af24e53d4848da2616208fb0e43a9615547c8da4244d2b53c11b2b44c46683a95a5d91544c15a5d9294ac1211bc9308d9232b4d919e83a822361b29185683553d15a9191b05e97698a26ae9161264f427c28e0c74e50714346c310da51828cae9555e4912c40188eab09626081ecb306b9221224596e0ca11b22a3f83399e578286a08a0ac28a94607f55cb330423683808a578c155d1f161454b91b911322a45807e60ac28d84884892b48caf2c49508b15e31c147073605215940672462995e2360ea8f9121f5612c48509f92a04a8eeb384a9468d846c9195e26e75a3e06f13e2dd1b09190e08e8da3e49822c8709f9161165b9220428deb18a188990758c8728cb12b525
private lemma k4_4_145 : ClosedState 0 238 (0xd1010020000000000000200000000000, 0x280ec200802100421000010000000000) := k 9 15 0x10311512943d3704fd2142c252a493146c15e2dc9148d0704a81591f5152c4911769e82c47d03f9622cc12258a7a4a82553d27e5ca4210a1f44a84a97a2e53123689858842d2901f4b12242060ce859622cc954f4054a165792a2f531015e989520fa589120b315e9880af0d46742c2f4a35542065881d50b2bd3d2556b29c14e2cc18f2c459a7214e9aaaa4a82eca94c442c5d972a781524a95e1312a4bb129305414ac1520b1254674f40b12553d54451c51d3d48448d1501eca916244827c58a060ea5792ab583e82429e9622dc9505b9522c409b5545c9622047d091112668152228fe03b03e9e8b92c4955ac8b05c9522c44c42a5031d605547f11ea39621225b91624613d2c4eb29c950598812a4152272338044672453d2c45c8fa0359624485992a66a9e8f82043d81b83d91626cc118e5484fd232be51c67422d3f07531d1523e13f26a4885192d51d1b2c40ba21ca32e40d20ba3f96e0fe0ba8b21148729cc10892e411689827a91a2a5784ad6146cb125409b19cc70410c0aaa03fa3631ca9146b08b2a5244846c411224a9621ae4acb921525
private lemma k4_4_146 : ClosedState 0 238 (0xd1010020000000000004000000000000, 0x280ec200802100421000210000000000) := k 9 19 0x11f17f55426e48c8a96e9e92a2460488ceb1a060bb47c91a72075a3e40c874b451c2a565484ad09502dc67092b09524481fc428208db26c1550642c9024895a017a22b0a2b2aaa3e28e89a060ad10c609d62468792a03196e2cd3d1520d52dc952256b08f90f52415a2cd2b22600c922548ad48c12a12a224672a281a3e9e82f4cd04fc128e2aa95a15a15a3382dd5f4fc244244ad5553d48412324254a7a8aaf224241c8989f81aca915a9ea4643c24643d030eb0568c73ac0ad17ac1a8e56d0311c4f52347c242b482b45dabe9ea2641d8711511548c14e318104a7029c5f0fe568c718c35c6f2044f44e55f090b4ea596e03787d4f4a91290fa6099e28e07f40c2429d93944d4b27d1f09f0090411aa3d89f29c23e9e9ae9581364486c95a2e49f8c74f494a0eb59160bb4f416e02c9d9392ed212360438ad2545483e15a2a426c5686602d4b0ad48d1f048440d4b47c7f0b92ec6ca5629613b2b52341c23e5481fc12b5245922cb31524a83045492a214b90b4a3e11f20e9e902116176252609361652ec9121c1762522544890e8f90f35c0c147c7f27cad1bc1829a92b25219a304484bd16eaa8758b34f408ab688518955423e6e53d242ba811320438a7a4fd212524b5652b403496e2cccd2445491253831d3d08593527cb90852b47d53c12a16e54a0643c20646cb31293042163a95a9581666aa7a0a912a9e8ad48417631d3d48c8da2612a25214e11b0ec24246d6511487126488a92b412a9498283a8203f8fa4989b13e1261225b82e96609f31c27cb91f40ce908b701caca4d4b9214a906d833cdb22ca91360a71723f854a363ac9530412322c48a7a272272b28909574f4bb09ba8e48c0de48c8113d2ca488204871d4bb47c51c4982444d90e2dcbb46c24c13d44ca74fd072b525
private lemma k4_4_147 : ClosedState 0 238 (0x8000d1010020000000000000000000000000, 0x280ec200802100421004210000000000) := k 8 16 0x15e14b40c118fe0c627c678ce13e6b84f56315e8381594f52309504685ac605690a1849526a10a1524895e05e91318c56418d474dc95ac62a2918ce8184c47d0af2244f44c55113d4848a92a75821cad2ec2566ec18c3988525448ac611224424427c892141628596307f4e4272c3a424aa0611226e5249e92a19a2bc6086628e50d9f3ac2b4bb5ac043b8a2282b4671d53d051d3d2552102cc954f55122abc94e1660632a42c63193e26c6712302b495136c390e35c0ad5254720e8d91628e1f45641fc489b22a49506721603f87e9e9162465389b2b4334bd03f88b2a4b318281848807f2c49b1523a95a1526a8252044752b4bd2ec13eab840c9f2ae3384c47d00b11fd036ec672542ec8929ceb53c11b2c48904e5634ec26a525471228d827cb91827592a15748c4c49e89e891a728993b2ec18751caf9728d95a0b89522451b1f525
private lemma k4_4_148 : ClosedState 0 238 (0xd1010020000000000000000000000000, 0x8000280ec200802100421004210000000000) := k 9 19 0x912b44a50f4dc2c42c69f89c82b460a821f53b13f4dd2942c33c3e8a485fcad4c5410b353d1b09884e5291674f461490a624a8852b42c65792291a0e22a15a28615aa09262c41226aaba0956ac31d9d6149fa7a13755413f554ad1728585ca2a1621620ad114a72541623ea2a3553d48431c27e548c729c1d41162c8890f624cad36408b124049714675d42a95a354bb4c44c490a36898819071ae025a9c8bb554a3040a7a4c52313127aa394d42c484485472468989893543c1269e9210fe246484af41c2a25152302049510a5182553d18928a4089f40c40c57a7e2ed0b098ace878242a384a89090ab194643d130af41d6b06cace36c40c15a81856ac685813f1fc952c45da269e82062069fa1643c954a414740c2c459a264aa42bc94e1760bb485030058b2a3387f29c4789f59c3654b2546da1e16d2546aa3629a0589b24aa7289a9e27a2cc4287d020e539aa5792a04a0890948514709142c6c80b29893d0843ab2a4a95a305414ac1529e89e96228a4fd2909309ba524f4b109c89528ccf4ec2a44e4b10870539022c4af18e94a4604b56751cb119e162057aeaa399e4a819eb09652c45c90a16751c16721c3fa8e588d58578ee09f66c5040328d292b51b03a8518c708c2b96211e2c4c117205786a604910b11665485142c8611d4229822e49504a8b0921224b117242a2a04487d31c15a428956a42b42724892a4596204890e225671165d831c2b96216212b35cbb2b42b45892a9e85d89084a87d51c9196209ea42a39232e51544d25
private lemma k4_4_149 : ClosedState 0 238 (0xd0010120000000000080000000000000, 0x290ec200802100420000000000000000) := k 6 11 0x9f046c9f13689851c9b2c4bd0248fe2444595a13e6a891812aaca469882a24a9622ed2b04091711b4c4953a4af0b122a11e22a4fa1a3a4cd01e90a27cc7
private lemma k4_4_150 : ClosedState 0 238 (0xd0010820000000000080000000000000, 0x290ec300802100420000000000000000) := k 7 13 0xd649812a8191e21a2961e4748ce31c933041266097a2061d24988b2ec0ee19e6084c4892ec5c9160b92044545d97a4782ec890358ca2550d10b3a4116216db8ae5c926548408b19b203e1ac0ca0f9b605e12a3987f33c8589586b2266c84a84dd2922ea5982498bb2b41262566c89b92b304454bd25418294854a5a748498bb0d919e9891544ca70b28952a414a0ce204a740c15a50c6724cc117a0b64ac4b4bd2ec9b
private lemma k4_4_151 : ClosedState 0 238 (0xd0110020000000000080000000000000, 0x290ecb00802100420000000000000000) := k 8 12 0x28cb115e48c216588bb4ac24cae854a8209b0528e2ad97617285a460a3176a880e2c394129d4744c1dd2b4c42369d88594b28eb384988d85128d7304098217652a06042afa2885d8b12945143c97a07a5ca620518af5dc770a31122f2b2a2e958578b9afa172b683c85057d0af296aeb4a5289583489fadab9aca9ba5229202e517282498b152c22cae9414ed290a893b4a4a0a461292c45da568681224dc5b14f51c948cf2c4614b9089028c4db762d96216226e21a9d94329d4710d26e9497a1512c45c86084dc852c5651f52d
private lemma k4_4_152 : ClosedState 0 238 (0xd0010020000000000080000000000000, 0x291ecb00802100420000000000000000) := k 9 18 0x2a26c82b56f058972a8a6a28e0fa0fab097215aa0a3613b16253848ca70bb5e4d90346aa8e997364c9db0e30e2d63cade30e9c94e04515228cad176a0a8e1372c45748b040d7328c5d8af962294a75453114f14f5e41794d4aa97291a2a0bb2c452424cdb4a429636c932066c80ad1b54129eb3a1603a9462f4182588a35549512912925aa79722829891e12a09492a295912c46d95e1232b427d41011936a78182a486c8a924c15c9b53c44c49a829b8fe08590256853ca095a15a2bcd92164a84a4aa95a15561d310aa95a0a942d3159cb109880ce9caca568bb3651329d2b0136b39b29a8a5891a7e2c29d8a882ba969ba5228696836415e23cb159c771351514a5374ac2ec1551c53b15550d150b102ca518af5cd512aa8a867a929b82c5610b99261361948f18ea5a521620b091ea5a529582b29ba764ad2d45c3042b4db0a30549262265195a2bccf11709e524579761971dc2269a9235851550458c25419c9316f2c668ca35fc0e649ab60714ecb186c8518c092a15a48ac6146aface1416745fd3b56d2306794614115d1722a48d430bc97515c2c21e9414c45e4989510574552344c30236495151252252c896227e545134aca70b11b61dc22a252e0a764c4a0a46065d292ae9dac60bb23d235fc1414549aa4628e2ec6ca6289848d150c133d4308f14b45d2b22c14e4986794612d594aa9b206d4dca90a70fe33cc112905943c8a294894a5a8482543ca524b517022e2d8eeaf94e5885285890a638919290cf45cb91f50d
private lemma k4_4_153 : ClosedState 0 238 (0xd0010020000000000000000000000000, 0x290ec200802100420080000000000000) := k 9 18 0x455130af0af42d2b0a90a736414e588bd51c1371f4b117aa882a4a515e0e20e24286c8a91f4b104a9465ea560254cf2a4b708594e2a4bd35d31129058a8644d3729a0af2a45286089b94a2c8608b11c5970a308a9621464a982093102608a329415e20952dd8ae9550608b75acbba6e5342b6919136ec22c1f46916e1162c644caa95b6ec5bb222264dcb3851a8609b24c408a56444ec9484d82f4dc14617a86e08821822b25d53b22616d58d2315f048abe1789d92325ab186da6e5359114122eec8b228e0a70db51c2ab761a82f4955b4278e2cb8ee051a7e51d4b27602daa29f814b454bab169fa525142ba8aa829185891309f94a5d5294c414722d150a3a2a16348d8729d3558407d28d6f16509aa460ae5194e0db15c934a410a1f4b10b12dc579b29585889192d0549262c467a528485792316d14752c2969ba569489d92b4b5175cd0d1310550af14c2dc5ea6eb28518b2a2e14128c4f9822dc9305ea260892f52d15d14111725427e8b95d5950313b434295314a4a71291822bd0b0950c103d90a57952679d210b2f42565e94e26a26a07aa188611e224a72c443421a4789f2144ac951225784489f31cd1
private lemma k4_4_154 : ClosedState 0 238 (0x80d0010180000000000000000000000000, 0x2806c020800000000000000000000000) := k 7 16 0x4349985457302d5b1274638ee28630ec295d1735441065d89b594850206b09375051526a09b2c4454bc96a4e82a8a493a5da6613f2d42fa574b54cc52c1412865a8bb5d53327eac825c539062ed470adb1e1724e84b8134ad2acb50999ae1512b64e87e5da7613601994e4e84d972638bb5253144c0b515eada0614340c869561030c750c9ba624348349c8b818ea1a622c250c31c5da920775446385d8c75253144d1b
private lemma k4_4_155 : ClosedState 0 238 (0xd0010180000000000000000000000000, 0x802806c020800000000000000000000000) := k 9 17 0xad4342c413347c9b0319265ca264e82345b08a84120c8510909e9d227292a2e21a8a91f2bc1064a9727583594511306547cad0471032b4418454d70e90be419764e8468aa82f8831f4990831764e98e22a1622ec5c4172b98ce31c5f1368f9d61030932064e88d44c1034cd1324e1228d96609144cb708991520c0aa418bb23411a5d93a6382168392a57a82127016c790ee998e61065893a083254af4dcab11726a0b28f22060fab989c851c7312eb2a868aa6626612e1474547d0c71610915e533594934d513093a162364fd1312a10e0aa9c8ad1131d4510a70ad08c45410e8a93f59c471a42864284fc9ca76898b292821c44c928a2049428b3289b1a2495a11314412636d8d124bb4c436c7581d5252bc2268a859a4a4241b69291320c2822b2b2a4a424ad58c41c2629290763c09312e6d8b149445d135944942051555c24c16130ab2ab204395a3989750c510ac9d642a3e9c844c579b60e60ea1b64285d494989d6a3a6e0ad0931f412a498ab028e56d7f26eb992607616eada069893322e41a2603d95623d3b098a260be21256d2736c9341c1f42b57d03ac630fa0563db16c282b45f03123c09d2b45f0c5ab257ca391ebe84984e89517c2163385923d4d4c44e446cb29370c893a1224aa9a2c29c8be8aa3ea5829ceb008516434a664ec7529cdb1620564af4dc59a660af94155c7750c02c94e23c8b17658a76858598db41c05f51ca69d60538975647515a9983c80c4615d54b0b9a96a8860c20642c815955902c2998ea15b4cd65564a590e2a24a82160a63a85929c479d62ecb14e43ac272858025665815944aa664385d96292860c4cd592ce7584cc872ed3547c0811e4589074e492a2e3222ec4ec9bace05da762fa960539d64381d4a7032085504b8b02045a8659c810a29c9b611e14e23c750db254b149515554b5
private lemma k4_4_156 : ClosedState 0 238 (0xd0010b00000000000000000000000000, 0x2806c0a0800000000000000000000000) := k 9 16 0xbb05c859d552ec63a169893700d1a9a4ea8e2769a90a5d82744f8952150b0a109713a21a3a81d48110a9a97609d13e4289542d2f086aca1351743896612e5c82828693d59415b2924590a9a9760ea0a15840caa6a1a4f56542d3344c2b2aa84f85e9560508ea1ac8d2cc13299972858aa842ca1136a084f49ca1643421c4ec99a264255f2aa46814225d1357cbd2ed250b313d2764e52509b1392cc5c82724c89f12c5242969ba72434bd1724982750d2ed3345c0b090a274bd172a585c49d15b3620152d24288955420d452f52f09993b2753500f64ead25049cb0204ea724089f4ec5e82dd7f059a822f607d2845cacab0806b584512f45dae61812254353416d3927a9980aa3e885161286c097328418d5a49c90227d3b4d51304993a0bdacaa584f8890a694550c9d4bc26c1c44989b52d172f42842044f93a13a13a2e97a5988b93312a27c1ec559121564f4932dd3705b94209f13642844d6107f4e4a12f401fafeaa93911331eb097a2e49549515
private lemma k4_4_157 : ClosedState 0 238 (0xd0010900000000000000000000000000, 0x2806c2a0800000000000000000000000) := k 9 15 0x2920ee24c9704f22d132569980751266a8ad44c859154cc4b9420f20ca45428a594c49022347311516d0279aa2e9134f474a0650840c266b28e28a855d132068f92e9b82cd1f024c8321513040c9325c0e62e96610321c9b2842cc1391c5331cc47c13e998e944c19499a56a595609b45c1162264b88a936818ab4cc0835b52f12f4550b43cbd08a88b20c26289813144d0320c59a6e4b9721131265681b6328569164993a12604993a9aa2607121a272aa8ca8f81334344e51f1c44493a8aa9625609593113c9d4d485832a3e03393a89a2a0db13b25eaba4a07a2b41312562f8622623293a0bfa6a4c53313140d9b44c2664951345c13524c42a268aa825085d55b15152c5044e84b898a825457f0544550a58a24eafe1f81457f2dd33133099a6a898858a88a894b42d8301d57556d134c444c22698ab686a5e2ca14554c9aa6642c29c2340f0978c610d0913ab78212ad90b2744c82f4a713a469aa95899830a9c94126a9784b8b94cd134540de21d2b45d0f2ec097a2a4c513019d1544c0e29c84e49da268aa3ea593a06547c23e89a2a08d24c45812f3551544c8196628e4c41d49913922645c8d2ec13545498a26494ab504a102fe98863086ab6455132ec29d0b4bc14b085544bb44d3543cc7
private lemma k4_4_158 : ClosedState 0 238 (0x80d0010108000000000000000000000000, 0x2806c8a0800000000000000000000000) := k 8 13 0x25e50c15652c9daa2043a4646d5b03a96a2ac03a8f65aa4646d5b42c9b055a0605342c5445149c84eaa22a249d0b59d034bc40c08d2d52f162858ad9769194e9881f5150106ad94e9d97609b454d343415b2064ec9b4c423669898935544b104384e48319b26c9d0a493a53a5e13a1ad1b02dcb51aa9893956c10a2d43b085206acaa25d8b48adada2b651d4107d1432b64e89c85049d50cb6a06a8814e5db160538b6428d514b28e28ea1842ac253d65053ad2b99422869da6a0851694d49cb022b62721582049b16f2ad434ed2345513
private lemma k4_4_159 : ClosedState 0 238 (0x20000d0010108000000000000000000000000, 0x802806c8a0800000000000000000000000) := k 9 16 0x4e8a743481a7a11a0a70b52ac59aa258833442a1a8aaaa10d2269e82343e9320551cc3c9421033a48480f80823c9362cc8d11520c9908d284a7042942578494a70a5a624250b08712f2768fa2a5a8598234730cd22c579321663ac970ae8b9a3e4c4749d61a1234b329cb15547504696615e4c8898494aab1a8f9152d42341555451f22a5a828245a261e4a129c22c0a72d47b2343e85a92e10b2d55d2c40158b655a2613613292842cab16a899260792741323351f2341132051f2d455414811a2ea7a274812625094e22605f23442c7708d15e4bca194e1f5312c46704590226426c6684d93a468499420731f427a4b93a10b2644e91a22608d1cc4b87a04a0ba2d88989e4e9425982144e9425787480ba5990329d550934940af1eca1907226b684c4a755492a162960a16b45d2c20ee5551f02ea2692a2a5a85a82b23d91a5985aca73ac2cc10cd311f0be7592e14e25d5d2c475057889907262575512c415b15624d5725e89a2a41a72142224116508274ab1c425cb947c43455c9327615118d272158b755c10aaba5ead89794b12f172aba2a2769e90621a5442e440d874f4212468b504687e86931092a36434e956c28416a13d4bcb968441004a4390a469328f845461c2744347d2f0991425ba264d82b99105893205f136ce8e24b8419152842a29e91f0994c42e411b5049912e2a8614942b6869255148d0750508934948f8ba1ecb508989e08d44c9d1132d4d5044c8d0652d493334b308693206a91a8fa7a0b54c42ac4ca3e434e913d10d08d47c9916a6680672651f4bd1329cbb
private lemma k4_4_160 : ClosedState 0 238 (0xd0010108000000000000000000000000, 0x200802806c8a0800000000000000000000000) := k 9 16 0x1fc8315405b27d0b1764688a8fa4c88992701c44ca5e4d5134549d0458971c422c498fa0532ec162269061032c44f8831f499045416d134e46704c8408e220d132ec1123288f82ca32a3e388b64f93a0990fa195552354b04084558f4e44548319c0f24c85887f11f22a9c8ce113454831f42aa2a8672340ea0ea4d976036a2a339561564381164f94e09b074b36899325d844d152dc8515b12544c08b8ce3a8850f44e94e01cc459762a932598ab23429c14e2cd13454d50398d50ba3a84c88991519cab16e3ea8250824cb180ad85029a26b28fa1d617c9b47c27c126a3859d47093544bb08506710ab9a168980b2c585657c0bb134410d886a508b95f42264d8655d51f10b49d310545730544335cd3144c0bb5cc2b2b9a62899072c53514d06556907d545850935e53502f92f5445853947d151131250988820b2284830a109a8a2ba8142eb86e41a8e54513050a4a8b976029633a2646c754c41e41264284a09e24c4389391b6d4142abb1a3aa4a85875851049d9d6052f11b24a5e41d407524ca114e5d8560754bc9280828d8fa494a10d241a268aa8203b8a72c45654328e2ae97a160b317c05955942c79204a7030aea3062cc81a720673ac0ced08b5b7285aa20933ad574c44ecab8aca7292850c1d43eaa24e4eb4d51f02ed3947d1709ca161714bceb09d92f24a7590347d15554b509aa2612f24a89917052d31236899175442369284291b22e1354bc8bad209290a234975cd1351cb10498498ba19c75015eb8a5e4d90a0b115c2c45bae209d21c4f84f48d81dd852c29aad252cb104c89b64c33972a38a08a0827642ad2c2a6a0b5215254e51312f0b10b14bc9a93e86a2a0a0a8e0338ae93e2986b5a427d734bc0b127c850ce98a261391d4b342cd3
private lemma k4_4_161 : ClosedState 0 238 (0x8d0010300000000000000000000000000, 0x2806c8a8800000000000000000000000) := k 8 13 0x5152310625e48c4dd174e424a45c7f09aa6217326ea9a4a45c8d92e2c217322e46c6b54caf51c15e2ad5908701d45f0b71ac8760416e12a5aa7212e86a2ea5828a4a84a89ba8a9292e2bc0f64b8919132ac48c89a969c82f49715e09928445c930bd25d391642cc5542555909356d25035a8a8b91b20c24a28a0f617a45a4a45d550952aa15522d254e49704292e28456c2647b2360f82aa3592e2495e3a96204e49744c8d9061352d4599224ea660b314b1562cc8715b2c21624bcacaaa57a724c430e1994726e1622648704caae4785e821533095050896c1a72588b92bc11e5e8b52cc2c42f4912ad2502c4671fc0e21ed390991224396689851d2546d0b
private lemma k4_4_162 : ClosedState 0 238 (0x40d0010300000000000000000000000000, 0x82806c8a8800000000000000000000000) := k 9 16 0x4d55b2ec2853d0b895109d176328598855045753d59417242812eb090a5882e84bb0e4ea6a9980be91aa8b0a42a62898145214bb166508b1836a0a90a2855528a5e84ec2c4852840f2a98aa945214166aa9625e89d5c416e2cca1504bc8598850a990b5549e96229a136aa97a08353c5ccb30a5a9a89ae20612243eaf222602e59803e8996e4285993aa0a660b48b713e5d90a13e12e5d93a044d0f64479029e50a264287d584b10292e53545424c8582bd63012e8a97a5082cc972c417a244712bd551d4043a66a79362b65984284d51527a4b8b744cbb0450bb21c21c9b0a7a2a47a1e918514b10578ea1662f45caaa4f413d644aa96210e5c8b493aa88554890fabc94145451410e2bc9b1668a82de1c4974ed3d48c1222756502357508d554754f427c1f42cd612e2aa850a828a857cc08a1aca9ba8a99a2e07b04dab642c912ec2124f84f8849594dc8309717f27d132c42b2aa80a9765c89d89789307910a12e0b3554b0aaeb88b2a124c4b14cc2c24c53342c1629994507908f21411e3c942b8a2a5e8302aa821c4b962b09314cc5542455d0b155d0b23525
private lemma k4_4_163 : ClosedState 0 238 (0x200d0010300000000000000000000000000, 0x482806c8a8800000000000000000000000) := k 9 16 0xba0248ca4297210317483274032972a48d64c82625ea660a38ea5a85a97a8a808aa1ecda5e45d0317a5883581ad2f59c2060ca625d93609ca2a2e80ba309764d89107d264b3091176058a1e178bb1ec017c8b154a12c45d8ce5580f4850852c4488338d5852c530d44bc8dad242829eafa4a468bd2840872e53303d96a15151cb94545ac0ce5090352c454285355a409928481a9607d13a979175a53910309d16a17a40ddb3021a85a92a8796200a93221c8505321e5e9764d8144870bb1c44c8544235392c4234bb16a3395602353920c4893a0bb1d4a093726c26c4e855922388558488bb40c0750d43d03aad25a89d2847b2cc7f009c1f4540ee858fe22a09b9428a8ea1312763b93a3d8a0807d9124a8a8495652760ce26629823906858fe4280f24c87b139262495571dc4c411d250c9a6a092ace238ea9d822a45d6711c3eaca42819c398aa07919c3d8fa0762663d96a22e133236b0a6a49424ab0a6242942588448a106903391759c8502a8ce29622a198db21419cb52841647114c0664284296a4d9760771f416c9d11b05b1331dd411394dc7b09d0ee3896609a14351d3924a12515c4544708da2a4954308d10b10b5f492b8e15d544858b618515d934c4852f49f04c96617a9981dc0ea9c8fa4c84e8672e413e26d432f51515127a26e99898850ae6236b4ae214240c48ca794b45499850c59a6e52d514e411540c1b4a12546680a63b93a2349905704e0ec33850c47142418338928ea3584e9164288b8a1a724947151cb105048d93140c9d0b113a027c6561492a8e4cd3114d2848519a1254c4bd2ec971630504a5b36b19061235049aa1e0a14cc1422556320c27e9793543c2ca508bd27c7f0429034e49a84c84c5572144c40f6ab93f07c2b9429984d44d56528446d034541dc3e8954f4b109904c8912141165589f2f48908a8ce02583235ac60a21068a9332d44bc9995b2f4a12ecb7
private lemma k4_4_164 : ClosedState 0 238 (0xd0010300000000000000000000000000, 0x2482806c8a8800000000000000000000000) := k 9 16 0x498590a793610e59ca79665da06029e8190e2bd5926c172578aa88d16a2e48f04f8b74dc50c56d5126cb11232ed2f43c4cc2665890b5fc077106a896242d0f054485a9e478266ab8ae599768d84192305fc9f4ccb104d9625d8ac8286ac89526c4196a2dc2bac08c480964293ea1906137236338468e24d85658f04fae24dc8305a89214f0d57d26c234b34cc12f574ba91a9e962087155246a79362ccbb4241669e82ec8d04f93720c554b9936a39628b83d85d03b95e3f82e8a19b649827c9b03d88326c4795e286498ea1651d417405726d611d4b1181013699afeb8aaa979420c0962508be858b72aa836cb5058d3720cb159414227c2c48311e9b8246b390e4dac216509b36c5552f2d45ba820b526d712142fa3f82bc4189b4e4b89620af4dcb71724a8a9809513328a3390e16d552e6a793616a598b3828a9b93f59c8700ba3a8924d8b32c56107f0bb21c14235812a3387126c59b0658a725ea2a2ae12243899939157554af01387b2d408e4297a4f84f8930951fc57410aaeb2655cb104face5e8b91dc2d4172ab92608e2e64f8992ec59c262ae9392d45ca6e47843855d55048aae9c8ee0508ea2ec7b03a8ee4796a1420b127c488e20ae21c8f2f4b342d25
private lemma k4_4_165 : ClosedState 0 238 (0xd0012100020000000000000000000000, 0x2806caa8800000000000000000000000) := k 8 15 0x11313146d3309908d8e289a2a4e8126389222b4cd09993a4942ec4e8aa08d2ec02aa2699a6a4e8ca50853d3320e025027223a6650d6503d884aca99b1a3aa4a8582764989b1751507f079070c83336ab8fe29c0f22c95e4989291a13924a858bb22a3d80298fec39514e40ba57a62858329767488588989ca164e8bb2b5412d42165781272bc0f2929d69c93142c1cc0592bc931362e913454b509d10e048a2a4950d3acab1330435414cc9f02ad3344c83a7210d4555525d37
private lemma k4_4_166 : ClosedState 0 238 (0xd0012100000000000000000000000000, 0x2806caa8820000000000000000000000) := k 9 18 0x1e402ab728a92e43d0d26425c2442668992e5390b2b4042a4a4ad0b2bc21449c92a1a04c50327e4d93a8982749f41c9710d20e0831fc4f93a3ac17f5449392522a86866a2641d372ac1fc44d1509ba1a44c9f04bc9aa263f81311e51340c50886898a264549711e4d82587308a8f255c770ab9061e48527c9d0939154dc21639a5657a1e58841846c81959126898094934ad41095895a1a2568d814c650428fe25c53b3689a825088584884708d07115c9f046d7711b51c8519a2361354cc8ab2e05f4bd471ac11b51d5320c9713326243a260d621d2b43cbb1470a3962012564a6a669c935014d5fca749c89a722662ae49d7f0790a12bd390af4c52542c15e2caa1a7213940c4e53326a89a2a12f44c93a0e26209b2bc3a5394ac49c19449c79021093094855952505384387b2841e428ebc8ee49a664bc079284286d48b2ac274a661423a52f4e426ac680621443cb32998baaae4ea621572ec0a74e465059181094850f2b2a4a89899885a6207f2ed2546c27c29c470429d609b2144a926a1829c9f027c5b50c9301dc9f58c5d8f613e125594850aba86498ce07b29c5d8ba89a2a08d9392624fa1683a8205fc05b0cc318ea2feb2b4e10acb94e1260bc9b4cc55c4cc095990ceb2a8e84815a04a4285db76b285395e9c8b9a6226615edc895b1a2ae13726c0ce4294e998bb2c433259dd70bd89c90a538bb5fc0ed5304f84e2660b2c08c7a723b84daa63a8a98a99261caca92a1626655c4ccaf16308e0d5d703ca7621c5784585d93e24c15e9b94311c2bc352142669b94319d7f0a19362ed534555504d442d2f4dd3103d9421fc2064549d21c12f4d49896210a07b1dc9da5e4cd1527c262748672ac21c4184b9425da260be09ba724250b1624d83390695a1e095a5e8791513510f2369881423f9769590610b27d0752cb5
private lemma k4_4_167 : ClosedState 0 238 (0xd0010100020000000000000000000000, 0x2806eaa8800000000000000000000000) := k 8 15 0x9889291b42c86826633557435150859154bc1e41aa538af174244ad4f419422e8693a234e92844c48b88d85944d14f127594c68ea92a1610e1751502ea4a07716721d2522a85821c98866a724251f22a15921c468ba35426650d0b3a4a701291a0ca4189c9150871d29288b9094ac10e8fa623a8748e65d88f823d1f0ad8ea1e52556474926aa96a05d4ac14cb18fe15a17a2b48714e48821c750278bc8aa21a3c8ea6a84093a57827429828483122978ea24c1aa2b44da1607947c8a9262748f11f0b28514e44e4929155550b092858d572b68fab22167492643819a478f23a4455670478158ea3c88f92b12b17474922043174478e64394e5a819a86a2a49c62447c8aaaa1094948fac648824c9108747c9395a558498b10a2a1a0e22bea895704cda34f49a9311d456a3e2661511d51f454455255542a67484787f17d0756647915e8f820650d953028fa2a0acaee5ad1f4253925d37
private lemma k4_4_168 : ClosedState 0 238 (0xd0010100002000000000000000000000, 0x2806eaa8820000000000000000000000) := k 8 14 0x2ce5389b85cd370a150d2342c8d89b815e41a6e2824dd3324e8a85e816224457aaa418ad4dc122418ad50d2343407f106488974dc4dc13b25443a16424a72d4254b91769281332ba5396a2ed0b05daa216299820c21a495574dc870bd04fc676ed372ce53a161390ad4f53740d232367484889f0a71763d89c8a1825458b4e9994e24c5d8ce1650e4ad05309711e26c951331622be5e94e16355c930b104d4b14e49eab20b14e543163554ad011514d5f29c4e96a09717cbd2441c44488704ec2325c4391e0929d221d592aa539769182ed5704bd75212ab96721c61c9724e13319123d57081aae59c870910998a6318d793e0b1126ba85682d93e4e831a12ab92e15a16ab8899afe938be13919c27d8726d4b03d96a0be5e82f457aaa2be11505b254972c44ccb50b50b55dcaf4e467109024c53b0e3389d5fc9c84984e8fe27240ca758cad4dd1f
private lemma k4_4_169 : ClosedState 0 238 (0xd0010100000000000000000000000000, 0x2806eaa8822000000000000000000000) := k 9 16 0x16326445c8591a21a216a795a3380ba1891e2349d1332120be0655349ca2a8f826c17c47afa0bebaa3e9884cc4ec99a2a0a74cd3947c2ce2564886121c74a4a14e11e19c26640c7510a4392f47d3155449485915504b509d00f5551d49291a03d47c419aa10614210c8d01a51f234d5174274338991027484c895939234cd004c812144e84951f02c58719d3d09e94ea891a13125e8f84e49aa3e4c55f2d44ec9388b811aa890b40c86a624954f029c5b06740c49aa29590647847d2b0bd13d4ac4e427a10d6f29c92a3e4685e840d514ac8321c21a494bd20609d4f4a891e0e940ca70234991ac0fc8b83597213d40c8bb0e3384f50311545c9d1254251f25d2309790203582d2149950403b2147b014e2591e4289d48cb108b9152c445405e84ec9a1aaf80f6d9a1ab184085d059262434bd103163434b14dc17a254b108b976103544b94f52b48c83031aaca72122a8a3e16295807b21c1065e89356ca749429c588589360d529c7b003e3c8875644a94e23c9347c22e588214b129d2b5540ad90e53a4a14e95a820ea0b21623a89d23c01332610c872b29190329c4ac17a53a4a12342d3120c1d4254bd0aaa3e4acb126c13547c5952556442c8f9d249a6e5a81ec4da6624c1155bd2f09d858b7a9ea2e27a4d48480b55524a15f695774e55910305ca7a4e51730ea884d49c91eaba4603a22a4189b08f9d24bcb509b10609347c98a7222a47d472c425420cb12e53725caf
private lemma k4_4_170 : ClosedState 0 238 (0xd0010a00020000000000000000000000, 0x2806c120800000000000000000000000) := k 9 16 0x5190240c8909942c09a5d8248928ba2649715646825c89089a063f92a0ee26609e32a4204b47722c570f62424c96e0e24693a26611321c0fe438991d52509da664bc02e9981d8211fc3aa6e13b1fd254541130f639a1613b15407a858f63f88a85522405d4941951315cbb23408d1943ea260752345ba2e0b94dd152742ae13c4ba1603ea6e495151fc2269a93a4a94202ec9d4f50d012f4a56f1840c29491213d174bb4344cc5da2602f8fa9e84cc9aa7a07d5052f4340e21ec7f0ea9282de3d8a34f5134553b05c91748442c07908c8907f09b2747d4f40fc15c830188951f47f2e5370789764dc4850b22698a06029a163c83d84f5372268a8fe25245489027a2b8ba929132eca110321a12f24a8697625e0f22753704bc754cd25454e72944c413c234615bc43490a5209ba2e4352922444c1494b50d226998869034a4bb05653328692899a1a2422664955526e89a2a20e4bc0ec610438a607630a4a22d0b10d24214543533090a5244889849489a1a45d3310d206949760a14dc25e9991343425450a4a8a82c9610218c224229a660570b48b42c5d06113326e4a48901acb78c24e53322a4e96e5e85e4b91131135bc44c974340771844bd3b43490a520408b62f50d02344f8b62f53b1fc2340bc05e92913554951d51500d60864ea668684ec9b92a9297a40d0b022a2f49712f084a5e3893646a4a06513b09d91a2045710e4d8974bd0d2ecc1
private lemma k4_4_171 : ClosedState 0 238 (0x8000000d0010800020000000000000000000000, 0x2806c320800000000000000000000000) := k 8 15 0x14294a5616e8981324ea1611536c1fc4e8218898e905302c6db526dc9342cc10c12f49702e495ad65488b91304e8d63045ca3e23e969e21720b65b9420e95ac22a3885d5cc07f1f4a90b28ca27a8a93a5b88589d1e239cc1055855a5a5499e3983545d10b2747884248f8b615a0822b41d2298ad66c1adb742c933045cc0c61590b1366097a4b88b822e44d2b2dca11ce51a6626a0974549aaaa04324c8595a1ce25ce912d1ce08d27c53847c9e9e22b2738a16a426647cf11421093a09239c1ac5b0fe548739462420fa8a829d2922a8592e5c845c9508f890a2ead8f60a54848f93614e1548b91f09ea56899422664a426d2139cb707492e39c5e41c45ba6222e0b44cc6f3a49d2f503
private lemma k4_4_172 : ClosedState 0 238 (0xd0090800020000000000000000000000, 0x80000002806c320800000000000000000000000) := k 8 15 0x1071154f4749520ee1acad22c39854c9aa4a24208b24d254241251491049529c2549d47c08b53d25454c1125032a3e424a713a5e89084e92f097ad6358ab47cb901acb954406f5bd4f48415a2e4b99022f40752745bcb194a1851bc8d4f4235294b455cada4a47d0d0548a54344841545d2f692a2a05713c60815c2fb1653cad17a01cc4f5242e46b5ac2de58d530872a65ad4929e29e17925ccc9492342d6494972b5551215cd2f47c0ba5082a8508c12345ea4a8aa665d890816e909168f85456312f05d04d41f17414a2424c8f61cc4f1bc09e3d90eb181753d4cd1f2ed2b1310bb03c4a52ed314ec2442ec5c8f60a694161c9d1525ba5645503
private lemma k4_4_173 : ClosedState 0 238 (0xd1010800020000000000000000000000, 0x8000000280ec320800000000000000000000000) := k 9 18 0x24c11a3f8999263e88a84cd5908fa2e94a920db2663f836c7f24d252540fe9288fa5256845413a9d92e89826212a3289eabe14a29d3522e4e81fc7d2a460a3e8182487d12a12113c2e89a9324e88f89d91544cc10b0ab207f1128f83793a2e95209f1324e84c94e51a665c80ca9984eca51aa9591740c4cc10626c3f01fb4eb584683795a3547b0bca662746a8ba04959b4cc9595a073264d521d3d049972040aca3295a04c47b40c4a52b53c9d80fe1f8caa994a13a6aa428f854c710fe13d20c03f88e9991f1bc2246161c1708f93320c4ec4f5330bc9269291f61c15a9e8d52b2af816c448de2040651542f857274830ad13a4b84f499aae0de234294611228f90ebf87e1574ec2ae49aa61031421684e84852b73c6f03288d49498ac2ad82a6dda7a4e44e53b47c2e5511ec4cca89468985fcaba662c6172285332268f858c5511609d83d1c45c98222c8d495152ec02e9768f90727403789a9992a1031cc7d04aa3e11a24c23e929311bc23a66115234bb17416ca32a410327420cbb47c0bb4cd1f4c4d533c27a4851f0468d547c22a9291f4ecbb05388a8a72342eca54944ec53a6213d2d69d822ca194eac850c8345d1f44cc704e44e48b16b22ead95747d0303f95a29422427a448ca0fe22c9507f294569520b589b4f425a9ea928f8206b8a7a12a4e54944c40c2544f55f2a68f8af93d29a89a624e80464489522c4d9460898fe24c8192a354c14ccb7
private lemma k4_4_174 : ClosedState 0 238 (0x400000d0010800020000000000000000000000, 0x8000000290ec320800000000000000000000000) := k 9 19 0x10d0fa21a1264d4652745188481d4299268583e8498a743413a9792147c50c86a1699874a06608133494748ea56806129e74a1a99885a064e97a0ea36c53c4bc1bcab9030fc54c9342d1f0b903f08187e4c840ce924cad01c403a308c11942a9322751f01f932869aa0e91162421e91224a4880fc74a1a4e97a9989282243197a0db1749343481a765d86088693204997210e54a163e82243890347c909aa63814954caca664ad2501c4db0711514f5332f65d89ea060aca6660816f21cad182268bd2ec4bca198e9292942c0bb5bc31d5742c0528ba3543545c89a28249a7a28cbb1b69d89e84bcbb5fc302a2ae617d2ec6085a053d49282978db2ec1765293a27a548de0a29522b4bb09d126608bd4242de5ac2ec3a4bd1c425e6089aa492526d3313d0af9775ad3314695a1a0aa8ea99899a7a27a0aa9762e53d4cd0d0bb0af9763a5334ac13d4ecbb4951710b20633642c8190e1520ba274b91571752d21f9030a49692940de449aa2e85ad5f0a49535ad33169037b5e6cd6b4ac6b2ec172ab88b80cd6b57ca1a0663a7a14966c0268deabad609ab797612e6385c8c106b0e20b625c14927ab5b3620c4f0b5a922e8de07e030a9226ade58c8706f12e5397699a5e8f91a031299976a9a4a27a1334f52b05053b2ed2545c2062be5bcdb2ec5e85544f45d0afa566d97615750c9798e9292942c2d62724945d2ec0ea21c9731c0990551bc2f89e5d8a94cc2740a55b425c991aa8598e0424552653312503d03d16c4894a2745d2ec5ba7a8f9420cf1cc4b827829cb71452f47312e4e8508a931cab
private lemma k4_4_175 : ClosedState 0 238 (0xd0010800020000000000000000000000, 0x8400000290ec320800000000000000000000000) := k 7 12 0x2241523993a1526782651302ba44aae28649a165298e22a2ae2b649497a2a8989292f08a9094bc49497a2638892932858388208aa224033155131b64987b06508aa2622eb18379162a9092340db4ac256198db44c42ce924c44c9591a4e81e81bd1322e22645d631162a94a5d81e53302d81453d1121f4730931fd332744ac8182d89b4cca32dca1
private lemma k4_4_176 : ClosedState 0 238 (0xd0010a00080000000000000000000000, 0x2806c120820000000000000000000000) := k 9 18 0x2252925a4991686907022d1525a869074bc0fa4f49d17613a2942958b02903767ca7ae60b9275a918b09d0dc29b1a9490745c25284806d195a959414c0c20bd1ad836a48906524d291390295a9224418d66ca2e1355740d66c9290a121ab2a2e8aa6e2420ce28257c61014b28ca15954d2be3ea2a0896a4b08d586ac5f60ce5b0e16167c52caf86c9460a513233906b58d68b85595943c1fc4543f843c6b204488fa0459263e8852e42a2448179090a65e95622e21e448770890ee5e83b9821354b4b927408b52cbd09d1764294a01e4bd18225a964fa1a21a1322d64585246b04709d12d8752d170558a324c2e49d4850710f04e9414b50d4c457c9482850721a13eac84aa5249822c832ed254cc07f2845e84293127aaf820e5e8a152c78af2998998605332f45085e8a11fc4349e93a8a89c82be5048b2940d65293a9989981e44eb1aada5e04cd170185b55055d07d454a5078a6645c9d4f410a4e85ac672945ea624483d8ab28426645c9d434d902f489142989210a110608b2249eab605291220c8b55c26492ace97809d2f45291245a660af84e99a2e5da2610d20e56ca58d622e10f2150d2624585290722e9e841c8697208345c22ea58d604aaf25c85c9322748b4cc9310904584090652a1a4c4bb09d09d09e94941d330a58d69ba2e12f4350f3655310f06c86ca969888a9174851307d01796a589275171322584d48ba2a4a47b4dd03
private lemma k4_4_177 : ClosedState 0 238 (0x200d0010800082000000000000000000000, 0x2806c320820000000000000000000000) := k 9 18 0x55c8b1461b20ad14e459769582925848b55c5842e6bb8e6cd801c8508a90a3b813c770d902584f215572c6458bb62c2e69a80ceb9aee57ca366db71611b20e628c8505118114d2c2cc85253524215f4d4c093969c2929ab6eb18ce0c22c2524a3176c3aee41d2b4cc0851dc9d09d03195a6c91629214209d126999151dc4ab36266959469f809e15a295632ed2f0d59b705dd632bedb9463b8d58224d95acaf814a20a9216b19d1f72c62cafb4645a661222b45480c6569b245a7e788af83e8a50991774cc811331b45041355cd411f44c92a51859577099912308398ae9022a4992ec11c988ab9774ccae88a82945e88e14c9d08304b0e64483295a6c81989995a3a4bb57c2665d81382684b1943495210a11254972a6819cad0d94c4524584a4b4612695a6610a90a8204e95a2a493133262a4856898afe4e4d94d48b52c1512ec8b0ad9793653f086ab615521a33a9aabe26a4e5413652b05253121aad81429890d56ca89b29782745c81f5612a54d0568a5595410535612aa958584a490a1b22a5812bab1845a961b25553f4d44ac1616dc77256b594b4e4141272ce9b217727ea094d525314cc1852255509fa1ab682255b050aca10a6cac2998a095f0d94fd354550f04fc6b10e6c83d93a1152742b4d919c151264309b20c2594256b293a2566ca66398096998c205ac4b594485734cc7d09d02423eae63653f00e1f84f09d19c9928d37
private lemma k4_4_178 : ClosedState 0 238 (0x200d0010800080000000000000000000000, 0x2806c320822000000000000000000000) := k 9 16 0x4c403384eacaa6a1a4e5330a94c493024c2154143498a6621a4bd1528c15152d310539462be0a711426a22912458bb40c3ba660449165da5e4182585184b0af93a5d8a603c81489651a562eca70aa9794cc28d312724c815a274d90372a493041d872fe9985cc03eb9896998d94ac4547b28c29c0d2b183d8ad10a338b25da82045d3d1fc1cc7d08b8fe00b8da398fa4e8a924c1f41aa9e9350ac0a9a7a8b9151f42986c80f2b99aa2553d26a958960158274aca722a3d9469b94209629604aabeb5a7a1172b457c5354b4f5330504ad36410a3293a9882451f0a90d5098a3e4cc652755b4848b029d1f1b28190f0730c156c0372844f895274548c152c4b022eada66398d602254129a9991752c13a99a1e10249421440ab604851761cbfa664c45951f52c22a4c53343c6502248512a548f2459260a53645384e8608d5254126454952e45109ea061214f42a531224791170a71eca128c284112418369425283d89d04cd215942726c94a142928ca0ca2895a13a294d52ecf1
private lemma k4_4_179 : ClosedState 0 238 (0xd0010800080000000000000000000000, 0x2002806c320820000000000000000000000) := k 9 19 0x9e8ca11c890a49167482654b4340d7916a9a5e04e926ad9d28782e89912542427451a2e05d4b51f28415326c53ca905b2944ca1a2529888b91505dd634941540c6978e91751f12b45d2d0155493a498a1e50825a4a5493a40a113956c4d3a52b08909884ea7a4489e9422e85384e91204522c3f95a358194ad13a294e947c21492a120a122492a2a73814e21c208ca0a9354528ad22450a3e0ad47d253c53303995a0d61cc8916331615a15a1ac5191215a398855ec6307489a08e24a2995a0e92241944e92d09ca704120c8b0a909e8734dd29051a6e9289f84fc9313f2746ca660548bd2741acd94cc7309304a53f24d4b14d08961c2244eabe26e5053f4cca317b0e95dc97976868504e90ca8295955040cd5f3a49d09d28c4bc4980b89990952c9793a1422240a6508a924ca34a410ea58134e94cc5197601f88f1ac27a966ca1e13324c14b4cc9328c26686817a4592a9093a8380d65d8e64d4a5857d330af9354cd2d050976a58ce8fa5655828c6ca6e16b4cc22c5fd3326e94a6204aa6674814a595293a53714d0e90a9255290cf4b5311e44f409d1b2a995f4f49681f4954a5370e904a94e9880fa4e8a924c11212929c4e8b62eca5a66518515293a52b12945c1d299a5a8785343e89327454819ca689327413a3a45d2ed2d47c0d945c57c152b086caaa999411f453a6e8a9420aeafe56d5329a27e0ae916bf97352d0f0bc93a13126c0ad26d532b24984f54129d3304995a9482540a361d4b12c2f2a496126d33050a726ca2e14b4a50f4dc27a4c55314e1734f44f426c2c2cf916a5aa60608c222c9556417645abe998a593714b14b5542eaa5a929682746ca969c817552c955252945c2441e4a90418548fe67c950a512a3c9162ed6b47cf1074a6613f254152a5a629484cc950b293a1122b649a6612956cbb3a52b131094aee57d2b0e90a51529e9334dd210999552842fe9a9334f51539d03
private lemma k4_4_180 : ClosedState 0 238 (0xd0010800102000000000000000000000, 0x2806c1208a0000000000000000000000) := k 9 16 0x7d21c2885289519c25499027a1a2428384ed1544c891370534cc1bc4bc99a2a4484b55924c85031a66045aaa4288f45410a9989f8630ee9d899a9a4981244f44122ca71252661214cc10a23d1326e8a92922441c10a19c8b21c359266992e0739023380814d44f264478da02aa5a3c51f05943d1941c45524c8b09913321c41839c9904b889932338ca0418aa3386d284810418894b413313c90a3e788c602b1bc08785e2a9021b4a122ca50530a58d319c4b87a06525c438738208998a62d8d62246d0868ce07124c13424c3319c0667894e8982784d21c8b034c33a5e278c64681323388f1ac4cc8700a6998d35ec3b0e72969590212d47c43492a262ba43404d0e49093502420a9623e43d2d3a40de19c710a71940ac4721c8b00ce25d0d4b4e918c852ec0ce24a4592610f0184a512a3388522c9311289822c6708b06f4ec0a519c32916a590a0418ce4591a5d896852820e9891642a668595221a1214ed130529a6948909251252ca5cc19c116a4a1e9a83ba7607d10a34a9a99806b2545f0ce22a4957910d21e20a660612552934c12a21441c43d870838e2b7a6a2c643c83a5299a56498a888711e11321ea888782f8a621a4ca66494a502053314cad2eca3
private lemma k4_4_181 : ClosedState 0 238 (0x20d0010800100000000000000000000000, 0x2806c1208a2000000000000000000000) := k 8 14 0xbb04b8bb294959d214e08d04eaa25857d2da52a5204ca9645a5e989150053634a54c49d12104fad635827d3321c15a2484688729c4f88f2a42344b9820d66391614758c49413aac9294f45d13324a4382150d02ead68f82955349497125008d16c312953d174a121e5d89584f49704e8a69892b4cc1f40aaa8e4cd654842ec63a7a4b88d494934b400ba664b8a72742a42349f061286053ac253c5303e94a569820a1aca5cd332749724d3713109548424c31a428c292897a1e0532142147f044c4110e4284ca065d83d88690e15325c54c631169e84f54b16d4c492a4210f1fc4592a49820e44d792644b52531ca501e90e1130649710f05d49402b8da4791a215132ec2961e9265084bc3588984c8961bc971764583791524213d43429645a5220e9092e2ed4f08b025286aaeaf92e24d33274d3
private lemma k4_4_182 : ClosedState 0 238 (0xd0010800300000000000000000000000, 0x202806c1208a2000000000000000000000) := k 9 17 0xa315119e428930318e20a31c5930411d24bc8508916d330265531640856ecb58ce07c6303190a1870ce1592645a3e0428a54c53309902be4c8934cd7f19c57c13154c9a93222d4f1ed1f40c0548629e8ba0b6358a48a4a962625253d4cc0a6198a896951c9da5611611663ca4a7a04e91627a53ab211621abd9995440824ca9299835829cb5abe51d3d4ad1f09d0b5a963589990e8b91a2561d21d25c498a660a51d22ea068f9422522761d221d3309d9332952916b4bd310930e94b424c25a4289320c3a4978de05b10a9791a9da1a053a5e8a8bd95b0a882a91aaea7652d3113522a0760b99469a91540c15c8b14c26a4557b4bd3344c2a289829a660a6aa24cd312524b48d096a664a4a14ad0f08b24a06509a4592513c2ca3290e03291616471132498879170a4a5e4851f12b12f47c4ad0f4c4266544a48a8aba0c2baa622428aa2614944c8b84cd1359412689899a3e30915494a5043c894c413d4bc99a268a84cc55cb1818e33aae4cd8744c5e5154f52523426629c6f12d45c13d19d3325e04ca7a5253306b40c0ca9ea268f824ca54c443c0ca8194a9591609ea2a9992f16309e8669989093d40c4551347c959311b49d3c44c413221c930e94cd2b063099090ac631a560830d607f0b9a6a49a565eda719c4b42849714e0c60c208d0c46321c4b4aa906a9a5e99a3e0a218c0a27488724c2144b499029a318534bc5d0d6468418b89314b4a54ed0d021c4c8b225699a5a4a410a9882a64eca54c5330298ca95a42819ce12512507f1151b4408a622d1323422643c31aaa15144c852644cc54d170a5a7a132b9825e2b8ce1bc4bc11a9e91519c378f62f64b8871640ce2653d2c2408818a122d130f11790f105d5cddb03688b0142ab3e8988988743d31020c44b52094b7210ea785e0d6298b24684f53311752c1753b4b50d2942344cc8ba2620698824d0d11744c8b274d3
private lemma k4_4_183 : ClosedState 0 238 (0xd0010a00100000000000000000000000, 0x202806c120aa2000000000000000000000) := k 8 12 0x7b294448fe13b2664f52d13713127a83a4207726411a2588703886b1bc2644b5e53344c10e3e84cd7944c0a402a1a8a93a04cc532148114a14a01f5552053b4548902148b4cc16c0574cc5b22ca51324e94622611322c4b94a0a3294116434a54548908394a14a29e9aa7a13543515274c709ba064344dd1708193b14f4d414a274611650dd174dc92a2a13b11552d4f08ba9621e9d90329445c12a1e94a274a308b2852900dc3e946a581544c8fa22e4a84e97a258117524a314a86886a4a062d574854b41c8b02043d0a24a835845c78a0e4348b2941168390f264116789422081429a8528c29f88683b27e9d84289d94620e4e8a122c5b4cc93
private lemma k4_4_184 : ClosedState 0 238 (0xd0010800100000000000000000000000, 0x202806c320aa2000000000000000000000) := k 9 19 0x2a24853b022d333c44cd0f1fc284050896408874cd0f0428ad21cf129c04593e2d8438a2788a127405952c4ac1d095104a304c814c30451a9a5653327d4b2764b81330cc7f27c2c24ed250aba4a45d1f08b29cc704a91752c4cca3899a7610aa68b6284a308a8b214d50ca9814241c5308abaea1a664fd8b22c12119c19c455912aa2d8a94cc242c3a4a9d92e7884fc264338a35346f40eeb9a9a044ac22da76988548528c113a4b89d827439284a319e9aa661791735854d052d735e486a6a8aa1e4984cd210988bba4243c5393a7881f537090a2a4484c94e4b82051314e274a101654b11527c12e44902998a20e945c226678338c729d0f04fa3e11304b45ca313e9b82a69991528c53a1e50814b27e9da668992901511546084f93a2982d8fa9982c932a582087d1329da6e0a9a66a589d81ed1f53c4ed3348487a5a4b815928c4ba6629d3104f93a31c13a998a716c2669d92e9084855513754c1351ed8729c4d4a9a668f8aa829d374b517089a62879e207492e0ab93ea5a6e14e95a427392612d25c252a194e08993a4b99e14729c518988670a3a7a5389f194226518972246b0224a3062d652e6998992749704ea6222613e2582a64ea66bfa4212627d1f22e78813125c49a668992922e87825d3301d29e09d25c611328f84f49b91f625174b54b10f027d4f029c9d4f4971e29084a4a74540d653a2e9b845d371e28987888992943c4b4788e7485314ec13a538948539e263ab64184c5330296338ca4b8a1043819d3352c19435ad64b8a12740a7194973051f11f45c12654898814d3344c9d1151292746094e09d84e2b80be4989d4cc8a942518cf43c12a6796d15b4cc8792b0990b610e2746094e0650be43835ad64b81593e8f8aa8908ac93b4cc25c4fa3e98804fa3e4eaca32824ca32553d44cf122d03
private lemma k4_4_185 : ClosedState 0 238 (0xd0010800200010020000000000000000, 0x2806c1209a0000000000000000000000) := k 8 16 0x22e86847c9698e1364591a0db1cc3f8a2845c28db54f4191540c629844c8900c43c17d7f0db1d2a988d42c4b48990f5348528443408948487a6221e7484ba1a21631aa7a4abf848840caf9ce34c670910916851700edd74bc4c5211d2318338970e918c1945722c2847890f36c09286825a2b90a25c750698a119c2842f90a448b2a98908738d317435809c2308924a328a164448408c895742a22a8698922a24e4544195210f42247389233802a738a11bc8b06992e488b21420928ca4b8a14b4698c608f90d19ce711334c8101945925c509b69e8b4840ce721e2c8db28ca5085099a269884f48d08f90f1c53110f09e8c622d3321686a5a226011aa28f824d134c4893c4d502090a15601ad6300d3d0a289a0c91a21418522cab01f84e89a9789e09691a2ad3322635a1a32819473a7a27a11f4f44509a4e8853a4a9
private lemma k4_4_186 : ClosedState 0 238 (0xd0010800200040020000000000000000, 0x2806c1209a0010000000000000000000) := k 8 15 0x9682322c89024c671b4710890448e2234672042163384d04da66136539d204b43117422c9989e9786b05d03789ea782785d194242279369880de998a743c559d23888980ba978874b446a1a10a25a52a62010a66329d244808d1bc7111e869225e80999ce8f9134f46703280d632a5a468e719c2348f4340248c23789319426681899a3e73898842d314bc96a1e749520ba0ce0e7204498ba9e81542d29a855ae28a82041d1d53d44c0db1469492d43c1751f09e8a64d5134c442c25a298ea214e928421e4b4530f1013d3d23478a3e12d43c25a8791f6a531224d5
private lemma k4_4_187 : ClosedState 0 238 (0xd0010800200000020000000000000000, 0x2806c1209a0050000000000000000000) := k 9 17 0x42c07222ab98a6047144892ac0a34a50f084810a0c87697a9e10b15406a2aa123c53d0a30db53c16c34d0b4f453085a6631c9b4944948a845a7a1174cc9289987894149498a7a266b98a62624548944c09a3386f1332160554b478a7a2e81543a9e289a3e468878508890ca5580d21b81511e214a10352788ab0dc6710a1150c41560cc3719c42a1a328194672248d04cc6b19426644c6543c11f1d53d08b827ab19676a50d4b48d010445a6644d0d43c89354a908f0194671844947123405f1848b11a4480de389124888f86a821aa696874809e388de21c651840308ae25c43c6912674882057112308ba428194338c20c22d2006698e719c6a90e468388929211749126c2fe1a8066378ca0e943c55a5a39c6112f03495625d2d022d3b206309ce42889843a5a0e27391a53810b06e32a5a468989ce21a0414c48910f3a485021a9691a43c6523c22425a86a1e6a95206747c4b5250858e747c4b52517442c879d21a6899425e821639d3d17403294919d3312d23455a7a13d174a12240458ce69a7a055a722ca4553303d8a69aac21411a63387b4f4a144c2261b14f4968623650b04986319c3f82ba33a060c624243d0353c25244d0b5046f0164670f41648529c4cc81913017c530cebf92f42c8b22428c3283387f1bc2063394e38a620db3c44688f91522ea7854d211b60d3156898db584530d326c4b439c591160ce17a0f824c3954c468e21573c4a9029e9d953644f12046512f0d31b6b082aa7a07613c6d8a08f11b6b081a68585b17433a7a2986993650a4a0a713d2e69681d2442821481fc6f08aa7825a97a9e5845306d10a4d8e20ab0378a758c030b60080aa5590f4ec8582141f34d2d019c491648d22414b04bb0a5152d4f48a8ba05b36c368bd1c439c27a2e8d52440ce2c8aa448468468da2448108d13d0ab1ced48ce548ca86824a44d6342c22c44c2150d504ab02853347c819ce12924d0f3a4a5
private lemma k4_4_188 : ClosedState 0 238 (0x8000d0010800200000100000000000000000, 0x2806c1209a0000020000000000000000) := k 8 15 0xc64c8a715a09d524174a73545245253d29429684893019d552cabf8354532742749b05e8ad18ca74cc2ca7484cc1f2b46aa064b84f45d1d25082c684a1613d19425e3188b5542753515127a52a660a52d64c81c50943a45f14c8b2569984bd2b26684a96558b093d09b26401140d029846a4a7a262d49022a4d50812849d01b49d1526a91a05b51325ea8889ac2988a5913524a508b13125a09225c50b4210e205651d404907c8b024ada4094a569e2036551242b18294a7932a5a561d208b14c2d62992f644d194e0d60d610e1ada719c5bcaca5ea4810967c634bd5b4cce7
private lemma k4_4_189 : ClosedState 0 238 (0xd0010800200000100000000000000000, 0x80002806c1209a0000020000000000000000) := k 9 15 0x17908ab1e2e6aba8211669a7a065534215550a51aa1513c469aba1428ba7a998ae8a0858c5557f2c2a0942155284a4a1e0a522cd34cc10a9980b2194d3161284a51aa9ea2a9a8a08f10ab0ab2b452a7a9085190926a08d42496aaa2ca4d48489a92d242aa812890aca25a52ada568504ab15143c25e87887a1694885813cdb25e87a124b54905092142451c81933029a6629a5dc97a825586e405c9d141264d53c51308490358c4849995611a2ad2d42c54c5382f29992d504a145d3d4ac2aa9985287b1e29582859b0a797334c5094a0b3a9655817ca534d210438ab14296a56858338a90ab8aaa664582649d1572fe12e1984122d4b2ac2644e8458a888b57428413c055b4a50458752b5553c427402c932b784a0178de4588119ca50d9284d344c09e0a6859a628c5bc534a0ab65442baad9514ec264a0a962ba1a6aa8d54cd1316d2fa08d574b6b0a09317a528a1152a28a5a6a94828c990978c2218534c691a1021b4a327445a5612b59c564a34b50f4c409928c49a760be02fafec097d52414b29ec0a925552f27a9983025f4294cc266bf8e20631745194e4685689995212f56c1329893344c4cd150930612f52952c09928d3b12f27a9992b4b4ab12b0a325a2a853897a6636d0913a10e1b62b65752f4cc10a4e861cd58c212c8b44c2ce528a928cab0d90490898ea6c83890a56826c750871fcbd13a4b849814c6b17b4bc214db4cc5fc2f49d086898de8783695b14e15a26c2c6978c614e51a7673806b1bc43a5a2340278de21d331c44795625e0d621c7126cbd0858b625e194ae827abfa5a9982ac8b0c6a08be12d2f4408e205916c5ea26529a68685685e8a094a7382f4ab13d12e0ad15255a769684bcab4ad0d09089492b504ab42c56c2ac4cd654a453c2f53b4b42665e8ad03794a9492f4c409797a30ab695a1e0958dea082946f4c416d4eca6a621324cd4b0ad00083e52a82558a144ce9
private lemma k4_4_190 : ClosedState 0 238 (0xd0010800200000800000000000000000, 0x2806c1209a0000120000000000000000) := k 9 16 0xa0a5e1e213d5052f14745cad10b0adaaa878212438aab2a1291b2b48122aa46a1e37828d0f2f65584c8db102788898234102a49468b89e93544d4b0499b609336c89a72292948d90275091326da1687889a0650a560e61b41366a9321361d44e80c4a7234bd12b09ea96040aea3a9e289852cab42c29c1322a91a28d0f2b408591a6d8a343c50426aa0a964e513285310530569b61463884ec95a8e42d7b14155c8d09312b12b1841a8132329522b453af614e15a2606d1cc5385cca34ec22a978a69414ad130ad36c8d051a762624bd1325d0f04bc4ac8ab668794144c51956043d4953cbd0711824e8ab34d0d04988b10b43c6f0ab28407b43c9708710222cab113284ad08795a021a1852b25ead9522b50f1bc24ca127414225654444c4b1bd0f08b2acbd3a41b62b51302a9422ac1428990d2b42ac8550402ea76a9a169682844548b982468559570674e419c0ca5484536c2c91a215410a9a8e96af625e12f2f49b06d02a8b22f48d08d214a134d25
private lemma k4_4_191 : ClosedState 0 238 (0xd0010800200020000000000000000000, 0x2806c1209a0000920000000000000000) := k 9 17 0x1491172169e8ba0ae02d8ea8b90f524a304a4aa9354bd0f08794621d1720642cad14f27a12116f29eac8a7a5e1a61750fc9754d2d4cc51d2b0a292d5bc61d3b00fd4754cd345c2f4788215210f11822f4710712853b4541872340a699854d3362c974b50b4944ec4b851c9599f29425cad1c44ac9685194e1161d8a581cc438d628d290d34bc968e22564a434d2f2850f05d12b2429682b48743d0b4c40c628d3b0087525530ec168b225e14c650a50d921c714cc0a51c45694624c2ea5bd55062d492a2aa94b5ac5bc62d6b54d330978ba21d0b14b4ac8d0429461464686f0185494bc5182e6a495b4bc8d011aa4af6978de9983584bd5b2352b43c1ac0c63894608743c17a2e88752d2b39c04d04f1c52f36424a388da0279b2979020e225e22e0a2a4a2922698208b1bc338e29789e13310f54d2f21c8d06b244bd030a4a12f1841d8b213310e3582783b4bc7129417a2952f06f11522e5e89a4e9a68687383897b2760612f4974344ec53c0ea37a6203b25c50a92998568a5028d3340d4913b4352901bd5502992e285494cd2f0968ae12f15c439ce0bd0ec0ea4e8a51c46f4ad0f0142a4a521491bd2b43d0b3a403f2f43780c24294a06d194ad18c2b2a78294710bd15962c29448b3692aa619a660a9a66bfa062962a6087524988e20aaa929789ea2e8689e83585257b4bc0ea4baa60f8732b53325640c8d06f07122c4890b06f12e42c2344ea7a2e822cbd132749420ba24252d5315515514b4c47104f2852b027452a623883a89784749418c5487e3640de439265684bc5d285330272bfa42568a140cf112507309952d2b39d1f
private lemma k4_4_192 : ClosedState 0 238 (0x8000d0010800200100000000000000000000, 0x2806c1209a0020920000000000000000) := k 8 13 0x13327a4a4e90339494cd130468c5916998398a7a6624a12b58c40c95bae0a985a3db120f6b794a2753d1741322f50325674a5a02f86f22c4ba6611613a4b82044693a9e8ba03692622d6103d86617449454d3d1942091a00300314c6700d1390b1aca928663895a22e0498971d4811161985d275133c40ba3a56309894f2654b0aa94b22c558a7814e4589323452a7a2e8a58a586a09d22d3d2a674a6622a11518c154534bc0a69789e1534cce94ece7
private lemma k4_4_193 : ClosedState 0 238 (0xd0010800200100000000000000000000, 0x80002806c1209a0020920000000000000000) := k 9 19 0x27a50422c5245d04e8de1412aa2144ea12ad82123fad6999b6057d095540be1fcdb5253328d0f03d8428a98f611a49a126d85249e8ba212274db5042345283f80feb5a66298aa9492c60be08d6f1ecdb4b50b04ea5a28a10228a4689d1d44249690a51a2e27a18b28c604525530429b6a3a5a34d330a7a6697836c9d92f55c9c83193303d93b11a9e8ba15a27a27ac596751c07f5ad334ac4cd2f36d2d0e98a629e14a9e8ba69a16046a7a2e8a30f102e91669a6604f0a669a168a816c8d04b55f4aca345d25028e8185ad3336d2d4ac36d250d309e03a82927414ca54a41351bc9d4ac979b612925a9994687a62067068c33082339169983f86d91a2b424a45cc706f36d630498ea1b24685844121414a3d81bc1b9b207f1bc552344283642a91a2144cac609307a32822a6c8ca4681c4032b575164004e1986e188ca468852a46709295a2140a254812555cad1572949305f2a58703895acca161752354d22c0569316c48b05f244ab04ad3503288e14c331b64580cc672a49303aaea4693aa0897828eb1a664e5251254542c2ba84952b07106c8f6b18da31c67116528164670928ce0c800d595334e41396ed65494712b44cc8b93a78807f40cd94c45851513322a4e84294d06c8f69582984ea825691687802b4cc8b8ca458458459574e40ec33a4a4c42953514c0ca338988fe0171ec3f83f87b14c4594a08122c3d93a9e820ae669a2613d25610a92a8201a810a2faa645a72ad814648a5226696a928789582a53325ea0895824c52a8213a87a669c92544ce9
private lemma k4_4_194 : ClosedState 0 238 (0xd0090800204000000000000000000000, 0x2806c1209a0120920000000000000000) := k 7 12 0x1465952903aa524bd3102ca45a724a55b0978d66c874a6695806358d39296958378aa94b22c0335ad3d08b0a625a31a5e358a48228634bc871490ca74a668f89e95508714605f5bb18c5eaa61821c48b25c25e3588717c24c2fa2c8bd54c194950914b08f9161fc11414e74ac6318a34ed0d
private lemma k4_4_195 : ClosedState 0 238 (0xd1010800204000000000000000000000, 0x280ec1209a0120920000000000000000) := k 8 16 0x146498d94ac0755552b22e818aa81181f8de9c8aa82d2408a91d53d48413b5d47514a98852a562624942ae92afe0a6518528328a54e40621955548422c1bd47495330338de0a64083292209d0de3a8872653d055d332563782a46f1161983788b1055b24c1652aac3a664bc1415d47514a988122aa8ca9e9b28980fc49a4227a03890e2648b0458ca40aaa15f27690896a5e92821c4f07f12ea9843a2e1f822d5536404957f1c41b4a94844124d3309ca2e4942664e5172a64089284b86d1d45908708719413945c8b55419458c2648b1bc55a4a26812252a720ca9e9b21391bc1c43a82fe33a662669288221c8b24d13014eb19331d429c651ac102b2896853a7a27a988ea2952109ca2e89a062425b496848824c4c8ea1548b026432b423a902aaa568f8b6895a722264a415b4ed1325281814b1d48d22cd94c50f
private lemma k4_4_196 : ClosedState 0 238 (0xd0010800204000000000000000000000, 0x290ec1209a0120920000000000000000) := k 9 15 0x4851f07110e07518c1646bc6354c0ce908129b245a3e07a27a5544d50d24aa9a120a98a747c98a4281a6626210d5ccdb10e8583880f92564c13c858db54c0de3688b038ae61ac6306b04f64c534cc15329e908e947d031942620931c40322090e8689a81c475495094cc21c1042454725e9284cc97a4a4359742c3b03889922c0ea4c8711b49d04ed5914159c95a1a21a9884cc85a1a21a98afe2161b22150d10d4c425621c6b12f08521c6547ca710b06b07c0ea998db4349586ca62a484bdb50438c636d550bea16a08cc85d5416d412f54d1f149425a11d4216a0858cba989155492b29ea4a46824ca494f4349884c53310d4ed2d036d4943498a5e0cf4cd130979b225694814c9311629d7f09310a06b0fc871161130aaa724352b56c94ad20481220ac8724c4cca705552b2269c84bd331b29ab2a10eb486a26a17f4cd2d13b09d4cd1322e678de25a4a445c1b2aaa5e28d331b625e1494cc9da5a9885e421aad8a0a163a885884ab61025384aaa86c94a958979410a593322d311552669ca2646a1e045a7a5253312b0989552b29d9351c45a44cd572924ca1a14927a99a1227a2924f48742c226ae80be4e8e603f2443492611f216bd851a5629861c0111a08d0963392f1c4489169981b299a764bc2764bc8b1544ac89a6a07b4f4a52642668f82347112223e5248117a95a12a5852ca489aa5a12d4352f0534ad3300de2893a22d33097916aea2604ba66299468782752b04f4c404e8d22448511427a260712150d038a5a1d28581c4854341215552b424630056498de1ec6500f46500915493014533216b290a3886c8932448b504ab
private lemma k4_4_197 : ClosedState 0 238 (0xd0010800200000000000000000000000, 0x2806c1209a4120920000000000000000) := k 8 14 0x14c16c630ab44ca511525a5e8226978a34ac1024e828e90a0644ca50e725a5e8a61aa0871164297a07f19ca5105310528bd18c1168f9090214bd152848a7a3e968f14cc89816c7394a2f419c2345297a2644ea62388ca06b27614a36563035ac609d1529e92f0cc132aa9510548ca14d6318c5191a27a28c974b40b79511ed2b13b14d131468785145d006eb191a31a7673a1a01cea78e208612e04125d7314c61214bd0e702543ca504106f09a11ce72a4e9
private lemma k4_4_198 : ClosedState 0 238 (0x200d0010800400000000000000000000000, 0x2806c120ba0000000000000000000000) := k 8 15 0x14e4b85382aea18274530c2a5a664b9260d91529985cc4acd9152998e609f1cc4c4262838b08418a66c8a94cc08e98939042a624e42b0225613644ea66b5916a595614b22c1843643645d25e10a30533274112112458ba5092e1210868e23053324a8a8b992504f14c45a164f8434610d913a4a89886553122a9991208957422c4e83b83283913a6c86b2544349888aab222aa19122853324a3888f2acd30ad9514c408685e979561fd6b09790d4ac4ec10a2555928655850d5924d3129c4bc13a558d35342ea19d57c9d9b25584586c956538a19269885692b4e5330ab05e54d435334550f
private lemma k4_4_199 : ClosedState 0 238 (0xd0010a00400000000000000000000000, 0x2002806c120ba0000000000000000000000) := k 8 16 0x22a4a84a91228610b20e44aba21e0448de4a8931e41264a8839124584349b91226c914cc155254934947104993610e0de116214610771e493098a52454d92546713110d42426e3c86b4948f10b0969129b84a496a1e21690a620ea2241269681496ac8912a30a520f28aa960deb3a1a083055abe4aa164552529445c02945d492541e44a81333643b554a6a5e09ba661d805c950ee6088f4a48b8448d913321643a5a86825429a162662aa4dd3b13725a858ea2aa1835549524d2512525a06104f14c7111e85885a069893e04aac29488b88491509345d4b12952421629aaa9b88a88a8ea24d2507f10b22d3128409b1268ba6e25a0d94b54f08b14f4ec6f14d29245417f1ad2d22aa584b54929a97a660d94dc08b1ad6b4a41ac4a9374cd1743443c29694a9e2523782fe35a1a05d41d2105d4a5334c49d
private lemma k4_4_200 : ClosedState 0 238 (0xd0010800400000000000000000000000, 0x2002806c320ba0000000000000000000000) := k 9 14 0x4ec9312f024c7343d2906710f20e7483383a50f21a398748ca92a45a9a0e919c3a49891621a39abe9993a21214c434212a592a458868979672550f36413352c97056a3e21a99892a429683a49718e87809e8f93325c0d631c73022ade10d4bd332964b84384c49d14ca14b43042924e8a51840c64b88329c185525374250f26c31c4354b07910d08fa42928ca10e0ea304652b497058d1f4bca1066d431334a496a6213695a1e45807327d4b0851844a44b50d25645a6642422443c7710e0418c222c931b23384b91e1213a4492a412d4345084b49b8e643c7110d26242825295a1e4dce94cc215092741252852d21e2963884952d2964298e55a1611211a4e8d902d9120e62953105088d19c224852a46c94e1d218c0f825a4dd3127454a664b83a445d1f4b4c709d042d312c29981952129c970748ad47c8581d24e8c147c8591a23e14ca14b414e6c89493a26e0a693a95a624388b82752d4c40a78e24e8a94cd2b3a50f0d911529ce726c27404e8a61854b4cc4548594e4b82986f099a969090b07484eb2a8f90b2341e447ce92852d01e49536460822a4ada507c4c49590e21612b0fc9d1827493625a454971291d263a1e49895856d310e94ac9b099afe454970a10224971428f9293a4142988988468a147ce92a447c7498296814e2a52943c13629d214ace722d03
private lemma k4_4_201 : ClosedState 0 238 (0xd0010801000000000000000000000000, 0x2806c120fa0000000000000000000000) := k 9 18 0x7a6ca1e47c26e69824d3743c4dc95a162068fa521ce1fc4544549092a49831c0923e92e49a260fe0f1454839266d8698698971fc1f47509712134c9342d2508787725c0948e24993613643c8d0266878ee4e8878879371f49325cdb0638b609316c1362da6e4ba16027d2f2753b09aa2a11e2552925a499a68680e722c3b92609d43424d3736c9702354921a949367488a83e8a6025c7d0ee498cf4344bc0971dd3b4351543c11524d253c40911f42e69d92a86899a5621a0958c29991543c8d01dc076528814a48a8fa498086408fa104cf25c4a40774ed25454f136c1611053708b9268386c92f21e21e949095241023b80955249b8c299838a2a4e89d8184950950ee8b92d4cc8a92611e097955235151f41715549ba6614926e99a522664dd172264a89d3650d041c849169985288d4552534c23426a3e88ba5249844d0f10f4a422687915242aa8499d24aa0651825c1268a9e26d861455d3725d0b09704ea0696844c974d425d253a412e4981269b92e85a1a54821e6792e23421e3c49724c3a452467a1e29212e0eaa4a968f874812ece92613628d372568783c51747d291130b0a264dd0f4d41d29984cc934dd2140c1363785b43b02501f1d46f07122c9715513711a8684b89b0974a426d2b43c0fa4ba2699826c51a1e48410e24c971e29993a0934a401f4694cd0d4dc065505290fa8792e12d1d48d33cdb04a50326c26c0730fea495927c67a5a4688f850d651494cd250869251a436c1a5332064d852829a8e234934dc25e9ba1e4ba165683c83d8991024b83c82987d0752b49724c47c47c89a6a23e45c43c89a6a4855510f23e21e47d2925a484ad12909314a4b8879ce74a0610324c14a4d8934b415a24d371493a50f42ca7
private lemma k4_4_202 : ClosedState 0 238 (0xd0010800000000000000000000000000, 0x2806c121fa0000000000000000000000) := k 9 16 0x23e1a6b589e3988309891f44c6528a23e1dc8584341053144c8f9124284b54321a42c2249891f44c9d08586d26451822c530961462647707313233e0da2aa864ec6f00d4711cc4724c26411c1131448b19c9301cca28aa4c9124686988988b0e44bc0d88312d5ac892144bc3891f02b22a20e22a898db1bc3a47d5048493a5084288385e21a41d3f04987d12925a44a1a26287a7621e41d430710979321150bc364935048908523e24c2424bd3d23e4e8fa0ce10a4489a94124ca144c1129782253b0891291f54b21eae8899210850378330c4710a134c1f498a26a588684e883912284d310d262ca825cd363d2f107262a1a820c64b49791f16504b99b31e9da8249a4a8582762d8714a42264ed250494610fa388674a49313d22a4e9b65288582ad1336442c097a1e55a266c93a0611e25585592f434126468a292512f286a095643d0b1150970ce4984489fa825588a8214d92ad0f44c3c43c49b0789268982085b47924c44cdb0909261133c4db1c53140ca50e90932762d84584e52f2ac07a27e2dac222a22c55a5e28e4f525262a0897810a20a624bcd943d13017d4121e3c82e889a8243c8b05d1252262947924d0b09c92d4944949e898a828990936ca129c0879429fa2a0871e2509b226219405b19c8d125504a113143c93042a2a22a4984f5412741dc10a44a826c9560a144c4f49d10721e94833842829d3f19455a4a8a9b608d1f44942e94243c14728653a5a43c9302e92e0fa5093608a0d62747d0a0a2614124d2519c214141434651dc3e93255a1601f4831269e825d4b0a126c49a5a8f8274a70a70a794e1846714644a6214729c2964189b47ce940ca9
private lemma k4_4_203 : ClosedState 0 238 (0xd0110080000000000000000000000000, 0x2806c920800000000000000000000000) := k 9 16 0x51c26675a1a05d93699821450d470b92b49b46c13624ceb45d4f1470ad0a624c2e45684e8ad26d332ec2142144ea8e03293a5c8bb2b40b64284293a589d68f8a581063d8428608d620d4b05945895a42a7e899460b14e4a385184788352c2b4578554b915e418b59731770cca74cc046b29510ad1723baa68b80b945d4720c23eb285652d12abf896aaa56a1a0ad4e50b3ac2fe26642c6f2b409d12c39a1a44cb103ba16579b69b85694d11355436c75a4a26e14f4f40578b914c590608a63baaa9b9d60938a7a76ac96230420c1d4b10b12b4609d60ad4ccb343426c244b346c0b115a3a9253ad1f4b48d08da6a20e5ac8b02a53144c90857ca6a624f56b090a3647d792640568ce418eb47c8382b46344d330a712a10b20c8d0b304a99a2ec6908393b484992b409a8ca3e88d2b4c1152a0815aa183ad431669d93f43420c1065c85d95a14e22cb13ac2ec264ad46d1f4b42bc2544e8a32c424a759720eb47c24289aaa11341d392442264b84a9d61134340c675a3eb182545890a9c825c51a1a0cd2929993144d552b5372ac15a41816215abdac2b2a2645c0428b65c8a905d8b115aaa82ba4294ec2a7604c89331c5d972a4a2605d95a2e48349d3102e49305690a4ed4104692a0a32543049b15aaa9655251322e8683b91b176968a4815ab98b085c8c15cd490608b136d0d56c9b0428a728c2165947736d374a50f
private lemma k4_4_204 : ClosedState 0 238 (0xd0112000000000000000000000000000, 0x2806c9a0800000000000000000000000) := k 9 17 0x2d40de518518ab0e42cc5192e1665795a1131fc5793606101c5a92a15a2bc12a5284a95e3c80fa294872b4ab0b321e24e03993e8d92750507087a6e8196a027c40ccfaf29b8ee2ccad25d291132360fe22649c974342ac5989b4b428c13e568b325c12b43d4103ba82242248912b40caa0966558121594ad4dc23643c61254b54a49d11321a4b42ac4a8b311b21e4b843c952bd3308d08992527c4d96aa382280de9b92d25c55afa0b0a1e41c952d5292c40174932cd410b304d92620e3fa8252d2902cc4d926a0a4a5a8379370498c295a1e8582ac04b866a78de8791e12d43ca9045a724a414c05a9290d42c948958f62654112b023d4951c94a1a43d2d15650846d4f047a924341ec4ca825082668984294ea094b2ac236a9899939262898019541292c3aca30eaa8de43a568795a21a21a46d4f1490292d25250d0970f6a094202a45090a8985094ea094b2ac13349c6b015c6f12ea791e12b43498a268793a04ec1f29d411290b342c8d9131565083585090d26289a1e52824c859060ea26a485650a381d9268990643842d2700aaa38be4ba265084b94109495124c4952d46c1511549303f926a0a165988581ec2852f5051329cb52ec2ec252434879565884a42ad0d055a528390609ca5e25e02aa825aa4aa397689942029e8790724cb510f0af1564998294936092a26434a105a54717689809623449a8e89907504b509389d851d4349ca14352d29cc7
private lemma k4_4_205 : ClosedState 0 238 (0xd0110008020000000000000000000000, 0x2806e9a0800000000000000000000000) := k 7 13 0xea020eb5b42aa8ea11720e919034f4b109293920d29081aca10359409395248d0320e9e822c4b2c56320c16208128458aea3a808116ca91629e8968508b148d0d236a29764e82525391a6681847502350758c8304e92948c0552aea0ab6091ab64ca628d80ba0ea1bc9924c2648756d132ecb5
private lemma k4_4_206 : ClosedState 0 238 (0xd0110008000000100000000000000000, 0x2806e9a0820000000000000000000000) := k 8 15 0x2ac9f47c082096a0653a1e39c931564284f52d047c0f8be15622aca3284f90a4e88d04ea0643412e75a5a04ed0329d3105144c43c73a8e1ce10d4bc98a2629d5b2ec2ac0ab21a878bb48c0ea86a5a5389b20e948116968ca007ca740c8da5a25229696aca42850c0c224b42ac850d2d5952547cbd025ceb2063a9251470948922a57d12321e2524d449449152c882269aaa2aa8a20eb29c24aac83aaa28fa5a42848c75aaa4680bc2a956234548fa58814e5548301e9325da460a717a2a50d43ccd1292f227a4d411a9e9255e40eb51ca70852ed412a407d4f4a702153527a53ac205393e4281297a275291e4a1
private lemma k4_4_207 : ClosedState 0 238 (0xd0110008000020000000000000000000, 0x2806e9a0820000100000000000000000) := k 9 15 0x838a1a8e2b60b956d3143d1b036a9e7584843a82e53143c9cab68184c47396a131252a593b5fc0f2508a912325a14b20c48d134c4b54e42343ac40d750b8802c83614b2b0e45d4b2d42965a8a939d4747c20ca7881a7209096a39d4b0a90851425e83390312344cb54e407d60ca10252ada3613914d1352cb50c992673a8e8f8fe0eb20602357561d3116d4b54b2d473821445c5a8ab52c2d52340c89a7224218550ca4a3616a2da969d6017cb51729890d56d0f1034e529022e548af40d474f49d0156bd9ab50d1f16b45c0920852d53928e8f853d2d45c4bc4b42b69492d4c41265ca92a3a1e818544b50b921a8782769896a2f51f27a91820cb517a12619b40c830535544e44ec5456b28298a1ea3a26538061124832a450811b494e700951f2524092e5c839c56c949164089928485039c61152428a108323e06925d4f0610e2428a122c0610192145489715c8329cbd15b04e82755b2529193b43c2ba2eacf81956d1b4c424a4bd8712546c5d49d024d3528243d1b03a9064eab610609214c086498ba97a308ea21419c0e6b99264caa28980c2418252b68c23a885135265511391160b96349ca9e51c13576d1b19540d534b410602820861c9316e4186a54c16e4184c8fe041ab6308eab685e49316e16e418c293232a960e60b964c1d443aa68d815866c9cb42208969252652339d1f2d4bb
private lemma k4_4_208 : ClosedState 0 238 (0xd0110008000000000000000000000000, 0x2806e9a0820020100000000000000000) := k 9 18 0x11a35a5a4f9d6085046c8190e27d4f2d45f2ec2748d82752922e43d0308193a7589685cc6512628e3f96a09951c469230968ca2464996a75812e24cb08ca5a9768f90604c4978a64c8498988a6a5976047cb124c10a274652ec8348c17698a1e89907103147092a8e4f5ab2c411b21a3ba524f49d09a9171174b42962d96a41819c0b51e56320c0749f04289f20c59c1ad7f2daa3ad208515ec0a920bd1fc58a729682f88348ceb09e88225a46c2650314c12d14c4b88346c2d445a4625a818be24e46c24a29a5a3597610a264286918e7494ab47c1265a82d4b9a5e0b550525046ca78be3289785aa4a29ab65d82ad3913548d1f44c08348c899561234a4a341ca108693941c50c1f459c85182a896224e43420d074f441c41c4356320c4340eea89628795614229e8791f04109c8828f90d48cbb12925a1423343348512712728eb394f4c44b48b849d3114f0751ad2d51d4343c0532d54727a908878a89764a4554046882418f6ad85da9e9ea4604109ea6a41ac62b24f5390b18f608209f2845a8a65d8930338ee55a5a8fa0624e14f4f5230a184a4a11569d93f4b405d8eaa792e91a1a058a7a4842d49313d48d4f45c09aac641aa22a29c81d47d08d05aa722ed4f1040b510425ad217651d7327a29824a418498eaa381d4a117a9c8ee96a3e75821ea78a608225e29aa224616a9c9312c41762d8498bb55422ea094201d4a35aca0a6287a8e0338339562ed614e51f44ca7
private lemma k4_4_209 : ClosedState 0 238 (0xd0110000000000000000000000000000, 0x2806e9a8800000000000000000000000) := k 9 14 0x95a528b89710b09aa3e08715129d1f1414ac830a88538ce8f92e9197610d10b4e47912913724e8591b2d4b304dcad47c2d44848690b4dc26432a9c96a2f51f24c2a29b92301dd654dc2f52324285891a1a050c53254b517a16a2b53747ca7029c47a468f976558b084f44a405a2188b27699a0e21a8794e91827d2b02b52b4a493045a5621e1214ad2924caf058c9f95a9e84ed374848794e8189b90f1290ad47d1b040c4352923e5b89495e23e16a949412b44a48f24d2b2ac2fe2f871045899294579060908ca5289f47c1321224391614c43c4589920c4d452c2369a93d54c4d4a4a662f82648b26641a3e5682952316f18758c0595bd5148c99a3e0bdaa291a1a43ca72ece711712627457881828e8f90b40c930672c424c4ac4ac999374a51709ba4a859661370b2a569492545cb72d448c435550a758c2468691b12d26a4851f10d42cad0ad0fe0ee23ea193f29c5893e0be0fe2044f94e5d956025c9313a99966049aaa4a49aa6613329c5b946918948498589662ed2b09493a28e5385a8b2a66266498bb4ad2140c28c25a0b141d292b42525891e55808750535252569768d89982865a9352525688f46c0be56805353d334b4a72ed1f0a70b708f172558bb4ac14f40ca704ec498ea81a860b94cd2b4b50f39cc1
private lemma k4_4_210 : ClosedState 0 238 (0x8d0010000004000000000000000000000, 0x2816c920800000000000000000000000) := k 8 14 0x2c42961214e53f4dc97155034aaa5396a28209490b1f437a6e4b84982354113714148494ada8596a60821ca711b2ac2665388f88492516d16224d2903b92e22d1f46cab16d23e04ec5549dad64ba4a5889d4cc9596660812ab1860854caa97a305232bca3364e700c60ec6f36c1466d8d207346c773045b82363387f3344d48498209e8d2668b128d4b0609394cc49c7f02526d926608b128d3710b12516328cdb226062092348ba8b8a36548ab854aea0872cc51a162360931668d8e62a6519b623689a4a0931063482ac771312762c6b29268d88d95eb6a8224246c46c23c518ea0d24ea622e54b090a2645c27644d2522eb181021dc7524c5583f88113259890a169981ec15447c5942cb32bd552d4cf
private lemma k4_4_211 : ClosedState 0 238 (0x8d0010000100000000000000000000000, 0x2816c920804000000000000000000000) := k 8 14 0x2160909265889893d42cf109e89196612548ca358c83024c5390e958a309593e599ce0af1ec1262bd33286ad85189795e8584991322ea584e82ce259622251b058caf8fe2ca162f257c2f45282e90e4e82146d0a51c42641742c8963b96222497092a1646caf09993d2740e24b8612c49b04c52142c12c0f14cd21136d18ee2ae0858b223d791734c521236a98a5a2e49a8e14304c48ba9646d3324c25c5788986845346c4b04854b2d64b89322c13325c6d0c24d962a38ce6980f12648f15e6982529e8a5a4249423d1334c14e85878816649a6e909292d42cc2bc9513222e56c9334d6320ccf
private lemma k4_4_212 : ClosedState 0 238 (0x8d0090000020000000000000000000000, 0x2816c920904000000000000000000000) := k 7 13 0x1164ac14e1354241ad211d53348c2c25bd352428faaa08d04b06e0915647301087116eaa92e4a81dc5b8e628c7d09107d16a0a2ad64583ea763a89f5549594e25605e5554848b1f44a92699a4a13307509554412a45a6691806122c2243e92208b0b4835549ca6692814246a729496224202d1ed63274d3
private lemma k4_4_213 : ClosedState 0 238 (0x8d0010000020000000000000000000000, 0x281ec920904000000000000000000000) := k 9 17 0x49c9716a04f9274dc9710b2d4c104a8a14cc4949e8869254cca192207f4cc9e8225330954bd210a149414127a86a461422f52512527a908ea142242bb8c688624a2c812ac692e21c24a4f45908710c7f04cd5310c755c4911571572a6c395f04694215e5e8cd1641c416a578a1164910af0bd16a9287d0288b2508ea2460e2292604a104d2f466a660a121c48c48c92ade4dcaf5ec6b4e50b0244870fe4683f8fa1250fc1644885519a9992904a495156388389464381d49500d6919134944b04347522403b1d44b0de4aa664a45d1464b97a10e25c0f628c8712eaa82f415444c3d07c254734e45904cc9ca2646c3d0a517a3c906509620fe0f61dc5b8af2441374cd130b2891106508a54f498a724e9a61634940fa255255044d424d21051a4a3e80395445d0f69988b9464aaaa129112ab8a304891627257a4e16a2c419a28d5508b0929af1cc51a76b190603f1cc3b84a99a2d42c69295248a661410b158d2546cf1011a588b52644eaae07342c1d42545a9466682aa4a8ea6a95e69819aab81c43b99aaaa660588c21ccf10668b54ec5b12648956678b48b69610e21534949e8fa12542c9d9429182fe5b50b25292a820494651425aa161620449aa4c84499a3048d08d0fa5081f50b2d52302d4990a2a4650a1614210b2847d2c4d35541252d50b05891a2165a8a290928523051525242858cf34c2c42260651ed552d41c4f142c194162a88c6a4a4f47d0102928f2528b52852309794233c589a69c8b20b119e89858a4611f04b16e45a4644c0a7234a30cb94e2753d15147c125114495730a4b14ec8dac60142b1a3e4a5234ed3920cc7
private lemma k4_4_214 : ClosedState 0 238 (0x8d0010000000000000000000000000000, 0x2816c920924000000000000000000000) := k 8 17 0x24a3e8399260ee55849424a99aaa45857850d6305890a9991626cf104ecb5162999568580fa4999e04947d24cb550424a5953d12f364f100e43593e4e4a10ada4a16318727e988fa1251169c942aa96a0a158c1f4508b214213d4bc4c49ca3e485551d44bc58cb5a7e4f9e285812732e9e95128d630b112613d28c27a5056342d551d41426c852a7a07d3649b1270c3a260a15dc8fa4a1f5632861311c43e828619a3e2bc591632863391626d0b05e8d94c43e850d0b2765094630e15f286bd96f19cab4e52331c12e66885851c84a4a3e8a0a4e334b511324a08d0851324f8429065085085084985b27d0b07d33cb5504c736c02553547d333340af1d46c82c494ac68684ec8b4f4cd09d8fa4a40ea36555254c128ce7
private lemma k4_4_215 : ClosedState 0 238 (0x40d0010000004000000000000000000000, 0x82816c920800000000000000000000000) := k 9 16 0xbe3e92613726c4782750b11f2ed670932c48714623426a4c827a8f8b748c9705249ea6e8f8ac83f88f87e24d3d48cab33422c136a79414a449d3304cd4326c282999292cc14b26c21cb31f449411e9482523892692afe37a6e0998de9b91343c97049d3524c1734d49d1624b84e93e0ee1661254d45290e146479262c52903789a90e27d33364ab02888f49412d555493648d04ad130b48e22448550425c4a492aae252a58ab2843ac95842c9e91e1665782156729e5391a12b2cc4ec9591e5082844bc99ae65992e96810637a520974bc99a260a08de43a56879761b24f49a823c6f14e51d29226266157266b2a524ac06f24c0de6c93e0ce0964894eb184a4933053708f52cab097a2649c097a6e53c9936444d334d414f1f44cc9d8ee23d3725694812b5952924c5da828799a6d87584193336c1712526d8eb2c442cb950c20c1629982cad6758a1a168f89489e84ea2e4b42caaca4a759130af14605787a84896925644ac9d60b14b4db13d26689aaa22612d2baac8b988bb269e9d6a3a6e2261252c445caf113305550eb51c36445c8486dad22a85d8af0b13642bc58841976ba8ea2aa428b38849461552bc10b65489132598ea2c5254b48d0348022664fc6512a13a1a41c44c86230498a2627e9280da24e6d8eb2c45ca860d68f839966968608519930db2164b8854b41cc4ba3e23e898278418e623e172929d628247d1309d2cd630999b614924a8f92d3ac51afe9b95615e2660fa0fa9d9334a493a6e0ae9b2588b709d19a4ec1460aa4fccd18208a5bac29a8538971a531a2089f8eaa485d4954c53344c27606f24c42a66899768799e11628c21ead893a3e1465381d43588756c4a496896a128f84d52f14f27a438a329d230a592f1ac10f53c8b13258a565d82c44994e04fd6322d3d26a10f29d412ac27a212aaa3e1291352828490f29d2302fa9626a93a565d89f84fca717691858a4e47ceb334e7
private lemma k4_4_216 : ClosedState 0 238 (0x40d0090000020000000000000000000000, 0x82816c920804000000000000000000000) := k 8 14 0x2351f2c411a05d4f446a3eaa90603d11a5881ccb10fa1260752c44991a26a5149d58c8348c0be4185c9321d64984f4a28ea27a13d56d4566c4bc285455541160de518aa0aa4e8184410e6588419520aaa5e2a9729d808258a7649ceb23455c09e21d2f1464c85492d4ec11f1c53d3aca52ec24a2aa5cc25c3a821c4f20d4f45553005d5fd4f4f52d0bb01c46f2ecb11555c4a0828cb1060d551d45dae25052526a8a829e4689d66c4244bd5b286b1a529d8488102234bb4f458c3aa2aba82548b0b1244122ba823422c9d5d46f06f0e21ecaf2ed5b0aa8eaa1a462520ae4181cc48962aa89f4dcd3
private lemma k4_4_217 : ClosedState 0 238 (0x40d0010080020000000000000000000000, 0x8281ec920804000000000000000000000) := k 6 12 0x5884cd6320c2d69d93302e46f08e9d9275cc42d1f2ec2344ec16c46936254b101e92d2c44783792a16205b01345d1cc772c49d06f2556320c25a2e49d11e5d9a60b958cab
private lemma k4_4_218 : ClosedState 0 238 (0x40d0010008020000000000000000000000, 0x8281ec9a0804000000000000000000000) := k 8 15 0x9315448cb108aa7a5c88a8c48d325a5882d28a8aa5091a25a14e4c9aa33413511429d3d0d534a276c08cd47c0ab5cd354a52309d34d6301440e628826ad8508cd1545055d48c2844e9a63ac12e3ac4f4a0a464c869891825c51ab25452d2342ae4199a58813c73146051ae64c8710f41c4518858aa3e8858b48538a1ae25243d4b4d5285551d41d62a89d024e9e8bab58978644146bf8b624d3d252b9a760978bab9a164682529d83791f42c8d085a7a5282e82aa9da5e44c8d0235691741fc71295412840be09a2a8652642e45893a33413b47c4d13b16c12d13447c5b2644f4a2aeab785888fa5eab89d9455ec0d547c4d09294f4b48f8b624d6304c8a32c458c0aaa8a7629e97972aa91a2f21d43f8588418aa91ab98a7a760ea1fc2e4668c612d1f16c19a3288924c970082ba8ea514096b4856c730b6848178de11c53b360ea09e0411cc5d1462aaaa46822499294a148cbb
private lemma k4_4_219 : ClosedState 0 238 (0x40d0012000020000000000000000000000, 0x8281ec9a8804000000000000000000000) := k 8 12 0x8d05d0958a63894a065274154a5053a662822aa1e8554f40b65382a85d25c9d0108d60ae2a94a969420650fa9684ac13aa49414cca8a5a4685889309693727c1c49727412e488fa559820ee0771f44a93e25c25a4684947314c4cc25e4dd0b16296858a4a3e94213e21c244b99372bc27c0c21cd5715c5b29426e2b815d3b16c02a89a0de3293a4f8ee609a60bc92f45555022a389264889509304990e25c7111e9b95604d4b11dd33017489176b1a521414ed1534ccd
private lemma k4_4_220 : ClosedState 0 238 (0x40d0010000020000000000000000000000, 0x8281ee9a8804000000000000000000000) := k 9 16 0x848a3156468055224b91329680a187a174b94f451a5a4680a30f52d2e45b9426a814e8f9171e427c8a838829d1f029d1f1c563245372accd06f0eb22a2748905185887e18d37014a2745b1758955c7f04cd3701ad3712ceb224870b70174bd254518a122402ba6e3f88728c2f49704cd150f4952c425e0fe9292d55c4542252561d0b55413a2284dd1513a3f84dceb21c20405d184184712541c4892f45080a34cc432f450a1609b0508e228d9f0fc1ec5190e11208a8822245097a3345d0468ee3892e58aaa3a84a4890608fa016ca512a3d8714a4891172747f15e1424cc25a21a1612d044b15c424a5e8544bd19a16848c9297a1175441e92d224b1554910a7a1604f5175cd3314110e9785e8a142c750978488426089997a4e89788b899a4a24a25e4ba2ab996209701d92eb99374ec28d0b1331514ec5850b22401b8e2378eb16c42cc10998de5e93a2162ac4cc1d64ba2a1252669da2eb983a8a54b4b15fc22e9d8eb1371fc22ea09370668a11ec334a34a4890378b604d4a48a9821465e93a05b089b1214a6e0a1a2e9d8eb5ccb158c26e9992525a03d071234bd14210b4bc5e5332264dc7f0a117a44a2a0ea0ea5e82dc771423e85e8a1254b15549f023d5715c266aa97a2660fe45942091aae58c2760aa6256b0fc2988e3f84083048d05d11e448359425e92e09712212e2457f0b495561c4a5574bc4797a43a9e2ae2ae5e811eb0889a7aab8aead88584fa6600ba22aae578a142c2e44e8174892f450a661334bc1752d037a2a05d2f52561d3b25d732ecd3
private lemma k4_4_221 : ClosedState 0 238 (0x40d0010200000000000000000000000000, 0x82816c920824000000000000000000000) := k 8 16 0x950fe2140592c45e8fe21ca30450254cf24a9d93314caf09d0638a52141dc9d24c51a8604f4b114a3f8c728d13058aae1352c467a661130f426c6114f07f5a426c57af297a2a2b25c433c254524854cc0aa58d59454aeb020a195953cb104ba664d8c29284f5710c79364f5130cf162020a7657d5117f5e5152929b92545c214478326a894914c64c52d592d25247f0b14bd3728696aaa03f936b789313126a10a4c41366054f4d5512c407709b13aa693b4cd1333c0ab44c4da6604d97a2bd7912f5a555058a760c74ed235449aa2a09b9369980dea793691a528784ec234870e7043dab22d530874cc06b1148508718422e11a14c308b225ed4b365c46d03085121c8104d22d81013c8bb360285288506f234590c121e1b5545552041953c9b0a501c4531b44e92e23c11a4d8a113b07645c6d06f22e40825e2aa52c53136a788925c439164285b44cbb
private lemma k4_4_222 : ClosedState 0 238 (0x40d0010000000000000000000000000000, 0x82816cb20824000000000000000000000) := k 9 17 0xd64689a8a891f3ac5184685451526a5882eaa596324d1314b28d5515b05081592f66c834d40820a8262a787a418589424282586702b243a2a2852f66c52c9d93d06f29612f55d552c68989b20c174a723410a22ca111a529760a7022c9708d10a4189b47c29e27ac48ba53a465d82eca511729635820c8f929214b13ac27a24c26c8d1428f83884c91a0be4b93e85a5a0389369180850faaa9354554317651814ea493551c19751ca71512ed310544bb4c52304fc8d1644ed5504289b176aaa5e1429aa2a89a1e09905245d2649b09912d20c1312149926d232ec0d62c51f136759ce638254eb09e9d60952bd5525c12e06d2c4833ac2342341065890a8f97696813229d3101a49b3045d856dbb11216e16e4dd4d28eb99264ed3344d0f33c10b47c2168f91a43cbb02657324d1308305393d2bca102245529605d8c61dd3d1745192e12e2d2c386b43d6c403d4f4bb1ac8d4b421610215446a7a25483035a3e13d1ac5190618961c0fe9e8d6469762dd233acd5
private lemma k4_4_223 : ClosedState 0 238 (0xd0010080020000000000000000000000, 0x482816c920800000000000000000000000) := k 7 11 0x771fc25410313c3f93a568a95041ec9d892824c3ba36548912b49882e45b17b29e24a8b863aca49821cbb05c932354c747c13148445c53d2158c550951e5035549b96a08ab26aa81332c5251f53904c89d35466a9219a03ead64e49092545c455374ec5b0b905549504a9065ca9e9085053b4c42451b40cd3
private lemma k4_4_224 : ClosedState 0 238 (0xd0010008020000000000000000000000, 0x482816c9a0800000000000000000000000) := k 9 16 0x12f2842643885753127a3e82043d04d85d2945a8f2274a148c4944950b504060a4a4c48d08a8aa50a46099146588c109909aad20a30e29c87a508c11f46a9a60329329284c8a10c11f51f2165aaaa10b62c1423f846962698b195111f0469422d53124ac397d3c416a5084c47d14258822d1f27653858c8b02082e3c92691807a919254554110b0a10b5264c5a4605891a2852304c96207d4f45091a354d30194994940cabaa3e42cb555475164123495150789a648d3d0a892f0ac24ab5aae24640cab9e28f808d34c754f4234174b5016d9320613228c8d34c5aa5e484545234541261fc5d1aa2ae7884bc98ad691a3e0f211f1744f54111f3c58729d5507d05052f2464e8ae9629e89789a9392ae9184e49e82e78a3eb190609326422a26c9903286f264b95540aa4c81c49d15311524a46c5d0e24683994f11a4c822c2a8b51741fc71295412840ca0650e2c3aea2a84195113124a2a89e8620b847d870204b18e21bc5504c5874ec8f916bf87e28cf111517505d5449ca3e24a2e430a3288926411627465112388d555c284a348cbb
private lemma k4_4_225 : ClosedState 0 238 (0xd0010000020000000000000000000000, 0x482816c9a8800000000000000000000000) := k 9 16 0x25c8a824c24d552d478a4a04e85a9264ba665682d89c92116a2ac7f0b110b1dc9082e83e8ee11249a664b878a366682ae4395a04ca4a32a8202b44e92627c9714ea09422d257c2b861c6f05ab0e4384ed1b11b0bf8aa9283286126646dc317f75d5725c9305689d25c539427897613e0f14e49aa922e41771c4518fe0fa5b82047f07f20c4ec9f35405b224a095f40ca51729e8908b098749422e9d83e8952842b24b95722e5e83f8b6aa89093509d95b55483122af84a88ba724c53704489527c4cc1175545508d495571dc07363d571432ae9c94209daae276ada420b92949ba5e4c5034f40ee0b7295034f41351353d22408d40d3d02e97aaa92a27a4d4255552e5512c448c4dc971552464dc7f0b09424f42041f45e90325c28243ace066a7a2847d4dd551d42849b94118705085b64c81a5e11653c664b89424ed330bd4855510311215526e5e9031fc36c8758c830b7a5e4cc4cc11b5947d584a10a78f1282b3a4a26e26e16e9793540d3d27d15021d3309f0234875549b4947113109d93349498aaa24a9191204385052f08d3d0874c48904d8fe23606b53c309321312a24f4611165290e11a4b97281827a8b8f612545c9f02e93a4b9422ae11c05c3d8fe04e91eab8ae2d97625e5a413a4b9374cc21c1f4974e453c4484bd4f0ca9c93d55c68c07ea78af9554946107f18525c4391610e5a97a29e07f5aca7a6e0f11223faee0aa8fa9e82c47d1729085555d49413725d6b48d5705553922a998165334c491ade1310974953b64c7742cd3
private lemma k4_4_226 : ClosedState 0 238 (0x80d0010200000000000000000000000000, 0x482816c920820000000000000000000000) := k 7 10 0x1472ec292678524992ed1b0b782ac7733c5da924ed3324610a1321162ae4caa210e9996213609d2a24c8aaa66a48b788716e8199e0fe23c2b851d0321cbb4c44fc2d281a5e04d94299a9a14329e81a6a27e1129d88196b0bb5e42d5591855452f02dcbd565335540a68fe2c53513548d810328592d50358515
private lemma k4_4_227 : ClosedState 0 238 (0xd0010200000000000000000000000000, 0xc82816c920820000000000000000000000) := k 9 17 0x24aaa85191e31d3b0909322950305449914a4d82056108116f6853b28c7f08d12a0a10209164292e31c518a611a25410e5084b8c740c5306b08192e31c8d12a0084389b0d5a12c407f16a479320c38022989291b20611a214532649733c61c16e1dc9710e9995b02f45a4a164c81a5e0a12ba5b8974cc928fe26210a9a85a4aeb2649490a2a16e16e3b9174cc1f44aa7a5882925b88f26410aa5831c85264214b125c02ca764c88d2149b33c0771fc4794625d0b03b93a2241f41b485044a765249912507e1dcbd14a3f84e84a903058aaa2851513a3f82348502987e3f99e4d81744c89607e2d6a782145708a8820d6508bd11c3bb964582754f0a7a7610a1f44b0d64c8112ae8ae45a060b113a9083269d93d2c52545c970970992242840e25e88528c214972c42644d99e064d154f4bcad211aa593a6388584945722c4b80769da066791ea385083ba160512844c8bd14a3f85184caba0d63f8254528fe28c494852c4264cf2dc12551c9e96233cc758c8304783b14927a7892323421ca504ca62428338118a125c2f24c86f23c43822a33d7b25c40c8713d45d9b12f22a0d68b89aacea38264428d60a114c358fe0d667ac6d482653102986521525003114c7f284a54f5710214469423f840d3125c25c509062063587a08523c21422b3a08526c5089a0a51422aa7a0aa2462469a93121411e4c8a12d42142149935555089123554a49210528da9eb5209908a862508fe2624b85a84c90e25c8308d1423587a4080368d2478ce16c8d10222e2344390a0aa1061ec438ca013db94ec6908d8ce0aaae91740c8d0471514ecb508aaa242932102020932468b51fca10262aa93281821c9b1424292e0afa06284972945908506609d265470234279322ad3b011a4c8a54854709b2768ba0616a294a11fc2841c44c8a5274246aa8b0a6a4c4266ab95d49485009b0cc27a622986b5fc8d25c0cc2144bd0326c8722cbb
private lemma k4_4_228 : ClosedState 0 238 (0xd0010008000000000000000000000000, 0x482816cb20820000000000000000000000) := k 9 16 0x379769a9310058ce135262585471fc42936033a2a9a847d7f09e1470d46710a989060fe05316c2964d93b1049304c90e03242890931097132978a605d12f1048129cbb097a6a4c417404b33c930412ba5d93229c1764c93630819d8703797640d2f1874951520c09b2ec9927d5502993b24c1622d82c45b0de3e94612654448489125454588498fa2625e81f46122a5a85454b30e2624f50304590a51a8e07d4f56320c4f417f26c51a2a97824d550aa8fa9e83ea769084d8930a342c53a6212f16c2aa9d92628d2527c4ec04d8ce01608c12932c3a7a9792102b8218e2ba85853d2ae575872fa9280e2cf86b4ec5445457f030892c6a6252819d150499069d82788f846aa233a625a9767882242a2a596324c51aaa11627442810c498ce2759b08d08b215550178ae08e2b62b93224c52c131126a8aaeaa96323455c2846f10e5a89e93127483175042a5e25e1faa215507e28c674ec30eb49425397691815529cbb51c6342ec58a8e8d92302793204f26451aa251c5442745e5511790d69fa8e53850d5129608d5d45349dab6296b794724c2649b0279325d99e0a75442a2518931dcb14c45841465e8a7a761829faaa17a4fc2e650a9a0bd28c29c9b05753b614bb5552f04fc8514ad486a4650c20ba8428193a14340c7d5e5354550f
private lemma k4_4_229 : ClosedState 0 238 (0xd0010000000000000000000000000000, 0x482816cb28820000000000000000000000) := k 8 13 0x17f2746095a09d1825692602646d2ec54a96558262569262625d85cc81a6a09d195312c24182682d87f04d2b493045d4b0fe49858c5540c8307b08a8a64681846505d14c479322b422a8f9352620611942063292e2ac569061751540394cc4119c53204bb5541fc4cc2b49724d372d452414924c77136b782e64caeaa8825c076498ab2d428e2c976aa80825a8951643e82ed612e681af20931f425cc1176a4a660298f60caddaea093106328ee14725c4d438e13a765584cc770ce07b564a3a064996a2061ac4eca692626ca90b50ad17926414cb5164549769880f62caf2033926b98564bc9262acc1176aa83d820c7b2868182ed03585354550f
private theorem closed_4_4 : ClosedState 0 238 (0xd0010000000000000000000000000000, 0x2806c000000000000000000000000000) :=
  (br 95 (br 101 (br 104 k4_4_0 (br 116 k4_4_1 (br 131 (br 99 k4_4_2 (br 105 k4_4_3 k4_4_4)) (br 134 (br 62 k4_4_5 (br 69 k4_4_6 (br 83 k4_4_7 (br 132 k4_4_8 (br 139 k4_4_9 k4_4_10))))) (br 137 (br 138 k4_4_11 (br 144 k4_4_12 k4_4_13)) (br 143 (br 141 k4_4_14 (br 87 k4_4_15 (br 93 k4_4_16 k4_4_17))) (br 146 (br 132 k4_4_18 (br 133 k4_4_19 (br 139 k4_4_20 k4_4_21))) k4_4_22))))))) (br 104 (br 93 k4_4_23 (br 105 k4_4_24 (br 102 k4_4_25 (br 87 k4_4_26 (br 99 k4_4_27 k4_4_28))))) (br 107 (br 149 k4_4_29 (br 105 k4_4_30 (br 133 k4_4_31 k4_4_32))) (br 116 (br 103 k4_4_33 (br 99 k4_4_34 (br 96 k4_4_35 k4_4_36))) (br 131 (br 109 k4_4_37 (br 149 k4_4_38 (br 105 k4_4_39 (br 133 k4_4_40 k4_4_41)))) (br 134 (br 105 k4_4_42 (br 109 (br 62 k4_4_43 k4_4_44) (br 117 k4_4_45 (br 149 k4_4_46 (br 133 k4_4_47 (br 137 k4_4_48 k4_4_49)))))) (br 137 (br 144 k4_4_50 (br 138 k4_4_51 (br 146 k4_4_52 (br 152 k4_4_53 (br 156 k4_4_54 k4_4_55))))) (br 117 (br 102 k4_4_56 (br 103 k4_4_57 k4_4_58)) (br 133 k4_4_59 (br 141 k4_4_60 k4_4_61)))))))))) (br 101 (br 65 (br 104 k4_4_62 (br 107 k4_4_63 (br 116 k4_4_64 (br 131 k4_4_65 (br 134 (br 62 k4_4_66 (br 69 k4_4_67 (br 132 k4_4_68 k4_4_69))) (br 143 (br 139 k4_4_70 (br 132 k4_4_71 k4_4_72)) (br 146 (br 133 k4_4_73 (br 132 k4_4_74 k4_4_75)) k4_4_76))))))) (br 70 (br 80 (br 104 k4_4_77 (br 27 (br 41 k4_4_78 (br 55 k4_4_79 k4_4_80)) (br 41 (br 55 k4_4_81 k4_4_82) (br 55 (br 83 k4_4_83 k4_4_84) (br 62 k4_4_85 k4_4_86))))) (br 85 k4_4_87 (br 105 (br 104 k4_4_88 (br 107 k4_4_89 (br 131 k4_4_90 k4_4_91))) (br 115 k4_4_92 (br 120 (br 143 k4_4_93 k4_4_94) (br 135 k4_4_95 (br 145 (br 99 k4_4_96 (br 71 k4_4_97 (br 63 (br 48 k4_4_98 (br 55 k4_4_99 k4_4_100)) (br 67 (br 92 k4_4_101 (br 15 k4_4_102 k4_4_103)) (br 83 k4_4_104 k4_4_105))))) (br 133 k4_4_106 k4_4_107)))))))) (br 80 (br 62 (br 92 k4_4_108 (br 85 k4_4_109 (br 86 k4_4_110 k4_4_111))) (br 66 (br 27 k4_4_112 (br 41 k4_4_113 (br 55 k4_4_114 k4_4_115))) (br 74 (br 92 k4_4_116 (br 88 k4_4_117 k4_4_118)) (br 82 (br 105 k4_4_119 (br 87 k4_4_120 k4_4_121)) (br 86 k4_4_122 (br 94 k4_4_123 k4_4_124)))))) (br 85 (br 83 k4_4_125 (br 104 k4_4_126 (br 132 k4_4_127 (br 146 (br 34 k4_4_128 k4_4_129) k4_4_130)))) (br 105 (br 104 k4_4_131 (br 107 k4_4_132 (br 131 k4_4_133 (br 134 k4_4_134 (br 137 k4_4_135 k4_4_136))))) (br 115 (br 35 k4_4_137 (br 40 k4_4_138 (br 45 k4_4_139 (br 50 k4_4_140 (br 55 k4_4_141 k4_4_142))))) (br 120 (br 60 k4_4_143 (br 40 k4_4_144 (br 45 k4_4_145 (br 50 k4_4_146 (br 143 k4_4_147 k4_4_148))))) (br 55 (br 104 k4_4_149 (br 107 k4_4_150 (br 116 k4_4_151 k4_4_152))) k4_4_153)))))))) (br 104 (br 103 (br 135 k4_4_154 k4_4_155) (br 107 (br 105 k4_4_156 k4_4_157) (br 99 (br 135 k4_4_158 (br 145 k4_4_159 k4_4_160)) (br 105 (br 131 k4_4_161 (br 134 k4_4_162 (br 137 k4_4_163 k4_4_164))) (br 109 (br 89 k4_4_165 k4_4_166) (br 89 k4_4_167 (br 85 k4_4_168 k4_4_169))))))) (br 107 (br 89 (br 105 k4_4_170 (br 155 k4_4_171 (br 115 k4_4_172 (br 120 k4_4_173 (br 150 k4_4_174 k4_4_175))))) (br 91 (br 105 k4_4_176 (br 137 (br 85 k4_4_177 k4_4_178) k4_4_179)) (br 92 (br 85 k4_4_180 (br 133 k4_4_181 (br 93 k4_4_182 (br 105 k4_4_183 k4_4_184)))) (br 93 (br 65 (br 76 k4_4_185 (br 78 k4_4_186 k4_4_187)) (br 68 (br 143 k4_4_188 k4_4_189) (br 71 k4_4_190 (br 77 k4_4_191 (br 80 (br 143 k4_4_192 k4_4_193) (br 86 (br 115 k4_4_194 (br 120 k4_4_195 k4_4_196)) k4_4_197)))))) (br 94 (br 137 k4_4_198 (br 105 k4_4_199 k4_4_200)) (br 96 k4_4_201 k4_4_202)))))) (br 116 (br 103 k4_4_203 (br 109 k4_4_204 (br 99 (br 89 k4_4_205 (br 68 k4_4_206 (br 77 k4_4_207 k4_4_208))) k4_4_209))) (br 131 (br 86 k4_4_210 (br 92 k4_4_211 (br 89 (br 115 k4_4_212 k4_4_213) k4_4_214))) (br 134 (br 86 k4_4_215 (br 89 (br 115 k4_4_216 (br 103 k4_4_217 (br 99 k4_4_218 (br 109 k4_4_219 k4_4_220)))) (br 105 k4_4_221 k4_4_222))) (br 89 (br 103 k4_4_223 (br 99 k4_4_224 k4_4_225)) (br 105 (br 135 k4_4_226 k4_4_227) (br 99 k4_4_228 k4_4_229))))))))))


theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1.H2 := by
  intro c hcent havoid
  obtain ⟨hl, hr, hne, hwb⟩ := hcent
  refine use_word [(114, false), (123, false), (110, false), (127, true), (111, false), (126, true), (112, true), (125, false), (113, false), (124, true)] closed_4_4 (by decide +kernel) (by decide +kernel) havoid ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [hl, hr, hwb 0 (by decide), (bool_ne_eq_not (hne 0 (by decide))).trans (by rw [hwb 0 (by decide)]; rfl), hwb 1 (by decide), (bool_ne_eq_not (hne 1 (by decide))).trans (by rw [hwb 1 (by decide)]; rfl), hwb 2 (by decide), (bool_ne_eq_not (hne 2 (by decide))).trans (by rw [hwb 2 (by decide)]; rfl), hwb 3 (by decide), (bool_ne_eq_not (hne 3 (by decide))).trans (by rw [hwb 3 (by decide)]; rfl)]

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H2.result
