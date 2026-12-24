import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Lane-parallel unit propagation branching certificates (`reject3`) for
`Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H2` (central index `i = 5`, words `[5, 13]`).
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H2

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

private lemma k5_5_0 : ClosedState 0 238 (0x800458014000000000000000000000000000, 0xa40e8000000000000000000000000000) := k 8 16 0x4f44d4cd0a919a5f82965491a2842845e499212b198e2124c419c5ac2d867274579aa0b49094f49aad6262668b595e5f85f9ae9581634d49bad65f8c746c07d1029a9093340652a4ab12546c33484a465f84852f02dd6320d2331c6b96613d262b78b791e0f6a984188499b24a4857306b1731cc49ade08f0bab9b1608313a294b68f6a998e04793e29d3d1212a4484b916b21227a8b93a6a824e48a6a4c4cd0a7127242929ae1356040368ca9e9355acab22e14e2244c4a91726a824c910bf1cc2340c2408894f4b90b9354d1055d494d45aca705589354c2a659549274062a4942849ae10954ccd4ac4ec14b276d1aaa6885395702fd9529c68aa29a84d4c717e9284c4c71aa073102688354d12442fca55453d48c12649c668c70ad0a4926488a13453509d98e2fd2546cbb
private lemma k5_5_1 : ClosedState 0 238 (0xc58014000000000000000000000000000, 0x8000a40e8000000000000000000000000000) := k 9 16 0x2144a925042a8a495810af906057ca715e9d92f5150f050854b0e538508a94953931c4ac04b24d8f2bcbf0af08792b2dcd1050d531164997e1532ee26aa2a1e63a360c62dc5f86682b4850b7172a48af33c2bc4997e123010932a2a1e63a364d82bcbf0b71532fd270548b72fd250cd0928911065797e0548a15548331d2306695a16b2fd2b46cab0a101ccb915214255a4a4f83b8568569724299e09092e242639726b84b8b284c98e25c932fd0b02644da4a5c8ab04cd252e403ea565588794e5c8c755c77058a1618e3440621e80faa4a8e0fab28c25c8b1494574588164a514e5f8c70d515d2e45b8c75cd2109297212b2fc47b3e58d2324c48c5385152b24a48cb7095a1e48c01657d51c83256998a7a7e4bd252e48534c246538878690ee9a84c84189f49421e41a36041ae649a4226e13728452a4a48c8d95604ed732844e4a54942344185093b4e52329cc703c946236638236b998e0cd49c2652521eb2887925524852dcdb
private lemma k5_5_2 : ClosedState 0 238 (0x4000458014000800000000000000000000000, 0x8008a40e8000000000000000000000000000) := k 7 12 0x11291ac65484e5232ec122919a614625c42cb911b3454902ad232565d85c9a608b1761326997217656a923482b23888592e2ecad0972c40990c43d2e423634c67c732c6518528b931c2aa58d43084a1626d472ed73051c1749908d90b16c7d184b952430246c9197611728e958cfa4669aae4982345d1652ac59814aa0a2e0d655a36054a72aa94713709cab29e9475cc272aa895a8ec089c82c5392ad5748caf
private lemma k5_5_3 : ClosedState 0 238 (0x4000458014000000000000000000000000000, 0x8008a40e8000800000000000000000000000) := k 9 20 0xad14208d8991429582ccb91744ac6d28c0db26c59a9e4b96e0a52042bea192b46c15e95956042ade378268190aa1b4a1055d7f2b458852d23276b791e042d65184870554b2a923093d20414630912234b909dac2122a084eda15251b344bb12304f0c794e2bc7501a89e3e848c0351bc730faad94f29c1b6538ab4dc0730954126c850a094f26c2ad371b4085b5e279662a94215e05389e94b2cc7548d3904da762843097614e4f94a04789b4dd47059a4646c83045d5b29c5997610b4dc9f2a41762cd2305997685826d3746cb931c0a2029ab29b926548a3049cbb1564789b8176a1a2e4dd6309115aa797726c18e498a095e59a3617204b972a48ee1171722b24c48f1065d8c72150b02248523c5981dcb316e1660771669ba665795a6d99e0852ac07e554a495651813c32a964850b08f09786f2ac810a495648842cb791e16349c1bd2b16f4bcab284276604ab2940de978b08bd88b55c51d27242858484978de2bd2b2e4bb12f064c934ed0b16325e053b26498a59668594204dc9eb26498498b352c90a165c98e10a25c4dc1491a43b9768595a679ae05398e4c81810a76f4615245e53d19411618c652242421e8b289212e06922c3bb1631c611f40c414e1884959409fac6ccaca12852498aaa12b6240428baba302b8aca055c216f5490d758cc0af230808549099124892140924491a5c85d80c24597231d570b717231c1f425e6b94e123574c09721725da762d84f410a1cc590d731d5708f5ccb91764994a16607718b1847d093294b92c4d3
private lemma k5_5_4 : ClosedState 0 238 (0x4000000458014000000000000000000000000000, 0x48008a40e8000000000000000000000000000) := k 8 14 0x18cd72ec1ae344bb1725085c8a28688d327cbb17e9584bc295452d25d828ea0a5606d92b35c68976508174db4ed27424166136638bb42c6985b8234514a5922296568a12ecd104884697215e529760e65497e13e1723b828a4e5b50549334d2b0274579666785c8b734d330b317693a2e0a71a25d89f81e454aee5398e3541472ecd118e14a08b17c09b87e25b36c596328c5d97e4986a85fcbb0aaad69c89baba544bf021cd12ccdb18e0bb5741326e423544097a723a98e2ce5d8bf29c1565f84bca72ec9102497616e2ed394ad732bc1452e45285c89d354155574a736c2a2c79a25d8176ad94e4dcc74ed23
private lemma k5_5_5 : ClosedState 0 238 (0x100000458014000000000000000000000000000, 0x40048008a40e8000000000000000000000000000) := k 8 13 0x28a344bb0b9034cb91849d027c1093aa29275cc9da5614e05398e33c9b176858a193b34c1262dc6da9a13e0b11572ec6bb0e53866a9e9d82ec5b9a63342ae5d8d33452f4ad0f151028419514a89762b41792e44e97616e668b890f272638d2895aae69b0e27621e638b7036d6d0bf515570638d5515735e4990a30bf18c2ecb105dade4dd510a30cc8325d94206f2ec256439b631c162a89375ccaf05c9322565383a8a10b1092a2828a53b46aa9352ec334db55c2ec286348698bb61c2eda35b49aa7668814e5799a0a319a355732dc69a66918a1848c4b9a617224d0b61c4ac2dcdb05c926858b353c13948cab1a613655ccf4cd21
private lemma k5_5_6 : ClosedState 0 238 (0x20000458014800000000000000000000000000, 0x41048008a40e8000000000000000000000000000) := k 7 14 0x2754105149d14aa084254528297a1604ea8a4d56b01263989d14aa29355ac8b0a29391cc50c2c256d9d514a493a049524ad4250f141484bb0950bb15e5688594a5f8a78a7aaa06f29c274d30712920855ac1cca734c0635aca72ed0b514b9
private lemma k5_5_7 : ClosedState 0 238 (0x20000458014000000000000000000000000000, 0x41048008a40e8800000000000000000000000000) := k 9 19 0x35a8a50448c8d9562365984e89c9211332824851b28c46c46d6b03093a28c6712f20cab3540ad1664d99a2e64d4524a294146c599466882050f05096e8d828c2846b5bc21d4301cc27c652154905390a5c8224732841b4b145c585230af46d4500c8e607b45c85922a0854c81085042a2e48c915150908ba924ec0a592326d170528ca53a8a4e42349ca12878a0849891a8a26a8d8e62acaf019440a2e10a16d0b5145593e668858a4971514a08185550b2a2e46d412425480a72bc87ace23884917020d732bc9dace16529c4fa863593a165514b9354bb0398d6089284a308495e5980575050b24c28a4e473087a8a5051b24609ca1e39a12578448674a49324296e09943c21e46c754d4ad33403b942b7a36484308b1848c4d6743b85085256f0908deb18d64484f9662ce41a120a111a27c6b106688a1809d5149aa464856f1bc5794e5d9b628a0c626c85811cc59770ce2654526a3999a13604ea7634822eb78de2aa9790a5384e858a1e3b811aa2a2e48442429c3ba2e42c851aa4f9760ab9260ee9da9a16f0fe21c6f12610a27450c9309d26c0d6438a70a75a4bb45c21e20c6b0b285923514b904c98b05892a2e55529c43c6b035a8a14a09d4e459545133504a70b920d172464296e05c8ce8b96669821e8494f29ab6829c4f9a61225daca22e13eaa83784e51727cd31232365582124d4891351d5a10cd0de51d65524770d51162ae5bcb28e62aa3f843da114104d4e41ad455cc27c388559322b5650d355ccd08d0ea0e6354470ad1642c42c47b09b1746aa8622e5997610b6840e62ec890eab988584fd0b21eb1aca5192610f54c09a8e62e5552ec59a4617623659a2e05058d4848dad648cab2bcbf
private lemma k5_5_8 : ClosedState 0 238 (0x458014000000000000000000000000000, 0x41248008a40e8000000000000000000000000000) := k 7 11 0x1522980b314d332bc29c29ca5152639b616642485a4e0ab19a49856823c7b0c6598ab2bc1724845ad3919c15528d3926a3a98e0a34d40ea5799a0a71d42c98e6da460578bf3340f412a3b97f36cd14d448448c5145ad4124267833c689666dac648826c90890952338378a305694626c932fc15e15e488ad26ccf06395e15a479b6a3a360538b126d4501dd6331c678638bf26c15e3b9b609331c14626cc719e578b10992fd4546d0f
private lemma k5_5_9 : ClosedState 0 238 (0x858014800000000000000000000000000, 0x4a40e8000000000000000000000000000) := k 8 15 0x2769292124c4a42164fc9304d21525066c20d7350c93484db042c934951312112136c1429292134c13a9f8508a5495132ac5845089712b10e69830830a8e12e4ac93aca8595904bb0224c31c2a5790e43424c844c9314542c97af230a9611624e898a29a6af822d0b085a4a69849495a2612742c8b0972ac69a96028c8149c8f91611308faca3556b29e32932b4a7a09d93325c6385ac9d14324e4cc9719e31c8b09992e55a1613342c11649a1e69a521161332ac698ee095a664957d153216b992647d212e42e45685049cae609913ea5852c9faca528ad49414a69a52079122528a39469592647cbf024d6b2fcaf
private lemma k5_5_10 : ClosedState 0 238 (0x858014000800000000000000000000000, 0x4a40e8800000000000000000000000000) := k 9 19 0x2d50b09ea1645842d2504a96e959a6084a566695613f26e858a382d44ba964fd130aea9685a4a16f42c0e6b184c8a51aca39a61091f4212359a642cb54ac50c28628c638a18b618e9ba26515350a3af292a36030a8291810b164b518e155504a6b02106ae8c22a606114148ca5172518c71cc51c2d54127e4ba4221605f25c39ac250c16a1460a3164b5604614ad290b10ad04f94a27e56af2358122b1af25547d0610e647a4a24644c02b8a88de95946919472941c44b95a07334cb14e5730a294742c26e85a5224a2165181850b21e424d34ac4ac0aeac65a8c207d5ad514a415ac0a6a8da922a62ac15a27ea3895a469084fd47494b505aa5614a2c521014e265890fd2b296918484b1896a38cf34d5724c10922c29622a4646c7316b00fc91a6a07322d295ac2a294a129591b33420c8d98e8f80471bc49b02918a98468a50b918c46c9301cd2b116498996040e62381cc7514e378398f6c7a465182c55b047c6f07ead9535545549c92246c08b126398962ce0711aa398cd12c48a4604b5ac12c9954d2b2acaf
private lemma k5_5_11 : ClosedState 0 238 (0x858014000080000000000000000000000, 0x4a40e8800800000000000000000000000) := k 9 16 0x2260a492a2d46109a8fa4c847c2369988fa12a9857a5e9581546b0af2a44ca724184789508486f1ac811325695613218c116252424832d44c8fa2522de4249ca92429b60a15541064e4a0ae65189490910a041a9e4bd0f0a5a5e9285049cae6919426d852cb5a4a48d1308fa9206b54ca5a6a057aa652d3501365c8a1525290265792d44a4a15056320d1b31c2364b84f98e0b92bc0af20d250958e69cae616521418e2c854ca38a2419428982bc8312b21e9aa365183e8928849395248515300945910639884902518b5284db3440ca398254831f42829392910f12556ca9a924285154904b030af2a4a521b656a3627216a28d2504e4c74948d816aa594749499aca49a266784d4a123611b02588496a9991b59425690ae6899260a0b0247d2308f9520a11acaf4ac085093ad64bc690c24e8b54ac4b2acd504fd652141fc9308988994a5248512308f0b448cdb16352ca106792352c930b290a25e06b1447f2842429f926958b208e4bc37611c97a5648d450a9a56085142a4a5e48d3904281acd50f417a6648c21433aa294295823d5353c4ac2c6b5a66a4a522de256256b292622614f155811395244ac2564385b6044a49ca921e848c870bca14d50f07d02d52943c56422a4a21e44c28c528b913292aca4289a92f24a44c25e4a50f05510a9291314443cd52844ac9320cd3
private lemma k5_5_12 : ClosedState 0 238 (0x858016000000000000000000000000000, 0x4a40e8800880000000000000000000000) := k 9 17 0x2ac87829c9d90a918a7843d491a42ac774d442d3d0559160651069392329d2910924e14c1a41431a43ca525848327c4ec15a1f51b07d4252901ad3b2365684f8fa9292124c0951062b8812142524947d11b2549328c21403d4ad292424084294a04a90a1424ad0f21694832a4a0ae8c2aba4249850821c48d63212949212044e9460450ee2b824d2b2469483d93a4d80bc6044b1229595669833c751614dc8d8a18879272462b89392327428d1b4d419e3a829a9392520549424d1040a4e02eac252469052af20b1af20490623eac2b28d209b584790a692a4090a10934c1a6239063ba5209391b524690ee9a99a5a84e41d42956350d0902848d2c641804a4c88d2849da7291823d3904f07a0fa42942928157185392952104994e24650850842414166c6f46c9d92626d6320c06a4981268590958d291434849f049a364bc136348a12ce9490943cb515502923c4d84848524a12649411a3787f2156313b07b48c12642a42aa90627642c10a24d4b02f4ed25049a869093e0a14a44ed3543ca90918a1123242aa9060418a34953b27cab31c1fc11e929a214e21e46ccd12533c11e6788d9a221e46ccd55c24a689263b848c9383988dad21464e846c552cabca6a26e58424d71494d1284b1
private lemma k5_5_13 : ClosedState 0 238 (0x858014000000000000000000000000000, 0x4a40ea800880000000000000000000000) := k 9 17 0x25e85842d3325ea3813325eae94526c25c49a96a38ce0448fab09494ac28e3392b022c9354d0f02c84d2142142e8621262ad5748c0a716441a5685a52226216b1848d4719c24c50a569e84ac41895ae649a42256252858c094210e26421e48c8114a948949512668490a090a1648c8114a041a524850b12c24a4a50b1432820b622d5748c8729c03b8a14a49aa56879210a5884a569292121ea380a56046155c53cb1a4a2e64ad2942c1fc8783088789590e1dc5f14e21647aae919260de09190e1491849351c77097a6a4249526c116aa83783b92f1fc0ee3f8978de2583f922959565a86250b09f86712cab09093a2ac08b2952924a5c8859a24982a85145549448c48c89a72494d10c08ae5a94258824d53016c930c793e55a769285484d83a90f2d45c92613a08d0522d94214a264234a12bc5741d89493919c1ec832a45c94615d01bc57aba204a908b1365a81f43d2855520cab48c03d18caba4603aa464996a2e410a509566981a53b13b1521492e48b28c2a42264996a9a82d457a6a09b4ec1524689b4a490ac641a360ae8b54949094e1412be15724c518a2ae208d63d554ec52d2f024d815fd374940a71721bc93146b1a521269093e8598e18e04995ea38a1a1e9a857822caf162b085a4878de56a524842b41f44855324c22c850ad0b50ec4e95e31c58946094a9213a3b95a5585682ac292429465a82d4850ea638b14940814ccb684dac64f85fcab14656a5211690a16055a4a12642c42c8311e94812a574611dd212d4242136b190643cb91626985489296a2e421e2ba52c84a661614d4a0a4a5a8b95942d45c893849c46d412d463a4a4e56521416252caeace0b557415255a96c5827cab09296a2c56109a96a6aa660a343c5052546d3b44ccf
private lemma k5_5_14 : ClosedState 0 238 (0x801058014000000000000000000000000000, 0xca40e8000000000000000000000000000) := k 9 13 0x25266825a1f8358d25489b95e5f8b58664b8a724198e24224603f54d3d3342844ec83035ad64f98e132272668a92fc242272b598e6ba262ae0a94e5230890af09619c6b14e0ae1232644a8d625e5399a246334bf2dc6ba560d50214413345fa525b8d71291aa19a5f85088331d23020d53272668d50a903e9165b84195663845ccd12e12322e668974e44dd2124a5f85acab17e6ba264981021e4204054610fc226a69264a80e63c88116ca533445c2aa928555254dc2a457a724b52305453927a16904e8ba8694a565f84e56b2a626e18d286565250468eaaaa729198e0ab31cd72cc19a5b85956f052d3958cd50a597e3552945c50c274a594320c50c24c46a921569e99a0ee14b60427a548c6499ae10f5249e9a2a986a93d4bc2ea4bc7506847b20449a9206924c4f49d06848111aa4aa6b782acad038a7a4e4a50812525a99a04ea9a5558504f90215f3449113aa484188f4a40935cd75484d516f0b514ab4955068abe43ddb15f09d14d4e4525690935cdc519415157d2f0528f627d432e65398e9d805fadad98e6968684b89554b494a860c74953b1510c71aa41823cd104b3545f95e2da0ab6355557d3948c1aa9084ec93a42a184781ed5f0bf62cab0499ae3355313b2d2554c74f43544ec5bb161aa2e65f58b0ac31c0bf52d7d48c31d3b20d3944cbb
private lemma k5_5_15 : ClosedState 0 238 (0x21058014000000000000000000000000000, 0x800ca40e8000000000000000000000000000) := k 9 17 0x2ac63815558c9b97e4fd7324c2fc17e3b8a15d420cce932ab847a769182fc509265f43226757d0ab13a41aca29e5442baaa958152b98fa1222acd315512b16535433c9d2145096e126284b34cc0ab2dc0cf584832ec5090a9382ee5b86aa2e0ee1aa344b71aea983b8ad4ed2b024d5761458455c14a638ad4ed8557402dd8b5cc933556d0ad0478aa15a3ab1a5455548c33c00d23e8cf27485142b2ac2156aa96e2b533019a208689463165daca42a4e9c80ad5544905597e4fc176328a5594ab9263365093b4ac0cf24cab96606692ab08689425ba6649d3d0ba82fca91422b9762cc5a83d89d93d34c27e4997e1766bac20b516667851ca115a00f0676ccad9425d82ec599520ea5a99e054aca5d9aeb0902276166548b505b94208552cb534c2165d9ae0a314a4997e5584e49faae1769d819931e498cf51c51caca469c826d474fc34d3b5cc4ec174931990ab34c655572844fcb5554132285395f4c74940559522d4bf05a93a2a45298e3b82462ad0b116638bf12b05f11e5b820c6f05d8564798e24a1375e4a516a254bf0479762fcd75cc930b494108309d23cd51a65d814654a8e14a48c0a95d59127aa09832ecc74ed21
private lemma k5_5_16 : ClosedState 0 238 (0x4001058014000000400000000000000000000, 0x820ca40e8000000000000000000000000000) := k 8 12 0x28e358834ac4783c8959335941e5592d448c04f4ad2902aa524dc730978ce55942598418388b62e64ec730a5a5615d0e650a5e48d2915612e0d603716a3b94208753c834ac16450c579120ee408409425384bcb9a8a25e949666d9761362b60b6a19b634c50c4bc4b4afa865d82e6a1936a3a162864ec16729c564b31dc32a72136a3a462720b350c9d9a628e85a6e6382ad290612ae0a2aea20d7325a498515292bd230594a31062d816631d4311eb98a5a5a49a162160c631c9334cbf
private lemma k5_5_17 : ClosedState 0 238 (0x4001058014000000000000000000000000000, 0x820ca40e8000000400000000000000000000) := k 9 17 0x42812e1c85590a1dca71664084848f012c594ac2969584fa8eb0a5212b2149b8259614a46915909f23c55922264d304b5492965981dc3a881564b0a6e67803915d592440f22644d23c2c23ca525f840823c53a1625a919766384bc14728642aca8582148105d04390623c6901eac24089e95d2252912b2acdb2ec055922ac92f2cc3165584d8b34cc939b61762cd0b33c1b69782c294a720a757c9790613b20446976918ca85d8d71dc0ce5bc8f13727c9342cc705589b9392bc96a4609f13434a165f95212925e05d03a8aa2154900b83d1d5652044aca792610a55a1604295224c811430a3ac22c29ea56286918aea5e9483062a8ba1024ec2688921545020855214ab36cbb0358834ac4784f8a593b28e858175450aeae694a5e3024ed232ec157252398ea5981d56125207526e9694b23cb534c14e2ad3b0ae894a862c69d9b6978b28b1b5e15f50c27c5da760821f52f29c1d44dc3b93d35c2a45388f27d5703a94e2ac2ac0f2538ab5744f0ab1ccd342c2b64e49f94e26c0731e4a709eda80f2aea72d084fd5d13927e51d6128a9489b8250171d48908d1352331ca10350ca13d2ec8102fc4d829c6f524bb1662bd6f23c28c53834c678ae5985f95e9b80ea3c94e12f6ec23c63a1602eac24081e98eb197629251c9196e0f60c71a6338ea599420a3899a92d2823d4905b13351c18e2ec4f48d616344cc1a636d470db4ed616d47510b02ec75584810bb31d652d4d112f14303b8d2a492d42c0b35852909304c8f62dcb31462ad230478ee11e08b2ec5aae6498478aaa6e96a165f802502eb59834dc5592f25259835cbb17e12f0a94dc772cd0b33c25e42cb3049c751a424e2462c8a11d56f09584d27ab09025d8b7344ad
private lemma k5_5_18 : ClosedState 0 238 (0x20001058014000020000000000000000000000, 0x4820ca40e8000000000000000000000000000) := k 8 13 0x2d42d41504e94542c54d275943a854d270a50b73445fa2e48c5b09b8ab2fc6982526d99a22e272515232fd570bf0cd2042ec5fa1605d902b2a4ea48ee0cd17616e3f842ccd1a227a9e09091761c4a54b26eb799f27c4a432894865156668244948ca5d97e4981dcb380f4750912d47b1466d855d2f09e8aa388a30388e60521563389929419c264732050b04a46713240a2e48cd309f0858f66d813d1d48119cd33440e614a9492334cb72843441223a82949d0db4a47115a5d824d29055d2915c0e22a48d1cd232fcaf
private lemma k5_5_19 : ClosedState 0 238 (0x20001058014000040000000000000000000000, 0x4820ca40e8000020000000000000000000000) := k 8 16 0x8b1a44a49399a5585bc9d043d652754901ad610a1ac2b28a18590f22a56d4a4cd36c21645d4903792f1a44893625a147554a1a9e4bc830b38ee2dc1063581069d92f1dc4a45590a408910812a4a70930b2a524081ec7716e4e9426d8428a490266851c9390b5a4b88b0853827d6545c939aa0ca27c4393aa49a25d82aa55a1645c16554c9790204083e956b290a2ed0b05bc4f14f594d545d490204a1584c289d9430998b621d61079645650930a19263485d942b6a520d50d52aa645b51d41028590f5952d0a7136909a60908b22b84c87d0a393f42c2d21f448a16a488ba82b2890941544d5024cd31463c8a94a4bf
private lemma k5_5_20 : ClosedState 0 238 (0x20001058014000080000000000000000000000, 0x4820ca40e8000060000000000000000000000) := k 8 12 0x25a1391e4af5ccd517e1451025082482248559c06b2148314e54814ec58d64e9aa2fa1542bca5334bb07d01f5651ac2248321408754c730ae07345c0da1ba52418252429025394209f554b680ac358835149e9024a82146b02c83f29545043c591aca29024c9a6035a1e4a485035a1e0d60aa215854a4a10674172bc224a104294206e5290604bc1d2044e90a5397610210a9499a153123204a1344db09506690ab282bd8b1ac1ac34cbb28455c284670528d3284bb15a9182b55548412d1f54149cab
private lemma k5_5_21 : ClosedState 0 238 (0x20001058014000000000000000000000000000, 0x4820ca40e80000e0000000000000000000000) := k 9 17 0x4aa72878b3a522ac5689b85284e4a51a2498e624215e9c9aa1264843343349f03292924ca545c1265386aa5a919a619a07f29448aca1a62a52d29285824c35caf4a40548d6b292928c66a1614103baa252d8b1ac0956d4890cd5455548cab2fc1ae408a48499b607724cd72740932e61093a48819c8109310e0ce6d8a493d3449d0498812de4e9223a811549057a721ae0d7284635257d081055842204db12d08149c2050f35c204d114121643c0d69492d09ca4e4a599129754db0a18a1524969a24e84b50b21e1066d95215648aca4289684194e1364f811477081122538890204558ee27c3714e509b606214eb28215675f4cd09e9262acbf2940ba9c8a1a922720daa8ecead22d2a4809cb38d608321c53a860b382a0bc7714e6baca2920291a41ec7111212842d2d6456d02bd671ac0de3b8909026bafa4e857845c91ada968268b09911041260a56321632812829275650a5ac250490afa548c88c8ae209209c90a4ec770832bd6703d50d65057acebe94a6a81ae9c94943c24229287aa640896861d8d1740691dc4d08588222485041112469526a8858142a094b48c85ade55aaa0120d530a3880d610912136056449aa0711128b9233442164a477094842449ae12868a7a4e8388614cea5243c490584c29aa2fc770bf2bd67053a760a710e6a8919b64280ae5f8db18c9350ca508313e02c882ce846a9e42842cdb29427c164db05d036db75a47713e2a80842885d0248518ca1514bb
private lemma k5_5_22 : ClosedState 0 238 (0x1058014000000000000000000000000000, 0x24820ca40e8000000000000000000000000000) := k 9 16 0x12124e678a282a4c70498a3863ad659ca3224bf4b44b45f84b4cf17e4f86384997e8784a9ae948968d749d0b14d09d8a2a166394e1320f40992de30a165f84296a96825424ca52fc29a584b6a8e2162a2428b099a8796a1421dcb34a430a528b5484d309c9572842c20a11fd552daa09212d41ec09b5ad3919c14e51d6d1b55547531c2cc2a4ab07b09c95a2457324c2aa3d86309c8b2244a31565797e91825a59aa616603a8c2114a513a0932944eb4e63850c9d97626659aa685824cd34dc0bb2842dab992d54c18ea1a766d896853d7b05586ea985da76508cd34c1b635cbb0a713b0a59ae31c9d2eca106b97607a548ca25a25e4ec770b2a9e12158d4324c07a34cbb18e5094a0699762cca10bf0d087a0bf19c6245966cbb295450bf2550b0598508bf18e529a69ba5205689b11a228992b65cccf0c72824b4909760548ee5982cccf19a5d829c5da862ccc709fa5a484bf42c0e648841850c85a524b4bf14e17629c9693b16ca503d12d25e5d807a1e4671323a88d0b0a722eca52cc29cb72844a4cd34d17014652a5a5f81dcbf19e16e9996619a1a2598b736c34429694a5a1651d455a9209d4b40a5a525bc9d122b28ea0c62cc4b483294db02de2d99a345434ecbb49d3d
private lemma k5_5_23 : ClosedState 0 238 (0x41002058014000000000000000000000000000, 0x1ca40e8000000000000000000000000000) := k 8 15 0x1ae4d8698d762c2ce56da52eaa385ad771a11a1604aca8eaa83024494a2d5410bf028cbf2e54706d8bf2ec5cade06f28e4fd5505faaa6154d5dc172a182ed6f5056d0b51769da5618f35c678929172ec27406f195752d25498e08b93a2a4bb04eae24a4b90bb31c16b2aebaaa6544aa85f8bb1849292605d9526a9251342fc45cbb16d7706393a08b8c6a995705f92e3b85d8b652ada9e85c8c708d97e31c025ace95aa21532da5d4a897617e95a862b254d3f654b5010a2a44e8a66b8d32e433cb50cf2cd3302fc6bae25654705f8cf2c54349531
private lemma k5_5_24 : ClosedState 0 238 (0x1002058014000000000000000000000000000, 0x40001ca40e8000000000000000000000000000) := k 9 15 0x2aca935c1066796a12525e4acd70979474acd50a1a4a679760d082997636d4325e9298e031cbb15214e5aaf2a086b88bada0bb62d4f4f44cc5d84a82cd7d2ac5c9a6047a8e9e93f31c06f2ec63a7a6aa2616a0ab2a46a8309a65c88986ba5e4f4bb4ac7702a45aa82bf8898d702d98ebf93e2621412d4bb12b131256504bb0104152e4976fc0b4aaa535ab2f65dafe5f848ca9aa225209b2d57d2a6a18136aa97e00ad13195312565aa8e0959ae5d8c75056f06b97617650c1a61dcbb10c5991e02c48f36c699762cc5f05a97f4c4a0830810d531665d85c92925d431432628d9132fd4f0a3afe0b325c2ec5c8de1296dc8d91ea780de53cb515c16aa194701c4bb50ca388212a36b422bac597ebb8a985a84a4ad05ca4a2992e5f8d345c24a6981852b13314327a538ab13a34cd72e427a4acdb12b1435bc2f8a191e6b89e9aa5d84e86b9765985984fa862465049fa2613f66d3d31d5724c2ba30895811e49a9e4ccd72e4226a78929a613d53cd72ec2ba4781dd5d4c49284fa7a63816d54d7506796a3555d17554453d4d44c35c33cd51470a1b6ea7852aba5d844ca1a2e63a7a16a29aa7a56b486a92908d68411ac78de0c757498a8e05cb16698cf0a792e27c494bb18e6b89885a9a631ca71dc56409295a2d4cf1aa5d8c75748557c0529562a57535c18e54809354d1327a4e82263b89335c6994aba97611333cb55053b
private lemma k5_5_25 : ClosedState 0 238 (0x100100002058014000000000000000000000000000, 0x1001ca40e8000000000000000000000000000) := k 7 14 0x236478971752d428aa794127416a274694a40af947694deb1210abea4a15f4944bc51d252143eaf202ac212143ea4a9486242157d49412517419e42afad29755e45742babe9890850fabcb4a9496a01f51b24ed296a042a4ad28be849ca71364287d2d44ab4268899829e59c752ec46c97a1e0bb1723b86949d7514f5149d1841a228a428518ee97850d3b12f0bb1e6ea9aa0ba92e5ca8a8d853cd1266958998d54a551
private lemma k5_5_26 : ClosedState 0 238 (0x140002058014000000000000000000000000000, 0x100001001ca40e8000000000000000000000000000) := k 8 16 0x4ccb51d41365fa8e1672cc1a228e54ca8ade47a860309264d97e5d85f95a0a093214524c419761fd530b7b26ad81a45bc932fc2825f96751c2d55b5c451c5156f03557151c9193b64c30e5ab12aa8246c9ace2aa0d16e4ca96ab7aa20a8b0ea3a9a95832a5a99e2fc28248c5dd535cc171654c396a2bea0a862fcbb0bf3cd1b01ec9b31c136a39592fc28ccf0638610fa6d824d37564545232beca86381858b12c4382fca90959673546b8bf2ed8729c26c50c959762a20c2b890a0b509d354bb18d215870256b7aa291862ca757d951590ac90aa8b626884dccf08b09335c699721a65aa66878a289d8b3a8e0a12c55f5c432a9b85dd4b48c0bf6bc4f1a6a389ba76aa8276b7863d894dcb1565250a28a28eeaf95b0bf97e29c5bd370a314727ab98cca46137655531dc4944d0539762d485564332ac94753527
private lemma k5_5_27 : ClosedState 0 238 (0x100002058014000000000000000000000000000, 0x100041001ca40e8000000000000000000000000000) := k 9 17 0xae8551430ea928d50a291a0be2942ed232144947d09424a5d8b51741d1584bc8aa1b53d03988114a5d85d96a0da23414a5d8b51724284a18e0d12ec638ea14e282294bb1669488214a13aa185da9ed6b321256b41ae5d8c708da821ae5d8ea03d2ac09f214251357916d28a4e869962cc8321aa24a354c705718e1b69297618e204b52a41292565984296a69812f34c6daba538a90670ae5998e3c85ed4b2661795143453351c2f6a5a820ae91e378574b197e31e5ed6f0beaba58d4f05f8d73a50f52c0b5534a99415745741f54d52c185514dc0d32d459aba1aeb1a6628a14f51499b32a1a522e219463c5345f42fce95740ee5fac6a78bea864cd29066d4f296b7859a6ea0828aa79772ed5346c1a2a39452660bea66a6a1e9585bc11eae86e3089b8a98550da1e44311666850c8d97e23cbb050cbf43c2fc50d0f18cc748c26413ea59512ec11eae84dd7f0b7b5e47a966385bd530a0b569b814dbb0b513714c6bc8f5fc79a96544bf44c930399a21a224ad589592924a3b8878558aa2948f0958a56ac9f2d410a518ab08112524c5591e09fb264294e11320c972e42364ad4f04189b1dc4796a25653829850a260afaba898ee21e4942369290f53c8f12529cd1040aa225644c7709b27c5399a11308f1855d10f2560ee89aa211ea59a65d85386755d4dc57543023cbb13727d5d2a22aa9fa260bb0a70a76d475575251434a416a4994346cc704990a0b8a6630889aa24b8a7892a9643ca9085274494948505131674a55d12b43c1025282954f2e5512ec13d296d294a0bb1422a55d494494ae96f44c8798e6b80f634a9608a15a46aba5eca985c802eae91e28d1325246d8f0c399b2eeae97b13309baba4cd1325246d8f1bc2aa4287714105d862518aa90a1dd130754955933d3b
private lemma k5_5_28 : ClosedState 0 238 (0x44002058014000000000000000000000000000, 0x101001ca40e8000000000000000000000000000) := k 9 16 0x50c34469b1658846c49aee0c71bc0c6dd99f24c0deb790e04c8ca15a3aaea0bf2e46384ac0a8e01bd6f26431659d6f27d474ed651431472b6c585c89f1269da7a02388a0f21422a82fc711145d2c5450bfa8e18e2fc53ab60b7acaaa84491e16518b5cc8f04daca5bd5563d370cc94a2b4d706bb161aea38a38258c5aaa2ce19ec4a7655d8f19d0b7acaaa9576653705c48bb0e322abb169e862429c5f9125285d85f8ba1b4b1514770aa8c5a7a6b85fd472fc2aeb28d0912155316b787997f5ccb5b1e9b9261762a451ca581e4678bf2d463a6eb284dca94f44d02edc9224055c93896c79994dc4d96a09bb321c9722ed6521559033d6559c6b8276a197601a5671ae4db0249cbf1272cc8f1752de0e5afea385fabe0771323a8655c92256f0ad96551d996042a4b282a48bacaccab2638b28344bf14b2ec17ea398ec093b46c1dc478a15154104d856ca346d8105b1852b617e46c8f174b50488ad2fc6382b45510a17e31c490d697230b924481a22e97217e12450a8a31d3d06249149c11418e2b4491d58163549
private lemma k5_5_29 : ClosedState 0 238 (0x40002058014000000000000000000000000000, 0x105001ca40e8000000000000000000000000000) := k 9 17 0x25e2861342daee14aa28b98538d15dcb6ae2053952c59455642eca995950429c5b456452aee18ec584c852d4504d142189a6345670c756cb304bada5141665cc9701bafe5daa64fc292bba965fa2e0bb6d41870b65d94a2e438ab59175a4a4a8a0a495b71428a5d8bf29d6962d2705daae1431ae5da8a2d219b09a2ed4527eaf957292b58ab891852aee2861852caa59aea285954b27e93ad64580c7295732cc2ceb58a4afe5fa2e16929655d65505290d530251451c2fcf35441452fcf35a44cc594ad850cbf9a229d85167674b6b0213b3456f0a2ad616b2e5330ab951654b50135670735acb10b596a31d6555416a0e6538ee16d6d56404162d6b16b2da4c80ba2aaaa68ad228e1a122416ac793ab58a68b54cd4943c1725384eca76745149d8a2b0a0cf2cc35cb94f569292938638b90a6842a92c09275ac2a655d0f1e615129a8785f9e6c2826c6ab02a496a4cd294dc43c172a39435942e44ccab55428e5bc5359159436cb29a155454d3d5dc05f93222d6b0d345d8527aa2813d34cb9162c9813aa394560461051d8f2fe5f8b994343cbb5b42ae8b8ab8d11aa5d8d74ec27eb294d05c97e17e6ab0e05158f2feb294d61ca705c97e29c2e47f0b50a30fe22cbf1769381b4bb045976538b7932a280d7264b96142a6a6b22c0ad609913a3289d84e8b9644b684eb3a5a8184409766a9a20de27a2ccd100de3b89f55d3b05d8e63cd4527a698a385da8a5fa2eb48aa860571372a38398428e29aa5557705d8b52158109d172172274a70bf265455ac05a13a3a9a61725f85f9aa8b85c8b54cd490295812fc534598604b69722fd6b085344d30438c21b60854cc3448734c0c5896309725fb024ecb514729216a29c5b0b506d344930730408893445f8d72e455b0203d89f3446bb0e9d85c82956b22d452ed510bf15b2a604eab654d93286b69495bc675455052b
private lemma k5_5_30 : ClosedState 0 238 (0x4002058014000000000000010000000000000, 0x141001ca40e8000000000000000000000000000) := k 8 16 0x4291b04fa5214e559a612e2accf05f13e13c22c3e8934cc9384988b0930931169992729c24c22d3324e4b8429565485585688113311e20c8b1364b8b533c26414ec090a0fa4b86ba960a712c284831aeab829c4c9e611295a8a6997211e11e20c8502e6a798155c23d4b4a414f50c8f46cad0190252a4a10b181ba9eab94b2365a84281747710aab8585474ec5f44acaa86dabeab86d84d88aa59272b4252a184a4558a60aa45b0606ace94213b25ebd96714305d05d0e412aaa17b2ce4788752cafaae11a939726b8ab91b0a181bca713eab9272e413b50c8f46d4928214f23c5c8a1584d10870332ac4886641908f08f55ca292250844d572965a9a60c623c14c2e6a493b26c26c8350c09158ca91432b4d708544ccf2ec2d45c812914cb509734d8f1775ed4b0ad5740c25c84dc949412aaa584a537574b50bb12e56ae602484c8c24b8469765c824e3b97656850493a3612612627c7d4a4b5524bf
private lemma k5_5_31 : ClosedState 0 238 (0x4002058014000000000040000000000000000, 0x141001ca40e8000000000000010000000000000) := k 9 18 0xa616c3f0db13eae94528424c2249f29424c4d8498298529120a626e4db2609789eb19476155d0db55c9f0a714152cab9ae54854855ca912f294d72ac012a2ea191305388f20420c7136c02d8eab0949204489ae2366895a1560a08824688166423440802a0655f2041640c82c86a4780ecdb0172049f604011430408de2085f07509391b504ae91a20573147282b280ba2a8de18e35c8104084e0f49f06d8be3db0214152caeb6218814cd31a2489421572765051314e1432825382991e6d84799e0418938deb287213b282558a192f31c4d35ca90ae94e20c44cc703198e0de559ae0a194f13eb28a117cdb294bb029cb2a92308890a70a720c53d2b01f9472ec07253906ab8538264492240a72562c8896052951429e4791352cd302524088d26c5597608ba8644cbb1525699e0930840964b9320999bd564aa9525240bb664190bb15654aca1c82949314e14a5d81dd49032acabc92e309ae2c214734c45aae072a285386b8a914e33e2924a48128ece86555c55d4b08f46cbb31cb912f04394eab94b23609f594a091b01754904a5c91b2ecd11490a787e26ea3b0226e20c5bd1352c44c13e5388f04cb562e57328e1faae09490e1f48f156ae9a609f29c27d730a18bb56494902226a389b9130751763081d5372260754dc89bae3b827c97a862b29b9295fd5d09b226a584ed4746cc7024499aaa3b82ec51a862ca5553723c266266ac9415951333cb5
private lemma k5_5_32 : ClosedState 0 238 (0x4002058014000000002000000000000000000, 0x141001ca40e8000000000040010000000000000) := k 9 15 0x5323d4f07507b27c296a093b44c0a64781badea198e11e15d2965a8b94dc959a625212914c25a9615517450c1fd4b236c0972296574574b5030a965caca5f8308ba83284095a1753329654817c4f96605154353c6f35cbb0508ee25612e6b8a72e41574ac772ecd30252ce8eeae82a4599ae3f85193e638282ba8a0932a58295412528d89b94307509b9296847d02ba9e5989b9d2a58a59412868d85c84c94aa2ae65fb0e1590c22457d0b11741e82367996636c23cbb1a60a70c4594da96a264c71d41662b85d8a346c1d4174a11326384697212852c3096a13e12250c959665d8479a6329a211b2d43ccb31651a25c85182ba3b88f4dc9596a0ee589a616605d2c48f01722991e21d432564f4d11a615212906f29ec0aae5157d06152cd72ec0eeab8184775742ae5554325213751c25230b42c089e94344c514152ea9aeb7851c6705cbaa6bb1e47844d572ee05ca966b9375fc7f04787b52c11e1ed811520b9152c786badea59450c43c93e63852d3d15d2361c82454327aba83c8488ae0bca864f4bb16aba86d5ccbf0d40975cc2ec4ba864acbf09597e6985c85da8a46d470d30a183454360489afe4785c93eab82d4610bf12e34d4b15705352c2c4611225d80da6d9765485c85a8c205fa525aa960b305082e94ac08aa2b55701b9b68d9760d72eca96bc095a5246cdb2ec0c6a588d9762364b97e1721725d9a2e58b29490a91576041a694959575730525654a49d95952d8553c83
private lemma k5_5_33 : ClosedState 0 238 (0x4002058014000000100000000000000000000, 0x141001ca40e8000000002040010000000000000) := k 8 18 0x5a9b60245814dc2ae52d370978ba295452263986b9232acb318104f89e4796a6982c6aba5246c1540ca8a2520c606dabaa597d4a4a49022863d8ab1570195141061ec810a52ad632263785584887a2a4a700c4811562a84081546f57ca522cd70558a62d41635cc7307b23c55aae11224404e4688b8ba298a7514112a283983d91e18aba69849c8bb0e04fa86b791e14323d1b344bb1370b51560087900087a09f5c4948f211a5494e0c0af2a1b320a758c898898320672cc0a71d43e8ce1743d01fc750ce3b96ac08574a716a3c83982cc3519c2e952ab8b982985da521d57f0a506b96602514ca9176bf83e1524685dd7f2be9ea961660670ba1e94e0325da8a16a2ed1b31c1292924088f1165d859800120581154369760324b834ab0a520ba129526b80a4550321320e652c998c63cc3134cb9
private lemma k5_5_34 : ClosedState 0 238 (0x4002058014000000000000000000000000000, 0x141001ca40e8000000102040010000000000000) := k 9 15 0x22cb91372b253cb333c08f53c156bfa6e6796a04f2944f8b191335c564a092f3441069791b33cbb059cb32265d8979ae6381ccb11372d42264cc9b96a2665884c972b984fa8e6988988b094aba14e999a6152099514ab9a60c206525d5f35cb915706f58c2044f9a2091564d308995f2ae5155933cbb01289e84dc81564b094a11e22cb5132ae835ca55148d98e04197234416a5393756422637a8e698458a29552beb892915d09b514abab2679629d82488d9221320ea0c74a4810753458109588305da522a87d2040536f457d5d5947504110e4c8c209b46c912d4112c296504511a0e444ae65f407a16a1145d0ca4084189384ec5d694a2abe4c89382eb4a3e8c205145d57c08a2d45d0ca4086b8fad0816a678c720457c7d4a40a71845d0991f489604b90448592ec5a84ec959761124b868946c0833c68a364895aa48154891021d2236d0ae6266aa84bd5d0c746c9996a1476044195a14156ca79a208f33c08f184b5172698538671ae638a792b0ad35cbb55c2aaae93308f26e6788988b08b25c28a55d8134c14b22c5592e6b97209f294294569ae08d564d10898d7564cf2ec33c1124f8d72e40b527c47ade0d7574ac8baa829794a14327c9931c0ee27cd312902ec8f5cc22ec0aaa4dd5933cb14ec5b
private lemma k5_5_35 : ClosedState 0 238 (0x4000002058014000000000000000000000000000, 0x145001ca40e8000000000000000000000000000) := k 9 14 0x5d8c75a4948228548ba12b2ec63ad24a5a10450bb18eb4929063a8a2558f1bc49d47099a4e0d525ccf1472fc06b8e6b986a9e6938274614a424e6ba565d8c75244cc694d0ae60e6b4835cbb17e22e63b1e24e1c52eab994b3558d04b84589391325cd71a65c835c2954f4a49385445a5574bd2b2ec12f35d2922663a762d82ed2f1412ba18b53ca2a2e0f30deb6a6e4fd2922613e0db334b3034d931ccb902a2aa94e979769582ed2f0b90b92be1aab99632ec146a397e93893828a9793a2b4bb4ac10215f5149d1852952422635c22e4b9a65c859c0cd2954f574a2a5211629d2706ba5e9597631d3b1dc45c53c53c9da6e29e8b817ea791629e8ba961532d2166a5a9e2968ba8a26e14b26e3089b94b5744ed7b66d570a7a2e13eb49374fd290b30a094a2541729b94763c32aab9515fc9f0528b999aa297e15a2fd3f4ac1d451cbb0a299a2ecbf48c9304e9b614b0f444caa92b1cc4a495ae60591e43884a4811b63aaca524d30d712904f8ce2462461e8ea3c8123574751e47329c2266b9562a4c716905c48d5a54509100a5893229492b594750d70ce34a3a82056903383135c6f1544894a5d818e1491a27606f175695142d25e48b07a1526b9aa0d71040d55a46f154a52e4a1
private lemma k5_5_36 : ClosedState 0 238 (0x2058014000000000000000000000000000, 0x4145001ca40e8000000000000000000000000000) := k 9 17 0x24c28a54c8b1664e807a529420be499760d2145224a50692d4cd1410611630892ec0a56dcd725c5a8ca15d732fc04b2764d90a67808aa297613a14f29c6b97212629cb5166698116a293a13653c6b9722cccf0ad05946124c0c21a4931f4b52fd4906707514e5f8c08408ab2d4cf14104f077334b503b99a5380a6b290a2842ca67816d512fd8b02497e66d9f6049393e07710e1264d96a0cd2d46384997e5385882155d2ae0ee4385cc9326cb51510c296aa494e07734c67a66c0824cbf53c5742ba24c770c7aba16ab294e698cf4ed0f02ba3eb1649830a12e6a94e5c829e2986529cb534c2d6348a4862d490975cd6d0e196a34d4f24cbf3cc1f42844e94e2a42cac0850ca51aa53818c9353cb9004314d65194b91811a62e4a12cc07d25c699265f9ae9b8a48172a88538bb67d5753c2665049305854327ecaaaeb182c22a861654524b560429e9d81856f5241025d8b31850cd204276c88f25a89d97326e13b34c6b8b2634b905c90256aa216a2e407b4dccd2cd330cd17613e2e42e45a9a62765d9020bb43c9bb12ab816329e428532d24dcb917e698db4fd6509ba9e2dea482c47903f00fc931429b80fc9350d9534ab485bd370b92b565292ab834ca51492763b82fc5d0ce0b15cc3f14121e5bc6b0892b4935440cd2d4589a62925fa7eb682cd8906b0a9aee5bd7303f55c930529a62cc5d94214e9d8334b307714e0c21b422445ae6148a086bb3e08927450b121f85a49194a189294508b2409762e65fb3a17e2a617230b4a07233e108b30612e450afa055c4e916d7ad6b9a920538de13a284d71aa5d8388a32fc10a5c8bf09f13b294588a12ec29ca31658551427e19a35c2ecdb0c89492056b55c7705c8d610f6443345f8d65a8d505f85d9ae87ae632213f0fd6d55c204266d28c2a49260a49a65a8a09432ec855352b
private lemma k5_5_37 : ClosedState 0 238 (0x10008058014000000000000000000000000000, 0x3ca40e8000000000000000000000000000) := k 9 18 0xb987535c2dc2fd5305c9ae9d9a6016a2b9264d98e06d24c4697e8d85d83cd450498b751573276029a3787d575733cc33463a364ec8f009d1bcb916e699e653a9e2961472ec51a460519261a55d14e798d32fc2bc53c53d3b2ec4fc9a93334cd74c4145086b1a2e1261652145796e6685f81731ac5f96e6aa365182482a6a294b45c4face0d620c48c5b53b29d310438498528c2204850aa5a9173340c624d53057ace8b97e08b015709c23aee2982b5ad5324c979ae5d83381260563b92a29253820477126c08c20933a426c5d3340a72056529a4296a1420a11dc538d70ac1dc4182847714e35c2b0891231bc2b82eab85385396b22e4f8a608d29c21d6d29a9797616a24c52829249ad605d292c0aae14e97a8a0a2a668bafa126a697229a48c1636554529e524a1050a2e142a990622e106262a490a1d2498a29532846b2dc2e40aeab8ee16e16a748d724cbf34c07d63ccd8568d615a3b99a05b8fa6681dd6b2ed4f02a24aade308126b18d64284a86b16113553d310af59ccd0a5906284bb2d4db4ac2a64cc25c7d0692b4b506f09b2c41bcaf024c9f15e3b81949326cb53340de5489d89d8ee5a98e1720930a136c7711e000581284988ee12647a760931b6146a98ee1ac5fa562a60ee26d6104db02b5a665a804ea489f4eca734c0810ee5397209526cb506912609360424d630b59261dd5d0a953c7d04f9365397e15a1a65a9b679a6e13511b24cb504985251b1ecb514e5f8638bf024d1b246638959aeb58594438da2dc14a7993b3341ecd71163782d653c9d9aa798a8a4653831c5f19a1495acca84984b56d354638bf6cc690850a518420caf9aa29e638bf61cb52ed1f
private lemma k5_5_38 : ClosedState 0 238 (0x40808058014000000000000000000000000000, 0x10003ca40e8000000000000000000000000000) := k 7 13 0x72358e64b839839ad60e6548b509914e5797e0c71a2a9817e5aaa6498274448262ac9352a41315649a8de4e94e29a4d4b535429257ca7b0213135559135292a99a27981ae2d49354d2b08b16a14e6a85453516f4e4a19a20d121cc748cbb
private lemma k5_5_39 : ClosedState 0 238 (0x40008058014000000000000000000000000000, 0x10803ca40e8000000000000000000000000000) := k 9 15 0xbf1d55334c51426cc70b52fd1b0c719e23651822c2a24989f31c67a7648cbb03a9850755556b0b55443025156b524162b5a7269a8608d9b60d52ec5f9e6a7833c9b1ae9994315b1ae055d4d6cd4f286bd8698db4fc0f65d89b1aec7a760ad97636d4f03d94e35ca7a764cd59010e5d9a2145344d308f31d5b05a8bb18e10a2765a9a2ad9360c71a25d8689a6a18654d12fd23068ada14f2ed750c71a20bb0bb34dab0d32e54f23c34668823dab172a7866d7550c9b03ccd353cbf51d310bf054cd117e5b83982d89f90e688578932fd2328c10448caf0a90812744c4b520c4ec13e408a5544b901859d2da529120f60a348c870a12dc1425b84e90e27645c9f1ac0af21d2318f4ec48d1729c2a291891a7645c9b34414a0568e2458b524d5307b08a2e24c47148cbf04e94a04e58d2a2b5aa6499ae5d82ca4cc6b5dc0fa1322746b5dd4d09d14f2aa312b894951429e554d54e45153345c0e64c49caaa1724d409b1bd8f5ad510a71712a24caae918b28a497606b21c5183197e918164a514608b5c4a89492e40dc07ec695122cbb0c0ae22daa896a498292438bbbae151605915fc5a4b684cdb96448304c92628c1cdbb3225f96ea980932741c4b11dc0a120445ad24f8d72ec28a378918930ae3b8d72e4126418988ee27cb54ecd302649d09b344b50418d626a0d6a99a25b8274699260691dc16ea9906077274a12d421c27c21d772ce359a25d9b6958a186893333c5f8264c728c34426654c9d92604b26ccf2e433ca98a8a565f84ec9580f621c77126a8b023089580cf56c61093135512b2c0993214b50a78b593e9d94e6984cc770a30971dc0fa25c7711e229a208f114073266688ee07b4cc9b33caf04995a0a32663b9a21512b24289d92b5bcd32d42d64c8a795206990a3b96a639b60aa0aa69808f136c0aa20911a242ab26996a02947d1940eec58d6b58c784da8ead825c7746cbf3cd37
private lemma k5_5_40 : ClosedState 0 238 (0x100008058014000000000000000000000000000, 0x50003ca40e8000000000000000000000000000) := k 9 18 0x3cd5705f9e69b94315f0a30254a58969b95b2ee4d99e19a2fcf314505a8b11dd3736d4d1730f61265d82ec6daea4786785cc7736d3705454d3060379065d8b51ecc719ea1a7606f2ec1a20578eec79aa5d9e62da236236c795e2f25754916f0db5753b26c26c15e2a4a331c2845781326688d89d344b115e2d47704c8519a2588c723cdb0db14d1495b4aea7669a6e2a207b5241365a84daba3453b34c3345c869826c9f344bb3cd430bb0db264d74bc5546d85d826c5faee5ba9a1632dc588669761a609b34c66b0e5a84d8aa9570af654d89761066d85086934cd14bc0d127cb503558724cb909ab620688f6106499aac3835c57926a797613a6da769586380995156328e0c97e4ac0812ec4acb734426c28ca731c31cd52844e429c0f65fab64ad51026c5fafa02f28d8356cafa8a51c1aaaa836c2fd992baad92b51414e2b65faba2aa9caa251d732bc15e5f81725794e50c15128aad96729c2154334429ccd0730f624cbf2ec2a2096104d990e58ca71630ee5f9a636d570b511e18729cbb0a8b0e574c705c431647aee4d8cd94eae8574aa97618e4db1ead8668539a6176176539a295a769185b5471371330bba961722dd3333c79a9a16a4cd4704ca8e919260f316eae9750bf0b096e2fd4b2721a63455148c2be5b8f35343542dacc85caf25a82ecd52ea68a8eab8564bb0cf1149b8184b915a2c41a631da517553433c69a6e5a831cbb0c71aa34cb90b916a5191617216a6785498e3eaba0b91dc678c708d0d516c15963cb8aea4d49d2ecd109f0a6a36678d74cd3b44c2fc2d4bb96e4ec3346882d5130d11aabb96e1a21ec46ca79269d84ac668c761c4ec2fd952f25a868d5504088b57d35345232ec1721515cca709cab22365553b0a14d4d1175334bb1672c609329c68ab214ea682bcd548cbf3cd1f
private lemma k5_5_41 : ClosedState 0 238 (0x1000008058014000000000000000000000000000, 0x150003ca40e8000000000000000000000000000) := k 8 16 0x4bc0b114e6985397691a860b72743542fc8b1732ae15b55c2ed3b22c674995744ec354a13452344c276c285d85fb6a0912ec5bae6b2834c284bb5942ec2e6698db0fc2fc552c40af15a498bb16e4585f82c42f88e2fda3050aca1614d459d65675b13442dc17ed283b90e5da2e16e2c53354c730d302848b21422ce91170b38dea2843a6a6881263da764bcd705bc6b344db2ec02f0fa2846b14529e539a65b93a1a62bc09aaca8994610a2e6509a65b8be96d06b8ee20c9d017ec5b0a3094a035a7653ca7106549766aa560a28579a26d8f34bc0af1626d99a2265fa569b85acb727612b07327c49a7613b0c761ca70c2afa554d148c2dc68a265d80fe23ca915ead8b389d04e94e152245852aa6a97609d23cb73cd1f
private lemma k5_5_42 : ClosedState 0 238 (0x8058014000000000000000000000000000, 0x1150003ca40e8000000000000000000000000000) := k 9 16 0xa18a99b61362d4f30a48ee2f2146a39260f606551c9303e9522fca331c1522f24c8d126ccf0c7018e498a32d4588688992bd631e63b9b68d8518b507333434ab284cc4cc811acb717e698061245451852756f04edbd5bca2aca5d8335651632caa28ab9a16051b0498bb0a997640aae46c1a646d6b09baca1425256b2ee6d92305d8b55ac1492ec66ad63ba76b782fd2305fade46cbb0a29066db060cd36c69a66b0834c5f8b5869aae16aa49763b86985f8b55bc2c651aaa35c930bf16e0d11cc6a97657aa207b25e5d8408359a616e0734ec5b9764585f85b8cd644995ac2b4588b708105b2745883d943284bb03482b942b795134c2dd1b345694ac5848d8bca6605b9a61d45512b236b282dc3a819344b10c701a89a1a258a461aa27d335e40b734463a36b4b020a62f246cc71ae0cd2dc6b851ca8ac20348a2bc96150d1b0b0aa695aca4985d85498e2861621ac1f53728667860c9331d1b0b505a8ee5d8d74ac2aa34cb516299a768982a57919a1512d4194b731c0b7af28daa648cbf1ae18e0532d40f4d154c286688dd9262869d810eaf9535e433a1eab29186a9494ad6f177071068a863d8934ec89ad215948d570595132d40638f640a929d8358692dd1b2ec524358459a21122a253850850b160c890227c5baea0a84484884e94e0664b90213b2749f16eaf88d953524d10489a22d4cd2ec09e0ae478f60752d4539762a25340f62dd79292a995746cbf3cd1f
private lemma k5_5_43 : ClosedState 0 238 (0x400820058014000000000000000000000000000, 0xbca40e8000000000000000000000000000) := k 8 12 0x4944ecb511b1a248c4196e08dac6a99232fc6b84183a4ad3342764189f31c2645484c99a5f85acc735cab0494770ab1341062f255932344cd08d90606146c7b2d429a8d92e5f8a98ab00ed1b2fc652dcf3046c29a8d93725c08157c7f274f334424c46c6511e2364b8262559231dca92fc236b19390d392229e938a8a364e4f316e66846cc1aa62a29198e5986a8cd0bf22c484262ba854d79484830664815448d99a23612227cd52fc5a46649da42544c72d4242af89e89f11b3cc9197e31d25169079ad2c585a5750541428d89391b2455f344bb
private lemma k5_5_44 : ClosedState 0 238 (0x400020058014000000000000000000000000000, 0x80bca40e8000000000000000000000000000) := k 9 16 0x7f13e13e5d85d8518bb1545a96e11e2969189ca5613e2ad3334c2de4785e55d2729291b31c2ec639ae15609a28e4e96e12324e4e96a6a82b8bb16e05995699855a4a6980320d24ea6649c8d96e6a85d9ae11e04faee5b80c81f4a921c17d4e49fafe4fa8e9298eb284e84f97614f0f4b70b791e0a0a964e44f49428e47a366383391b0a324646cb73546b81666885697e35d5129601425d8b731d7d51c9589c81fccf179282a398e0b70a915a67aee55a962f2282585754fc272beaba9282fcf30ad33c3423566658714c33c3f86e19a2a25858b072d415e57514435a8e09297f16e6391e28e50ccf5dc09bad64c9915a4b0ade8d816a5087d083296a396b354204cd0418ad16113420d792d4494bb86327e5b82ad4129653cb333c6ba66b2926098a6e30aa5926262aa816c8f0908ea2749f04d8ee0821563b99e1d5552566986783789c932498a30a914a1521469c81f9aeae84f8d75acab1230344b287a1a49351cb531c2ea9891b13d0179514c45d4b7a422a28d8ee26250abe1a549495aaa1672c28d92b5a416f1bc7711e9197616924c4cd551312366685448111b06f1dc236c791e668138b49551dc23c5b33c2be929ae5d95a13e1121c446c7712316ccd04dc5b27c4e4b08668bb2ac16a4fa6e3b9a609f51c23c14c9f5542be5d8d32720d3585551dccf2c53b
private lemma k5_5_45 : ClosedState 0 238 (0x1020058014000000000000000000000000000, 0x40000bca40e8000000000000000000000000000) := k 9 16 0x1760655e4d507d1062ecc7055899952274b909588ba7a29e4185591e35cbb3542ac4e8b506a8ab2745897614d22c4789d2e4d309f05311e5581f4a52cc4ac9c824a4695a0ca548920368e29c9312c4a697613e2565d96a13e6997e027452a465d8de0458892ec41a465acab31c7714714753c53c7713e13e11ebb899a7e0a913619a9e5b81aca793f1bc16f51ca797646c8f05549e9312de4fd7f51c9b93e6381b41e95a2c40b23094a0c21251841047d294568b928c2563082c9312565d96a07322c4dd1b25c1994c4a51726397e05297e2ed4114151c2e4f335c2741064e4776040612d45d9060b512a3291e5b80bb51c79952274b935c13c2ba8d8b7a563085c845d2516a58858a9a5d97e09d16a5557509896ac5829e4ea3614749491a864e49bb0217362c20cab08346c7d31d5724c4ac11e24c51b526784dc930ad2ac57c07d2ac7995228d5d18b494d706baba53435c7715d16cd32e417c0b557415d1763c15241a9e4785cc8f16f26c9f0a39aa1bc67445d9b2d41ac2ad1b05aaba4c46915d2155f0932b2a099e09e9aa30857d5d22c2aca0a4a6b85581364e8b91dc349aa699761412745a408b1c41c4348eabaa8209e8eaba96d45c224a52ec33c24a3086f24c574a690a1a4a915929a062d692a218b0a30aae828c8b5d4a524a5c824a3287724c27c9b17324611e26d9b2ecb531c0b5172c58ee26e2be4dc7733cb14ec5cc20cab1731552a40acb50b509d45c831172e4bb11704dc731ec8d9262cc054d432953d2728b84951753cbb0a994d544a193708b4fcb511714f2b254c8b8ee1174945a89a5497e1062dc45c9f02a8b52e42d420d172a40ea9c8a7a7a4eca994a1cb02c9d24c4c44e49ea2e2dcb316b2a65598e2b24ec5652535d1f
private lemma k5_5_46 : ClosedState 0 238 (0x100820058014000000000000000000000000000, 0x40100bca40e8000000000000000000000000000) := k 7 11 0x5d8bf63c6f2ac2ec2ed772dc35427c6ab6209d10a5d897654f303442d4d555cbb0bf2ac11e6a8bf0bf57cb705d89d344f35640ad2dc20cc71592be5f4bb52c31c1725a8d15ec5b4aab32a882b263a4a9ca4615524c2ea534d124a5d8d74ec6d40bf24cd765452c534a89760772ec2aa498bb2fc2ecd5654b505e4b52ec46c27ecab32be93d34553
private lemma k5_5_47 : ClosedState 0 238 (0x2100020058014000000000000000000000000000, 0x40180bca40e8000000000000000000000000000) := k 8 14 0x28c558ee27cb50ab2e44cc46cb901d56115aaa84fc930d328d472d427c688698ee5899e0a327c26419c41936077184a32a40a3574418ce10626c9f2ac1d44f852c9f92634d472d4c703358f23c0cd63c8f5dc1c55f1730b9ade55c5b0478cf16d872d419eaf80a94f455d5b63d7715b59c8f0a5aee4d863942a084e8ae9511410cf13ecd9475d4b50678308ee26c9d1726a9a20615bc18eae82c4cf18ed28e2929760548a5574aba822c29285dd61010acd956ed8176189835dc4fddb22c99aba494b90204774fc1524784c88b574929262821949f31cd7
private lemma k5_5_48 : ClosedState 0 238 (0x100020058014000000000000000000000000000, 0x240180bca40e8000000000000000000000000000) := k 9 16 0x4f4830fa04797627c850fabb96e3cc0ce0adb36be8329f95f05a96e34c0ccbb27c354f351c13d65431c9d2dc23cab54c0408de3b976354574c748c2ba06523027c12e2c97e5b8cf534aca960c75fc176ae94b2a25f82a2a5939104cf54c18c0a33446693e5ba660c749434429a3e8a093e13e45b1e03f5fc2d4a091e2825faa64ad4b0bf96e33d332a2a382ba5f52358c31ea589298f4e5470bb0ae93212a688b52fc2364c99ea9ade0b52f2685d504c97e15d264c705498e2e4d514b23613e678c72d5a50cf0cf246bf8f36553709293e09f1aec798333c2fcf312512516c35c266d285ca4a1289587e5dd612c6545470132bf9895b54b067aba0c7264d72ad534fc9306696e0d08c2544b52fc2d45c813a20c7513e5aada57427c55aaa6382a55d09502f229b16a591b5dcb706957f1fc12a3497ea98a5a8ea685d8b30494710da5d97e2aa669620cd0d55dcb74cc0b93664f9762661162ec2ec2b5cca092614133450451ccd2fc46cbb1ae7982c5250664492ec95a8e17ea084e49b956aca460aca6e558664dda8e5d8a6a36af81f55d0bb0a69265f96a09b8c2bc8d0aba53431c2ba458a396a5dbaa6a89b89f9375749e826ed9926a6b2aa98ee0d15c45dcaf8fa2c418e2dc7d04093e13e49a66a386895d27aa9864c310d52a5412842ec0eaca96a14a3557901a226b2a5a8bc9aaa68584ae89a12366451c5b98e17251cd75e5251230ad1471231e64193313448d516355521557
private lemma k5_5_49 : ClosedState 0 238 (0x4020058014080000000000000000000000000, 0x50100bca40e8000000000000000000000000000) := k 8 14 0x9989f939266a380c83a96a345410138548d2a5a2e27a059a7253d332864f5772de2662664e54b05a89a0957d13327eaaa8e29650c31d3927e8b831cba8ca2964fcb51a2a0aca29604d635391414fc51d3314b0c750c1f45ca7e33204d97299ae215217230af20a931d3951c09762c2105a8c71444089a0972d4568eaac820c4796a13268a82b290a1a51c41175cc0e25cabeae93f5c40772c4639569c8a383e9a62e2aa852d8f59c6bac22b24fc2c45da722c22c245d5952c09f2e4588e2afade15d282b896146d3b
private lemma k5_5_50 : ClosedState 0 238 (0x4020058014000000000000000000000000000, 0x50100bca40e8080000000000000000000000000) := k 9 16 0x14114125c51824c6d0b921422e564b92364b8498a0a365a96e04ac9db02009420de2864ec2763b862ac8065575c4b913b2c202cc3b2854f5051b2ec48c45d652aa2cab8823e8ba9618124c23e8b966abab20710ea0ca11768557184a50598ea06d2ed470bb2ca8b94208751c2fe8b947594a94e427258517117272092abae613947d234f42e649836218ae6604a102a49f264132b2926083594a14e42cc5d97314b176a3aae199011a33926548b763d471568da8203a5732842964f87524d172461422964983124ca960eab9936a3a7e0ab63c17211a294ab63c2f0b09722d415924c519722ad8f0519612e45ab762d850819ca52ac5c4b097238a766385295904494a2ad8d1590a62e452af216e2ec2824fcc708323cb509f90e14b4ac9fa2e564b90b504c84a5c9a2b284ccb51332e41722cc4f9322ac48aae3b82c60c82d4c70192e4870c727d4705ba8e2be17c47b029189e84fc315c4bc8598b916e63a2e5080775bcbb2ac1845598e0b160407714719d5d27e9185d956b88c7ab25ca7669824d470d2a76558ae815c9f50c9e81dc4c89714321c176a5830afa49834d61285650bb13eaba8e13f08d5bd5f13d584aca765c88f81ac9313d27e5c84280a6bf91e49976a380a116c930548ca4fa960414fd554ecc70558f3564b335c13e4c8910aaa4627cbb14127a598504ac95213948cbb2ac2642947d0b312b6045896a256256d08cf80ca4615a27d47604bb14327a0d711e2d8c297952c3422daaaa382cd6108f172be83e84112b20d5545c18446c184c72d41d4d1505650b513f1392820795dd4722e2d8588e24785c8b112b34214a4c8b63eae64985e53f05588227eb8a7213f5bd3d0558c74e424eb7a7aac89f814b2ec0350d7d0a592603f24cbb31d1747cbf
private lemma k5_5_51 : ClosedState 0 238 (0x1000020058014000000000000000000000000000, 0x50500bca40e8000000000000000000000000000) := k 9 16 0x5b8bb08f9a20612ec5b93abe82b291b1aae84e8478ba0bf1dc48c8b95724c8fafa2d616e1162656b05bae6a7a3e49d4d024d7305d5b4b4b729e92a0b71666989188ba3e638246b992647cbf08b8ee2ae498aca3e23e22ca782fd1f2568bada0fa2648b9275741c10ca2c95724c45d1f09315901398e8ba3e18a7ac294a0771663887908b92647cbf0a092723e5f9ae055d3d45d1f31c22e509a61170d13cc698cf2cc47cbf0cd1461266795a09d4ac2d28ba3e5d8ea26602ed730fc2dc6b4ac2dd3324c08b16e0b76a4a919ab59563cc08b5acab08b3cd5901ac9317663a2e8f81a28f9760ab5a4c74ec6505cd272562821562757d67449c19e4ea66b096e24e4ac19e9391f20cbb05588305bb161fa3e6390ab2827c0e23e96646839817e2b8ee47962284133574cd2b433c17e959371cc07e5f82c54d4cca095611748c22e5fa3e4792a11a08b3165d845c8f0fa6680bb55cab1dcd319e588678bf08b99e2fc8d2fa5682cc5b9a6508aa23e09a54831ca91425b84ac832ec176ae95a42aaa0ce47c47c8b952027d4d62d2b2462ba09d59567123614255552140d08f21a53d58c4cc9d2842742749347cb708f09b1069584e8548d11ae3b88b9068f82c2428ee9397601fae65184dd7348c13e295571dc2ed1f2fcd5
private lemma k5_5_52 : ClosedState 0 238 (0x20058014000000000000000000000000000, 0x150500bca40e8000000000000000000000000000) := k 8 15 0xa3ad21555a5174ac34d330b094d27e95832852c650ea6780caa69726ba660a0aba0cd2fc63a7e918a593f4ac19e5c8358d512b62cb74cd731510668d12dd3355c9309596e0b71e42cc9129449c31c45c4cc93344b315a3a88b8a39ae08b93314cd50d5344b70d11a65d8c75cc45d572840c718c2fccd9762cd4b26617616552cabb16133555a75e4176248598b8976a5852c934fd690b195f0668ca9393f63c1aeb595724e12a52c99b1e0f32dd3f5e452c99ae25454d031d1705d92268a9602a44797e1a25d922a58c4aaebc825452d6b2641663a9a2a8aa602493a0de549aa0459ae31ca501e5956c4d50c445c9b841a4e4cc9facaac85648b05db1208b97e3459b5c54b0cd176a8a468f823c04fb5eb5a3e4acd711733cb90554aeb1e4785a4a8a968f8b49514acbb015524ca5b1e47a4616f08f5a42ad6d52d1f31d3b
private lemma k5_5_53 : ClosedState 0 238 (0x1200058014000000000000000000000000000, 0x2bca40e8000000000000000000000000000) := k 9 16 0x11f04b5731ac58c534968d65589693695807724c1023292e5aa3e14f14f534bea5609a94358cca82955129aa796a8f90625a1160851a45496a9893606f50c11ea19062cc55c2be21c55c8f50c830a1af24d4b349420c12f1dc832cd2b36cbb1250b105a895504a1ae64981736d5414949595e0b113524409b846b78c24996a8f8494b4a6a1354944953757405195e2ec8905e4774946129414a57856c894b4a95044ad4d6044b42ae2ae45ce923e49a8615128291a6eb6855c8b05d926034a86544bb15a9196a4953114114315e041ae65aaa645c9305a83087d6fcb591724c25cb72cc24c5b936a797e14626c598af8afaba0ea15e1362fc892a54149426c6d80c22d5412a2b19222864bc16a9aac609b544aea8e56a6e0b529a11e9da5a5f40a78ea9695f4ec9785aaa656a626785784d96a096a829293719c09a912548b94941315749309293628cb913a04996a98828ea09435e52508d1568f952b190613a2e45a85282954f22c4ec0a565cbc8de14f24c535572c6b9ae202f25eb9afe5aa6209b1841265f8b32940caab810adba824d4892a44c4b9494276b589d827452ac6ca8a1af22e6a796a4951f2ecc7
private lemma k5_5_54 : ClosedState 0 238 (0x4200058014008000000000000000000000000, 0x102bca40e8000000000000000000000000000) := k 8 13 0x2648504289d8c24d96a1365f85f823d3729e2fc9b1b633821c64c9305055b2c22e85c8a13a58128a4ec9b14336c146c68498a592326c519720fe5742ac26d5d13c0ea4d91f214a1026449a963082bc9b1b64296a050872a0828c3909abc836c8f9262765587f4a41414a4450ca44952b190602e8c222c8107490a0531849326c3a4a308927629e4989aa3e0321361360c82f58c598a608f20c5f8de09a2ca1121083d214452a412966c9311608f136548ab21424c752d411203b82ab19265f89893547c4d94a1261061990c5d108358c59a9e06f1022cc8357c4ed1f284bb
private lemma k5_5_55 : ClosedState 0 238 (0x4200058014000000000000000000000000000, 0x102bca40e8008000000000000000000000000) := k 9 17 0x358f657850ca32c448c5058d09307b1fc5248b94125c519e6598308589e636c15a4d8b323e4b856c959365782bd2b1665196e04b46957c8715d0ad21c21c21d7f50c8f038aca63411e29832805515290a1af2635231674d4b314706b16657a56162030a8a58571282388a48db14348c28a50c8f45c1263aa825983589b09b13547c771410ea16ec68b12bd63344bb13714129e598505652629691f0a28f60d1504a2a2e0a945c504a3a464d80f47b04788a39847c4f0992b45c8da15a5982354104c936a39527985889b9521412a4588da294ab2bc1bc3d8568948c09522e4af23e798514af48c28628a50c6f1e69183b8af45cb102e95e15e59828abc9412442448d1dca514f0968c205292215cb355d2308b51c53c1623688b50c2440a83896259a2e498ab8aba460934a49aa961632a54109a95aa49565d81d420c49922b181843a8913445493612613203f55c9b92698850c2b94a29e49a2e59811724ce9966bf829249824afe598a958cf32d428ead829455a5a3b81dd81149286b794724c51ca48a08e649caf28c14715c1ec499760af24cb345c5b86048f95e7992e5f82c428cb51d42869a8558286cc9175e4a91a2a080ca498af1565aa9215e2a4174b30b5152a093b5c41624da8e48845c9496607724cdb09b117252599520a19722dc9b1564b84c49b04a55f5249b966578a32b415d05355cdb07145d430498c60a48af58c63146ad8018a3896aee318be94b45d4326c15249824c8d10294824d4b45c56d352cc14750c968d22b62cc77036a8622c054a485d4655acb324cbf2eccf
private lemma k5_5_56 : ClosedState 0 238 (0x100200058014000004000000000000000000000, 0x502bca40e8000000000000000000000000000) := k 7 12 0xbf053c7720434824c810126883a8204b3644cf17e5a82bc919b62a25f8a999e1321325f8a89a2b692a14317d2bea897e1266686b4b899a1495cc1254b34429eaf94b33d2f0cd0db0018ea689761712864d99e9daea19a2fc58c16e668bf69c19ed3af24c83286d8bb33424c5b97e0109322a57f33cb517504ed675d4ae86217516424c5190225433c25da72655134535153033d3354c16d2baa593354c52d3b6c43109d2a5a5
private lemma k5_5_57 : ClosedState 0 238 (0x100200058014000200000000000000000000000, 0x502bca40e8000004000000000000000000000) := k 9 16 0x188ea5283a820c4f0c49d1c431ca105f87212b5c49d0d54a4a90978638bf295750a504189b5e4a913a6a84bc94ae64b42bc5d5c912415f5f5295454553c1775ccafa8a09d12e2a84b9aa2154d09b2be97879a7604996612324cbf2945e4a90a4826c9350c2becb8ca9495bd4f5d4514639d24ea82308598bf12306796650d7355c286598388a912e5fabe052ae659aee13606689aad93b2bc2745091e0cf2cc1524697eab82f2b9aa6585270b317eafa820cf2742753b09daea5282fdc90bc95b534a085cc93292948c2545450a914a274d553c8b02987b27414931e59ae657d2f09350409a1249d11a1422748503093a32a8a05d4750c447c52d7511f5e46127450a6a0772044d8af006ad68c23b89b274d53442dc31c2ccdb5d41750dc2a6cf8be26d6f17553c9302a5732044e817e598ca20c2cc8f66c5881d44e96623c54d730a09512cd230b357c770c70638cecc94229a42aae16f24c68943195544087655435c45c432ab8a86545230110ee1a45d45d46127463485534362b685c4748c24e818b1aa0a5a06a8cd54c8305453529a2a8a696d52c0cd20cb75cd2f0419aa31cab05e4a7906a99268f86a92b31a1a1094afa574850bea524089d69419e4bc9d5d461025c7712640885545490b694d292c3833d7110626d4312d01849d504355735354f4ecb5
private lemma k5_5_58 : ClosedState 0 238 (0x100200058014000000000000000000000000000, 0x502bca40e8000204000000000000000000000) := k 8 15 0x5989b33426cd1055853c9316ea980bc8126a978b3a4659815eada5e59c9b16728cc7094828da94d4b991f2ac29e55c93012a9aabe59d7f23e558a354c09b1bc5595e24d232fc07f16e689666d81fc9389783b95151447d3525c1dc2a94659826a8f92e5b8578126ae82bd732eaa791f22c234d10fa59847d5305249a92a8fa4e5b99a13723ec589b0ab095132ab8b9839aae53c9314f47ccd02824a89955c968ee26a3495215b1dc344a4abe172b39460c791a2954f0a50ea246589325797e0ee14a4b8574992bcd53cc13a28c2ccaf36c14636caf0a317726cb52dc0388ae0e23592a5784987715e0472bcdb2cc0d60d64a8999410af3cc6d90623e59aa60458a520c4aafa585272dccd09790612f1aca30a8a5e4d9aa058c611649302d9060272d42b926598ab054a9e504f32fd2b
private lemma k5_5_59 : ClosedState 0 238 (0x10200058014000000000000000000000000000, 0x10502bca40e8000000000000000000000000000) := k 8 14 0x498c7093016a3098e499365d82ecc7056ae66796608d1a41b4b92fc16a438af98e14115a4d99e0b50da16a5d89196628c931474b4bf50c0630a11264bc8353c6f01bd630a4afa0dec3a9e3b8872d41661363b8b75f42cc504a596e1dc5f045a8a04a8a52d4db16ebe9412bc2e6b6a5e66853d430ee2bc25e3e85249d146338bb12f15e4182bc97ae65246b2dcd50cd16a0a519aa29470ab524770588c215a3682dc9514a2b4cd0cd1762861e6504a1aca5254f0bb58cb516f28c9301bcbb514a3859c9516abe8a4ae608d3a5412bcbf4ac19a31cb30bf09daca0970ee448833542929697e5d8de13b6340a52ec79aca6685997e2fe2924eccd0ab0329565d97eb59161060932140ea24c18c9d6b42e9065d8b989a89a8bc90623cab2dc24c428088afa92408a52eccd03096614d4b49a9e65f82cc126b18a1a9e4ec83024b1a5fd492ecc72d51f
private lemma k5_5_60 : ClosedState 0 238 (0x40200058014000000000000000000000000000, 0x11502bca40e8000000000000000000000000000) := k 8 15 0xbb09a8b6a8e4d99e03aadaa397e16a2e40a38c23a97626a568b933c16a5d98ea48106a08de0de5a80bb90224d7f3ccb309b0b553cb70358259362ecb70471451acdb2bcd106b04b26c2bcab14309e1bc2a2b395e5d9aa30253c0931d58128a399271430568b122c68aa609314a59a2e2acbb01aa3093224e45ad60932444c9a25185bc6117622e1845da9e22e9396a1911d2b28604a7aca04d26c4c962b481dd6d5c4a92fd2b024c53c832d4bb04996a13a26a12e4096a2dcb3009762d9129279a9a26a0e65dca792609ab2a53c8f0451acb754c336a7a5e5d9a21a253c9385a4b8b2229ea494b286a98152458d1605352fc2a214954c2852f6354f31d1f14f1336041a36042154534418e27a9ec28979475b44bca385f8c703ccb319e688c72741473456f5458506f1472d59d09a97e31ce95a4166798b586a9896046254f51c68449d8509d059b465acd1605350b912b2754d52537
private lemma k5_5_61 : ClosedState 0 238 (0x200058014000000000000000000000000000, 0x15502bca40e8000000000000000000000000000) := k 9 15 0x598a2aca4993b0638cf17eb182fcbb1412764da8ea48a48668ab34e0cd1dc2c4cf345810498ee12621c55c773342ac35a578a5ad64bcb309926ccf17eb18a498102cd5748c28c0c0842a4ad64bcb333c09224ccf19a1415bc2ccd119a3b9b6b19221260499325699e2fc0a2af61d99e15e04386a548ce639460a3126b18688a18a3604a291e6da8e07707f0ad90226477126689661571dc28c2d4b324c0991aaa48ee0ad5241cc4b99a29251926c085285299a1491dca3514bf3cd3706f0508de185410b3037ade5b85184dcb336c5d95e68816e176418ab5f416a59a6e5799a06b2bc2bcb19770b1a92358b19065b9aa1162d26889ba82132059aa63cc9316e688598bb505811412ae166504ab0505491492fe23ade59d5358c9397e9581a2b196e31c25657ccd0b59325f8c72ac2d425c544811266882be9392e1492ae118a49795f4cd2dc15e4c8bc82a47b13724cb50cd345632fcf314d055afe58cc0aa20799a2c0a9213a0ab6f410268b02c385a82049134551014320d9b58cbb96a1631ecd15e55f0b196a2fc1d44e89d8f62eeab92b345692ed1f
private lemma k5_5_62 : ClosedState 0 238 (0x20000058014000200000000000000000000000, 0x22bca40e8000000000000000000000000000) := k 9 15 0x8511da10b50b529c58aaa28614e29459050d291244e88ea784b5670a2a520a15a4a4a5a3129ca9e2781850de9da8a06f5555729c214874bc16227477166052a8a0deb792f4a4408ce13a322ce90a2dc9f0a28da28a948b8830b426942084b41128a399292942944d97209b12258820d2308918c244572941cc14567ca50712e43f28e498ba04949391a224b91bc22c22c4b5b5054932b40aa0ae52847d2d27aa98e62ae52c06b0fca5515291ecbf00849d51427c52c246a29276e45a4312945a49d1272a53d0833120470d6699535a41acc984fafea08274915252d007e2094e3084d93a0438d64d81f90654a726a85147303a89f14c162138de0a4b2e5946f126a293a0439362882d9492aa489aa27633aa384f843a8e33a5fd455a41722e8d552454c2ceb69495fc14235b3aa086aa729682b57728a0408672754511409310e4e8815947509b1232743a2189226aa7a15a14901248846962a2827c6b16604393608726c9318421c4952409311aab856a5a0cae25ca4a6884882fc97aa639855c7303291a37252a8a9e8b2832ab494a5955704485f59d164a5162a2827a538ad1a5394a4cd
private lemma k5_5_63 : ClosedState 0 238 (0x58014000200000000000000000000000, 0x2022bca40e8000000000000000000000000000) := k 9 16 0x16653d2d0498b229e17e3882852d174b354c25250a861494bc15411e2aab69680b2379670908dead94329c53c1216bc6f56ca19366a8528ad01594a2b5290ad94a14abba425f804a54f1dc6f5aca712125a5f9a628614a94927334f31550a1ad25055d2ae25e12626c8f14f29d2d1752e214a2866aad22eaa0a420a766ca0a4e9d893947029cd519a5b55d28aad8af953012cd117e47810259ab25c56b0aa9712da90aeaad80ee5f94a24e6a86a8d319459ace9683345bc5723c06307e578344638de18da756ca72869da460ad1145982bc8f1452825382e2b7a5a4dab628aa1806f0f6468b11dc50c9355c5152d2fc55c2845c52d56cc714111e2b650c9b0a712350c24d4f31c23c50c9b04089f29d633453b0a4a8a4e4065514b929c2e449ca193e59825eb7a5a1490a11b54f52c2925ca862de2852323c4f423c3449114aa28525452865c82b54915e9497e7981bc224388b65289d89c8bc94967cdaa8639852c9da9e12609e26c5992e10e5384d89333d430528e214cbf2e40b352c91ace3025149c8142418a767d5750d2934d25052d5949456431c874b431c2844e8b6b0e1383556d2e234a7215557c5c454cacabe9694b4f416550c9e9494a42460f52909292950d212e409d4f4a4a5a0a54f52108f03094e5289d4e4d5039ad654c2469e8ad9535252d0c296f27413e489aa9c9a2097ad248d29272669e614931c24c0d6688d55c4b4a7a31609d14ab6965354b7a7207520d214ed1f
private lemma k5_5_64 : ClosedState 0 238 (0x5a014000000000000000000000000000, 0x22bca40e8000200000000000000000000000) := k 9 15 0x2b5591cc1029296a06b1390d628a4cc9b4ad2902292a14511499045a3e52a7a6683986a95e2a452c1dc50c93334548af4a42a52d13f29608f24c968c63445945ad4925a4b8a9051496ab64795e92890825d2d5241574ad294e405249719ab58d639a7e8f852895aae04689956c7b09926d5d07b04a85e484d54e42865a52925a173282948b9a5a0968e635a3eb682d85ac6b24c4fc9b5dc1728fab24b895826c1ac734ad450890578a5514b2b1e12a295a54a4cd4f4bf05297e059184b515d147296a485f84b8a79161655d242a185f94f4fc979720b9525450b89aa1324e8538378d65b8b298d2fc588e282fd8104998920d4f5f4296ca84bd692c2b696555c33aab94951499a5217205fa52c094552c96a4a0a70d65b8355652525fa72958268951a21aa4f802c93229d451949329414e26d4916902e8be5844ac92aca5257124c2521cd69284b914f17e0b6126a2a565ba7a6982d42944695215226c50c9713e2482a52b04b926a58ae948246b09294948f91e12b4e449c8f96507712d115454f449c97804b61d732cea589b4948f92e25612649c5252d494b534447c2ca2caab93928a95a521262920eea290209323eb794523c2343f8a490208d104794a53d334b3
private lemma k5_5_65 : ClosedState 0 238 (0x58014000000000000000000000000000, 0x22bca60e8000200000000000000000000000) := k 9 16 0x47c9333417c4a5490258a085614b0944a8e64e8a299a2a53d33c13947ccd13d23e12947c2528f87e2823b95215b2e69e89ca3e578498a191e5a97e282054b6e58d5b08f9262854b55414325a5a8a15547509314312522d7307506501f8f63a8cf8ceb5a3e9c98e91815a3281052947ccd057811a528b74f496aa63986681854b2d40fc3f9529497e958a994b1334e420ca3a521412da595630499612ca949334e405f8e2175730b94ec93485430a129228617ec38a78c4b1a3faca16152c29251d816945cc4bd691435856d081286b2aae0b78e6508ab8b48835959d30a296a4a8a4cc066ab95516f185266ab9555ac55d4700ad891d5531451551bc59452d472fc5144e93eb8827cc093a13a3559333aa084e82e44eb02308504c697e06927d6f1cd694b42ae4e84a4a98e6274a125a2c660413a1f8136242e61f84f8aa4185096613a1bc978d65b809f354990932956501c4a524d292fc1541062443f54c2dc9d14304994ab29454a4b14e52b01ccb28e225c3a46324c4b40a524cd28e29594327c0de24d430c7a5648cbf29c4cc9484cc9d1a2ab828a3b8a289a4e89586127252a5a0398c71e44894a25e0fe25c5712b21c2524093ebb8a183885d1554512953ca12cc2741ec5384ca722d8b38a709d4ac0d60ed2b514a794217e4996e04ec5d1540c29492151c8308b0bf1ccb7a565ca7a14a0ae9425993b0bf50c5bc12f284689662fd3d4ac7309308507514a308195631e4b509f05724cb10154b31cca14a416518152420c2c825504990f214321420c5389b24c612d414329d3b04fc4fa865380e6a18ea5f92614329c852944ec05d1324994ea18919665098e12150c51c04e22c36aba4849b0498598d62ba4dac651d4b0a72869d9062aa5f41ad524b2b0214e4284bd9f1cd5702944d926285290935254b0c093b5c52d4acb9494d3
private theorem closed_5_5 : ClosedState 0 238 (0x58014000000000000000000000000000, 0xa40e8000000000000000000000000000) :=
  (br 130 (br 143 k5_5_0 (br 131 k5_5_1 (br 146 (br 95 k5_5_2 k5_5_3) (br 158 k5_5_4 (br 152 k5_5_5 (br 149 (br 107 k5_5_6 k5_5_7) k5_5_8)))))) (br 131 (br 107 k5_5_9 (br 95 k5_5_10 (br 91 k5_5_11 (br 109 k5_5_12 k5_5_13)))) (br 132 (br 143 k5_5_14 (br 137 k5_5_15 (br 146 (br 82 k5_5_16 k5_5_17) (br 149 (br 89 k5_5_18 (br 90 k5_5_19 (br 91 k5_5_20 k5_5_21))) k5_5_22)))) (br 133 (br 144 (br 150 k5_5_23 k5_5_24) (br 152 (br 164 k5_5_25 (br 150 k5_5_26 k5_5_27)) (br 150 (br 146 k5_5_28 k5_5_29) (br 146 (br 52 k5_5_30 (br 66 k5_5_31 (br 73 k5_5_32 (br 80 k5_5_33 k5_5_34)))) (br 158 k5_5_35 k5_5_36))))) (br 135 (br 148 k5_5_37 (br 150 (br 143 k5_5_38 k5_5_39) (br 152 k5_5_40 (br 156 k5_5_41 k5_5_42)))) (br 137 (br 154 (br 143 k5_5_43 k5_5_44) (br 144 k5_5_45 (br 152 (br 143 k5_5_46 (br 157 k5_5_47 k5_5_48)) (br 146 (br 103 k5_5_49 k5_5_50) (br 156 k5_5_51 k5_5_52))))) (br 141 (br 144 k5_5_53 (br 146 (br 99 k5_5_54 k5_5_55) (br 152 (br 86 k5_5_56 (br 93 k5_5_57 k5_5_58)) (br 148 k5_5_59 (br 150 k5_5_60 k5_5_61))))) (br 93 (br 149 k5_5_62 k5_5_63) (br 121 k5_5_64 k5_5_65)))))))))
private lemma k5_13_0 : ClosedState 0 238 (0x148034000200000000000000000000000, 0xb40c8000000000000000000000000000) := k 9 18 0x638de9793b53c2462fca92d412f53cdb0a916a292a29a22fd2d0651a20d52255d0579b64bd2b06508b355495042d45083b8a11244bc4e8a10d5524690b514a54a7a06f16a5b85baba29611e15a2c46f0faa782c545574db029e3796e5081163795a6d86d8bf2a459a92169296978504db1aa5ba56948153554a94bc4e434495868aa6978549e6ab89c9451e616a06891e17c890d24e85f95210e4d8262a9a6e4faae3b82e24694e06d1bc256c394129c9d06d91a0959b65393a2d49f09f11224627c11b1dd692249d16a6880fa5acc394e3482563293e08e20c4296e689529d8224db04389593536c892740d25381946911208e4389f344234bf2a412321cd11521a2b39225780a7a5e1786f16a5b8256caa5e4f98e25648cd32851504b4d31aa4f85044ec6d27c54a5623608d8deb386a4a92d23485b4ec2729a8b54b44e48a90a6882dc9f050aa62a64fa8213a1bc5ba4663a2613d4ec08116e68a76968558152c79a29da4e03794b27c5f83422b8af27c5faee0579426d93b53c4f4aea6e959274a40db2155d24e0b3b025786da769c85793b5041021ec8f17e1a216a5548f15e14a5fade0db6255f24e96a468484dc2052b54c25a5141544286922c4b47d53c29e4c47d1394252b0b38aeabe0d2b5a9e8d80d2548ad21450a966d81c48aa8612b22a0b53445f8d5674530a5916a2aa625a4dc1f425a438af3452b0a152cdb4d431c334638d360412b4e450c95a6ac098f2bc14d4ac50d9b1ec21215a6890ea982d58126258a5a13934414356c349a24384d48b139296689b6aba4604e93e294c71aa03bab2a985b555035ad6b2a92089514aca6a0ee2bc488329528a89c8a1939214a2a5a6881ec2849f037204c711525a6881dc9f354b54bd0f
private lemma k5_13_1 : ClosedState 0 238 (0x448034000a00000000000000000000000, 0x1b40c8000000000000000000000000000) := k 6 10 0x54c57a56057a8e9091505d0fa51c909154ac08b524909095ad1f2a422c2a4244758be18e428f61560ab4ac50c98a42458b32bc1129290947d230a08fa09081dd5d2ae2fa569290f51c4944951f57c9f
private lemma k5_13_2 : ClosedState 0 238 (0x448034400200000000000000000000000, 0x1b40c8000800000000000000000000000) := k 8 15 0x27646c4548f84549194e21e849520a91725789f22d2b00d29d8af29d1503baf230815e5389b0208690c2848a70741b4292a4137525092044593a13e09d86f5ac8113e5388a89f22cb901347d27c2bc8b2c52102d09209f47c1252152448c5352104fa3ea4a1209d93d27d1f0af48d59008947c7711e9d8f62c6234a390e0da2564c4852dc0f40128960a90a2246508f94712c8d27ca90918de0de46811ab1857a625252f21c43c1021fa3e2bc9f2e41f41b4a09121211a4752c4d1
private lemma k5_13_3 : ClosedState 0 238 (0x448034008200000000000000000000000, 0x1b40c8400800000000000000000000000) := k 8 13 0x11f23c0c22c86929c4249b04091e23611e26c4549f4ec23c11e3e9a28f8d20c604547d4bc7b23411aa48664d104907a3ea5e08d55d2321c7704788749423c43af213708d5249ca4a08749423c43af21c84a13129c68a2a429521231bc48c8d9b60de2766d91a046d493452f095a36a096e1021526882ae989392a51521e4f94209b1a42044680be13ca94542043da46c380ee3491a27d7929c26e9092314527a28a9d93747d0904bd3d2568d8a6834a6e90a824e892848c8fab22c84ed3918404e88d1ec0f4871dc7d166548849425280cc978de0af8beab82743f51c11a928d14bc8707d116053a5e3791a13a43858d2f2764f8ce0854bc07d20452a5e3789f28c11a3782352112f49487174b9
private lemma k5_13_4 : ClosedState 0 238 (0x448034040200000000000000000000000, 0x1b40c8408800000000000000000000000) := k 8 14 0x2345d15a5784088508a9023d89291f11f28452a6a4f85250912b03393e0972253709f43c8d10f2952505f1432624784c48d156578478af21d2309aaf21422b54946c053aae3b8af2351536c46c4bc8f91527c408a283788f4948789583388549421433a3e4f84f88f9234eca11230a12249b2341a412e2481b6079091642890a1b487050d3524a4248f204ad09f10e28609210e44a4a5054904f89b225592441250144956128244962688454db09291b5252f0a100fc5921d1f48cb3
private lemma k5_13_5 : ClosedState 0 238 (0x448034000200000000000000000000000, 0x1b40c8448800000000000000000000000) := k 9 17 0x5385d047a125689d12b22c0fa12123e338da4489b11506929c9d12b2949f02c52547cb304951b23c53847a7624621e50c9da4a07d14e4fa5609093e3e84f94e9b90a06b0da2e8b7045a4643c8f166013c4721c6929caf09b861d374542bc5649cb0e9194e007d1a49f19c3da6e90823c6915e8da822ca292908a1a468493a043a1e3d88790a13e9d81090ca548ba2dc891665794a06754928ab2a1209cb0e5e4a71394252312302dedea92a08de1f51b28411b2564ec6906bc5f57c4ad0f214073234a908d1a4af49413b2bc95a4a276091234af48ca72b4db01bc8d16e30821c1b6408b723c4ba9224847d312c22ca23e24ab7a7aa4840851c4921d091a448c9085d48f12e8f824a484db07642ab22c810f1a43d91e025a7a3d8ee4684d83bb0e0919b65389b1a41152144b16628802847d6509426e87b6a46824a485491a43b90643823c0fc8919413c338a323422422547022425494909b64293e0db09f224af095847d214bc8922a4296e5484b843d2b0959374940de95a42a385795748c28243c15e248695dc43d4552454a5e43847895887044a861087521414308485194212909411f49f042aca11f1340a2b6e9d85a9e8b210f12b485490909231bd3b15f47d090690c25491a04947c4f42ee4eda128e24a4a09d92b27d1f1492569293d4241255453d04f49f47c91a12ac90248824643d3723ea2822a9183da6e28a4d51f5457912f0b746c16e8a8394c4a90a2a5e11207b12454a7a25e9a94546c10227d3513b1169e8bca628fa9204084093e2dd4928a8f823c8d16e91a1250825e4381e93e3a87d07d141048405085511b42823a8920af50c11e90a3eb48508368a291a9b826a50aa28faf24481380f521282348518da08fa424c477234a92c426c538468262539020988aa5391a978de2564944dd0f06311f5c4a988fa421772622e89090f51d494bc2be4285495e1528fa464384941f52f19c9f2e4d1
private lemma k5_13_6 : ClosedState 0 238 (0x2001048034000200000000000000000000000, 0x5b40c8000000000000000000000000000) := k 8 17 0x13909491a2054326e2aa2564dd2908f5058114525234401f8c69084586f36c8d14aa193700fc574e4a086d849d7f574a88438438d51a24e8ad48455539046a9a94a8608d50c4ad394941a210e59a869bb02011d455ad2b63caf0504af59c068afe1f86a96e57ade2728783662bc4790e08f5bcdb08731c69aa614aa08204d104eb02909aaa1854c8305bd5b48468a9a52ca0a261891ed254b42ba688db05b9a236c24a2e2234a0a865381423e83052b24ad38f63b8b75bc6f0638234db50c92ade4784acd5047a4a11aa19b6344af4ec1dc608cd12d14d25208aa2aa66382be3d8a291ab88a5869043a86a2aa668822c8304ed45272aa821d4354caf4ad1f
private lemma k5_13_7 : ClosedState 0 238 (0x1048034000200000000000000000000000, 0x20005b40c8000000000000000000000000000) := k 9 24 0x1024b46aad22cebe81aa34d9d27c55a6e2864f43041ecd118eae818eb794f4b42e2d2aaa2aa9ba5692806f274548ee25cd118e15216a2be4dcb4963524929a204ba92689a613a6390205ac7711e6893a1391dca9354528a980fc890fa142d090229448427489091057c2d5695bcda8de3565ec330a4b0e0b8f60af05c1290a2924e4d5344668242b1a6e63ad61512563d8aa92b0a49252059d0f40de278251a5a70091344d32054923c9f04f90213e68854c4f8633441a6bea4231c7b041aaa0c16bd694acb7034d212042ca3289c9aa549568f84e83547b1566082ad4912b49429c479aa5482252b14e68825614ea1ade37844846a86579b69384f813e4096a12d29a4e9aa07b156409829082984f83549c8ee27da71ec08a968214b51529085aa9a5b9a204189f60cb731d131530851aa908b30a7a76125574a8a8e0528ad59c595141dc16d4f14f0528ad1c43aaba484af0a513d20490a3e1a607459416c51b0e2943a90250ad22ca1a75948523ea5a5617e0cd2bc9f0690c12a440a422be638b34dc29c50854d4f50c0a9354af0bf47d211669382044e4a59b695a1e9485940d6b298f2bc10654a769585f84f8ab5241aa4f59b4ec4ecca859d2d2fa6a8354af5552b48458c36d3b0d517e0b18b75bc6f15e6d88b1669583d80f621d6f1bc14a3295e6da864dd2704face17e10e2fc834ac4ed2144d41
private lemma k5_13_8 : ClosedState 0 238 (0x804a034000200000000000000000000000, 0x15b40c8000000000000000000000000000) := k 8 14 0x14714e5f80350f4a721c23c21ca73545fa6a0b5053ad6574d50a50a923c4497e9a93e28e14358447c89ab2a982045d52416427434ad2524564a488984e9026d52d25e4f847c25aa48d25689d21c2a45649d355350a1087143226a981c5714d52d06a95f1b52325e9c810ab88685575752307b11b55ca4a6a08713eab814231af2a4a5e9882c52d2ba25a57412d56ca190ea4a8e0a59435649f4bc1ec2d5494d52534424652c8b057a524b54f03b8b993e9792325a6889c82345891e2b4af1472e29682d43915b29e08a224204ad16ae28ca2363da929281255948567c23642854c7d4b54f4dcdb
private lemma k5_13_9 : ClosedState 0 238 (0x8048034000200000000000000000000000, 0x15b60c8000000000000000000000000000) := k 9 17 0x18e23ea982d4a54ac9f0a294229e8d816a33aa78faa9a6e054d37262ae8fa2d52b0bd94921410a2bd5d46c1451ad6b4ad2536c0451b43e9822864b4899a209ca869698e0d51ec52416f5ad61292c09150388968f92550ca5849543226a389c8204454a19493451f1494ac530688d525c02a389160fa4385a85098e23e4acd117e2985887b11e34b3a12b5ac044b8e1093a284d15155327c2243458108a8fa305532960d12242aa6890e152544948fa95855c9bb022a22ee438834aca5a4a2ee0a11a43363d97746c95aae989b69a803a95eaa9a22d55329622a2d44a49caba25a4a5495b446d450508359a21f53904dc8510eb584dc7d55d2914b052d65345390b2935345495dc27c4e428535345454ac2ae4e4d10549b631d5d009b2eeaaaded0abaa48ab82a47711e5a85246f07715e6d9a28d84095d14956c4e41a23db261453445ab2a61d574ac23c10a1c4a127c2148752d31010ea2a929a86881bc8102927c548bc95d3445aa9298854cd129296a860ae9a2524851490a890aac93127c4c450cd10aba620a918e3b92d565490b8a62aeab62aa4d4a2a560a95dca28ab86da924ac8552d254bc14d1ecbf182055d55296929821125fa6a0a70a735429c1047b2fd2b22c2c424a4d8af1dc174a703b88f2c413a3b8a7204468de09ca263b8a71ec22c50c9885ca4ad0868d312263b823d25054aa6a1868d3102daa6a1854a56ab898b1e5782142c4450b9175712562269aa5a0775c42624e89111ea286947c873442624086890e10221ca903daea5283d83187b2040850f64e89b3449290e96847c8114a08511e408b991a37942638ab8439a22d40552848b0a2a722a4d116a98812923ca914a428a38528a2ab651d7302348f15a228d155caf0a54b52536d23
private lemma k5_13_10 : ClosedState 0 238 (0x20048034000200000000000000000000000, 0x95b40c8000000000000000000000000000) := k 9 16 0x1bcababa25a25a3781391dc7b59c2be929155c51f34454c22c22c7b09caba47aae90812522c3daae5fa5618200fa2baaecfaba4f82c49f0b70a913eae96a0b753c162ae93e6982b2175151f41371ed4f24a409829082748f04284d8ae10634a9e47cb712101e90aae93e63813c17120446859c8111ab78de15369d1f1dc7b06252129aa795f2dc2a2b882a8b766c5442ceac95168c13ad18044a366ca3a620f66c51f24aaf8204b70770ab8ee28531256ae92515c9f3453b013c6927c969230bf0b72ae10ea7a5a48d53047a4646d5d0690a95c4ae83b9672e237849d6712754d4f13b2a605baea0a81ec518ee2855f4c49293e68828e4f88754c2aa47a4620c18e6446acab94f675534b41525b8a784f8b391ecd97163d3b48409f2dc91a5a16e27d3b4ad4106f08a91e638d30a985046957d1527c334ab0cd02254f1bc2568a93e48cd10b713e63b020d8ad26885ba9e11557c0f62046f13ed88181225692723e8b557457d251dc0de6894f2841594848118e2da760710d211654af226e2ea158acabe68827641aaa246a8a4a0a8abe5ba9e8f85a45649f344504399520a61a25059d0688d5674b7156a9868cd128291831c6996e15f6c42dd4f3453b4b5350b508a91f2845299a2fc1564781a48f1126a83b9825485c8b104487b13eab91f2a41162e47d09f2d45fd4135450440982908278a3040814c8116eaf8de2b2534262ceaa68f92e0244ad5c453425d311a51f21c274274518de0224d511a3d83490e5482247b1164e8a99428f8ee09d2e4548909411a41f84d5312840770fa6a9354c40e29d88fa6a152a9a5a23e4ed2557c25a4c59d092b3e9d93715c9f344f3
private lemma k5_13_11 : ClosedState 0 238 (0x40048034000200100000000000000000000, 0x295b40c8000000000000000000000000000) := k 7 14 0x5584c48f8156db8ce9b92b4d49f04684f9029496609b92f23e9a93e053a524f96669806d5752f1bc11e2a214f575294bc6f2040ce14e39a6e1374bc3888f4d426a9792b1bc9f0418a353c4ec8d92b23e3e89a8179522569496a5b98e09cad69781cc7b2729d81162255f1ec47c8f4d41549c84bc8511e02769a8fa3798d5a469272988548979062252b03a9060da1d48f4f4b715109d9354c469204d1
private lemma k5_13_12 : ClosedState 0 238 (0x40048034000208000000000000000000000, 0x295b40c8000000100000000000000000000) := k 7 11 0x8db361d94336c2fc30466a560cd23411e224532a4db4941c443810628a721c805554d7921c0e21680a90e12f21c1bc9f0e539244214418890690891444190e12f2143293e548224770890894bc872e4d10234d51a202e89a5597e548558215213546897208da8248ca92448b0354630a90a93552108919a2a4db2341749b92b08f1410d2bf834abe0695fcafb0207ec7a461822ae0988eecd81a8c6c79a20e659a5e09d36cf321ca7
private lemma k5_13_13 : ClosedState 0 238 (0x840048034000200000000000000000000000, 0x295b40c8000008100000000000000000000) := k 7 14 0x8b5a53522421cb948407d31c89564095a5e688d521c5ba720f626e9a897aaa15531a5cc8f07d23445a6224a021c4d53c7d24a638d517eac83548716e9c952063a423483f03a8861dc09134463a423482a1310715c4d11531393453b0274812d5351e6af86d27c2a434c9288b4849595608b4841a64082863793e2dcd14ec1a24e8c14d497
private lemma k5_13_14 : ClosedState 0 238 (0x40048034000200000000000000000000000, 0x8295b40c8000008100000000000000000000) := k 9 16 0x27c349674dca184e4db0a7a964dd2b2a45c89482d6258fa2e5530a2aa6a182a45caba928638469374a49ca56978a19e605f1369b91b14b09f1569b91b2a45c89582e24ad3111eca84e4a9174c7054ca92dc409a201543758d3736d2f0638915149c8438db50c236b69454dc95a463cd57054d294dc26a13616336c5d5352ac0aaab65386a41a6212158cada4a9784f8db02cc5593eb18eb4a40b558c9f1b69a84a59b013a6d856b1a4204f9a2b1aa62ea9aa5e9b8122538ab5149c82424e52f17eb686da8a9ba4626e0db4dd2905a82d29894e4944909bada4c47d65c13a2347b05f27c2b4bc48cbf4ad571dc15227d2112b15f27cd1024e46d634949584a49f4dca90a903e93e9496a14326e5393a6d84784e52f2a449455537256bd98e0b5344d3018e378a916ab48b94f412f36d551ab12c9e892b120b898ea783396a2a56917d1692aa4097298825e6d84bc9f3440db554b8b1e11aa7b52548a18334b391e50d3d06393a2e62dca94c5695045142e59d054ad25b5310db495290a70914ac91a72348298262aab3eb38ae87b02ca339b63e86d8b2ab86894615766c95b1e9b814e6d9020912047b028c7b2042ac469b63446f1551a24d49f57c54c1f892836c61d2b3369b866a4ace8fa1592a29e836c63aa2959255545ccb18ae98925206f31c66b4240890ab210220c469b698a5e0592d468836c1211f5732b637a5e988067304db0d7ae656c6f4bd2523c77026d5d06f1022dcc7023c489822d4ab0c128c5049d36c2442d4a30752744d9a2978131275871ec09d31cb709b2052f0814dd4f16d3b
private lemma k5_13_15 : ClosedState 0 238 (0x48034000300000000000000000000000, 0x695b40c8000000000000000000000000000) := k 6 9 0x234af0d118e102274518298831363b8af4bc6f12f24604854f1f52f24663827a4ac8b4a4d521c17e548458c117e9084c4929022c428c1bc8d1252c477344f3
private lemma k5_13_16 : ClosedState 0 238 (0x48034000200000100000000000000000, 0x695b40c8000100000000000000000000000) := k 8 15 0x48c47c47d2f282a492b0a11a20064af36d812c6a08605415241dca883e80f6a48de1f4db043ac663a820f62840755a5612c4549a29b866541021cb15842bd415a433aa088b5252b04e9aa22ca8a3e9a8468db31226e4ec0ee54a6a4ad6102be2be55ca9604af4d54113b0af1361792a448b7a16eada82a4a4a1b65043045242c2544b14d4db0528ee63a4a14216e5481bc5b88753c579b622d2b06114224a5488b47d290344215a4548c109da8647c451910b115aba8ea06d0af0ee54855cdb30448a821b7504a4a7604a5e53549412f614b721521
private lemma k5_13_17 : ClosedState 0 238 (0x48034000200000000000000000000000, 0x695b40c8000100000100000000000000000) := k 9 16 0x811ecb516e0812d4a315e0771411bc459b625a639421250c14d56525e56814c9794129aba945047d6b5342844182d4a15cc53d374bc1bc3544dca5b12684d118e9d859a829e84ec1026a9a222d6b01847727450a829a85753709d2823a84d84193a304d54843cc2cc5a92e2bc56a4a24855ca7b121b63457104eb120d15d4a2ae297850c2845538268a6a0ca1421425a9a216e1424dc142cda7a4c4db01ec772745098e9a831c6d94295a8225e2b4c9850caf0814f498a6a01d4d12c49b13a6a82040ee179b63547d03b8324b81d4d118e4d96a9089884b4d14ec2823782869893760c2d54134411e4e89b31d3509a94295ac20c75940094772847b11a6d86883a8db5bcb750418e408688c72dc03cb28b78672344f43396e6da7602349126c234a115a6882b41645088f4f56f0ce6d9e60a08de2d4db187041b169e84687b5e4d104da5a63a5ea48d206aa424583b88709295a20c8506903796a2955f05a83da9e3484595e568279064b84281d4b125c49424a378d22bcad23c2d407b1bcad14a1c82c8978fa23c7728c02c46d514550830691bcb50bc0f44bc290811a410a408a51241dc3d8a50c471284db0f326a4ac25e3b8af36c1463b84695e60825cf32fcb304c4692d42141dc428c20c22ba978e252845820c918de1166d902041a5e3791a1060de06d0db6bc8311eb485e5b9420b711a3784294a5198e9481f411e9d9232041069d9232347b08f08f20c4bca32dc49420c3088a0a51461e8831f48708302748110a3d828c5f20cb706903483e90aaf8be43819573085085098a924846953d2523c0e64685288a047ae291916579b60418ee2bcb101a52523c4296e047c772c525234d107b16225e2ba25e9093507b5c4b1a624ac8f90615e21c9b3540d247c23c1cc4395e47c45017755cb28d2479b629a4a11f1a410e2c5352563b8fa6080450c2a491a294f32fca9
private lemma k5_13_18 : ClosedState 0 238 (0x4a034000800000000000000000000000, 0xb40c8000200000000000000000000000) := k 9 15 0xc088daae2528f86a90f202a4815e949823342528f88f8fa8d89ca2623680a561265041e4b504b13724c5b82d51f58c23e578b115ac083ea268d84984988d3051548416a28d2b04186a4c42a24b847d3554c54d2b1ec134214a32ad1306911f25254d6b093008d630e56b0550453344b8f69aa1e12b44d0127c4b411f1621caf60fa494ab48404b0423b83b9312bad594b2ad3f0485572144c52d4ac4c42584187b2c4534a096e24a17411e3485d2dc4949952452c2544b49b8fa2d54d04b47d0d6418a351c1f5414ac2820d2989322953546c4e4a1853d1f15e9a8296c788a4852b054c991130e6ab8ee11354c9490a9fa2a14e1294945d1472641ac9f07715e11512c0fe2b23ba924e5650691ec990890732963593e9a80fe42847d632eeb58d69fa1e095aee9189f92b44c2d42624ca928da0254892816aab92613257a560ab1eca192b09916aa992347c0fa29e47c9312a949410b51310b5494b2a825354902c87924c5ba4202644558ca2aca09958d414d51b1350a948c2522f8a094d5251b404b3
private lemma k5_13_19 : ClosedState 0 238 (0x2000048034000800000000000000000000000, 0xb60c8000200000000000000000000000) := k 9 15 0x28a0d61321ac59d6b0fc2125347150d81049a1e4252d0eb13202588e579560d315e38926ab84156b0ad16a84a3e02c95e498ab00b2c08e18de578eb2345595a1a60f62bc75a0a46cb102126a95e2b4931625aa4212624a4681d48d121244c107b16d2b24996a16a1261555dd1f08d08d24caf25a958608b5485090711a612657a0a0790a09261ec992d40cd24c15ebe94a95a128091b2cc23c0af3ac630851eca50018809953ac0a50fceb1dc8faae2720ee23c1d4454b51724595e31819a2e47122c6f2640ca45820d1355c8f8ab91f2d44ac1cc12d1355c9697329425ac594e06e5981944c837ad6109165430ac4851b06908d3341a4b522caf24cc70959d6162458418469294248084a54d43d8108b5cc21287852c694e408f4fd0f2564680eeb8a1e414b10110fe52a3e1161162244502591e214a54b44ac7580dc67098a2695889a424288292113106b0fd2b2bc44c2724a53f4244e51547c08528234a1226289a5a5588a91b14d26e95817c8d48420c4851304694e11b31c95a9a758ee031d4d1dca505a8ee58a5a11e54c4f44f43f10526e3ba6a4ac0e61f9668f8f608a1351a48f02652b27eab90a0591fc23c732268f96e54854844c8314e14e3e831d0123c7b0a912b16e3547b1091523acab2144fc9084598e0a51f42cc2024596a34c5f03e856b429582b50950d770b50c74841f52b44d5724c1011648b1d62422124f49a916059caa8562c8b36352b6044f573099063831c59166c08a991b55d431354048b08b1432aa1581f81f9162aa2cc2b55c22d8f4ac930848b211506a11829895a1240431c9aa362cb02116272ae82123ca8690ae63784d4352acaf133087af23c88792b2644d42563189343c8aa721514ac4ad3942408d5ac8b0515572beb694d4252947c95
private lemma k5_13_20 : ClosedState 0 238 (0x448034000800000000000000000000000, 0x20000b60c8000200000000000000000000000) := k 8 14 0xaf0af0b14852b0578cd0a49a609e57a4221292a5643c8b08d1722825298e0264af53d2b051cab9161f52b48409613f64cb5a9e458959328f82553522a04a9468a845a725252b43d53004616950dc9225494ac9b85fcb99d62aa0a53ad090855dd2b26e92899a1e0854e4ae822d2b2669088792b4540374d53347d53099a4a15222d1f57c9f01f537256908418569332651f0b30a315e958548485590674d5331490b35944fd414ad25034825a565480a65492257a3eb5805d3aca94cc9589284aa6e03f2bd2b485472ac1492a451c98a4213e5942a52122a95895a364283f8730f657c042a56bb95f0fca90af8734cc9747cb7
private lemma k5_13_21 : ClosedState 0 238 (0x48034000800000000000000000000000, 0x20004b60c8000200000000000000000000000) := k 9 18 0x2120952268490151c19d4b51322aa988491306744f4ac8081091f52b59429645aae89850d2b05786148495090b7a0cd2bd9335e63a36a385ac98822cc7242ab82d427ca56752d44d5324c152182a3852c8092b51d274242a40ee9984faa6126a3a4225a95a2613724249d53454ab02a51b2262685a84795224e40428e54a36a48d212d2264052b09092a8d9265b815a51489a3695804f504a895e5251b2424a81062daca08946c80a820952d46931c2ba2d52b12d2962562d8639161554849544c2d459513404694a784c87d53428c710958af26451847ca287a5298e11f0699623548b0fa2d52b22a4aa1ea981595552d05547b54496a3e8982651f4540a60dc2312e04625d592a22c22d6a4838a729584ac4ac9bb3e2fa5a05ab3a9682a44b8f68fa2606b4ac4b51340410c254930a916a8fa2aa9822ca289ba4a8791351c9f06905555f4b40908d24b8895ad1f27c0a7ad6908d24a889895ad651c0994ad6b06951ca9058d2b5acb346c236ab8548bbafa57d1f45425a89a025b815d2643d54c47cb702724a8da099ad6759162a460a3e09f15a458a94b513113404ab4d40fa2ee31e258835a4a5a5607d18e4a82bcc747c0c20fd1f4ad0f0951168086053d0578a0a928d857a1295811680a1e27a4252108da869592a18204b2d49510923652854d0f09ab5e8d95e63a8e13303ea56aba12009c458d6a4a6652d0f0a596103596a2ae3ea5647c58d3743c2ba959374555309fa124555f27c15ab5895a8e2be09351d3d03d8a35ad2b2545982968f9334fc24c27c59afa50424c8faee51d2b4241522cd4912b425010b529e5dc8d8ab90a8a96e1534ac9385488f93e05489f58c4f4a2ad25049bad651d2b05452b15ab59474850904992d4fd012ad29
private lemma k5_13_22 : ClosedState 0 238 (0x20048034001000000000000000000000000, 0xb40c8000a00000000000000000000000) := k 8 13 0x9a8f348422aab935041aba909265b8a0824d212569d94608faa29a808355c7712b04f23c19c974ec0fe5a9e623e9a9562761e64ec690f317357448d1524cb700b55f4b4a7e1fa7651a4240808325c20c9911e9d8d21250958c26a90622419c06e9093d4244c92a04487b0f4951722e84793a4980eeaca3e04d51f14c3e9063cd210a591e08f8ee3e823e3b8fa4c9e69f89193b4acab02562fa764994654851c5a8479252425b823d475cc9309b8eb090aaa4ad5724c4c452d5547d2326a11e03f19c41892809cb517241875554959261770a9554958d247cb74ecc7
private lemma k5_13_23 : ClosedState 0 238 (0x1048034001000000000000000000000000, 0x200b40c8000a00000000000000000000000) := k 9 15 0x7d2a45995611e6d81b64854715a8389ba1e0b596ea782ac69a8e838a9a6e43d570b0a9e41c16a6da1eb29260db18e3a84f41cc4b09520d6926e9584dca2aa64cd0f0932b4af0a99662a41025695f031c890e2b6829a4a9591c53d0ad21ebcaa64989596e8f895828d5d4dc27e24c8d2562c25253326e548595550c791e1d457c8341c999b60db18e83828a4f49503eaba63ad25f52b2669482dd690b715e5482d454926047ac6418aaa565b98e8f89e806a4183396e1ed4909ba924952b2a428c12e20cb71a40d64495e6da4e0a1ac6938aea5624a0ad122498b747c10255a4eb981bd63147256498ab4dc35423d2526ebea429d829a26eaeb2a4a8574af1526a89b8baa862fe05692acea8e4ad5d05c55724c11aa1899b1e2f25bd572bd5529a90826edcaf258427ebc84503125571029c7702246d0e2bd95eab8354894ec0b3254ad1cc0b307d5713b16c15a5992630aba16636d4b51450cca8a2849aba3084ad5d0a915acd91a0454fc2bc9f9660ea11a9593f31c0ea2245995e6daee92a462e215eba95d2960ab8ea63a0e13b0b30cedaaaa9b89f89d9452bd2b031d471d4254910aa9221632b64a8db51c12a2a5554dc36d4341c2aa3a8910498ee0732545495e8382bd554dd2307727e2bd3304fc50d8d5554927695a4213b16e6d8518ab0831521b6518a7166a48ee0469221d5550951669595e93841c20e5cc9319c2547551c12a2ce53c4b106578ce93d4ed2b4a541
private lemma k5_13_24 : ClosedState 0 238 (0x8048034001000000000000000000000000, 0x210b40c8000a00000000000000000000000) := k 8 14 0xdc7701b8ee3d84a497a6a798ab826a43aae3ba4604ca36065264499369a85ac9190e24d2b2bc1b44d479926518928143564a8a2a2925ad2b54c930929372a649a5210e24c454af48c08d16c2aa2a0652641dc7b0691bd494bcc704995203c8672b666a4a1251ec12458897932ab96a1322d42de3d83395a24a54a923485a808d7929610e1fc16aab94958d354942d51524c9b0978c224a2d411eb2a6a07d4c4f324ca312924a0ea1c49311a2522aa92818f11c991623c8771bb2353126c4544a48aa6e2aa2aa2386b4948917529e25e4d42ae9a821c65524451472464a4534948f2bcdb09191b2bc1a68f8af5441261b695aa628a97a921261ac15e524771268392b05796a8fa5226a2a41e448cb6847d3525ebc932a88a983ea6e4ad2945495
private lemma k5_13_25 : ClosedState 0 238 (0x848034001000000000000000000000000, 0x290b40c8000a00000000000000000000000) := k 8 14 0xbf82d84995e28d4708fa92aa8149286978de0de438378299065b95e0b228e2dd2926a48c9309492f2bc69a3e90823ea4aaa51c55c20c575474a447d2f2469090207724c4a412e20c67494909620a4a4a48c692b413b29647a4a4840ce47819c3f8d21dd5520c4549092212e0691143691e2d4ad2ac2364fc6f04548111a92840a3647819d411221320b21f44a8de22a4788aa5e9d8ee14158c4a44887546c282b9a421228a92651858ca49060fa04aaaa51d3b20c5b2dcdb04ccab14692855a461790bc4d414d490d428c146c0a6a1466da3648c53d210950691f41562987d4842548f92124aa481a45336d5506aa7a49428ea092f48411e26c6936d6320c09b14e2290e129184932b4a913b24228233a9da362762765ba3e0b549416e9d84688149490a5e09316e9a8154af4f490a4627627648c9347d5512908f4949085ba3e14629c23c5189d2dc146448225410cc2746924c0351bcaf235551d4c7
private lemma k5_13_26 : ClosedState 0 238 (0x40048034001000000000000000000000000, 0x298b40c8000a00000000000000000000000) := k 9 16 0x91a8247c12f4c48111a1260c74ec8116415ea191f2255911f15900d4774bc93a6247ca9092a5e25e8fa420239560ee23d3b4bc939b61414bc918af925046a629789da3e63824a9da5e49cdb5548309b971554172aa94b544312aaa620752bc2bc4c9250af6042656d5442bc312abada90a462da2465f55d0c704c96a2fab58225550956a55d6255102a4a7172bea629d82a4908d21ec54427e3faae2864ecaf48c0feab8db057aba594754dc1fcb2a96948224c29312640fe5395d14b26ea7a529aa5607f2a428c579b60992a41324d9b62e61352cc574810990a0ac6558af36d571dc28c578a74ed2f0a931e9384d5570af4ec2764987704c91a57afa1532cc29ca917d22555129094a9eaba9695813f26a46c95aae3b81dc3c93229caf2cc16e0ee24cb303b8af4bc9b264db12a9e82a4a712b24c0deb99650b324236d230db49c234919554acaf50c0b65986f01ac9fa7a4d4b30042bca6aaf92354426a5ccb34c49915504b966a882bcb3564b547cf302d4db5444489289faa22423c8a09550af50c9e9b62557908f891849a8624e2969792347d53038a8615c21c408b2909660af16416c9792750cdb56491
private lemma k5_13_27 : ClosedState 0 238 (0x48034001000000000000000000000000, 0x698b40c8000a00000000000000000000000) := k 9 15 0x9104c8b2b78de1622348f03d9023544c44c5891252c4409b61069a816a495212041642656f36c10e1ec6d12a54a923b81dc4792a0f353c3cd3705f03e8be4b88f4ec18450459132a484a47d11eb29b625615a50461132549262be48416c5a8a4a6a9e8a491f4ac4a44ac8fa6a0f325c5189d48481047a920fc11e418f31a426a4a84952b184932a411e9e925025c83112b781f43cc7525c0ca549069d8d26d96e1413545052904485b8b14cc6f05916224cb5097a92504994d416f50c0c627a9e0c61cd331bc154b54844941495946924c13c1cc492341674ac265434d44ac56a4a448a18164574f44ad352541144c91e6d821cad09512e106468a38094871265692b494531325495e1321ec4bc9092b36c7989784c92213279aae0958b20b52b5352526d84389894f17c087504610591f47f3cc919260594452b4db0db16a4986d8928a6468164db1412464c49a9e624a489325781643e89b8f62dd2f0b5010a6a4c9e68f9661322bc12f4f4989e62dcb303b8af16e4a80ee9b9e659a6a0870b14ec7703792a578b707d2cd2126c2929d8b291a5042922c862c9323d3d1a515b2829a830a8a2524bc2a569097aba0c254a8228ea5a7a09906f0842bc8d50453c7b4942765b890a5e8fac61255741325a8a31844bc4f05180e46b0fa1e83789eae94b51c750db28e17714f36ca3ad212aa5a5215e29e4981f4591066d85796ea083b80fa41ad24dca911f52d2f4acc7
private lemma k5_13_28 : ClosedState 0 238 (0x48034400040000000000000000000000, 0xb40c8001a00000000000000000000000) := k 9 16 0x49855a7e22a48c5584c51521e5c80f42951b3cca12bc2468a90929c1f4a3851d290674d4ab08f107236578d311320eaa92b48c12325657a2a46cf348413525c1e65c87d0f32768980fd3b4548494603cc2b12320d3b45426e9da1253a424081972e6989434bd150165414c410227a5a8981bcab16e8f90f094a1206f28426261caead25f4830aeaa24c499454055b3e424834ec2654144c4c410697a5287a560714a49592d02ac53aae12b26eaea763b81e87d2841e4934540a31a6ac8b20a11dc9944c5e499a3e9a82bd5d027885165812ee10a11f5645908313761c4ac47d7326e9787f1e42bc28c7d09794e409728a83e84ec20ca316eac8b21e513091089ad22144ba7612d1c5294252127c1bc1ac4d9230809095640b2978de318ea26a20e908031ad637a5e4d47945442425e4887f1ad1f27c05c42480a6e46c0b28d83ca2a4188f91e13b214b924c0fe24c4293e25c0f25788991527c2028d91525c8305789f1e414c91a124781262d88d92e3a88a93d12344c7904b2149b08a91b5e426ab4ac21355a444d311a42d2040a7a418928da925096e1234842a225e98902058c1720d691a5150810978b2aca1e4042c690890a468494e09d8fa2151303d43c27a9781f5654d4020d5d4851b2023084849a89a27622a2ab4848485564790798de2263cc9309da2a4f9722268494668830e4d4a0a8e4ec93024c7f44c959e60794a44ad150590b94dc0ee2c86b20d13017d6521449a1e4f82586112913b2529890a1063489e9412442141fc1949f20c1fc2149f26c10a908264654d48f44c27c1224d8a523c0769a92120c5ca0e07212144c8f12926d092ac4d494857c9f2469887989d8f62464983182fabe4fa2a12324c25e8a92127d07090a7610291a125384989f00be8f86e2c63f92606e0f2258a527c0be4294625c8314b06b07912c529064781ac3cac612b19c00c1788987a0d4831a4a12dca9
private lemma k5_13_29 : ClosedState 0 238 (0x48034400080000000000000000000000, 0xb40c8001a40000000000000000000000) := k 9 19 0x3e8414a39361f47508293b28c414972e41bc4248da3e04114119c9d146898a4848d09292aa84b8d320d0704e49d1468989d894a0e80858c8346d3504e4096849011a444956284850425390dc4081b88294f14ec289612123e48d0922610e24d1b19c4250127446c13f17d092269d9462020f210553ca0a36292808de041b1a1bc79424af4ac95095133131505131294544251f052c792544241124ea8289809d1e44b4251f0538fa8aa5613304d142698a344c15e2a89d4553504cc7d1e44242ba3e894a123c92a07941424d132c41f4b94849f04180fe4155519c950212244e92611225a2684b89d1a53301ed3b24c0834851f2460a10d29a850a828982ac8341d3314c13e9f818c534ac0d25588f891a562c89581e53f1274ad1f19c9511f07b41c1841262543d1b407a1b90a2952b09da3ea4906030906908a482ca7e8f841a0e47a1224227649c9e841820d3105d285570a15952b454246aaa121152124fa0e5395208f20c4384789b1e414548c82a1210740424201cb991f1ac3f88a1214249c8722424e4751e4214691624a80730f53d20c2c80794e46320c0ea3c93e8a841841a6a838a8849414a1041d3b20a4980ca2153b2464989b1e4b91090899061bc6b080a763e808357d152369d84ad152368297207d1128d849a265881652b1412768981da2a5094609ca76504751071074844051b09c89f4ec9aa3e4a88289ca2a28241d1b28420e4184fa0a5c92e25a524a081268990556444d391e407924c4790634852d1520e1391642be0f93e0c7a624851511241a7622a8280ec830ce9190a020a989072bc3f92625c8314928244841c8323c6d0a3824c53a96958ce27a13d52441d2112b48c898d623c8325452c44c0874f5712aa958b229609790ea5a5612621d4719c5d2a4d1
private lemma k5_13_30 : ClosedState 0 238 (0x48034400000000000000000000000000, 0xb40c8001ac0000000000000000000000) := k 9 16 0x5a4a88f29d824c5f05f0de3b83e93e89817c978ee8d87984f8f325e96a1e2a220c51ca092f14124645a420994c41c41554ad691e454a4247d05098a4622c4141bc318a34bc28a4c46348d2b43c28291848c8b12b4e50f40407926420d2f1bc51c919268d95e24224e8382a451a5e02d88b18caf48d0f09aa1e8094e09c8c60691852108103b8934844c52b2343cc14c93215150d11234ad0f08a93e43d072a43cc9709329209327c344205214bc27c10e4287d5952b02655d3cd2745422c54820457d471bc1e6688a94bc770f325c3fa3627e4ad0f08a93e1420de43c7700f53b24c9f3cd1328c13146cf30798aba468a91b02ba2ca4649a1e95809a82a6626647c07aa9a1e15322d154ac9f045a3606523408314c2491a12621c8522c0f32351520e53a4211a10e10f1645091a31a329160259e621c49a2a43ca74aca910f14724c1163c8958ca4f81ac9906d0b651819412c850fe4c8de0fe0f22646527d2f0418ca0f220c0270b4348f220c65083214934ec0da04b1bc852641e44c84190a30e2e926919a2578454af0758974fc1062395e9088a91f07d0492352103891f08b454af4ac9f00c62891a2955d00e52123e829134cca92ac4149182929090f4142ae3ba4695820a9584bd052265189b4848134cb9
private lemma k5_13_31 : ClosedState 0 238 (0x48034008020000000000000000000000, 0xb40c8401a00000000000000000000000) := k 8 14 0x1c8b641494a2a07e20ac3847484075896989292568a843a429b816c4b023d055547547c26c12c8091b55c4548da3e4b448412a11f5ac5914b19d390c387f4dc1f56523e95a2a1b34dd1b149010c9928515404874bc11645482a720ba15ea985044b0590963886742482a5612b07526d0915d46d0102bc8b03f45482a720a14548da0209ead61575ad5347c2d62aea9a3e4bc4b4ac8709785f1dc46d2d1390515434ac31295a728490547c7b049a120931d4338b988707b1261fa2a136605054e460426c3da12137574b3a36808c69182745b173028acaa56039a564f467202aba5e8a810e97a568d848d29424a110103f02da9e0670cd7f1fd2b16b2028d92622a1214bc9184bd3124282891a1246d2b0979234553947cb7
private lemma k5_13_32 : ClosedState 0 238 (0x48034008000800000000000000000000, 0xb40c8401a20000000000000000000000) := k 9 16 0x13f07b27e52d0f26e31607519c4141a50f22aa596326c1322147310695882833816429aba3440f06913156c03d2b52456d2d43c25682a4204b1390aaad695aae42a2a3d803d430a790643d5b10f036698b1e8793216f43ca516c4848090f0b196d43c5ac508af455654ac6f4bc20e12b16d2f05b3020b657932204731a61160b6c08468272ad8b64c95e102968c608aae2b793f09591520e4c85d08422a7589b043d0126e9f837a564858902995e1d647aee34852c334508ea4ad5521e469260a190229509040b1687825e3f90a2129689355c7b48c14d4ac9d042a964ad250264694e495a4604293eb195b024d4125eb195b2a4286ab93a29612929649a7e052aca42a5e9292341c18415e348612541263384ac5b2bc9902f8238835b448d772145795210612a9584293e5a8136ab90a1325793a8a815eab84ad7726209355ca58ca20ca912315266a2a80894805b24d634a53f020d8348460d294ac132234af07b4b411a5794291a126d89884192b5544ad390094b9152aa895a7292813a3e84ea6295a4209ca4a50d55010d8f0a915d4f492ae24fd552729785ddbb0b54840ee9c93a17234a2d82e55729e9087a08d132378419b6ada562622f64f8cf94f0a10b9555510c48fa90a569ba2a1252aa4f8a793f06f07b2344fa4a09d1f4a1a429584b4928ea0ce0de4fd6f4ac16f704614e52342413728650ac6027d554fc106aa89f5c52f2528a8212aeac60436748f04290607b20c4f9520756acb555525020d8f5552341d3b
private lemma k5_13_33 : ClosedState 0 238 (0x448034008001000000000000000000000, 0xb40c8401a20800000000000000000000) := k 9 14 0x3587b0790d615748c7b21c4fc12aa789e1af03c3b8fe49817d3728c13b0ca479321f423c15c3b8fa9284c8478871f5150614853908aa6e11e24d2315503592628cd1057a46115555372540f6438a31f424c578ee9589624a14f4dd1b09348c0db03c2ea9626e92824d372769089f92f48d39066c6b21c4984bc6d90e115554934dc21c352c492691a563389b93508715d2f24c823cdb24692a720935cc52d1f4c423c3084d88f26413124a9790e68a922a648ca486d9234950943c43c09358c850ee9289592547c48c8783ea0e05b93223c851269289889884987ab1a3ebc8a589596342412a4c8256369a2a0a361a29181dc6d077195254f44ec0924394214f2dc8503ba724ac9904ed2b21e98941345150479324249d04d89921c5181ed0f07b13c3f83d91e4988d92301090e03e4988f5e411eb9a2a348c24183f89313126e08641a3e23e0934945249290947d650940863284855d0a15047d03489919455424d31214d145411523ebc93212147d092749f
private lemma k5_13_34 : ClosedState 0 238 (0x2000048034008001000000000000000000000, 0x4b40c8401a20800000000000000000000) := k 8 14 0x202a6aa64284289c8c61ec7f03d82247b04481b15d8957c5f08d85636c7f20c07a3b84282f8eeab89c82aa9ca568490f47c050ae26893547c32e958ee3984282fa5a21e8f8c611f43c2783b8be4190e29a04a8ee849155c44ac1ed3947c42444cb50194950f08326a1d6a9895a3e12a2853f1fc9303f84f4e40b684b45483a5e3f85f404346ab87f20c27e2863d92f4b410207942879360931e424814c49a56258224930291cc5903d0449261cc5902b20cb708906311418c3985dc570d24987590e6890a08510e318234732544049b264af12d16d1552b6849136341cc0923187b2744988f8c28784a83dab650412c2bc508c61551a4930f6808498890308c61ed5b43c590469b61472028d84093b36c63062d4b2362592609924c1a48726c670630f623e2021c84d46da4a1a8235410cc870db236a38348db10146cb720c8f
private lemma k5_13_35 : ClosedState 0 238 (0x10000048034008001000000000000000000000, 0x20004b40c8401a20800000000000000000000) := k 9 16 0x11555c9365425e43841d3710f2ae4392620e43d1f08f10708321e41d8709f0af43c83a5e12b4548d8fe4291f1144ac09ea592b43c292b1a0e08314723cdb46c534940ce8783398f45441c21c52a965cc0db1ac27d2b5950f18f45420e9ba4242826c47a5e1654bc871dc46c4088d84052d43c4052f10f25aa390e02f00bc6915c4392a0964790628cb7026c572147b53c1ec454838238a58a5a5687895a36b281ea7642843d3547d2504bc7b1dc50a823e82049284d83385901f16e26c6963c1a43da82b19061b623e4bcb74ac1b63d84ac26d891a43d88f93754c4954724c25e34818c57126428524a98d63d93e23d0f049a9617352cbf93e4ad15023c9324247d6308d88dabe5cc26d8f1255056320c13f29ea493725eb191b43d0702584d1425b893012c50aa64989f43d012d429a2b84510721e4dd9507b09309ac781349f15c16eda995019ac68d651d870932556309bac69092d13c23c102bd84db6634858c9316e4a8ce10723eb192b1fcb50b709503d87a308b524c17954c9d92621c7703589e11e2295e5284dc87aba2ae9f92b49509
private lemma k5_13_36 : ClosedState 0 238 (0x48034008001000000000000000000000, 0x120004b40c8401a20800000000000000000000) := k 9 16 0x27e0af25a95836d3727e83a42013649a0298a6e8a880895aee0a4a6280abe0a4a6e4b5010b596553d2b36c28c0ba2788f24c26eba857a4a2948703308f20cb751d1b0256bf8d60eb63d3124c0ee4384f818d4b13647926a38a98164a994723c4488d9732549311b16a254a12dd1312b15d05917d20c9ba569284f81ec83256b181ec774e49fa3e07712c15c8301ec8f1712dc49a6229e90813ab28f84fa6e8a810910954d5547c8309f90a5180ce9f91e13c93006e5b88f20c23e4ca96b889b80f96e23c6927d130a0aaa10a24c9f2720b214f2dca495320c2c60722057b20c9f47d0705253d22609e96e47c8f15eb19068da76125113236b2a7651c0d68991f07b01b91e2bcb7021a264549f4ec6d82aa50513202aea8ecd82264055d51daf1010a127c27c809b613e9d848513236a3a6e03389cb025089da4a1029693144c10e20e5b9422ca4ec319268a81063391e8da9610723e8a84ed0716346c83202af82b81caca54c25609e184b554c9312525a07b50ca5abe0f612b23e1e8a38d2ceaa64f88a82547b1065a87d0b28af24d2536d0f4d42c69c858ca99060fa4fa422765e452d6312114122429644af24f49f4941ec282ad822a762185fc21c5bb5ea58438b2098ab654c4320d390d0aaa04190e6883e9329c808715c835a423e5ba9698a562ae2625082b2bf8c657895855495a624849ca762624e56d2b22193e8a89296d013ca490a2bd2508545496ab21732bc1dc56d47525310958a12144dc594af2924c84ac9f1592624ac873453943c13558c8326e4ac08351d3d26aa485c4b6821ac641856d4943d31083131095282a695d4ad2146c25a5b8db050a7a50498a922824c52b010298aae42821c0925a93e3e9420ca04766cd12bd1504288321c5242569c95e4c815c9f2d50f4052f
private lemma k5_13_37 : ClosedState 0 238 (0x200048034008008000000000000000000000, 0xb40c8401a21800000000000000000000) := k 8 15 0x951bc688468a51c4478528a08a0a024c841901080b369596e1412024c8931c43d12920a02f96e41aae2524956302dcb54a4829250c420a48d61202256948f225a9085a8a50a10414a114a518355dc5710507f2e45291a26297aba09914a9785283188f0bd8d2498b72d445a5225248d2564c1a220a50aee0458d124c4c9722746912124a1722948b13246b024281bca10850f210a1c49524c4a41bc892940ba1c46f11646826e2d9494ac126a4a1e4c99a04cabaa0868a5e2ee36c66d2f4ad15
private lemma k5_13_38 : ClosedState 0 238 (0x148034008008000000000000000000000, 0x2000b40c8401a21800000000000000000000) := k 7 10 0x509b63883062d9425ba561771a411e6684a8158eed78264438eeb7a829180995ad41018c9914aad8b62ba4da4683895895a5210e2544e49916a9782652f48d0f05b8db4d42dc1a8605891a4a0a4602c932688c79654d455d2b4bd15
private lemma k5_13_39 : ClosedState 0 238 (0x448034008008000000000000000000000, 0x2001b40c8401a21800000000000000000000) := k 8 12 0xa389190e25648c929b614a14acd82555324c3d12f23e25e9188faa613a08b24c4c89d2e424c4a8993452b12c2dc4988793210923c4d93a272344d884e5231394556f1d650811c4c43b87134448c8f90723c9933424643ca112a528ea075a5e3782e43311a49824c14c5d1469590e1422e4b720c24a4555528e0a38bec388486886f70ca38cda5e418909254dc87a5618d4ac0c64c88b454275210319328faa60d14842a208d0d5b54c41e46b4944ad1f58c9f
private lemma k5_13_40 : ClosedState 0 238 (0x48034008008000000000000000000000, 0x2005b40c8401a21800000000000000000000) := k 9 16 0x126a18388a30255551bc5a96e2352f02289319f27d3b06f1632764fa5e9282725453b2dc12f5cc3327d1f016cb71264184ec5b1160ee54c7502d96e41a72918978590a122411a0865ba5e48c8f90612a2841d668817523262a9810a3188b48d672642e49304399a11e26210ab885bace4d4d126406d10acc93221ca10438de2649d1d424c834e41b64c8254c083f48c48d2f21c10a9185a8ba4984984e92a0991cc359421213444a4cd2247509909313223e6884e4713344e92a13224c519722584389782555b144b712641a5612b4d4a081063592a23e0a10f426ccd4e41cc37a564c84ed0723e5b886019a5e129604a2a6ea184dd2925e958b389791f265716542869b812a08434b02b489ba5295ac24fa2a04394230244a5614727d4304fa8653c18159c1ad3727c50c934ac24d1f12b4b553024d891a425612621d4345450c22d814e44ac4ac854b5530aca862865452526246a460cd234224a504293e5a81462d8a4a56439a21315241cc262479b612318c4f936ac93297806b0e4850aa5a9250509b6958b395f28e91824c5290a1540872852b011b028f916a9a52878498b711f26e55c22468a569282d44f4841b411a368792541fc0ae13ca109ca7a2a6ae92a3c8a988396e1e94a14a20e4799a2d5290126258776246903a89e075555390a509d07e23c8705287a5b88a11643c10e9ca8647c571371b619aa609d14ab78508e612b494cd23523020cca8b56049da5641c4ac26eae8c0a563a8831551b513a21c75106b798f48c2752150509
private lemma k5_13_41 : ClosedState 0 238 (0x48034008040000200000000000000000, 0xb40c8401a29800000000000000000000) := k 7 10 0xd20f62655308089627aaf845466b662263faa64f887898a366d81bc9517715c25450aa621e21e1fd5328e4f841c98a1e6da520de1131fd530a9a2628e9593e20e6da820ce0fe15ca10404a118c544405731bc9902b8c636ca503f06f0fe3482983b15c93115101256ab92d1ed23
private lemma k5_13_42 : ClosedState 0 238 (0x48034008040000800000000000000000, 0xb40c8401a29800200000000000000000) := k 7 12 0x8a8de3184b52309343c087aa65289540459155099126878ea1262642649d20c7b10721e00d8759a69da3e4849503393210a8390114b43d2f02644b52c5327c09e9d8848b21215a42944fa521293350941c2041349f13a418a38670a547c1ec772644502185b26413d0916324620ecd82645299a4551b02593e13e5ba9620e46d3b4bc27424c27c6b0b6a581e49913a8d8a614b136808831fc33
private lemma k5_13_43 : ClosedState 0 238 (0x48034008040000000000000000000000, 0xb40c8401a29800a00000000000000000) := k 9 17 0x670ea3488502b86b4ac950850212698b61ad2b0630d68094209490a06703ca14ac951fc212b189582d8851042126d8d23390102121ea5658d1f00723e8be1bd3b0615246904bd1b2029491521495011553d2f0bc3786e1630651328483090a0e13d08675a2a404080a9242a5624208c0d62044284612d0f212b184083592a06a1543c9067584283ad1521250aee9484951f009a3586319c42af68a8554a390628e31a2610210220d3d11354c04a8d69b8ce66a129d81ed53044d5347c4d090a2605513aa9a1e45469089ad206b44c8aa7a08316e2a87f54ca14d44544848990713b454695049f07d01248543cdb041891a1e6d9322760ea14958c91a1e6d84294a3d83c898a9e22622a9785e2022796e0348d60fa2689e0f60f616e5ac84a765246909b8fa508ce25e3f883841d5d28e9793b2149f26c1b646c4543384f96eb48d21471bc24a5b8db1fc991552268482a2aaa3e03ab0e98a560de27c5655528e8984951f033820d1f1ec75ade27a1213e0ba8fa0e037ac641a369d86d84f0fe10750c9881ec550830118d24d90ac388f8fe4f8212348794dc46c4ad15212a1843c84aa629a4fa3e4a8b1884a8e10f52c8a8ba11516cb7284164a54a40de47c8304f22a27e89a561094fd0109f9365dd0f03b0308ba19c7751d230a111523628e338b707d03f8fa4d895041c675a4a14a41b63023d8a98ba8791b5246905053120c0ac20c5b0fe5081850f26c9910f08996e1ed5d1075bc4c42b2b2a1e0de8d99a2522529d91f184794d493
private lemma k5_13_44 : ClosedState 0 238 (0x48034008100000000000000000000000, 0xb40c8401a69800000000000000000000) := k 9 16 0x1bc13915c3e90a08233932099106b284ac8daca4280fd1320e2b94626c2629581bceb1dc2aa4c490827a722c8378ce0328ce139068988fa0e037ac641a364984c53725623e4dc430328a511509ace87a1a234a260d124a8fa0e4f817d4553f19c878459310994e58908a82ce89a7e2c850a1ebb8ae06718c1dc10f264d147c5090e0b21a24e8a124c4d91a098aba45846843c4b214126429a24e84594203f55c12b22c592944e51520e08f90e8aa1e4caa691823eca96e2429c847c908524f813a3f80b6a89322a25090e10a4eca34ac1531148716e9c8242bfa3e4fa2a13124251c8308306b21c1dc9b94695a3614204c85e0f4850fa408a50b89a21a20ba92a924382853727d0f4bc20c9584c88b47c13222d1f0b746d4510f0671ac2f22c93210a5189f49459487822d4527a9182746946c26c136b28ae27d255844bc2ae5ac8b022aa65ac2143eaba4ca4608620e10abb8ae0250f49f49417926419585165154e41269e937027cd15142051547c0d61790947d574a4a4aac8a9887a9223e22a33832832892087ada8a90a4c843c8526c519a212b34416e95a3e43d4f009b345a14bc6149531016e9790a2346702c8832143e9460d14549f00ca3788b19c41a9e4ea428284d875892ac64f88f95d03eaba92a7214614226c4954725e4382944da4608f81e45aa64984947104d28c9f43c25e4289b037a5e5182350f2951b08790a21e21e6154f02dc6d53c6f1165080d21e8fa0d23693e15d4949b45529
private lemma k5_13_45 : ClosedState 0 238 (0x48034008000000000000000000000000, 0xb40c8401b69800000000000000000000) := k 9 16 0x7f07921420c1021c9468a9130950d209f05b1a42aaf216544d631b41b4495044541342f12909d94626d1523e0781b51523e07f4548f85e0ce1e4871a420c414125150db46c5b15c2462d855d2b12b45491a5e27d5d0691010695e5152460692f28a9230bc19c1d4338a34d4875047d09a8ea4ac4d420a9c89893e9786945a55d16d2b4542624541f08f25e9e8a346c0834bc5b04bc7f4ac9ca9e5ad1f0808876244e579034af222643aa6919320c0ac64ed2b1631634ec58c09516d5d5a4bea569481d52912b1052769e8e68f84fca08e60ea2783f86d54d2342411e8284bc9d90a8d89da2a44c1d41a4671394d412b5dd1513941c80a5e0ce4e5051f409f23c1aca11a409e3491217f052d132361585dda7455691a40ce349123e826a8d84d88f4ec6912630a8214f1d44f846d0522609641480a721394ec8fa2a2147d10122499083a4213b246aa905041c9350419d2123eb78c206148c48d1f4e5092740f24246b0e621220a08f4e45909b0f63aa7607d4ad1f16c104928246899074941152d2240c29291e04faba22814f4a54d224494ae8c22c8fa4280ae1043d09231858c9f1ac0ae8991f04f8c626c3d07d1234244f1e41f42653d1cc1bc3e90a5094a11b1ac8091303c86910a909150930f68f93e10a13e499461314bc0920929785b5a52b09793b4548289da128f896827ea592b1ac4da6a4ed13147097ac695a360ce4f40ad5348ca1050a2a23e1f43a8fe0ea23e258e608aaa62d83e8961152365089312f47c6703aa7a3981bc5d11b1f4a30f40e61f4a311520ea988084e515236a595f4bc4541141f52f18b27c4b07d0e651a0a10716d2321422609f41489a3e46c4b092880b2a174851011cc5b1132364d8f211b19c19c89812c5941d3913b07d4148991b4ac6d264d1
private lemma k5_13_46 : ClosedState 0 238 (0x48034040024000000000000000000000, 0xb40c8409a00000000000000000000000) := k 6 9 0x458d10d1116266545350595151f06d0e20fe2984504389f47c57896929011350a14c4808798494931426d92b4a416ab784a49a9b64bd655251b11f023e9e96d655534a4544574beb2a04514ac29554e415d2548d09
private lemma k5_13_47 : ClosedState 0 238 (0x48034040004000000000000000000000, 0xb40c8409a20000000000000000000000) := k 9 19 0x1a426e4cd7f07c1644e452caaa9234a0e054a6a16a9483da5ea980e6959a2b4a1e24a246838b289792328449a1e4d809645a3608b1141a5230b2a924c51b08f152879b61a21121a4db1bc04b2a468a5624602bb020fa1e2ee2651b36c2564a89283720c8d21230fc228ae8781a44caca8d9b62d8212a9a5613704a80634a56c084248da56a3834492a1e08a4951b36c6b069023c45494a904aa56689060a95944144157710954c5722c8701b6358bf89682835a0e9285553513b2568289d9294251f04bc8f9a242569036d290604bb87a9aa5635aa68793e08fa0a4243d08fa121b68786d81aa3612946d0112942577043c8db361c80946d2656515c43c4242645aaee95826581053132959352a4048d774ad574248091b3444ac4950f03593d5951b36c69068a0a11f5e41911f21e0d6849014dc9f24c0ae0e28390f25407a4c84384522c2249f4ac135164499321328d90536ca52bc5649a85484adab12d392621520931a4db0db27c24411648b560d2ca89629230a4a0c212f27c25e429b6bc80d2a5a5e35e5553b23c024487524690a1a52429b693815e438993444ecdb48d070931a22544d421c4c9a206921ca94bc0d29793e8783d824d770d11ed2313b27d0929c09b43c8992b25414e25c6f08f9232642768f892a468490124cd111f11f24a9d887a5e25e28a0969290f414809134fc1052051f10525ed28414832764bd6312912942489a6e9580546904b1168f8b5820d534ac4da1e2be23e4e53b44d3527cd30508931fc53810e23e2d8368d283a6a4a880824a21a764048990520441547020e478d29289d909042a7682a3e0a388a9da269f81a51f0bf93947d0711f14289a6a4f81169f88f49423c438348948388922923490a92829c6f49d0736cab
private lemma k5_13_48 : ClosedState 0 238 (0x48034040008000040000000000000000, 0xb40c8409a04000000000000000000000) := k 7 12 0xf22848311224623e10691a0a46c80916043a1e46d2904542495123024cb50de9b837a029484788949449430a4953948c32a4a8a514294a1208712694a3624a1322344b1391d50536c1644f829d3904fa3e48d0521e24a4c51b2644e49509f2d4d1
private lemma k5_13_49 : ClosedState 0 238 (0x48034040008000000000400000000000, 0xb40c8409a04000040000000000000000) := k 8 16 0x10e8788d9e604510e0890f49343c46c8a9e69a821c6b0631265383b88711250a561e60a0a2a79a6a2aa14eda84949ca46112a3a121068280b6be9e68da564587984ad3524a4480a5584b1a4a7991e044aae438930478b212f15148c8f14124a449e64ac9909b2d409923c4d9e646a2a05950c126448a74ad0908d1294dc9889783c86b4940de79892a5e9893622a0d624d2b05949489058c8d848d7f4e4a91269291e8784484489b09b0bc2243d43c3aa0a6d892824a6d91e2250f022d2318d0703a91e22c0590ea9ca2a0968290f36c1dc6f26418c22c470a202f0b2348892841ac08a8789621e2464bd151649921c084aa258d2b12c0a25a8ea499a21b608a256458b53cc0e20a988a3c9524384ac459e646a2a05288d4ac4b414b3
private lemma k5_13_50 : ClosedState 0 238 (0x48034040008000000000000000000000, 0xb40c8409a04000040000400000000000) := k 9 16 0x1e44589516a0932a424aaf92336c9591a2464386d9628d8166b89b608da824a821c4f9422548b0931565aa6a046c555ac929162d52b4542a4494db43c25421e4d80b23689e89a8a90f28413e3589ca0e43c1a51b2541392820392a29ca94d409b4dd25048c951641362252f24679825444a6e4fa2a0a111279a361394bc8a84549b4c426d2543c4950936c50413e9c8f203b82a8a80d292a0a0fe22d1527c0571e444ab20f254a1e26822426c3b952878da00f1268a88da8e12323eaca1e0b1a868a91f27c7534408e4389302522a2c4a1050509236454950b784a0592de27c872c6a19422724248a891a1e53b1a0e480a5054511b21e9a8919494242da12a2a4480b10946d0d24486b4952b26441c1a43c8aa09951c41422d4712c46c93044a4a04520c8a848c8346c8789a20e4a846c878b252a6a5485a49905b26a31817f12d4125280925080a824951520a9182285891601dd734f41a5253cc9946c5e4a785244513206556451ca90bc03b8b61ad87564234a916428eac8a39392a44b49448d0143cdb0228ea0878b2368115312863a9b605543c0451d52318cb103aa3647c9304bd07212096c2a4615748cdb21cd1024646cdb2345a8f208b22a7988a88ab1a809525991e05e499455390750f34554109c9322824e50916a95828279a2a41c09c0432ad6908ab1a9192a1424180424a8b124c894ac8b04053904153924a91a129588a91b4d4b31311314bc12a9c9314ac1ac2b22291e2252508b08b23408612891ace4d448c8791e09592f5aca0a724a88926412a4c96a8a891812a80a46a0a1208d0a11361783d43c11a919151d50512526208f4c44f4f3202bca366d82587506927248ca092f21c21e21c550db25c1161188f26c04a269265889a88789a12f2e24d5151232b287a7202d1d54126423cb534471
private lemma k5_13_51 : ClosedState 0 238 (0x48034040020000000000000000000000, 0xb40c8409a0c000000000000000000000) := k 8 14 0x27c9111a0494bc4bca912e8d90905489b1229784a44f89b1e440823c30a5213e3c96a0278f609655a5e3cca909f15229c79854a8248a2a1334a50955c4e436c504ac838aca9b9234941529a8b494b4a416a234790632a565027cdb4a412a4fa6a1b60b527c7b0e2b286d931252b9a6e14e1592a41caae91a2a033a56948478baaae91a12054a828092b06108f2a44a4793cc21d2346c9312b2e62562561c43c84389f085350b520426aaf827d35036ad240a5e1160770fc3fb169592355c0fc24649d3f19c38ae60590840ae95a52c0a2a09993e19d29019d7f1fd23424014d8915c1e4b11dd2f46ca11332a213e26695a6212b3442448b51429248a4a08d5a45483388f0359e6bcaa20ab4145442d45754c15f3ccb54d55902a5794d491a728a88289c92548d090a69351734a4f346d1f
private lemma k5_13_52 : ClosedState 0 238 (0x48034040010000000000000000000000, 0xb40c8409a2c000000000000000000000) := k 8 13 0x8084d88f92e6885089c8fa22643d35089a8e6883b8a8a3e08f8969da262568793222612f43c89a6a3d93e1a22a430227c932769281e52f15212b095aae3ba5e4fa1e0774d40774d52527c13b1dd2509d8ee2853527e68a0e5388291f02647741451c51d3f07d1429aa260694d44d507036aa282a3e4f81322348f1dc0968f88f91e02f2ae47c671163b8fa07d1a48f8276a38fa26c6710601dc3923c6713e89847c7d4153508fa0a40423e8290120d2b2a4ab0930aba4a15b2c6aba5e3b89707b055c7b4dc80a5e4ac4bc9582d47b12f2563983755c7712903da6e929264f892849cb89354953b125020ca713e929234ec69048c9b43c0b253a4e50a0e46cdb
private lemma k5_13_53 : ClosedState 0 238 (0x48034040000000000000000000000000, 0xb40c8409a3c000000000000000000000) := k 9 16 0x4ca2a97894811c9914a97a1e09a89310a92850a6287891a124547f08a8f64b850c95a5201f5794a56327607b4a50941c0ee1311ec4da6a978418a68f619c58c2c63e89b5e40f6b19429b80864bc7b09b19d6341c1f43da6294855dc10a4820c4b75d6300d2543c03d8ceb193b1dc4ac136b281a49519d3724d1527c29647c19d3f1b654823d6120412b5952524e12b11eb0a529d8525275041fd2311f08f11f27c7995207713e9d89336c1020fa34ac611f58c8311f3cd350489b60ee27c8312a95a2a04948fa764a5490a494720d352a425cdb13f1374948a8aaa3e4fa0e1e60690ee3385d09323c4d83b92a5488f88f93e2c2504a94d420c4aa568984241fc3585548f065049ac6198ba3ba7e5481ad0922a95a025589792926a2aa0ee2149f122929230a0a7613e928bd81168393327d3f256948948b9a8291a1212a01a44b67c988f623c9f00f2338b18f66da6e4ac9303e83ead2349568a84a412c136b182147b0c6958ee9793e8794e14e0772ac0849311503d92629d0f09b44d352542022b949045a2a43c991012264280ad2910f52421e9492f21422a218a11064ca5625e20498854c1f56b1ec4da1e0430fe50898a3e89a6a4f80ce879150898f623d3b098a1e9788aa824f81d51f24640413b5a47945493344d3
private lemma k5_13_54 : ClosedState 0 238 (0x20048034100010000000000000000000000, 0xb40c8449a00000000000000000000000) := k 7 11 0x4984d8f21544d4a08590bc8d23c8ce12a2182847b026c1928449a820930d290a763cc9708725a03e93e16a9d90623e4a8d212a4995202c83b1bc7b03d8ee21c9b03dabe3020b22645347b57d3504b037ad23d9574ec9f09f142132284730b48d20ec9704f9065a96e6984dca6a5a2da614969314ec09a54a822be15b1f4b703b89a1ec1f4b74ec0de5b94201ec3d4ecb286a49a6a0770b69d92d494a3
private lemma k5_13_55 : ClosedState 0 238 (0x48034100010000000000000000000000, 0x200b40c8449a00000000000000000000000) := k 9 16 0x11f01c88b1651464da5aa389283b91f1434b447c17c2bc51ad295aa651c9f03a85093e95857a4a6da6a26e4949689289ba5aac8aa97726e9c82749b0a929c57426c53aae5086d847ae213620d5703d63caf4c52f01a44e8ee9889680f6aba623b9a60f20de6983b9525389a82486d494256ab823ebca721cc631391bc5d07724a0754e4398c621c8f0b92b20955c412a2aa6a9c8e257a4602f92621e5089093510f4c4928ee09a8f29892523ca3049ad212b09347d691a40e6498929061eca9056a6215a8f92e0f320c4b52b0f3494a32dc4c424aa38ea050ac24c5690b708936d410834bd2b1250b093136d351314bd0f2bc11698811f1dc4525aa29253cc959668d827e9da4e12a15ea9822caf59d23004d712bc5ba3e04ec972bc2723d96e8f83a857c5509d25d391392b52705384595e2aa4615e0ea2b4b746d3502555724c2aaa38b72bc14e4983889308713ea38b72bc2dd1f4d40254631262e88f22caf48c2a48fa5e9085b8a315e04a0a34ecab8ee1354ecaf0d22c8578348b20d22982353b1b63b86a04d42528c5a9260631265c4908ba2d4af054b123491e12e1123d85a8ac9395c49095e12e69a3e92a0e11b24a1552a226a90af68f96e29c1231230149314e27824d21091926a192557413e8fa9611f2dc12b24c3baae91848d2b09a9216c51f4ec7309192647c8b0a893147c9734c0b74848d8b600aa769085ca4a498a128c504288348aa07120c4950f1b404a0e2a1ad206f46c989323a95e0a21b424c24cb746c184348518fa18524aae8da05a46a420a0baa0a8518fa06a46a6254a0a0b74ec0c492a54aaa2ce9c82bc554d5230af25e24604e57f5752325657a6a25e96a1e0b48f25a84a85489957412a54ae24ad4146d01
private lemma k5_13_56 : ClosedState 0 238 (0x48034100020000000000000000000000, 0xb40c8449a10000000000000000000000) := k 9 18 0x57c2745aad22a24c8a28988b48f2b1a6e06da62585694ac27c52cb0a569c80f2a984c83ac791723bac65549f057ad252d2b0870518f22bc990518fa1632da3c96a4f85ac4c8f248aa22564fc4c48f89889f5cd7111f59447d354e421c16327c43aae3b84f8b747d214bc25647d8909aac25440572bc69b029caa62da26a5b53924297a460470ba4387b03d87d58c28d2f0a989e9235c4af1264893227e50c2fa908a2a469b92f4e541028ca14bc16cb0a56087039a665749f2bc282548132c39b69b926928152a48ee12225c0daa490e26e4995e9084383d87f1164985696e0730f64c84c89127cd309313e578116568b724c4f92e8f899856ab248422a2625458f0336048703324caf04795a69a468285344f49ba824bcdb04b53d36c15b296c4a7a50d235c40ba4b4771420f214149c7712f1fc9d11f24a5484981523d9262047f2d411ea092e7982aeb4a6a48c2bc75aa20614d40c29aa62584a902a5711e697a92568408a914d282142978fe13257a568d817326ea48ee9792309315ea092d09ba6a2da9182c6122a2a5e2da91aae3b84886d85c52f12748c6d023d2f36c9d26436c9312b27caf455010a9026e5485692e49aa68f82dc48aca92896896a4a0b6a18999452720438bea9a5a8f86d8495712a45aa7e0ae09c9455dc5721caf48d09
private lemma k5_13_57 : ClosedState 0 238 (0x48034100040000010000000000000000, 0xb40c8449a30000000000000000000000) := k 8 13 0x1072768f82547748c25e87897a2a22a2021263dabe51c13c2154901d8a61ed1322a9d84c5154bcd327c2264553d04fa2a9880d42a94226a4a8f224a3128d84bd1b1254900fa4f8971651356420224e9e80eabba3ea49254ed092dc4940ee4c4b1a5e48d0f026e989014ec2e23ca6ab4a2a12524e9da125383b8509591e4030ae24289f1bcb904280f4410fa5b81545c9063b8971bc0ee215130b94549f04549f12c3e91e9d81652d24a24a8d896a1e79825c7b21e262564794d4a3
private lemma k5_13_58 : ClosedState 0 238 (0x48034100040002000000000000000000, 0xb40c8449a30000010000000000000000) := k 9 16 0xa987b2541065b88394e20e26c1ec4196e29d7911517927a9088a9134c56908da0ea48d206512a5b85d00f61da2a44d3124209a1062083a9423f82885789d0943292acd84184793e3e8f20d207d5e4790a3202ac8b212e14e2bc75083909172578838849076aca721410a578a71740fa2588a91f0508d6959471d40be13c752b42bc832dc47c9b84ad210b71a68fa1222a8382b4a344c4ac8aa024f88a884a420830dc17c8f88f16c09e3492e5b82f8809091f4a308093e04f4251f34c7b06917222a46c8fb1e1314548d91f4dc0aeafa8aa56908c0a9a2b8684acac604609f2bc53ac6484236578a314ed98a607715e14e2bdb358ca68d222a2a623641d9b1156056329ab88669d81ec7709587547c26c8f01503c8ae4aa7e5b80f20f40a69090abb8ae0f209e848d25784d82b50922a3494e9183c8485771a41eca31362be2be3d847d3529a1576ac51d211a4b744c809e623609746c52d1311312127d155a405189b15c1092a2e84a8ca07b1065b820d1529c692a42dc80811320e4196e29c690a7244a916541
private lemma k5_13_59 : ClosedState 0 238 (0x48034100040000000000000000000000, 0xb40c8449a30002010000000000000000) := k 9 21 0xeaaa891a624dd0f2120851423f8978831dca302d2aa8ea20d072125382682b87b1e41541344bc67022a5254126aa78fe24e57876164033ac6268fe548d209593149c2f1f40e418866c2ba9e1bc3b1d4a10830fe21220820c3f85e3e84192b1090960590762e84520c80a7622679946428404a381ac5b4ec850692763d82bc5912d1412762f8751a44ec8520c18f28e3a9014ec226349593cc1a5411f41a41154d4798d22144d479b1e1780ea0f6ddb1a9d884915554798b65092e01ac830f6b7a3615a1424187d5a40f6276418d20831a42e94209daaa8a90a548d496120213d1149aaf201aa7647c455a47901e53d2429da124a81f8508ba07d15c3aa760a946c4ed0922a3181ac3da0e4241d51513c0ea0850b62f84b4ec6b4fc8f08504f51b14f44d691a446c8984c48515ebc9591e427e0f6999234ed0926cb7050d2106f4c5631210830fa98a562d212a11e1f47917237a3e16e34c34c5ba7a11f266b192b4840311d53d4950914725613d51c9596e0432143b9468982dd1f07149507029a268089291f058c774949591f43c0f619c4f0988d2098ac6019420fcb714689847caf142032a26b4a9888a0b569058498b4eb48d21422ae47d3124254a2a11343c8aa029a80d6b5a422b2057936b194b1494ad31058c775943aa4a2b296a1e0535749a8b1837a761062ba5e4791352a44312b21ecaa620c7969172228391e5514542a49a83b8428aa93d5b49d8f28aa02978494a304192b0908d212aaf8831ac4d96e89896a027981491ac3dad69090101065493b1a403f832548d25096e12d1dca344c2842765b8db12109a8d64c5631075c5691a5155049f
private lemma k5_13_60 : ClosedState 0 238 (0x48034100080008000000000000000000, 0xb40c8449a70000000000000000000000) := k 8 16 0x10715e0fa1e846c89a8e36824a24e35906236478ca1f4a90551391b44c49c8ea50846d7502a52127283883a025788d9424a80d7b36b5a3eb88264930872846b1362262a20ea1410d49f5ac3d8d623e2d852ca136d0711308991f1ad7f11f4e5151134042a2bb811e418675054746d35024ec48c4ae2e287521418c2547b0952124d8d20570ea8d893a2a424af0690551bc32846c93a0220c4f8ae33e33e3d8249363a82543b07b1a41f8c217827e8491b2b422a9391b4041423a88491b2b41328389694546c8aa02c78b61454041943488544c2ca20d0749c4fc4e48990927d1f5340ea8491b0bea260d28da8e08544d394853b0a90ac90a0ca57a4a08f4948aa0e0f652c2424fc4303b09f10d554ed1f04954151d1b41406f15c3a8561cc26c2283313b1211f42a52d1a413c0461e93e4985e4192846b11f09327624aa385b53b0a9535891a436c23c92adea0a360afa824b51b404f3
private lemma k5_13_61 : ClosedState 0 238 (0x48034100080200000000000000000000, 0xb40c8449a70008000000000000000000) := k 8 12 0x20e0b220e44a3644c4ac2048345446c2142151507d41c8da760fa04b0b29590a828f32e411409a2d8a10f40c44085087a2e84ac4b03e942338f31b45cc236b188391b5cc15d7d4ec4948da0a02344cf3214990938f22aa24e3169d90a2560de1748307916caf05b24c6b027c930c29d8fa22602f0aa2b8208f6418f32849508702ea260da9288a020c6b262a4880a5a9782382f82c93e41a7622646cf321411541c2f02b8a23f94206603f1744724ca9
private lemma k5_13_62 : ClosedState 0 238 (0x48034300080000000000000000000000, 0xb40c8449a70208000000000000000000) := k 8 12 0x3691e0ea07542480b364982d88f89609616c3d12b1b4990ad10716c4394214e5c81ed770ad172929151050a11395f482a2a31613e285090a14551f04187b63d134ec21c23e2d88f12a568a105b29d23047a4a0995142e52524682835810e4c8b95949daa227698a2a9790a24205c90aa882652b47d1511f08fabe05507a50aee8980f4990a58fa254a145480a6a0568994948515f16309893218d774ad1f4141264c82564e5772be89942a08fe0961263d81041055147c54c4d48a84f89347c4b1f444c8311e4c84d426a48c3747c4e53b4541394ed1f42424633a265088a921004aae18f1153b02556c5b29c79
private lemma k5_13_63 : ClosedState 0 238 (0x48034100081000002000000000000000, 0xb40c8649a70208000000000000000000) := k 6 9 0x329120e6cda420448a2174955342469a9250cf91e27c4504b4db23c1fc1248327c65032a460164192a3480d25689f0d411e4192a5084b52323603b4bc2a6c4a764e51501ac3717c6ac45480a5e4144b22485
private lemma k5_13_64 : ClosedState 0 238 (0x48034100081000000000000000000000, 0xb40c8649a70208002000000000000000) := k 9 16 0x8d84f86611cdb0a70b188a0fa7600fc99594450429352b46908f92b12c41c8992507c1993ea581952504c87f10a56a0a08a2be0fa76b986d811e6d83b624690af11ea0a460978b24488f09a03250812f2461b87336c8f09528469107107484086978c7a568a84d49d8968993e09a0af4ac3b09191e6d90e09546c4041941b8921cd3b11524a0fe4bd2b1152264f90a4c9060d20fa11f5e47f1124f88f0a99424382252522a22ab583fa3610758c27d2112107f44d6b08f46d7301fd2b5fc4953f04c8fe0264789f6ac0ad10a348991fc4fae6a58660450421b86712f0260790c2cf92a28469012c1cc430fe3489d95e328494404651a4ad27c1144a90e0809491fd2b0124db46c2e2b1a76214692648307908907e19f2546913241810a2c95e28e54c25a5786db721986d8214db0dc39b3e3484193208536c098ba47823c5114243a4610e1cc21c2148326415c15e2490e1cca111c6b0670c213b454850fe03b08e20d2b21c48ca084842b52b16b46c3b0418761012bd2b2a6358202c983fad20c8963483981cc3f8d23288527c2764ad2115d810bd809e3490e958399214ec3b09d88faf62429595e23c1123293e3583989591b64c4b66c1351a411e39932328b29551132367992320a4284288d92b15c95534930909251fc484db2361b610e3588e0b217719d2b11504b0763288290a4f8899e60891fc47812c24c674ac798d205121c2106522a44c9f07c14e228798d22388285e4a125abf88d9ab4bc3352c22620e44d3908526a808b210123cf30ce91802b224850a10bd2f02b90a4f8a5835a8214f4ac8d9b611b53cf30a125a978fe09f11e348054a11b424e358332140da3587f254af0b9a2636c49c6bc2f4bc6720c63
private lemma k5_13_65 : ClosedState 0 238 (0x48034100080000000000000000000000, 0xb40c8649a71208000000000000000000) := k 8 13 0x7307f27c056478419362488083aa9212627c59027a460ea4ed491a4850288838d24789d905034a764159b24c6d03aa6a4b41129a92d49c0938d22a9069e84ac07ad212b27a1d90627d151690a48ea2b53505b4e50703aa468485fc350794f50528449c9c8448634942563983983d4942623aa468285692b46c2723a80646f27d150a0a3611223d15404990750b78ea27c6b048d3b2362890627646c9306f1062b40d24189f45482890a129e88a9090a0a362460b69da2a4246b06912f1e448c8523d0116b0aa9676bc9782a83d604212c5a923580a2359061d4a14ac27c3a83f87504f8755dc4bc251bc2b5231ac15c4f9268f92a04e256358631071070ae9d90524c20c9b01329da0a41c6527cb9
private lemma k5_13_66 : ClosedState 0 238 (0x48034100000000000000000000000000, 0xb40c8449af0000000000000000000000) := k 8 13 0x25a4395209b2752f04b8810972653b04f93a97a2a027a764989f12e8284589709d12e0762744b8ca13a2684285d04293a2a44d112118454a912e2ca868384983e93e22a10a1dc571070908934547d0712b49f4ec1fc20c7713109a0958964294e1dc81041c82aca42842a5a4380de118968fa3b93e9789d88512f43c8d9e65188f85189b047c4c8a31fc1a4a74ac839268284984393b10f2c24846929d2309910e089085264468de21ca709f8de4da5e69816485095805095896428894bc6f157051aa69090f0879320995dc6903582b9164c844952a9a4623e08964c1311516c4949c8a493141408512d954552b4bc870286348995f4850ca41c8d88aa7628e0ba2b8548852b414e3490682926032a728f83b8654544ec0d632a1e04b275154bc2a44841e8e21591c40f4991950527caf
private lemma k5_13_67 : ClosedState 0 238 (0x48034000000000000000000000000000, 0xb40c8549a00000000000000000000000) := k 9 18 0xbe308fe1ccad0a10a120a41d2309fa720ea246c094289844c82a6612e20a9da9e8f848c114508d28484eca110a89847d4f12f285154ac5ac2d6348791d406141c690fe0d24b95a12e58a424a88988982f90522a519534ec44c12d5a51323e9d8762267581340fa2584e53b23e5889895a348a144c23e4ea2a06914289a029a88491522610952c495a511358c2768991f27440427634a265882264490a5289602b51f24ab1a121428a9010ac28c1469d91320c405490ed2b03f27612e4a5090814141a48291527424c27634a2658a424f8ae848c930ad2ac2ac7714e958558538fe20e094923605071841465548313b4ad154848106902b2643382595628c544b0901226424b710929c43c10a5b8a31147f0c091f41c07f5dc12b58c770fea994724c97a1e27647d1505b94247d134d40d20596050718412641a2a9092a051a768984bc8fa9604b4bc9babe2764ca2a09b4a50f13d24a4042ae0ec8344c5a5150a5a1243c8aa5222a9780f5135052b00b21ec5babe4ec4f44c142ae81624984c942ae87a8789b92b06709b594a108111326eaea7613d4c454d7947d154d407d47c47db712f20d154849f2d40142bb96e9582940a4a12dc0a113d8f27d534a42043b82345705711abf8fe09c8b38aa0b728456a024dd7f1fc8faa6485234240194454d57926413e979232d45948f85952f23e26e91aa60252b2ac69b91f27c27c91a029a80aaa9a6a48c2a69a8094992724a52f5948fa5650a2a03f2660f6a78a48990810410e64c87e16cad0992c413e1f94a8fa0a5981264fd0723e8284149325a9184981c4a143c14f0fe1dd5324c55a0a0bf8fe8991504387f43c8a92629d234ac24c87854d1521e82821e3f92629d2315d06102287a0ce20c55225052260a358c146538ab23e95a2a9090223e010e2052f19ca14ad152ccb9
private theorem closed_5_13 : ClosedState 0 238 (0x48034000000000000000000000000000, 0xb40c8000000000000000000000000000) :=
  (br 93 (br 128 k5_13_0 (br 130 (br 95 k5_13_1 (br 106 k5_13_2 (br 99 k5_13_3 (br 102 k5_13_4 k5_13_5)))) (br 132 (br 145 k5_13_6 k5_13_7) (br 135 (br 121 k5_13_8 k5_13_9) (br 137 k5_13_10 (br 138 (br 80 k5_13_11 (br 87 k5_13_12 (br 143 k5_13_13 k5_13_14))) (br 92 k5_13_15 (br 68 k5_13_16 k5_13_17)))))))) (br 95 (br 121 k5_13_18 (br 145 k5_13_19 (br 130 k5_13_20 k5_13_21))) (br 96 (br 137 k5_13_22 (br 132 k5_13_23 (br 135 k5_13_24 (br 131 k5_13_25 (br 138 k5_13_26 k5_13_27))))) (br 106 (br 90 k5_13_28 (br 91 k5_13_29 k5_13_30)) (br 99 (br 89 k5_13_31 (br 83 k5_13_32 (br 84 (br 130 k5_13_33 (br 145 k5_13_34 (br 148 k5_13_35 k5_13_36))) (br 87 (br 141 k5_13_37 (br 128 k5_13_38 (br 130 k5_13_39 k5_13_40))) (br 90 (br 69 k5_13_41 (br 71 k5_13_42 k5_13_43)) (br 92 k5_13_44 k5_13_45)))))) (br 102 (br 86 (br 89 k5_13_46 k5_13_47) (br 87 (br 66 k5_13_48 (br 46 k5_13_49 k5_13_50)) (br 89 k5_13_51 (br 88 k5_13_52 k5_13_53)))) (br 104 (br 88 (br 137 k5_13_54 k5_13_55) (br 89 k5_13_56 (br 90 (br 64 k5_13_57 (br 73 k5_13_58 k5_13_59)) (br 91 (br 75 k5_13_60 (br 81 k5_13_61 (br 105 k5_13_62 (br 84 (br 61 k5_13_63 k5_13_64) k5_13_65)))) k5_13_66)))) k5_13_67)))))))


theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1.H2 := by
  intro c w hw hcent havoid
  obtain ⟨hl, hr, hne, hwb⟩ := hcent
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · refine use_word [(115, false), (122, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false), (113, false), (124, true), (114, false), (123, true)] closed_5_5 (by decide +kernel) (by decide +kernel) havoid ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hr, hwb 0 (by decide), (bool_ne_eq_not (hne 0 (by decide))).trans (by rw [hwb 0 (by decide)]; rfl), hwb 1 (by decide), (bool_ne_eq_not (hne 1 (by decide))).trans (by rw [hwb 1 (by decide)]; rfl), hwb 2 (by decide), (bool_ne_eq_not (hne 2 (by decide))).trans (by rw [hwb 2 (by decide)]; rfl), hwb 3 (by decide), (bool_ne_eq_not (hne 3 (by decide))).trans (by rw [hwb 3 (by decide)]; rfl), hwb 4 (by decide), (bool_ne_eq_not (hne 4 (by decide))).trans (by rw [hwb 4 (by decide)]; rfl)]
  · refine use_word [(115, false), (122, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false), (113, true), (124, false), (114, false), (123, true)] closed_5_13 (by decide +kernel) (by decide +kernel) havoid ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hr, hwb 0 (by decide), (bool_ne_eq_not (hne 0 (by decide))).trans (by rw [hwb 0 (by decide)]; rfl), hwb 1 (by decide), (bool_ne_eq_not (hne 1 (by decide))).trans (by rw [hwb 1 (by decide)]; rfl), hwb 2 (by decide), (bool_ne_eq_not (hne 2 (by decide))).trans (by rw [hwb 2 (by decide)]; rfl), hwb 3 (by decide), (bool_ne_eq_not (hne 3 (by decide))).trans (by rw [hwb 3 (by decide)]; rfl), hwb 4 (by decide), (bool_ne_eq_not (hne 4 (by decide))).trans (by rw [hwb 4 (by decide)]; rfl)]

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H2.result
