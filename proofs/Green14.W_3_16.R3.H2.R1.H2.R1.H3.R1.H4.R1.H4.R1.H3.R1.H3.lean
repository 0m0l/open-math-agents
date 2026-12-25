import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @wholien. Outer symmetry verifier and conversion adapted from @GusEllerm #357555.
-- Explicit tree for x = 87, blue 85 and 81, red 82. No lane splitting after collection.
namespace Outer87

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
def reject (e N g r0 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance e g M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let clashes := Nat.land (Nat.land s0.1 s0.2) M0
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 560 z.size))
    Nat.beq (Nat.land (diffuse 9 clashes) active0) active0
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma reject_sound {N : Nat} (hN : N ≤ 279) {g r0 height code : Nat}
    {s : Nat × Nat} (hchk : reject e N g r0 height code s = true) :
    ClosedState e N s := by
  intro c hn fr fb
  unfold reject at hchk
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
  rcases hs0 with ⟨fr0', fb0', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s0.1 s0.2) (tiles g (low N))
  let active0 := Nat.land (tiles g 1) (low (560 * z.size))
  have ha0 : Bit active0 (560 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have heq : Nat.land (diffuse 9 clashes) active0 = active0 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (560 * j0) := by
    have := ha0
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (560 * j0)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 560 := lt_of_lt_of_le (by simpa using hx512 : x < 512) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_512 hN) hj0g hxpow).mp hxm)
  have hct : c x = true := fr0' x hxN hxr
  have hcf : c x = false := fb0' x hxN hxb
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
    (hk : reject e 238 g 8 h c s = true := by decide +kernel) : ClosedState e 238 s :=
  reject_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem part1 : ClosedState 86 238 (0x2000000080000000000004200000000000000000000, 0x80000000000410011500400000000000000000) :=
  br 118 (k 6 11 0x40439c7923215715e65d050af4647b08488541447484a324f821463ac60c6114b3a4e1c6758730f907139c594cb19f444d72ac2bc37ceb0f128a4145a91509e2e2baa1204f9d6b588f2145ac9590b58493) (k 8 15 0x2b21131de7b95107917e908910c729680986034b2a5f8438df10b404b524c43c2ea8096a2963c92d33c11e4290910b0e42fca68871be42c932ac5643bc8990124c3fc228b08912424049333c196174214848d2918899261de17e3188a9011971dcd33fcc31471ce32c2ec67873afe4fc65a1258423c5f8cf214ab0c51a61d2308464694043943dc778e51a4c127d050928fd1de4647504ba063645d0df24c3fc3050527c3c41e475079174c30d70eb19e428c72ad1d1590e52024f84ac65887901424691252c258c848ea1f23a47787551cc312b24a474a68698b51144b45d33d291072321228988291521a534930e71b24f8be8729c61b231c729f218a364752ac29a555091272fc594d32c61273e53130d11)

set_option maxHeartbeats 8000000 in
private theorem part2 : ClosedState 86 238 (0x2000000080000000000004200000000000000000000, 0x80000000000010011500400000000000000000) :=
  br 106 (k 7 12 0xf108724498842463a622446904b8ab0c67589f88f49c27c405673fc2fc55a266c86189127a464254d71c611e59d010bf44d0316324e18e988938eb1ae44c48a467385549120213a42c43a62658bc96307712e3a8938c52324389f0c74c511) part1

set_option maxHeartbeats 8000000 in
private theorem part3 : ClosedState 86 238 (0x2000000080000000000004200000000000000000000, 0x80000000000010011100400000000000000000) :=
  br 82 (k 6 11 0xd25c437c35c638cf2bc2bc63a2217638c3f8cf39c790931ce222b19a62f62cc574c517b3fc85852cf12168e837d6516539d632fc52c5d8e314b32c678d31ce15e39c658d942c830d319e31cab) part2

set_option maxHeartbeats 8000000 in
private theorem part4 : ClosedState 86 238 (0x2000000080000000000004200000000000000000000, 0x80000000000010011100000000000000000000) :=
  br 70 (k 7 12 0x14a39cac8809aa2223c4590950728be1ca478b31a44b473a5220233c738e556424c818e75c43546ba22848618cf0ef24c564d9206b08598cb0e91ce3c5850f126272892ae21933652115527a5e48a88a8ed4ac51583444c7) part3

set_option maxHeartbeats 8000000 in
private theorem part5 : ClosedState 86 238 (0x2000000080000000000004200000000000000000000, 0x80000000000010001100000000000000000000) :=
  br 88 (k 8 17 0x2d63b4ab97f1de1731c676a4e10537c6b87f8ef19e4289b8770fe23c5e4ef44459c9b9ce3c83bccf13e25a444778fe29244457d0525a464948afa7a6b8c31fe1da9389b96718521437c7f8ee0fe15d111e4d31251031d6898d78913bc414aa9c621634c3b8b3a066f92e19e2ca3952308f2be395111da2020ba89aba07f57c8c8e65581a4488a54b43a476ad22161ca38cff21eaa9061da10eac83893720244d030ef24c1d435c5718e1de319834444047e8ed32c8d) part4

set_option maxHeartbeats 8000000 in
private theorem part6 : ClosedState 86 238 (0x2000000080000000000004200000000000000000000, 0x80000000000000001100000000000000000000) :=
  br 100 (k 8 15 0x2363ac4fc6b89f34c2bc2fd031e244471a4e29e49ca295921abd8699fa0df1ce898d71c64583a9272b25149899622a1563689f1fa10621a49c49d5929e698419133a45442950b454e71071ae1ae8794f11320e35c9f11e4984f87c9ae2265988f10f11e7184f88f22d110e911322d030870da2566788c9553fc3b433a9e32e5bc9f32cb10f712520e8d89291326e464749161f22264dcd911940cab1850af1b52b0a52f24c50b31c3dc598988cb2fc478a4875a627182bc678f24a438c8f4ac3c47487391e2925f4c297e42d1311d1a623a4c51921683898874aa21166983e43949c5151959c85) part5

set_option maxHeartbeats 8000000 in
private theorem part7 : ClosedState 86 238 (0x2000000000000000000006200000000000000000000, 0x80080000080000001100000000000000000000) :=
  br 111 (k 7 10 0x4544148e87f41c21ca393714726e4155140c19635c8392226e56ce948c1967c891aa22463b55f4ac4148386b92d1ea32d2334c1d4769232124142b6404f94ac2044a8a6a422b632d051b669a4e28e19624e7192b0fc32c6c9035750b) (k 8 16 0x1b61b638c870888c921c7f0c91861c6698b79b6478618cb13f36c9f07c8718cb1f432cc31da23a44c8b1fc1aa848699da478888d50eb3b441cc32124f9ee26e48c959090f746c75859ccb40c52c2149f12a12a7485a9b6395070e50e930c848a38e54951309f1028587687693720441c9b92736ce30c91263b46d89392b55c4ac899ee20217c3fa0e7c99e1c63646a8788eb24624a7c8758d51ca888fa0f122a3a4c90e53e4828939aa4586a8a79d224651c889ca6189f9470e520612a7b8eb1c64287bac27697e27e53c2fc3b4849964dcf705f1252de4386a91105f3b52b0912fc9ba1629e4dc494bf40c2fc6786193e8383e472a4a23a444c32128998e28e17232c679131ca3dc32c89a3a48c4fc21496a4e7c895927444c30810db102678899074fcb50810f55fc3e53f4241eea495b0f720e46c6d95b23c41c9595b27c1ee959072fc41d7f11b20e9f9da10949c3b475a0e2129591b53cd7)

set_option maxHeartbeats 8000000 in
private theorem part8 : ClosedState 86 238 (0x2000000000000000000006200000000000000000000, 0x80080000000000001100000000000000000000) :=
  br 115 (k 6 9 0x10e4dc1da3e507076a32b384791157d1b07f0bf1aa458678f140c4447695931c38c418828835cc3b44187156c9b9f22b653cdb49c1fc3647883faae9388495d4644945a8c742d13) part7

set_option maxHeartbeats 8000000 in
private theorem part9 : ClosedState 86 238 (0x2000000000000000000004200080000000000000000, 0x80080000008002003100000000000000000000) :=
  br 90 (k 7 10 0x21e1e27f83fceb32442c9487494e24e514a7a1e32a53d071fe6d8918ad92926a6d8408f1354d71290c92523d46047a9f290884935204394848f5304cf10722625224a938848e94d4c108394f59c4a4ad96f21689a222be49c42d133c4e7) (k 8 13 0x24e2c631c729fe53cb113712943c938ff3c441cac945067a0a9393f10b0c139d4f0608f933c2c4828c138cff1143946a86a92e1fe788e71291f2484608739620793551157430432cd953c7d1050ff10b5343943ea0a588235051a4408408e52461ce7f8728c097f2050b564206718f51ba2be40ce50cb13e40cf10c11e2244e74a43d457c939e213e6e8af9ae0f2638e512704f57cd50e309f35c7298a88831c878f142c4447898a2be59cad9fa7ca1219a23648c469ae07f3e4cb0b10ff2be72846a063e442c8133c38c75913109176408bf9f20ee18cc0a062fe18cc0888a7e44ce539c3744188d3540e249c91a421b241c910f72ce41c9393f29e2e51136c36c3a46da0e3e441c9f94f39c19a939c61f26c8ac8f50f5204f705527e53d03324a7)

set_option maxHeartbeats 8000000 in
private theorem part10 : ClosedState 86 238 (0x2000000000000000000004200080000000000000000, 0x80080000008000003100000000000000000000) :=
  br 97 (k 7 12 0x12b14943c488a588893f39d0516727e9183d473a7e53c4fc898ad913302919ee11a8387b83d11a87a6a0cb24640ce51ea0fe7c8659073ac32ca78eb39c24cf157c44c7586d8eb0f935d0f0af99644cf70b11e2445073141ba324889d639c2065cca708f44ce910f3c527) part9

set_option maxHeartbeats 8000000 in
private theorem part11 : ClosedState 86 238 (0x2000000000000000000004200080000000000000000, 0x80080000000000003100000000000000000000) :=
  br 111 (k 7 12 0x42459c7b9922263a484a1649c20e918ff0cb42c1927e8791d20f28498e2163fc8390524622641ce739448c879070fe42cf92c43e42c52320a1624a48298a19631d0b0ff1f22c482abe1ba414204f749d2112321e2c44850510318e44c83a161aa414c52443e45150510720a6295f11312b3e45150742c36c8683d49cf1) part10

set_option maxHeartbeats 8000000 in
private theorem part12 : ClosedState 86 238 (0x2000000000000000080004200000000000000000000, 0x80080100000000013100080000000000000000) :=
  br 96 (k 7 12 0x3fc4242c2959ca11a74a520b524a6c84a9d218e7aa3a24a1861ce928b210f40c43c4195eb083bcc352c3bc2049f425051610f531cc91452b22ce5643a47f883256468b8a0a8488392b1074f44acf506b494c712b1094fc87ac224a39c83a967684ac92a5256432c9587b3242c2af8848f52b2929020b643c7f86592b1d649d091d535) (k 8 14 0x1031ba1da6383d4ed36439c6e90b3e43dc858e30f5126959571593fd0908196a20a3c85399a29240cf91250eb1ae768f926a6c8758e51ae40c49a122921b640cdd14938c374829de166898c2b0824e44d0935411a2d50919aa684689f96a1ea74a520ea3d42d446a127687a99210642c424ef1133f4f90ed0cd3a44143d4b517f33453c9b9ca2ce2d48288d3b4414469d284ae21da2262be6b9c60ed2d50f05aa1e57cf90c90f92d449d2d127414cd5848106f8ed1ba4d5810959ba4d4cb0b0a3a515030d71ee11e6ea922163148512b1924748593d26a24a0c73d4ed14553435c47a6a8c8ae9254dcd912921e5f47689e88d474529350c521629d571752e26c83c88d26e0f2235353d4e915705aaea42c629350b53d50f16124a3d5053e52107692d1ec30c768d21865286f9251da6c8778528ed2cd090933e491)

set_option maxHeartbeats 8000000 in
private theorem part13 : ClosedState 86 238 (0x2000000000000000080004200000000000000000000, 0x80080100000000003100080000000000000000) :=
  br 88 (k 7 14 0x3fc949350e91f28787fa0a48c415371921c635c8c87c84d56c30c1e50944c2352511d216415370ff20c3f49b89f1f26e86e8852c216ca74b44142451914e1fa3948d0e31be29cc90fd1226ea060df14e6490910726e4f4929090fa244fd0929927c88291935440c7c8f71fa6e99631e21e414235251ba4f48cad6216528849251fa465230a7913494c92b229e3acc08834d4e7) part12

set_option maxHeartbeats 8000000 in
private theorem part14 : ClosedState 86 238 (0x2000000000000000080004200000000000000000000, 0x80080000000000003100080000000000000000) :=
  br 128 (k 7 15 0x5647683fd271eeb08969622063fd090ed0973bd570551869a82c440a5a8582fceb0a730ce70fd1ce42d370951ce25a39cf90791ce7693559c0a539c17d2d37c29e9490522639cc30e73b43647394e74839c828a59a66f84296a0ea24e59c8114a3fd090399fe769662ae2264f8ab926256b3885a6e13ea78668a52048f) part13

set_option maxHeartbeats 8000000 in
private theorem part15 : ClosedState 86 238 (0x2000000000000000000004200000400000000000000, 0x80080000080080003100080000000000000000) :=
  br 109 (k 6 10 0x25c7687318624a3d48695e24e25c5790d37c3c49f0dd1e2778938530cb22c16638d0f1a625cb50b512e2fa699511e26f88c94ec187f83c9861de34cdf11d1eaa787a9453b54d) (k 8 16 0x2be638a711e14e7796208f2d43dca70bf21e3d5251d66487a8eb3b42fc698eb0eb0f6779470ed3dcd51371f218e7685f90f1ee31c1ecef48c9a849ceb0eb43c32c5f8d33dc570dd1f23b4868538ef4b44d4779965945950351c23432c37d2d1ea7889193533448cb557cc30659ba3c4718eb0eb1ea3dc9a86ea3a6182fc479ee6a829c5f90721e409da24e21e2fcc53e44041aa888889e2af9de4982ed370c32fc7183ba3221233471a6a1627e88885a8c3594d30e31b235476852a223e46f87c9111da5788a8ed1c6538bc97d1f20929a98e1fa1fa5a8d31be3babe22a3b47a90721a4dc1c6848c31233b52702a8a2af8929150950da57877465710f71c64043188d26a202364404ed1de8d86188d1de5da9a7f846c41c7790f11d31d2330c23630cef10f3ac6f8619ee6a83ad0f0c318a57c7ea560d34651b0c71fa3ad233b41be58895a9a1aa335713fc9f)

set_option maxHeartbeats 8000000 in
private theorem part16 : ClosedState 86 238 (0x2000000000000000000004200000400000000000000, 0x80080000000080003100080000000000000000) :=
  br 115 (k 6 9 0xc715e23c3fc57a464dc17ec29651234d442453888a6e17e3bc53a3657b021864d47c8538ef46c9bac614d0f29a847a3229a77a261b63ac2e2598c744d4f) part15

set_option maxHeartbeats 8000000 in
private theorem part17 : ClosedState 86 238 (0x2000010000000000000004200000000000000000000, 0x80080000080080003100080400000000000000) :=
  br 79 (k 6 10 0x48c7d14a2162bca7a120f13b44ad0935d9307695e1be8984acef2be61a1e26e34c43c7790b1860d289aae15730c89a061ba37c7795e928898ef0fa12d2c48096f37c57c698409473bcc30c3424cd) (k 8 13 0x2122b66b9272c44947a99218e2fc6b8df2942948487d15e40c4dcd30f72061ba1e4f92126b8ed0910c229c589de3d8a788d95b1373143c4ef3e437c639071de668b08ed14a3250f0df26e4fc0b243469a6e7b86f8f71e2878ae1a6206bc85f8a720e8688683f93544c8390335c7484685fad2374968bc8cb1fcef51c0bf4dc9287f40c4349293511a8381fd3721a584f705fa5648cef1351da87abe618af8659070cb37d631350a7585270cb25a4151329e24e57c4348195f1ec3d54f3544343c4638e31be6687884598721e7495e3d443d4f3241fc5f88f0a797e2bc3fabe1c6394572950b0d71922d46f8ed1071de43cc310f20e21e48c779ae1a63bd470888af43434cf549d5b0a70771ae8783b8a73bc57ac2047a1e6188388f1a620cad8cb15e40cdf4dc2bc2049b8d337c2c44b9de15e868c5494db)

set_option maxHeartbeats 8000000 in
private theorem part18 : ClosedState 86 238 (0x2000010000000000000004200000000000000000000, 0x80080000000080003100080400000000000000) :=
  br 115 (k 6 9 0x4d5790fd26a7485890907d0c69aa1a18680861861a125652505aae60fe40a262c635c35c33434aae89a7a2b60d69285d90b43d4f) part17

set_option maxHeartbeats 8000000 in
private theorem part19 : ClosedState 86 238 (0x2000000000000000000004200000002000000000000, 0x90080080080080003100080400000000000000) :=
  br 97 (k 6 11 0x324435370cb2be8d87aa1e2d632503093a0641c43cab9271fc4955b3b446c4ac81a1e17e43d570ed08527d070ed49c3ac2ed034dd0510721e32c81a6a0ef29e4fc839370c743c9f4443ac8d86ea0643d47) (k 8 15 0xcb1ea1a63ac37d030539a6888cb2c42048895f1be1d6878658f553cd510712729e5f8c71be2562cc538f543cc90788eb2fc6394a1de37c37c6ea3a1be8488c8cb1de3746fa4e14543c8383ca3256cd710f1be3bceb0a728a222b19091ea3ac2ba394adabe6b9aa25641c43cf512b35c4aceb32435c484c70e90d32227e8e52fc4845d9be52a4614f0ed49c8194e20e478938648959da8390335c324394ed13542c8197e17622c29e35ced1ba698959072be75a1e1ae1623250729e24621281a6e21a939be1aa0af9a68288d1ba588ad91b24649c5bc8591b354f110f17e889de49817e37c53a0a14e37ce93242fc778849be35ced51c41c878df065a0e37c32c6a9113bd6310707b48c444414888c941d2b1472de8d9ae25641c35c88ade55c37c878ef51ceb10f075a1e8d90b53c9f)

set_option maxHeartbeats 8000000 in
private theorem part20 : ClosedState 86 238 (0x2000000000000000000004200000002000000000000, 0x90080000080080003100080400000000000000) :=
  br 127 (k 7 12 0x6c8a395f29613f1445fa0612b43d110d321e7a98612e31c5f8638d520a424cb0df36443c639094449f0bb1821aa3b4bf0ed144930c119617e31c29c6b8c743d110638a743cf523432c3c4748e51968586f8e545437cd92944dc889031b2514668f51451ea4550511b534c9) part19

set_option maxHeartbeats 8000000 in
private theorem part21 : ClosedState 86 238 (0x2000000000000000000004200000002000000000000, 0x90080000000080003100080400000000000000) :=
  br 115 (k 6 11 0x2de43c55c87a4615f46c56d0f246758c31356047f8b7923151465631490659dab98829de19221a888879253b482ab69381ba7590b43d4f) part20

set_option maxHeartbeats 8000000 in
private theorem part22 : ClosedState 86 238 (0x2000000000000000000004200000000000000000000, 0x80400090080000000084003100080402010000000000) :=
  br 89 (k 6 12 0x7711a2c40ce578cb29421e3bc6f90223437ca536c1ee578f62122c2588ac8732c246849571294ff0778df0d29395922642443c488938d2588b891a1962fc6f94a738348df24a4249f) (k 8 16 0x544898878c329e21e3fca7a1208143c7f94f3b52b14726a2b63fcef48c3bc43d5147434d210fd1da3bc42476a5624e545370790e6a79ba1091862c5130af2ae3bc7fa5615130d3729eb080814244908143cf7111192768699c612630c9baa27a8338bf0f529c84855c93aca769514642a26f8958d31fa4648d9da16225640a122e2a7a7a1da53c6f8348a529e6d853c670d66189b893880a564fc9b98621e2b69393736c49c6f94f27e8587e1373dca887b8e314e6d86f94f14a858ae15e2145386b8d51921165f8df14e4987b51c15c9b88312e1262c2589de2fe65c9f9a62c22c42c91a7f82c8a705fa262e27f9261da4049a95130c49c878ff07129cb10ff1be2fca51351621ad4f39c2c2214ed15137ca793e8683d84b8e71fe1733bc7f9622944fa120e31a45ccb11091ea4089f3b44f4ad834a6e6f880855d091ea95884a7a202b9877a264dcc30738c319c30c6d8f51cc3486b53ce9)

set_option maxHeartbeats 8000000 in
private theorem part23 : ClosedState 86 238 (0x2000000000000000000004200000000000000000000, 0x80400090080000000080003100080402010000000000) :=
  br 98 (k 6 11 0x618df1262927e88589344c2fc6fa6e0ef25632cc329e29e498b10789be9b87e27e53c19644cc314f1be6da4e25653cf714f15e2fc6f90b4dc5709fa3a44c30478a9e4249f) part22

set_option maxHeartbeats 8000000 in
private theorem part24 : ClosedState 86 238 (0x2000000000000000000004200000000000000000000, 0x80400090080000000080003100080402000000000000) :=
  br 40 (k 8 15 0xcb2061dc2bc8d14a2c43dca3822caf0cb2066f94a0e625c8d0592064448136c0db3bc538bf55c53c77a5a2163b4af1ee3d8778bf1232262f66fa8e256a781c4df4dc93029c7b95e3d8918d317e4988a8b30572c4498ee7f83dc4fcd316417e34d5720e3b95130c2a232c3b86937c34cc30f10f2a793e22241430d470749867b9071f249c76849a1609349c9b97e0eb20e2f863a4a42d4f0f7192216769130c74953f10328e41ca793f0c33dc8593e28e3dc6396522a28e4543b9a610b27c34c7718e928a488ab3a1dced3fd71) part23

set_option maxHeartbeats 8000000 in
private theorem part25 : ClosedState 86 238 (0x2000000000000000000004200000000000000000000, 0x400090080000000080003100080402000000000000) :=
  br 175 (k 8 19 0x3f9252c42fca503bafe34c40c658f51b225632c8587e4685f8cb294ff0ff1b229e35c5396210b53c8494a3d8668f11093b437c4b8869ee6a86f877294931750f92c47891b13732cb08ed0b91de29d150cb5441e47714920e4349b8cb2c23548e8f909b93f21e41d051f24343551d24aa888e8f956c56ced1374543bc4dce91f23b47714453c3d48e9050f13e43e47a98e394395152943b53f0fcc30791a60e9474c31251be53c4ac65a128284fd0321e3dc4fc7ba0a6a8a782fa12888638659112129590f3b49f09f0af13eb88658d3166294671272223b88788aa6e21e9e89b8a714f42d190fce7) part24

set_option maxHeartbeats 8000000 in
private theorem part26 : ClosedState 86 238 (0x2000000000000000000004200000000000000000000, 0x90080000000080003100080402000000000000) :=
  br 166 (k 8 13 0x1ca29e6e8a50b11ee26e809aa1ee648778a71be424f906f8e31a6938d70698c11ee93a567689a8f521210124cd50f523425ca796217e31ca542c4acad88ea6e0cd2c4a710f23224c409da2364dc8790b2b6a79b60ef1b67c87c90f2127684990926e23469a0224e24e9b94f0dd1da36d0f1273bc3f15721e49c395372b64045710311d3bc7a85395b3e44846091b2b676abe6188787697e23636cd307ba5636c85885a02528858d31111ea5983998d36c8d3fc3fc8d8ef0ef6544543bd1d1fe4142e50b37c40c858ff53c42c7f9da1fe3b46e8bfa0a8493e0848ff1868d8608ff21285a920cd3fc84a7a1de4642fe588d542d130ef49c4248994b11936c464aea169b836d0f53ce7) part25

set_option maxHeartbeats 8000000 in
private theorem part27 : ClosedState 86 238 (0x2000000000000000000004200000000000000000000, 0x90080000000080003100080400000000000000) :=
  br 49 part21 part26

set_option maxHeartbeats 8000000 in
private theorem part28 : ClosedState 86 238 (0x2000000000000000000004200000000000000000000, 0x80080000000080003100080400000000000000) :=
  br 148 part18 part27

set_option maxHeartbeats 8000000 in
private theorem part29 : ClosedState 86 238 (0x2000000000000000000004200000000000000000000, 0x80080000000080003100080000000000000000) :=
  br 58 part16 part28

set_option maxHeartbeats 8000000 in
private theorem part30 : ClosedState 86 238 (0x2000000000000000000004200000000000000000000, 0x80080000000000003100080000000000000000) :=
  br 103 part14 part29

set_option maxHeartbeats 8000000 in
private theorem part31 : ClosedState 86 238 (0x2000000000000000000004200000000000000000000, 0x80080000000000003100000000000000000000) :=
  br 67 part11 part30

set_option maxHeartbeats 8000000 in
private theorem part32 : ClosedState 86 238 (0x2000000000000000000004200000000000000000000, 0x80080000000000001100000000000000000000) :=
  br 85 part8 part31

set_option maxHeartbeats 8000000 in
private theorem part33 : ClosedState 86 238 (0x2000000000000000000004200000000000000000000, 0x80000000000000001100000000000000000000) :=
  br 139 part6 part32

set_option maxHeartbeats 8000000 in
private theorem part34 : ClosedState 86 238 (0x80000002000000000004200000000000000000000, 0x2000080000400010000003100000000000000000000) :=
  br 94 (k 8 18 0x21a20e56c56c8985fa0e0c2214b322a304205232bc304550d51823a4c30e91c64da3a1661821e48f2260f21844b4812fcc385995b0f11aa23d1318e9185d55b43c4da1208f907226578ef13e2a256cdf07b31c8a88f48c31c1ac7195e37c8a8a88d92f24048f34c614a892108f594b08969025f90f2e4304479070670f65e4790b297556c3d97e4887e8bf10f2a2594f108e91318e7890922a434c90773e43fc899b2102718409653a431c4f8bf584a503f9d61e26d8d51191574948691329e584d91be0eb29c308df3a545) (k 8 15 0x1e23a45bc638df33437cff1d6648649590b5334a08669be7c85c8eb3b444c8f89191f27c3b8c730c3224b4d312e6a84d8c32343b430caf0eb1f64f8648d31da3acff0eb0ed48cdf18c3a45c83b4728e91f2b6874a3a0da3198616525a408d935430c3a46aa3a1aa8486a8db2e49310f0f91822f88c90f2e49f0bf1f61aa3a50f1b24687b88f9652067483f9ca1f634cac94f364a55343c4504ac8c3234504a505c93e234ed01bc3d8f20de3083d922b89aa08f97e43c7d8b294a388619221863c9f20da13ec987c91511323e7589e9152956b08f8de5e56332517)

set_option maxHeartbeats 8000000 in
private theorem part35 : ClosedState 86 238 (0x80000002000000000004200000000000000000000, 0x2000080000000010000003100000000000000000000) :=
  br 130 (k 6 11 0xf22149a83885f90225860838a1213eac95e13e44c7184b8409de74863a1a2f24247691e0ae18cb89f65c87d95928a1964684b97a4d86388f1611021b8479f622c204612940eead8638971ec91) part34

set_option maxHeartbeats 8000000 in
private theorem part36 : ClosedState 86 238 (0x80000002000000000004200000000000000000000, 0x2000080000000000000003100000000000000000000) :=
  br 112 (k 7 15 0x119105232409372921be5bc7c9111b2316be8a494f2b68793713f29a21e40d5b464918de27a2743c48c9051845243086321e4dc7b90229240c7142432c324898c359425cbd1b240c9b0ef05c9867d87789d0e2898838bc86f3bc8109738c5648997d1134648291e4288890306f36423c3597a20411c478bf30d4b) part35

set_option maxHeartbeats 8000000 in
private theorem part37 : ClosedState 86 238 (0x80000002000000000004200000000000000000000, 0x2000080000000000000001100000000000000000000) :=
  br 85 (k 7 12 0x21217eb086c8df1a6384668748639da2fc5f0bf18e2127ba261f61be3b54b3fc3f0ed12e2fc22cdf1ee1ee2fd3f13717e639035dc47c418ac8c332c7d84f9172065c8419220de18c33ab6878758d517e0d66987b9861c23c4cb2063648d) part36

set_option maxHeartbeats 8000000 in
private theorem part38 : ClosedState 86 238 (0x80002000000000000004200000000000000000000, 0x2000080002040810000001100000000000000000000) :=
  br 77 (k 6 10 0x1b67486d9f6206404728879da14a1d49f9f66388186397a09d40c7c9b6578585091da3e43e53724a0fe7d90735c3b4728bd95d404cf) (k 8 13 0x1172122061d631a7a1ae154318cb4c427a56cb340433454466a624f4fb2260db0cf156415035ec2221a465a2eb887b8e55241768984f87b2cc3dd090e91ca475030b323e33d010db13e7d8aa1961172bc244cf0b51ca8f9b61b23c48489137c7d8c68c8759371963ec7683d8d51ee32c6f97a0c147cc30eb1be3dc7d9922021d6898809513ed270bd14a17a294d90a53942f4409be19e37c659da2b6648618c93ed191fc1aa4983a8d53a4226578d717e758748b09d635c989da1d61d630d131661ba3c4688d94dc30d5b0ab2b66b9ee0c33dc32c575131a2758688813b50f0a696514a10a7b9861ba19e24ce9475070ed09f186a684249891323e244d5624354768b395d2f6618899276248108f85b30c4f87b4a50106a87b2fc8788f08b12c24c3c95e2ca1ec91414d3)

set_option maxHeartbeats 8000000 in
private theorem part39 : ClosedState 86 238 (0x80002000000000000004200000000000000000000, 0x2000080002000810000001100000000000000000000) :=
  br 126 (k 7 13 0x196444ab15927c3e4638f618613e1eced0cd3a43a48f85f93a7c83d9b2348244818cb13e0d2639861da558cf1142626c86d89f45475061a3e20a3e4df0db2bc3f8b38cd167494ae99e408748f113e2bc2ec30a0a1592ba6c8e933c3dc749f25282fc7b0df0914943dc8b1612f26887b8de2ce5e47f47419e31ce95041b6c59611172ce1fd2522a6186c8d13e4bd) part38

set_option maxHeartbeats 8000000 in
private theorem part40 : ClosedState 86 238 (0x80002000000000000004200000000000000000000, 0x2000080002000010000001100000000000000000000) :=
  br 119 (k 7 13 0x7b91f0fe1846689113a23e364ae8750691228b9051ec2741848111711e3a9b60db2b63ed2920a0f147c6112522e3ec758ea2221f632d291fc9f09293a1fc4044e87f5341fd170c11d4c30a59b2222758929171363ac618ea17559c35494a4a30826c610f23f97a186102354484b392531c9b09393e474a09b61362441fcd732c4f4928d13accf) part39

set_option maxHeartbeats 8000000 in
private theorem part41 : ClosedState 86 238 (0x80002000000000000004200000000000000000000, 0x2000080002000000000001100000000000000000000) :=
  br 112 (k 7 13 0xbe94514b04e9ee378b38659a237c4055d15d2ce9299e2ce3a46b9262acd515d1090de3a8a58850ea6788c84586f44c9d05fab64642152515676a3a11920241caf1291aa778d704e96732c1d4d92ae20244c6933d410851b223a504849250de3a86b12612636c6b93a7c8768f70cf16d1fc5b49d44c3b47b87d8f72751920206135c184e952435c35a4a20622d3112559cc3) part40

set_option maxHeartbeats 8000000 in
private theorem part42 : ClosedState 86 238 (0x80000020000000000004200000000000000000000, 0x2000082002000000000003102000000000000000000) :=
  br 97 (k 8 12 0x1a624e34c3fa5233c50445c5e83799e4885a88f99a608534d52e445c3788d1173ecd13bc34c9b8cf0d31ac5c4fb14d22a6489e8b088d454a684694d4448e98206b2f4a689d19e23ab09226e86994d0fb1375441fcd34a44dc699612da6783488d45ce50388b92b63f8b687f274538678c5a0229c8f0f714e3586e92527a6b865860a06b39c207550423437b0e22a4d4c29650e11bc67869a9ab988a8a729a7d88b8dd52c45c8187507f34c59d6d4dce9) (k 8 13 0xd91e23ac708f916d3549290d03a86d32460879296434ff07f1c64f8a091d27a23c5050d24a6785e8a50d93fc40c6396522a08d3ecd907c91d2cc52a2e378598294bd1c23f83e4dd1c61c6708d64f843c810ea29643c6f1015042d4a08a0a4a4648086f1a41acbe870aea22a3656d2344545e8d323e4f99eb58818a506a8fe4f82143b8a73fd710a71d41a4b586993e0d252cd545c13f325570bb40c53a0a2961a43bc69ad61a61fc9f2f45143246a9011a44743c8b98aa12e4897a0e2204154808d212e48a060e21aaa586993f1a4d933c7b)

set_option maxHeartbeats 8000000 in
private theorem part43 : ClosedState 86 238 (0x80000020000000000004200000000000000000000, 0x2000082002000000000003100000000000000000000) :=
  br 73 (k 6 11 0xe923445c711c21c2354678ff11e8c87c8fd08e90938c2fcf946c818709d69b87f8649d61f23fc679d22122d456c8f3850f15b0a55ac849710849ae7089b8d717e8b9e21ae45c17e34a120d2468b285b1c505) part42

set_option maxHeartbeats 8000000 in
private theorem part44 : ClosedState 86 238 (0x80000020000000000004200000000000000000000, 0x2000082002000000000001100000000000000000000) :=
  br 85 (k 6 11 0x4748285288189f414888758e91e28e9fa20a444444829171aa364390d919e38a321b22744fccf0d919ecb9c220a2222a8428dd38438a4e2e206f0ee8e9052023553f0cf45cd3) part43

set_option maxHeartbeats 8000000 in
private theorem part45 : ClosedState 86 238 (0x80000200000000000004200000000000000000000, 0x2000082022000010000001100000000000000000000) :=
  br 105 (k 7 13 0x13e30c3b461a3e1aa4984753717e5e88e8d526a3a41c4ed43c23a4988e9920ea3acc314f28230ccf046906594db41c2046385993e186a68cf12217226c619274a42ce418e30d52cca0a2e8086a8a51920c935c474a527c4fc9a87730cfb05c4b297a17a948b69492c25951d2826088e8bd1aa5c84f5292b2504d90b906332c6c992244ff07112d35c38c4e8479265c83d8cf26c24c3895e20e4fc24c4f9c63089287b24505) (k 8 16 0x1e23a43dc6c89335421e579da126364ff0812e2678768d51ca26e3ece930c38c7f8c30ff0dd1ca3650733c3a47f8748ed1ae6187688290138c6c99ebd9361f23b438c6597a0f2244d50713241ae41ced13717e758f730c3dc838cb1072fc324e324c38c6b8638d7234db544324768e90769091f23a4c911f374828b612d3a46e8f11ee19e47c499c6378658e91d638c53c8f9b641847c80afa494444e30cb2226692e1b23743c4d713d24a47ca49fe3ac2f42f4930f67197e0cb1b2468ff0d727c324a083b9f2196669867da4e1650e95c4bd0e91b264864a8216625c6793f3543dc2344f8d53c472a220b9212728679d2828838c719e0ea33cd53b4354a68458b54142e4489da17212e7f88f324db46421e41c47d0332441d090d71fe6c83b46d8c91860c26a8cd47c325072b61feb39d223e43433c9b3e44143e4409091b25f868a1e7584750d1ae21a43c9b38c1026a88b87508141cc33ed35)

set_option maxHeartbeats 8000000 in
private theorem part46 : ClosedState 86 238 (0x80000200000000000004200000000000000000000, 0x2000082022000000000001100000000000000000000) :=
  br 112 (k 8 15 0xcd85e937164a584e8b312e1da658e31071c65f8f71bc25c6b88d18c4fc648b597a0c6469fe20a19611e444e311934c6f0e31643ac5f8d713f38c5ea124f87b90f20e404cd8828ff21e38c7c9962b627c8ea221aa4f4a79b20d556ca793d40ccf0ada0e3063e443d5b23c212ad97e11d59c749c606f1ac2c99649853c748cf12e35c4785a8ed594dd032c9759c458b2232a59b60bf1033dcfb0bf1f62ca6596959c2bc3554f19e748a7869a7a494d70819f653c52d5b23cc3) part45

set_option maxHeartbeats 8000000 in
private theorem part47 : ClosedState 86 238 (0x80000000200000000004200000000000000000000, 0x2200082222000000000001100000000000000000000) :=
  br 173 (k 7 12 0x10d2343e438ce12d46486084fa5a5048291916c5043a46f8d51c633d2d2323c46f06d8cf2d46886f13624e5c8305273ac1be498cf3850f12911e1ee31d670f91c64f8968f709d49ca79b67d83394f0e30fe4249f08d30d37) (k 8 14 0x23226c528eb4843e47f8d519e88888a621aa4dca087d8cb156355193844a4708f91aa7884d87587b12e718989f614aa88584bd14a7e84f47f0ea709721963ec3c4828f926e26c730b313638c7b10923a3ec708ea6083849b84f9270a5234fb09b9fe36d415d44442952909f2825ca5a19e1a2378374e120a9b95e0fb2143ec2dace18626c6f08f11a55a120ba234789051f64dc26c7d8de2fa4156509326e7184687d8e15948a8ea60af618e3fc948ab0b3a621e22ac94a3e15625d0d32c2da3ac8ea3e434a712919e434ef04ba1a21e8f9c608d17a324678e123231c6f09f25cb309735c1bc4687c93e13a558538b6a52619f6b584c4a50ab26e758d703a96529a6186f0f611a31c829563021bea294f1654c4db3a441447cab0db1c63bc6b8f62141ec9d0ab1d4b9047a9e172274274d54643ac7c8e34f413abe956708988b089a2123847513a2323a4b094e2ce274cf32573)

set_option maxHeartbeats 8000000 in
private theorem part48 : ClosedState 86 238 (0x80000000200000000004200000000000000000000, 0x2000082222000000000001100000000000000000000) :=
  br 165 (k 6 11 0x1c214e75832a3a25c8b8529fe11f26e6e9860d532c6389b986378638ff12e35c4e8f61aa3744b99e11e2223b467a0e32cab) part47

set_option maxHeartbeats 8000000 in
private theorem part49 : ClosedState 86 238 (0x80000000000000000004200000000000000000000, 0x2200082222220000000001100000000000000000000) :=
  br 173 (k 8 12 0x1a637c688708d30d710c4286f8cf26d070570ce4c45a8399be87843c4750734c4c40e6578c7475190b51e229a585773bd1f055a1a1de37d050ab46433c5d8679a237c1dc339da87a4e21a19e4187897e20a4447b9562026987e8bf0835a44344048899eb98889091fa55a3e1da3848284f9e210686a0e0ed36c4f8b309f19e6085c8d534c344839011d24c46a9c213e77a1e1ae37c8f8c319e9b9d61b633c378478cf13e1bce110521a7789b11d19e698384699ee9b83aced23a41436cef13f2ce434fd07b0ae4d88e86f11e70a1e21e4049289f926212252878f60ed43cdb49ce3) (k 8 14 0x242404404888d312d2227fa6e0de29416d4449b33c35c7789b36c3f49f41c33c4d46490a06f26c9a8379de8883bcb916d26e7f97a8b835d1712d2f48083da1a9387f8378a55ac3c47f96b1ed1f10d2c20670fe584ff11d38cd30b321a4d4ab91110d32c9715611162c538ef1ae10a4448082b9b25989e90d32c43455ae6938b38428cb0d23e50d262878b4864ae62e621a33ccb15138d0f0d91925ccab47c22e3f51d20a3e43e4e14dc434538b99ae2ce718339512f27784b8ab07517218c55a5a1724043d8ab5cd1f0418bf11f17e2b89f3f444427d053bc3246196523a414d341c36c3d91719e22e47d510b0a3e45c1851d34d3758ceb)

set_option maxHeartbeats 8000000 in
private theorem part50 : ClosedState 86 238 (0x80000000000000000004200000000000000000000, 0x2200082222200000000001100000000000000000000) :=
  br 125 (k 8 15 0x368c60f118235c758c6b185f91f14e22a37ad622a43431ced06c9e27091a24e234bd96311114d27ebd83b8b958c6f1630793ac7cb066a8698d711e0deb594a11929e42452ada24e3ac45cd711d22e529a61f2415150f91aa1f28f8718759aa3e4d960c9f0631412ca474364635ac37c5993f2c60aec19aa1963645ec6c936196364d32943846b8d519231c45c639960aa8f81996b3648d11114a1542742aac660c154d927cff0df23247c58c34c708710c65643b9fe3a858c938ee27e6b86b91e4086987f9961363fcd907faf68f94a18e1b24b88f2341a6a787ca4e3066b83b9fe4f9b606f27458c4088529c3f83f86f06f0ae1fd0f3dc4048781c51f2027ca7a0fe30429c4f9c222a6681e8851ee2e460a1e14e7cb0613638431da507117213a7084f87f304cb1371aa31c4056f1173dc7759cc30ff0ff23e365830c31aa474cd061ad660d0f0eb1ae2e43b563544ab) part49

set_option maxHeartbeats 8000000 in
private theorem part51 : ClosedState 86 238 (0x80000000000000000004200000000000000000000, 0x2000082222200000000001100000000000000000000) :=
  br 165 (k 8 14 0x7d8d71d634cd91192ec1963797a1be23234c464df0bd3bd0709d2a23bc8ca1e0d53645d85944794a8ca2e1362b2778354eb23a6991947cdb0b31ae23a8c87e8d54dc3548e86e9f28f89b89f9fa196b693511d4650f0a084186f494e306f4dd0733c3e433c948dd3bc6d83bc770ae7587788e98e4dcfb0478ef3ec1ac4596523a4dcd30a52fd1705385718e7d8b991e1f69b82b8c747c86a1e618b597918530c3b443c8e97a8c8bc8570fd06b464790ee9b9fe19e2328f8d71191e21ae30d173bc33c5f8829de7587e9191363bc618eb43c1da3b93717d47c354d93fc7b11d1d636c3b43d8479867f88f8eb0f132d0f1770d11da5dd1912113a5c4d341cab) part50

set_option maxHeartbeats 8000000 in
private theorem part52 : ClosedState 86 238 (0x80000000000000000004200000000000000000000, 0x2000082222000000000001100000000000000000000) :=
  br 129 part48 part51

set_option maxHeartbeats 8000000 in
private theorem part53 : ClosedState 86 238 (0x80000000000000000004200000000000000000000, 0x2000082022000000000001100000000000000000000) :=
  br 141 part46 part52

set_option maxHeartbeats 8000000 in
private theorem part54 : ClosedState 86 238 (0x80000000000000000004200000000000000000000, 0x2000082002000000000001100000000000000000000) :=
  br 137 part44 part53

set_option maxHeartbeats 8000000 in
private theorem part55 : ClosedState 86 238 (0x80000000000000000004200000000000000000000, 0x2000080002000000000001100000000000000000000) :=
  br 145 part41 part54

set_option maxHeartbeats 8000000 in
private theorem part56 : ClosedState 86 238 (0x80000000000000000004200000000000000000000, 0x2000080000000000000001100000000000000000000) :=
  br 133 part37 part55

set_option maxHeartbeats 8000000 in
private theorem part57 : ClosedState 86 238 (0x802000000000000004200000000000000000000, 0x2080080000000000004211102000001000000000000) :=
  br 53 (k 6 13 0x1ae304348810e212515d1029ea32384698144c915d34c40aa27b8748e51021c44d8738459ee69a2a10924a204b39b72f472857440a121f4929661ba3947493e1823dd2b0e91c28b99e2ba1f43851715f3ecd9) (k 8 16 0x2ac9493d0c31f234527145156324fd15b25270853440a7a698958c91a22ac20c789051fa34d5b5441f2439590af22c54441a2e37c1568f90a24e26cab84d1a4af9b21c22ae5b4d11b2106214a084f9862b66fa4210223cab83888106d3848596d15d2b0389635644654d45ccf07f8fb22e6c8e107e9923a4464f11821ce504e11b447c8c8bf2023a46987d8d31fa6d8cf156384810712223844d903042a021c46912711323c494849060b21283530436d5b1565e86e8d91ee4242048b9093f41bcaa9c224e31cb79367c863867a2e19ea084d93d2ca61a423a84c4dd2522c23053d0bd192205510bc8fb3c45b44f8e52c66084c4dd07b35c728df1c43f47c8e523240c6a9028f87d9310870c92f4708e21aa17e3dce113134c8112b13e5e4c142c204304709215e40e27087298220490a521ba9e99e13122c3e8fb0b31be2144118218237c693647f)

set_option maxHeartbeats 8000000 in
private theorem part58 : ClosedState 86 238 (0x802000000000000004200000000000000000000, 0x2080080000000000004011102000001000000000000) :=
  br 93 (k 6 12 0x2524747885e8748f12cc7292b5640f2738ff252a088d8710f11e5170fb081424789171c223e3ec8b9b22284b8fb15945c5752922a1b23c47088e8923a8fa22a5944d9862b6364df) part57

set_option maxHeartbeats 8000000 in
private theorem part59 : ClosedState 86 238 (0x802000000000000004200000000000000000000, 0x2080080000000000004011100000001000000000000) :=
  br 73 (k 6 10 0x6e86591610a688df0e70f11ea415711c2248758dd1e222a3048d8d33443847891520a6f8a21d24147c8e108c982385090e137c590d30f935c7388b9d627a454df1c41ce4f8f91be42469) part58

set_option maxHeartbeats 8000000 in
private theorem part60 : ClosedState 86 238 (0x802000000000000004200000000000000000000, 0x2080080000000000000011100000001000000000000) :=
  br 98 (k 7 11 0x11f21211620d770d30f725c5148c87d0ca688b21f25045c46509b0d639825c479e220982212364988a4a02212a0841905282608d22ca31c1bc678df32c4841acb29e25e81fd410ee7a8558fb131202c2860aba1d63c424ace8f8f22ca63c7a8c38df5243344247c8f11c2ae87c90120a3c54928a188ac864b0e168758df1e23d4888cb09471) part59

set_option maxHeartbeats 8000000 in
private theorem part61 : ClosedState 86 238 (0x802000000000000004200000000000000000000, 0x2080080000000000000001100000001000000000000) :=
  br 88 (k 8 16 0x19e37c2058f07d1ce40d5d047a0639d7107f11e39c6f91513ea483b95f03f8df22c32c771ae7c83b86f8d322ce516719e6386f9451c233cdb0ff2be818689032161a23947110338431c4f8b8916698ab8750de57d5d06421222cd10773e439c6b83c99e6d823d071ce35c7f90940c1e4848d331c1d1252121ae1e4848e51c41d4678aa1ca36c8193610a57ca49612e26982ad683187d8fe1ce3fc9b1672ba1067c8c796709f574e707713ea4afe05f0de1fcf709b1f67f8d70d11ae3ecc71ec564a28678e758c1f4659fe11640c4b9d60ee4d9fa19917) part60

set_option maxHeartbeats 8000000 in
private theorem part62 : ClosedState 86 238 (0x802000000000000004200000000000000000000, 0x2080080000000000000001100000000000000000000) :=
  br 48 (k 8 18 0x1a2a48810c921459462a424f4828678c5202204ae93d1e439d5107f1aa2029e86b8e74547a88b8fb414290f50f21ce33c708d12928488e8f52923448b9a62e24582046e9fa2825243f8773ac474b29053c4226a89ce3d40b0c720636c68868a921be45bae1286d8e71fe45c3c4759a223e3fd011ea1fa1fcdd0df1a245c29a2641c1ea3752920a404888c90f524a414c11c25f8788d11033543ac7f9090d129269a2a1ce3c470a021b67a8808cf3748f09f24a22c6b0f104097a33cb89ce37c708ff2cc37c5f96529a12e22d1116212e7098a09f34c454ada4a6b86d8c709f1d42146386f0ac4543f3ec19) part61

set_option maxHeartbeats 8000000 in
private theorem part63 : ClosedState 86 238 (0x20000002000000000000004200000000000000000000, 0x80a080888008000000000001100000000000000000000) :=
  br 175 (k 7 12 0x438d30873bc3bc3b9be2124c48f84fa4a11e2f49691f2c4494cf11f2f65d98e1ea38431cfb0af1a62d48497737ca711d19a14e24ce107e8f11c29288f96a3d49a9860ce37c2ec538b15bc8741c33c588fb1f216a9a8848e5384699ae1150d51ea3688b4d4f7) (k 8 16 0x15512635c5f89f0d71fc3a46b89f15ec78749de10919aaa8aa9d235cdf05a891212395191011fc52ce109116a9a89b09b1c27884d87f1c27c8404e11a63bc3f99abf85e4678bb08f4054b0cf1b64d823cbb0cd33cc70928fb20c37c6b1551d24d9621fa37c74a6a1ea043a26598e91f60ce8e96216a678a88f923a3d4a73bd6f0b126a0fe13e1fd191fa0f29a85d5351fa3bc2ac7f3e456444c3d1e24c5515dc32a5345351d2b24c4c70cf0873bcb1092a3a3d5355bcf710710e33c638e70d13dc72841cb78c72bc618b292221d0b0c719e1e260857a063949b0fd16a304b78f74d41622ec3f9354a436c638f71ae559f21fa2ee24439c9b0c70ae36caf1862de134874543244a4df1b69287b95911d3e53509a90e5a89291d1367884383f21272aa212b4a41bc33a9605d4a41fc77a9a2ad6f3351f)

set_option maxHeartbeats 8000000 in
private theorem part64 : ClosedState 86 238 (0x20000002000000000000004200000000000000000000, 0x80a080888000000000000001100000000000000000000) :=
  br 135 (k 7 15 0x1f22f467870a621de748489661093dc424c723c3f433c6f9ea3a47c8d10ed19ec5842c3f99a1d2898e115d25663d094a43bc3a4cf46c1f2898e91133bcc721c4247a95514d1c22b86a99e23e1f4479261261ce2b96a1fcaf0670ef46c5783bcaf31c3bc7086d8ef1c2369ee398aa8e91da1e23b467a4a1da3bc698e74541fc679ea4d8a687892629a5045a9a631a534ae83f96a708318931c22d424cd357cd7) part63

set_option maxHeartbeats 8000000 in
private theorem part65 : ClosedState 86 238 (0x20000002000000000000004200000000000000000000, 0xa080888000000000000001100000000000000000000) :=
  br 179 (k 8 16 0x2e47a86a9f636c3b43847f15e2ea594c741c30c2589b15e0fd4748498e7387d9411c23d4ef0fd0fd3b47485789f3c47a8678d51a68f86189a95e26c2bc4d9aa3c4639ce28230c19cd512d1fa404c70f53c4ef58c4544644d9e21367c9011631012bcfd1b618e7d85e84d9d21fa6da0e1e23d414e8e8f519a3c5411f6778e15bc4244f8709f21a663812c7f0af3842bcd341c3c43ec788f914e578439ea1f6668e13bd1b11b25a4243f8e70e611e39caf0e726c1c42f65788739c7786dd55384c104795e46c2bd092d5030fd0e91ea698ef1c20e71c43f8b59de1ce7090e2bc15e7e8e11cc18e32c678da4da1e13e2264c484aea1ccae830cd32ba3c8778e11b4f7) part64

set_option maxHeartbeats 8000000 in
private theorem part66 : ClosedState 86 238 (0x20000002000000000000004200000000000000000000, 0x2080888000000000000001100000000000000000000) :=
  br 171 (k 8 14 0x26a40c7b86b9312327687d931394545051054047c8859351c21f223a4147c9b63848b0a094d40436cf51353e47095e0cf20a21c47a164649a8e13dc44c8c8899c2186989cab786885d90f1ee414db0bf119226404bd39c4d4d70a71ae70ac21c211c5387f1ca1da47883872a261ce8095e20230c9a91320e5f87490124a6788385f88f3b4554f90e12ce415011d232e89a1e06f10e30c67a0e1da33caf16d36d1f4a4424668e118617a3846f0932bc3946d92b1f21d42b893092919474988cd31d1f04995e8783590f06b166379ce23230c709ee35cf1) part65

set_option maxHeartbeats 8000000 in
private theorem part67 : ClosedState 86 238 (0x20000002000000000000004200000000000000000000, 0x2080880000000000000001100000000000000000000) :=
  br 147 (k 8 16 0x424668e91fa3b43041f4f95943f4788f90f942444c738d34a43f47799e19a3e4bb02d0ab595010359315dc849da5a84f8d30e11e23e5850b11d24045acf91da1d23e45e8b3425750db0cb20e3eced1c23a5550db594750f10b38cd3c45ecb39c22527487d9b60ee2ccf94b42ec588e920e4651d1653b485101101614848818ef22c34c6d8ef3340ee4243e9621c25d9f2828769011f21d235c5e8b31f28488183a8ed36c7c90a2524047bac27a81f4e90f919a232a89be1d211e5943e9a67687b8ed202ca8a687b3ec3846794d16711e1e4bd5741041844731215e40ca48bd34ea695f424d50f507a8da2143c8822ce1f6658850d30f27a85208e1ea258838fb1eaaf8b787e1ea214416fc4747c83bd491ea8d9616bd35) part66

set_option maxHeartbeats 8000000 in
private theorem part68 : ClosedState 86 238 (0x200002000000000000004200000000000000000000, 0x22080880000000000000403102000000000000000000) :=
  br 61 (k 6 10 0x1570db0d318a384d7614252768ac94105e6a8628d72264ac5549d384d111712b30c44c778bf1ae45cd51172c44ac598d73b52106899a39d71) (k 8 17 0x4048b9071de2ae23683a1613a738778f51ce8888c8d120631d1d0e72827689591f196444504ed2066a837c7e9d214e37cdd20214e37c41c8199e18e7f8819dec883386a93538433c3393542440c40d091faa2af20d31c233d071be32c29cef0e119640c538cf1be3bcc55b45144d47c8fa1c242c678bf9ce28a8b8ef0e72163bcf92cc1bcc50b18e715c679ae9287f8a70df19e6c95709a8d933d9109a9ae315250f11de1f23bc8b9353a432cc55b51311124206f22d711bf2261e535464514374d70571171bcf907cada28abc845a32b8a3e58823c819111960ae0cacb8ee9581dd8547c18a89862a5610f15c6786b62c36c7c97147c6f0d723e24a29a8f9ce2e98614e2ec55ccf0f542c62828a2228a4a46189fa16708a29290ff252145353b4374314708d761423244c77a2e908658d92ae9a9621b23b43fce13e487)

set_option maxHeartbeats 8000000 in
private theorem part69 : ClosedState 86 238 (0x200002000000000000004200000000000000000000, 0x22080880000000000000403100000000000000000000) :=
  br 73 (k 6 13 0x2c4738d50738e91ba4047887898a58862861a5644c83a0a3547711320a23641ce116139c6a9161aa0d54ac6b91314541ce134438447c838bf42cf9) part68

set_option maxHeartbeats 8000000 in
private theorem part70 : ClosedState 86 238 (0x200002000000000000004200000000000000000000, 0x22080880000000000000401100000000000000000000) :=
  br 85 (k 6 9 0x42ca89014141ae909713b442c61a2212131c19e838c7196818db2c432c32cc71ae6a82c4768cb10e7e8818c742cf9) part69

set_option maxHeartbeats 8000000 in
private theorem part71 : ClosedState 86 238 (0x200002000000000000004200000000000000000000, 0x22080880000000000000001100000000000000000000) :=
  br 94 (k 8 13 0x768769192be6f86f8ed1c2878ac95f0c50fa379de1de7f8870989da3fc5b4ef2261961fe7791363c44cafa4218a464a088cabe2624043d88747c4b4bb4acc70ab0c73c431c579da3e42bd0f1492aa7faae0f94acb287a95f1febc867a4a2164047695611d2ca3087c8d6378af87724c5248741c32a554ef2261de212474a28ff47c838b299d44d7b1612da2da898b6a0eb89ce28a44c599631761411aa3089087322658ada1ce2ea164b107131e5daaa10e236658af96541c7f8bf28a0e21bd1324d17) part70

set_option maxHeartbeats 8000000 in
private theorem part72 : ClosedState 86 238 (0x8000002000000000000014200000000000000000000, 0x22280880000000000000001100000010000000000000) :=
  br 205 (k 6 10 0x1091c23acf708f45c3a45988f43c2cc628e92aa67859874906554494f159c5bc678ff1da2ce5b5172aa8381ca7f8de3c4a689fac2554fb) (k 8 16 0x899052aa4c432c334c706f0ee29c43d1334c678318ab18a384d74ac23c688b396f3844c48092718c59c7f865262699d625619eb38a71351c2478d70eb2ee35c9aa3e6d83fa160de0fe154859fe11e1bcf12de7d87b8831190feb783b84191e788698cf11f2267590b1b6a28ff0db12e1c27b8d7585ab0c52624044645847388742d3f0eb0553ec838d757c3c444ce514526a23c559d635c394758d70f51f0f723e1ce3950720a4049899e23e24e465673fd631031d61d63c4818ff59c384b795f0e920a2accf1fe8389f8cf20e2cacb9ae1fe23c4b47f14e5b4fb07f11e1ae9f86b8e71b23a4709fe898788749fe3ac6b84b8eb18e35d1347d7b0cf22e0c33b50f0b33dc3ac33d451fe6b8929312024656706b93116745c1bc259667f87b87711687a262ce1bcb79f61da3ac3956f1972ce1ee57c438e56a4c29fe26a3952947d6b)

set_option maxHeartbeats 8000000 in
private theorem part73 : ClosedState 86 238 (0x8000002000000000000004200000000000000000000, 0x22280880000000000010011100000010000000000000) :=
  br 60 (k 6 12 0x7c95619e116618759561da444db0ab1b67889a9273e4750c30f60f68597b07b45c3b5350873e45b4c887b1ee1ee7c84387b42d2b08712b1b61846f41c1ac7386f1a21fe30a261da4447c8f159cbd) (k 8 14 0x6f1b6859512de4040f62286d104e10e92a23dc78834cc726a7389a9b615e2fc9a86d13536c319c22ac750a70fe206364858a70eb2167b8b39ceb886c90122659ce12f43fc34430c6b8eb136229da2261bc6b8f11561862ac453841ea9489a9ce2ac3ec8f9b636441c7f86f106708ea0fa18c6c842ceb10b39cb928a1a62bcc70c71ce1da579e214e39c7894538449c618eb2ac414ff2f46109315633c28a3c4930452aced1131e22ac18c4387ba06394453841fc2b8933e439c4a47a8eb30c678ab1c20ab31cf10ab3e4750f72b221615e7c8989869583146f1261b23848744c1ee948554d91c27f9011f22ac78ace5e8e20ff384678930cf1c20d67c9561112823a4cf1111e26d87b9291e23fc939c21d64447c8cb2ac750611a23847887faaa5249883d8db072a4a4d8389251ac6587494e8f84c470a4a45c38478a1229d672f459)

set_option maxHeartbeats 8000000 in
private theorem part74 : ClosedState 86 238 (0x8000002000000000000004200000000000000000000, 0x22280880000000000000011100000010000000000000) :=
  br 100 (k 7 19 0xf90dd2aa9082b8d91da15636c6b97723a5941acc31da3eccb9ee0c65dc62a3e42cf10bd0da2b26247538432c2748734449435c9586b8db2b28f8f60fe47c23d091ea2cac086d8e11d233c3fab23a88f8bf19e35c47a92308788d10d134c4d8374cf0750f68faf60d347d5115526293847c7b42c790639560fe4648706d166788574b2ace15c1b4873fc24c31887514384439674a471) part73

set_option maxHeartbeats 8000000 in
private theorem part75 : ClosedState 86 238 (0x8000002000000000000004200000000000000000000, 0x22280880000000000000001100000010000000000000) :=
  br 88 part72 part74

set_option maxHeartbeats 8000000 in
private theorem part76 : ClosedState 86 238 (0x8000002000000000000004200000000000000000000, 0x22280880000000000000001100000000000000000000) :=
  br 52 (k 8 15 0x44c828f911f29c4d5010e50b118a7b8758f73643dce10cb14935c4ac8c91f31ced0a71da1264e8e13e57d0fb0c93ac15e8f90f36c324588d91da1b6708f935c1da364ac8c23848984d8bd166809ce20a5f86b9562da2027c8ed1ce63ac22023ec4d83189b36c23ce11011f211e7095e3942ac4791908f384f75bc22a26a768f211f19e2fd030bf2cd09514394504618ed1f2394c70d91623847c99609597e709ee1c216abd89f93632ce71270cb3144d87105f9ca7099e19e21c41c4b9c24d447c9b36d29) part75

set_option maxHeartbeats 8000000 in
private theorem part77 : ClosedState 86 238 (0x80000002000000000000004200000000000000000000, 0x2a280880000000011100011100000000000000000000) :=
  br 120 (k 6 12 0x20e3dc6b88b8b31113ec2ad070cd18e4447292547c0c24f8753bc3541d46393e30ccb22c35441c598ef2f45585e8d51566592e11107f2f4b91de478828ed0615c41443087b9071ae4fa2235493) (k 8 16 0xab17a0e224c2f5290c3126829ca17a27c10e5952b20e4d4728cb1f6a88a28cb0933953114509f35d113b418c9e9191260c229c7dac20e53b447cfb1ee988498832c24d52112111f1f63f8bb126889aa23a4d41e4349862ac42c2aceb1a65e8638bd424544ac85e8ab44430c3bc9297a949ca1451a4958f50f521630cef0c512e1e432cab554b49da6085e8ef14e52445ca4a621da14e6a87ea621261ac539311a41ac538f22889088597a0df2f48308c9aa33c6194e2427789388d9091a5491844b47283ca6a4744744d47533c558819493b42ce5389390618642c759de5e982748aa93d1ea14ea886a89d4441fc62a621de0ea2883c94e7484586b93a1fc1ac3f97a608b69611ea5443dc6397a18e4f8ab1c4f9)

set_option maxHeartbeats 8000000 in
private theorem part78 : ClosedState 86 238 (0x80000002000000000000004200000000000000000000, 0x2a280880000000010100011100000000000000000000) :=
  br 108 (k 7 12 0x11125623e4951d0ff20c5cc9287b51420d550ff0ff4ac779071771e27691d24c3bc759611611cc514f11274a46389484eac23c41c4c73e4514639da4f8a88788ac8c23d84b8c71ee1f632c7f27c499aa11127c2aa515111455c51f11d31ccf) part77

set_option maxHeartbeats 8000000 in
private theorem part79 : ClosedState 86 238 (0x80000002000000000000004200000000000000000000, 0x2a280880000000010000011100000000000000000000) :=
  br 104 (k 7 12 0x18633c46d150490f227a0e28fae21ee47c43c9f4a4ed0710c223a6784786f27c3ac72956888958f720e3bc418768f71963bd650d91daaa8a488ea0e3bc659275142cc2ccf71de8a97a13e1b2438ab11717f49c8f855a0e35c6b0d71f63bc9d3e45fc47c1bcfb2565c83186f27a778889090f24184e996524d5) part78

set_option maxHeartbeats 8000000 in
private theorem part80 : ClosedState 86 238 (0x80000002000000000000004200000000000000000000, 0x2a280880000000000000011100000000000000000000) :=
  br 112 (k 6 9 0x11b09341c3147a92510e7c88c9250de24cd50d50f713a7c87b9292f421c8b4d417a8c9250711bc23c6a90b24c1f27f88f069274874243fc2f44594e1b23dca48c591636e8b97e2922742752935d61) part79

set_option maxHeartbeats 8000000 in
private theorem part81 : ClosedState 86 238 (0x80000002000000000000004200000000000000000000, 0x2a280880000000000000001100000000000000000000) :=
  br 88 (k 8 16 0x584278a711e0f61647c93555419c4e8ca0f752449c7b8c7292292478a2788389272aa5a43143d0cb12562cf11bc30c14ec5a5631630d1f20e49c4b48291b1e23543081dd153443dd6b5243ac8e8d718e49d3d0709271fe658b287f2c24f4d712b3a4414ef4fcd307f8cf18e45d2b0f718e45d2514e2e6778ba85541c3444f4aa96d41c92a5a1a218c6793d2da1ee49d914443fc478d51e21aa4549ab168f8328c526a1de35c678a720ebc91f24a3169e96d322658f222e43c7f8878ee35a1ee31caab4e8f81e89685507a3f43b08b07ad694941c1c4889f622e41c3b46a87a1c23f46fb5e6595618e49c3f8f71de17a2c2554d91ab24e659c216d4247d9173a483) part80

set_option maxHeartbeats 8000000 in
private theorem part82 : ClosedState 86 238 (0x200000002000000000000004200000000000000000000, 0xab2c0880000000000000001120000000000000000000) :=
  br 67 (k 8 16 0x750dd4143f46e97a0a27685e9211de1562322165597a7e8b69092621567e88f9de42ce512d1ae6e845d5d13122e5e9353b4b103f9673f41ba908bd49c58490a6a64837c85a62748778c52ba4d43b462ace6085591f14d26a9689a92532427e65862a3e7688c8ed0ab3f48a97a6885883acbd3b46e8619093943f4b516f27e688679171da3ec848ea8888f8fd1de2de538c491111142437d311fc32c898a720e5fc5846395e16f31cef0d12625851f314f9) (k 8 14 0xb11dc599091a619e2c4e51110753f42d4ed07518637c6b9f21822c4989ca2da6a93e22229c1fec59070b127a7785e93d49cb30d51b631c1ccb10588c75bc9393e7d86d88a9fa18e33c6d8bd4d42f46791527a77ace17227c1d4ff0f60ea5e8738cf13e7783b85a93e8586f8dd18233c0c4c90312c53547c0a733c6d8ea18e15c538cb0ee5889597a17e47c7a8af1ecc50c719e47c2f4fd0f742c36c6fa4e55ab219214e5888597a1ea44431c690c522a5e86a9111ce45cb146426a3bc6396232417430c678d2354589761de31d0b0608b145c779d68f83486888f98e4d4c30693546483f8ef18635c839170c30573ad1f2c4314949151172c4b28d517f42cbd4ac47c9396f22220a2d51908e18635c759a6182444588aa9e82f5270b145c8fa622361e247446c789861623c4d51ce34cbd0e922239c39c74a2e598738a713545c4d4ed36c1aa5d4ed11f30c9f18e18e2f50959d4d)

set_option maxHeartbeats 8000000 in
private theorem part83 : ClosedState 86 238 (0x200000002000000000000004200000000000000000000, 0xab2c0880000000000000001100000000000000000000) :=
  br 77 (k 7 13 0x1a2354658d311936c5bc6a853a7e27e6d9130a71da3250b31c29c36c6495e8b8589612ce21629d1339c0fe3e4cb24a6b83b4738b10ea3248f15e1923fa0e059a023f88a90123631ca70b110e859de1de18e4d46aa2e0ea18e62a0e2528981d511554cf) part82

set_option maxHeartbeats 8000000 in
private theorem part84 : ClosedState 86 238 (0x200000002000000000000004200000000000000000000, 0xab280880000000000000001100000000000000000000) :=
  br 162 (k 7 12 0xd11f61627f868a3e20a8b82c4ff20e47cd311708226cf10b10873450912445c848a7107212688848ed17f22e3b4f10e91da988779133451f01f96d47c778768d55cd1106f14e1a4cb17c42c758ab10e1a41ca3b4b12621fe44cc11922e241cd10d12ee8497a1311a4649961922b25e8ab3d525) part83

set_option maxHeartbeats 8000000 in
private theorem part85 : ClosedState 86 238 (0x200000002000000000000004200000000000000000000, 0xaa280880000000000000001100000000000000000000) :=
  br 168 (k 7 13 0x10b0b39af31c538bf3ec3a459cf144c62c5749aa266f8615130db17a2029aace7386a8ed08f2c45e86a8809ce2fd670bd20208737cb144c4948092b08744ca745c2c430c738f91111ce588d51fc21d0b0b129cef0768a218639c750db18e1726f8cb16d0ea614bca2239cb141c3a47885389f42c5948a9352c427cc91560ee29c2f9d60de22e758c70750f66486393e5783d8c71562c431d3d17759cc30ab0c531c37d2921d1f) part84

set_option maxHeartbeats 8000000 in
private theorem part86 : ClosedState 86 238 (0x8002000000000000004200000000000000000000, 0x2ba280880000000000000001100080000000000000000) :=
  br 61 (k 7 13 0x13629c9e8388693ec3bc638e714e66868a123d41623487135c30c324f70ed1ee698748ed1ea3e4d70691da344b68cd1f21d4e75c436c4246b9da3e46a8498a224e1ae34509325950389f61ee848bb99535c3dc7ca268b8166939172bc1bcef05b16a4648994e0d62cc59ca89862e6938ba87126ce70710a21a4cb9ae7086d8578a73847a8e907e1164f823a2e5dd05) (k 8 15 0x136226404395112c44653511d47c40445cb10cd3043844248b9351a5031bc3b4648ff0dd226878ee0ff202424819d22221a4ed11d36c36cef1d44046086b9f24445048888b982618a084f9250ea3b4c133c444349aa0ea0e2166348de0ea1a51906f18ce102b8369863287d8b31bcb10a70ee1b44649f1f264aba0ea45c1a435c848e20e2689da10918cb10dd0d32c5050591172da388693e434c32d172ce35c7b90b38447c779131c2226385670cb49c384b59aec586b9130590ee5b52b16732c859aa2e662c1dc73ace2ce314ef05932d1b0ef31623c3bc658e159c6b9fe498778e92023ec4d847c959f20ea808fb20a668324fd1673b41d45886f3bc7c90547439c6a88c9052c459cbb9928481bc8b9621de37c930d319637c9f44c59c6f89390323c6283a87147c47d17038a3e7398624e59c738a73848b)

set_option maxHeartbeats 8000000 in
private theorem part87 : ClosedState 86 238 (0x8002000000000000004200000000000000000000, 0x2ba280880000000000000001100000000000000000000) :=
  br 67 (k 7 14 0x738db18215d08b4d4c11a27687483498282834830c7d8d289834a120ea7aa221962ce7d860a2626a6b814890a6a35e938d220a66868a120da7f9921de23242c4589b0fe898369fe07a1952711324ec088b8fd1131a56d0fb1fe414cd17307f19646c858ca8496221619ab097d10f1ee3484d55159ce1) part86

set_option maxHeartbeats 8000000 in
private theorem part88 : ClosedState 86 238 (0x8002000000000000004200000000000000000000, 0x2aa280880000000000000001100000000000000000000) :=
  br 172 (k 6 10 0x19e36c751aa0db59cc90e90db484808920e511d19e9a9a219ea087c91d2a26f8a20f90de33d5d1a219e32c7391f4248b9621a223e6f8579de1de47ce71ea308364ff1ce1ba39c779621de3d49e91f33c71) part87

set_option maxHeartbeats 8000000 in
private theorem part89 : ClosedState 86 238 (0x22000000000000004200000000000000000000, 0x2aa288880000000000000001100000000000000000000) :=
  br 179 (k 7 13 0x2da19630d310b317a3241dcc319e10931d6126c21e1aa57a120bf1ee3556d3849887b8e107114e3850f15e898eb1172e261aa219231c22c538ab3341c25d87f14e33c8f96a23e1fcc11411f21567e8db1d622e74ade438578c71ee33c9089b26a26a3f8348598c91e23f89b0bd196444e15bcdb80acdba3e41c2accf0fb26a63af6ac87b8d31b631c3fd351131fe33c6d8c34c44545a87f9821827aada13e3546d8e95648f) (k 8 14 0x18e2bcc509f3ec10e33c590871e211663884a8a6286f86f9a633d3108717633c424b09261fc9a9ae878678a298a12615c3d88735c384324f528ab78768c910928a6287c96608a4d47c9aebb9ee13e24c21d0904987f42427cb31aebb85e8e51f23c470ada1f23ec788df4c43c47785787b10e5bce116f37d590d119e34c44cd9196226b28c9515170c71ae1b25945b4bd1fc3c4648f50cd3654507292117a65c77b1e1964142acbd192b7aaa07f0d62ed2d04b0d657909564ff1092a20da43849b060fe3653d17b56419e4995522a3d42ba6b86690e31c2b0f718e565bf67c1be2ac638cf424574cd0f11926b8b090e26c5544557b564394aa9593fc21cf50b51f)

set_option maxHeartbeats 8000000 in
private theorem part90 : ClosedState 86 238 (0x2000000000000004200000000000000000000, 0x2aa288880000000000000001100000000000000000000) :=
  br 149 part89 (k 8 22 0x30c3ecd519a3ac678ab0ab32c1da4d46a95e2e2314558bf1aa818839015945e9111964a43bc4c4ed1092c4748b644c30c5e8ed1563c4710d517a0b27096615e17e8c9313248b0758f12f4618ed1aa3242f4668cf1aa166094651fc3146987d8d33656126c33c839310cf0c915633cf71b5305211970e213d114690c70a4b320c2ac43c7f8a899a3f48d90929c66cb297627a678a09191fa282888a09ea368cd876b1631259441b6a06412982aa88d8ab13e0ee618cd0c334c226a09312426a88e89f11330cc10ab0a730cc90511561e23b8419b12f4b123c2ac3846c8eb1563585382da3619e55ae617e3bd8b03097a1aab288b1568982893132d49)

set_option maxHeartbeats 8000000 in
private theorem part91 : ClosedState 86 238 (0x2000000000000004200000000000000000000, 0x2aa280880000000000000001100000000000000000000) :=
  br 159 part88 part90

set_option maxHeartbeats 8000000 in
private theorem part92 : ClosedState 86 238 (0x2000000000000004200000000000000000000, 0xaa280880000000000000001100000000000000000000) :=
  br 177 part85 part91

set_option maxHeartbeats 8000000 in
private theorem part93 : ClosedState 86 238 (0x2000000000000004200000000000000000000, 0x2a280880000000000000001100000000000000000000) :=
  br 175 part81 part92

set_option maxHeartbeats 8000000 in
private theorem part94 : ClosedState 86 238 (0x2000000000000004200000000000000000000, 0x22280880000000000000001100000000000000000000) :=
  br 171 part76 part93

set_option maxHeartbeats 8000000 in
private theorem part95 : ClosedState 86 238 (0x2000000000000004200000000000000000000, 0x22080880000000000000001100000000000000000000) :=
  br 165 part71 part94

set_option maxHeartbeats 8000000 in
private theorem part96 : ClosedState 86 238 (0x2000000000000004200000000000000000000, 0x2080880000000000000001100000000000000000000) :=
  br 173 part67 part95

set_option maxHeartbeats 8000000 in
private theorem part97 : ClosedState 86 238 (0x2000000000000004200000000000000000000, 0x2080080000000000000001100000000000000000000) :=
  br 155 part62 part96

set_option maxHeartbeats 8000000 in
private theorem part98 : ClosedState 86 238 (0x200000080000000000004200000000000000000000, 0x2080082000010410400401100000000000000000000) :=
  br 82 (k 7 12 0x19e414589be21e21e849d61a642c7e91914921a888a88fb404cd10b0cd3ac7398221624c8f88f89335c7388e9292ca9286b90343c444948772e2669e20770de8e90511919e1f6464cd1a6b888a91d079232b296d4841ac2345f926869d21fa2346987f91d1aea48468d32a20de19446a32b89b211a15e47c6c9a633c23c4b4cf564d1) (k 8 18 0x10922625c25d1d0de1be43ca28d71de47ca68b68cb4745350d1451ae4754936c1bc698cf14521a6dab22aa5b4554a2a1a1e23ad49444584474868d3524aa9fe1035044ac868fb1fe20c37a5a1823c81bd130f232ea6a321ce35d550ca9a8738ff0b11ec39c3fc85832a6a5890e11d19e8392b2261be4b9268289a88788f3ac1ecef1be1fa2924d4e90b13ac41c8c8fb21a4a48f8a74743f48c8ef23a1bccd36c1ae37c778f223e37c1ed3f34c5f9861264142fd1d29a29a9a87788e88f4d4c113521a3bc8f8aaa52669ce14d3a4809051fa25245482ae2524cf08c8ef0de4943bd352c45f4a691923a679b2348758ef0ac92926a434ef1ce808fd0930b3474b897d107206435351fe0853fd293a44749a8e719e1ce33c4514521a859b22b2504202a095933c4749a98626a738738cf4a4d1159222222868fd20a4943fc8591141c444444e710536cb33c48d)

set_option maxHeartbeats 8000000 in
private theorem part99 : ClosedState 86 238 (0x200000080000000000004200000000000000000000, 0x2080082000010400400401100000000000000000000) :=
  br 112 (k 7 12 0x6944c4a48d10b2141a23bd291feaa88594a1fe1ae40ca53f421c33c6f12d1963647394a1e249a4a10629e4dca488742c29253d1b2c2a88a4a02828be85995541442d370949252022b86d8b31254f514344b794515112e6d8b79511bd1d0589554a4a28588873fd35) part98

set_option maxHeartbeats 8000000 in
private theorem part100 : ClosedState 86 238 (0x200000080000000000004200000000000000000000, 0x2080082000010400000401100000000000000000000) :=
  br 106 (k 7 14 0x1d240c2fc6b90120642d7710f2a2a69651515c423c688aa9f635ca78a78699728f834ccd2a29b8b69960a65dca791f3bc0aea094d434db11f26e26c404a091a3841ec679de7f8aa87d94f23e33cb6ae21d686a2229e4ac7d8b290b11a21ceb06f1b41bc4699e0cb1b24454f25d35) part99

set_option maxHeartbeats 8000000 in
private theorem part101 : ClosedState 86 238 (0x200000080000000000004200000000000000000000, 0x2080082000010400000001100000000000000000000) :=
  br 94 (k 8 15 0x1153bc434eb0870f6788468e71861ec3794d4041bc3bc75a221de37c7394f0de23cdb0873fcb10a885f29a6d8a510729a2946f0d51ecd90eb11f3c441ce106f10721a2e4db2c437c34d4511e6c85f9091a6384ff0a69ce5bd0115c12e23cb286f64c1bc1dc379de37d250369824244046f43cbb1930ef454514b082fa9e6d83d94a8588389b9d62b25f4379de4448c8a288a9b62947f8b6a222d68ca3e1fa3bc8c9112cc39c8591923ccf1550ff21a6f8eb1372562fc899073c493) part100

set_option maxHeartbeats 8000000 in
private theorem part102 : ClosedState 86 238 (0x200000080000000000004200000000000000000000, 0x2080082000000400000001100000000000000000000) :=
  br 124 (k 6 10 0x618cf1de384564be96b21e16b33c5d97a378858e121c2aa7f9111111bcb108f8d71627e86c9013842c50b29447c8988f8d713a434788329fe7e8e10c306537c194bf42c93) part101

set_option maxHeartbeats 8000000 in
private theorem part103 : ClosedState 86 238 (0x200000080000000000004200000000000000000000, 0x2080082000000000000001100000000000000000000) :=
  br 118 (k 7 14 0x12c134658c6468bd0bba1e4387b0de0de7c85e8d52c25545650d2322ee8384384395e7d8328d553d0b16d05f23417c7b1ac17532c58ca78eb2c4630d11823c42f8f921c1cc4fc5f1f23783b8831ae2cc34d7d1ed1f0698ff3ac29e434b125c27e43c7f90e6094e0de2343c9192b21061bc20c8d4845b57108d4d45e843c6f3e4cf) part102

set_option maxHeartbeats 8000000 in
private theorem part104 : ClosedState 86 238 (0x200000000080000000004200000000000000000000, 0x2080082080010000000001100000000000000000000) :=
  br 94 (k 7 13 0xef0d51b233cc708341c5e4e709093121a42c828be0f25953721e20e4dce337c21a48433d1922618e19d4f26ec98658bf11e879860cb1de7388aa0e10d39c5350711d1ce9bac6232534858ef55c41a121562d638c41c71aaa4c4e712b2ca6187197d232594aa93142ced) (k 8 16 0x33c46a3e10e534858439c62f22163548711a2c4590b11b4fb0fb20e242a78595214dc564b19654ac34d3109710e5951937c2564dcb113a11e5d89b94f42c42c6988d47cc30c35245e47d8d70b1464a48738d5216365550831b2a7a6a15942c718b116b2b26f8b594d30c38c58a820eb16245479106538828a71861ce30c5d1412c44544d843a166a8da868618b091f5045384b8bb8c329c7386f8c34dc6308f9da1be528b108fa8237c768a71447740c21a3d8589610ed1f6aa889a6285821d0507b2ca8e88e88fa822e8b291f19e21c559da2e257cb29628c86b91f2820f6306589f619e25221498a3e769a60bb0bb44d0d15f1a69091a1620f246a6a638a29651451ea354b2af21866683dafa13aaa8588b097930cbe8da2b25ac318589592d6668aa9055f50d0e92be1ea678e116f16230ccd4d447c4248738cef)

set_option maxHeartbeats 8000000 in
private theorem part105 : ClosedState 86 238 (0x200000000080000000004200000000000000000000, 0x2080082080000000000001100000000000000000000) :=
  br 124 (k 6 10 0x22a156529550830ed106aa8b7a620ee9b83ba9285842d37292554e113623e2b2ba8be8a259439c848fb554ef) part104

set_option maxHeartbeats 8000000 in
private theorem part106 : ClosedState 86 238 (0x200000000000000080004200000000000000000000, 0x82080082080080000000001100000000000000000000) :=
  br 181 (k 7 11 0x4c4a496d2aa2aa61a220f51133bc7e91a13f23e43ced1fa61a521de39c8990f10f35c46473a3ea086389fa061da8d88d9de2de8986391a9a89b8a29612aa44c9b83397147cc706f26e47ce313a858504e718e374598a49ae4c4f9) (k 8 15 0xa790f26e11a20e698ef56434d4d0aba1e41d4108f26e29a4d4a08948c753c23a68a6e8988886ba8216626e7aa3a102474fd47c424534a0a023b51b11d18a1ae7e9410c74d50f17129a18e55d1d0b123a9aa061a61ec6d8c391f56435d4126a77b1e2de47c7687ea52292888f9047d3f1dec7a821f231e81a9a23643c838ef08111e81a6a738718c720617e7c8ab0d31f248455d0327ea68b08838de2f24fd1109763cbea8226e55c4dc6d09d2cc4dc811072ae7cab22da17440841aae2faa7888a0eb88554d511a36c23c6a8c60f255cc70e91aa494814d50b1872ae1f26183751f29e29e7388491b21e3f485a6e22283892909216aba3a2562369b88293742c37519534216ab8464db35c344889ce06f36c88a0ea086a9032362064650f16f41c5bd2b4d583)

set_option maxHeartbeats 8000000 in
private theorem part107 : ClosedState 86 238 (0x200000002000000000004200000000000000000000, 0x82080082080080000082003100000000000000000000) :=
  br 67 (k 7 13 0x19a61c61ced08f06cab28387695e2b25acef1be86841c6f97617a3846a98a29e354758df2c52107ca3e56c39c6fa262de37d071c6a4849a062361aa75a6a1c22326f88f9071c23d4db1353ec3345c91126a73a7e2ae4843d4898fb4fcc7) (k 8 15 0x102234589351aa29441c758c70eb37c5bc6f94f23e7388f9aab886f89f9070c547c718819be2ae3acd92c44fc8f9aa17147ce70e71f621281873a1a52a9a11d2b2408478c71be4d451462a3e2b22049a8f94943ed612c447c8988793f1ecd50a713510d24a4d4bf39c25cd523431c5f87caee52a5208f36c3046d8d523429c4d54f2c43eca78479ce52826d0f0bb15b434b88869714fce71ec36c9f87720e21237cbb0a73149341420637c5f8b31de53c971034dc50436442ab22feb898341c52456ca793740c504b59de2c256c5ac6f4fce73842b65ac528ed47c504b5a1a2c2b88c792911f20e53d715e41ec9b8b1af2b288f90722653d4511e2260ed39c39c9747c5f84b8bf292878ad9be2825f4b29de1ce25d4f0fcbd)

set_option maxHeartbeats 8000000 in
private theorem part108 : ClosedState 86 238 (0x200000000000000000004200000000000000000000, 0x82080082082080000082003100000000000000000000) :=
  br 115 (k 8 15 0x3b434d5b1251da83869a2624a77852486ad618c5cc9b94f2aa27e869494142bc4994f10d1f641c8f94f18d710b327e1de4fd6b385110b91c220a385071070b13ec3bcd70ef4351b0bd0f6102584d716b4350f0d91623ec4450d44c5ac6d86f0ed51436cb688da8a3ac6347d410f91823a415e498a538c4dc4d9761f226e47cd906d86f47ce30b5aa28697a0e92746c9c28e83853f07b3bc4b50310e09b0f68793f07b47ced1032e215e9f89fa1a8885150f23623a8f9b69488686994a21c5458f11f1a66da9a0e129a555070cb1a210e6aa9e2b620a21ca6a0e036bba361073842069690e9f8899031d622a5cc369ae23c5ad0d43d35) (k 8 15 0x7093529e4fc2e4948fb1a250429d9b0a75dcef14f27e6f84d85891d314475190c51da2ed4f0ed1454a4a694135c38c4996d55c23a3e5830811be8286fa9abba1e1622da21ce30d724c2c25acbb9ae29d3f40c314538d31ae1ae1c635cbb9da1ae68a1e10e116344d714e5dcef14523a414a88ef1aea7a3629e11a3e4871110c543c6f13516d102a687c90ecd89a88893521c236878689c63e54d08711b53d055dd070df0e33ec7c8314699be1c6314fb4741c67d83147e9f63450f10f2066fa529b853c578df0de8e883a220de2d663d1118c6b8468d51f243816d1d1511de4188e95934d291191410873ed8f5351f)

set_option maxHeartbeats 8000000 in
private theorem part109 : ClosedState 86 238 (0x200000000000000000004200000000000000000000, 0x82080082080080000082003100000000000000000000) :=
  br 133 part107 part108

set_option maxHeartbeats 8000000 in
private theorem part110 : ClosedState 86 238 (0x200000000000000000004200000000000000000000, 0x82080082080080000080003100000000000000000000) :=
  br 97 (k 8 14 0x82aca50426eb294d36c3bc538539375345c444c8791b4d44dd4d39c44c46c89a6a1cea690ecd882870a9a13f23e659374a44ac3e51f5043ec8f8a511f50443c9f8fb29e4dd05126d9847d5707ca3e20a869ce0fb25653cdd31c1a673a6e8889f90f4d58313f10f1d65384d50f1114fc21d1f31c31c29d0f1deab837a6e858538498a74047085297a23a8f85f8879ae1ae315130c547c570c127e26e7c8e11bc4a4709051da2163bc8f9d61766e90eb582fd1321622646c85a9e2563e4414e71ae2065fa6e1d62064953737c4449a9292161ae7c89493539c76a7e10b41444c4052b5343e5411031014452909b3b50f16f1d23149a84e8c526a438748c5135555293bd77) part109

set_option maxHeartbeats 8000000 in
private theorem part111 : ClosedState 86 238 (0x200000000000000000004200000000000000000000, 0x82080082080080000080001100000000000000000000) :=
  br 85 (k 7 10 0x8b20630c4dcdf0c32ee63831cd90931b2a88ed39c23421c6d9faac8808d923e1628ca9a29e30c31c878875acc789b90f1a673a2217e37c5650710d39c23c9b90718c10e8f94f17e4dd031074fc474444bf11144c9b90731d0b) part110

set_option maxHeartbeats 8000000 in
private theorem part112 : ClosedState 86 238 (0x200000000000000000004200000000000000000000, 0x82080082080080000000001100000000000000000000) :=
  br 103 part106 part111

set_option maxHeartbeats 8000000 in
private theorem part113 : ClosedState 86 238 (0x200000000000000000004200000000000000000000, 0x2080082080080000000001100000000000000000000) :=
  br 175 (k 8 16 0x55c638d70f61ea1026b89740c23a8188191125c53a36102109504ed103474888f947c40c7a95714e35c40c9743c1da4d51b0a09ea4747c98e2da494e341c1f235433c76a3a07b5acf531c4143d8768ef2f4770a79aa18e6787697a4b84fce10ef1a33b4630b3102444cf41d0b09720e4d488883a3a12e2fc83a164981ac8da0622a4951f2ae1dc43c8f9ae24c29e3ec8691f31c19cd75ac3f48290d0ab9de31d0f10f1d28da6a61822a82867a822927082e28aa1a5e8f909347d6b10f10f27e41c3b8cf4748d88a97947c56ce30a297a11a504c88634349fa4a0d6594f93b43bc7c90d11f21abc94f10d5251113f0ada363ecef4d4e708897e23c3389710f0ed1ea838f91070ed47c7aa1663832cc739cab) part112

set_option maxHeartbeats 8000000 in
private theorem part114 : ClosedState 86 238 (0x200000000000000000004200000000000000000000, 0x2080082080000000000001100000000000000000000) :=
  br 127 part105 part113

set_option maxHeartbeats 8000000 in
private theorem part115 : ClosedState 86 238 (0x200000000000000000004200000000000000000000, 0x2080082000000000000001100000000000000000000) :=
  br 139 part103 part114

set_option maxHeartbeats 8000000 in
private theorem part116 : ClosedState 86 238 (0x8000000020000000004200000000000000000000, 0x2280082020080000000001100000000000000000000) :=
  br 139 (k 6 10 0x10e768aa9b62f65cc369924d41661b4db0f664c21493af61f2b5ada24e21c6b888986988368348af1ec1ecd714d26a354414c91a2444c30d11b6414648ed22240531098ada1ecc497f3e563) (k 8 16 0x24ead8829072ae21c6b99b5045b45b56353458c93a6a0fe4d48c82e5352ca5c43246aac63d8594b895e20a20ab899a4083f94d0cd136379622220deab8368fe2e24d48130c5c42bcb0aca5346193e163594ab14d1115949a90e85817e36c690c6ca830c6a9024056d3021b630d6317310558c4943d8378c621c21d0563d4108291121649c6bab61ae49d7b0d758d6509b0cd93556c8287530c614b6a16192464669052e61d47b5c4e7141135282378588db07b9c2136588de858a09351411ba3d46e5354a4c306d90215e13c7b1352ca5b45b48513528242d61384282b68ea738b287b8af2122125b46e986948575092c68893e18e414ab5ac31a53446d6d2aa7688107b04f3027c8b94d42041bc439da4450b15d2ea1d230c345652043a86891521c13c9a8f6738848948de2128893e0f917e335112ad5f)

set_option maxHeartbeats 8000000 in
private theorem part117 : ClosedState 86 238 (0x8000000020000000004200000000000000000000, 0x2280082020000000000001100000000000000000000) :=
  br 127 (k 7 14 0x1622ca369572c610abd83bad625a29aab8a2378a68a696555c570598c722aaf8948670feb58b5aca5c47517b0a25acb18c6196324588658d540458d110f91c6b894d27c5ac62c8507722232d5f2ac4549e853aca18c2e49a96542c324888b158c87) part116

set_option maxHeartbeats 8000000 in
private theorem part118 : ClosedState 86 238 (0x8000000200000000004200000000000000000000, 0x22800824200a4000000003100000000000000000000) :=
  br 132 (k 7 14 0x70a322b642c8896b4b457cd50ed222aa8748e12022e46aa824d421c3d89eabe1ce33d670e73224d46909326ac186b8e22e227a8892926a4096a15f3b457cf90c31a46a8af8748d54b44d519204bf17d29a2be958af95149413c458f62be4f85c90e2aa9a8810b11025ac204595250514d2825acdd0cd8a093556ce719e20a8b84588142cc9) (k 8 15 0x59480871102b689a91120a42c8b89a90239c870a714d0e24d56d30c45c618db1ce4d87c8e31d23b43a5050e339c7d0cb1291f2444cf0871367385989b19638d171864d4690af90e29c4a48293e12630c4f97e1365cc57cb987b282719ce5c8b58678e722e348be96b1f43249490526a5c81a4c90ba4d45cce708b1a22c4648f620a45c9a90e135554b09b6bb9ae19e36cb58b59ce4d4192ab84d95539d0b06b166216a094d26a8c8af96711928273a3609b38c36d0745c36c61d0b1051bab5882abe105252ad853ad673b021014d44d4c91ba10556c3e5731ba5ace749ce1)

set_option maxHeartbeats 8000000 in
private theorem part119 : ClosedState 86 238 (0x8000000200000000004200000000000000000000, 0x22800820200a4000000003100000000000000000000) :=
  br 142 (k 7 14 0x4d436c679f218626cc10ef2b61b6839a21be38c4f85c9862226a827cc133cbf0d526a1822ce1f4e31ae3545c9354b4384688b9504329ce1f23844f51111123c0de26ce71b6b384349f5ac24c7726a1b63e47098114e4087f2d430c678db0b146436caba7a23227c384db2043845c8b12aea490d414574b98b9aae1dc35d5b0a7434c9) part118

set_option maxHeartbeats 8000000 in
private theorem part120 : ClosedState 86 238 (0x8000000200000000004200000000000000000000, 0x22800820200a0000000003100000000000000000000) :=
  br 122 (k 6 11 0x678db07f0cf474a08db35c1fd070ee282438678db0db41c438408cf18660c38d6b43c6f0930b930c5ac42840a6a6797e26a504dd) part119

set_option maxHeartbeats 8000000 in
private theorem part121 : ClosedState 86 238 (0x8000000200000000004200000000000000000000, 0x2280082020020000000003100000000000000000000) :=
  br 127 (k 6 9 0x13516b36c4146503b8ea0db59c8713e2ba1dc712d41f24d42c9821c62cc3b8e22c46f13d2922d677836ce31662325ac6b136b39ce0c635c3b92b2aa434c9) part120

set_option maxHeartbeats 8000000 in
private theorem part122 : ClosedState 86 238 (0x8000000200000000004200000000000000000000, 0x2280082020020000000001100000000000000000000) :=
  br 85 (k 5 7 0x49c888594b5a4e7088e8659ee10a32d1720e6182f8a4a562ce214cb0ee7f842d1f20e32c87) part121

set_option maxHeartbeats 8000000 in
private theorem part123 : ClosedState 86 238 (0x8000200000000000004200000000000000000000, 0x22800820202a0000000003100000000000000000000) :=
  br 97 (k 6 9 0x8888391f15f32c23d113b456c9585394129a8f88fa0e25629cdb3e42b6538cb10d2fc5049a8bcabe282b6a0e0fe554ad8c1a0e6b89487ca824d51f39c1a61c26bad64d41a6538bf57cf5) (k 8 16 0x1264743b4538ef20eaf88f8a0a0ec1841cc90632e641c0cd252c5290dd17146464838ada1de4d47caee3a8658dd1c641c8c88c9ae20ea09c21091da7490d0f61ae41c3b96224d050cd1924141b242440a6a444a0ae6222c190e1292b2838564d31c28293e1f229246483abe10f2c44fa9a0d31ce588749924f5290c91621624254911e15b4249f4141bc648589a619213e69a4e19256c779ce7085c8b10c71963348121d0b088873926324bf10132c1ec4f8c90b987b434e709f32c5ac47a92718554afa120c25cd6d0af5650707b2d623cd745c4147785cc9b3e4504a69351da7181c54122e23e444a70f95b4cd15f29a1963bca69355545aca693e20a76a1229a57c858f920a1de32c4d9ce2928b9c222e2e660cb5a822129a94d35c26a1923fa4a1c632cc58ef5249ea3a678828878879ae4584146c8c94d43d51155435c708c90ed43c8283a9a6a68878729ce222828649053347a887564db)

set_option maxHeartbeats 8000000 in
private theorem part124 : ClosedState 86 238 (0x8000200000000000004200000000000000000000, 0x22800820202a0000000001100000000000000000000) :=
  br 85 (k 5 8 0x1da22e32ccf10134c32cdb10b23a1b67c8ed1c219661a0e2a245cd7) part123

set_option maxHeartbeats 8000000 in
private theorem part125 : ClosedState 86 238 (0x8000200000000000004200000000000000000000, 0x2280082020220000000001100000000000000000000) :=
  br 127 (k 7 11 0x778cb1552ca3061c4f50e15246f07714e1625985c8e132c21cd743c29c644a0a0e3bc6b8c1aaa738779071071f445c838ef524282839192024f48f13d35cd30f90d323caa99216227a698c920c0ed32c6c9490cb5952b0cb0d359441a0e35cab) part124

set_option maxHeartbeats 8000000 in
private theorem part126 : ClosedState 86 238 (0x8020000000000000004200000000000000000000, 0x22800822202a0000000003100000000000000000000) :=
  br 97 (k 7 12 0x534a083e42d4ed19237847cc724e698cb1052fd0b033a0a1f21fa3e55f25237824d0534c49cbf3bc216a6865a8217e37482b060de3b43b482926afa0e1b62c2768f910b2223b47c9054242145795f0d260cb594d282b6a1e15f58c5ac42c6b1bcf5) (k 8 15 0x930829d23e50f0a69aa3243249b0ed414394828949053243644987b3b4b90c71151de3946aa521de55c27caf12682a1218e37c57cac88135422c204df3243a46f8848df3249f33424cf50cd1ca3a46f8ac9111d23d4d50f50ee37c4447a98e32c409da438838598df62c15c3d86f20e578649360b134c64a4e0de439c2858768f91c60e23a4a0857a0a1027a83d50531cab88742c3e482888abe4a4ac89b18321d0f1112d62b2415270cd21cef08790e2b24a4f512929a709ee21e0f60f6afa525043bd4d35ccf0b51da18e8882cced16a828668f50c920a374af0d5216b18d74a442c838859071bc698b6a1ea085c8f51de1aa688858f937c42c8790720aa08344873b5590cd06f38443cd7534db)

set_option maxHeartbeats 8000000 in
private theorem part127 : ClosedState 86 238 (0x8020000000000000004200000000000000000000, 0x22800822202a0000000001100000000000000000000) :=
  br 85 (k 6 9 0x16314925a938748ac9da1967090e5dc61a162ee2ee439091092d65a8c34142fc6390f08713e30d0708713e6d88796733d11) part126

set_option maxHeartbeats 8000000 in
private theorem part128 : ClosedState 86 238 (0x8020000000000000004200000000000000000000, 0x2280082220220000000001100000000000000000000) :=
  br 127 (k 7 14 0x111087126828808e10ee3d46c8949ba1ea364598c7464364c91bc29a5047c8e12bc31d1106f3d41d44f99613e5b47705c8caa482e54d0ee64a1e09f1fc21e3348719e27d0b1de36c5947a8ed20a3883f89b324830638cf1b638472a2216a1d4cb0d7364394828f924c3b4b58b5594ab) part127

set_option maxHeartbeats 8000000 in
private theorem part129 : ClosedState 86 238 (0x8000002000000000004200000000000000000000, 0x22800a2220220000000001100000000000000000000) :=
  br 173 (k 7 15 0x609ce3bc768d51d22d67a9090db1f21f2648d515916647ccf0bf18e1753bce757c33cafa322125648ea1e5781f23bc6f8a23544246f99e968ab1712ca6486f909414cd06b0ee41c414afa4e708b69070ed1c2445650cd56433c73a6a438658cd0cd20e5888e90520e19a4386f36c47ccf0f91d2434c926c324af8838a734c25a8f97e2acc3) (k 8 16 0x20c438ac9be2aa6787c9413243a46fa3218e21c3d47499e878ac8fd0833a48085887b1265c8458ed30c6683048899e30cf534c21c314c32ac33c20cb90833343246787b26c439ce1b23b4738599ea26a86849a024c41b4459190b333c22cc30b91ce4f8619561be39c6a9268f97e3162be86819a8b8e70e2b68729723d43da3e0af47cab8588c91c2414e74f427c5f88ba0a43c434e752447c6c949202989c622a5947f90118b38457c3687f0eea487b91718e1dc4549f4c41aa3b47a96a1be3541dced2ac738e1554cb0ed1c22823048c99220a4447c83f9922b2574c115f3849f0cb10a3948296220a29c6588321ca486598b1490c516a65abe0e119265aca20cab41c20aab8a4abe24243c8293555421c58ab217238561033877524594ac9195b45643bac2bd857c73a9221e46473ac2b584649691524223e5888ca22aa96d58cef)

set_option maxHeartbeats 8000000 in
private theorem part130 : ClosedState 86 238 (0x8000000000000000004200000000000000000000, 0x22800a2220220000000001100000000000000000000) :=
  br 133 part129 (k 7 13 0x1ce1cec18db18313e0de6da0e1352b25c5670cb4f4ff08e99e8f836c690de1ed1711d24e10a8b9561fa32c709270fd41c2bc93a3e3bc6b8558d31ce16a3bc4c4d743c49c778b34156b0d324e22247c870873d559073a022da7c83a51d2da8787e8d32b21923f474a3a1bd075040e6af8af8af0e68e86d8e75043844d5832be83839c8eab24d52738d5b)

set_option maxHeartbeats 8000000 in
private theorem part131 : ClosedState 86 238 (0x8000000000000000004200000000000000000000, 0x2280082220220000000001100000000000000000000) :=
  br 149 part128 part130

set_option maxHeartbeats 8000000 in
private theorem part132 : ClosedState 86 238 (0x8000000000000000004200000000000000000000, 0x2280082020220000000001100000000000000000000) :=
  br 141 part125 part131

set_option maxHeartbeats 8000000 in
private theorem part133 : ClosedState 86 238 (0x8000000000000000004200000000000000000000, 0x2280082020020000000001100000000000000000000) :=
  br 129 part122 part132

set_option maxHeartbeats 8000000 in
private theorem part134 : ClosedState 86 238 (0x8000000000000000004200000000000000000000, 0x2280082020000000000001100000000000000000000) :=
  br 125 part117 part133

set_option maxHeartbeats 8000000 in
private theorem part135 : ClosedState 86 238 (0x8000000000000000004200000000000000000000, 0x2280082000000000000001100000000000000000000) :=
  br 137 (k 8 14 0xf70b113e6f8a71f20fb2c46aa9a1c637c204d508f2c44f89341431c6583f881354870930f61a6584be93e2ca2048715d1bc1bc6fa827084f88b2222043a44090e2ca3dce12ac05134c558fb20ab885f8d30e11bd4d0df0de205410814d4212828a49f21f2a0834d4d15141443a221de3e4728d14d57730c42c1bc8190535442c829621627082c470a164383f8d315d42c7d8e127c1448289ea9a618379262ca2e27d88596a10a61863887304ab3fc4748287ca161567f87f88f91142d4d0b310e0c21e43498ea088583d840a16c788f4d4cf08b0da33c1bcb11712ca1fcac95727c2c4871552ae10a22cd307f2a25f9860de564354708694d47b1a12ca192b888186f1c63e57d1fe56449cb8959444ab0ab24d17) part134

set_option maxHeartbeats 8000000 in
private theorem part136 : ClosedState 86 238 (0x20000000000000002000004200000000000000000000, 0x228808a000000000000001100000000000000000000) :=
  br 149 (k 7 13 0x2ae5a84391f29e3bc6b8d7aca8884c4b919a172b685c8cd3bc53c379c22ee8c93753420e3dce111f1be344a79a6ac8878839612de4dccf0d316d43ced5042ce23cac90738421e5056d2b258cd31fa2ae2da699de948b79570cd34c5bcbb8929ee418bb8cf82d09aaca1e1593dd4f0672de5dc43d4f4dd0b) (k 8 15 0x69a825345cc8c95507719a8587388719aa094d5dc504a686794d67c5356f12929a3c5575b41dc8387498e39c22c619ee0d324c7bb062a23bc7509698635c4d8af4a43dc7d836a3243ca0a9a8e8a092908516a282699da2325cc8e9ee25a4646991d1d44b48c837a822826999e7a8444a6a3229a69a6214d19e21d0b1362ee69ab21412b2858b6a2215e2ad1d131534504858b08c2a1a384850ed2b25a8d5093414a6a1ea787e88390f3841ed05177232a68588e310f33d41033cfd2a234d590af19eb1a5209f1ee6988f85da1e3dd190af3f51d1590854f4b284789f2c45dce308e9292bca789f08b23c610532de5eccf42d37)

set_option maxHeartbeats 8000000 in
private theorem part137 : ClosedState 86 238 (0x20000000000000002000004200000000000000000000, 0x2288082000000000000001100000000000000000000) :=
  br 147 (k 8 14 0x378ef0f727c4f43a8ed2bc33c14a678bd2c4545051da0ce27c1d4af0b315e37a3a0752bc678738ab21c37a22b582c5a72c20ca9b89687b8ed3c41d4d51568887b8878df2ed050610d324d0b5941bc6f91f26e3c47d8fd0e71721e22e4f526e338778b534c0fc6f8af0ce27c37b061371fa4b4b110f0de4dcbb5941763b4870b11da4f89b8d333c3d47d8deb5a522ce124278df1290b142c8e97732c2ac2ed052527380fc752f41d44c4f10753e41d4e947c1664c50f1692aa8f8b795520a6794f44559) part136

set_option maxHeartbeats 8000000 in
private theorem part138 : ClosedState 86 238 (0x20000000000000000080004200000000000000000000, 0x2288882200000002000001100000000000000000000) :=
  br 143 (k 7 13 0x21e14134d1110f16720d6b0a09a616a34c72a2216a7cabe2aa5641d4668e550434cb1a6a7384447d15f25a50492ab22aa504ab99a8582da88abe1da59d4d2b22be34c938df0c29a844caf1be67d4135444cac869a9a1a657c8ca6a1a657c878cd42cc709297562cab10315742c4d4ac9412be7c8859411da2d442a1eb08c98578cd2b2504aaa160bf1824252521e2164ac6999ac78248c11ca2fcab9755ac1a23a59357d29) (k 8 13 0x18e4d4a0842d593dc34c9a979070ab25049aade838438838d3216ac8598e90b52bc42c874a441d411ae87841d1129a2228c869863a1ea093559c216a686990517e43d2906ba1e55421d055ac34d3555c4645590b1a619a29cef1ae16f2fc4d4b51a68387a8e91da4c43e4a0ace136838d743d5f0750f72122bcb78aa8bf42d6b07b92d21234d050f725a34c84a22af87390f17e1da3bcd30cd5c435c7784297e10a3bcd35ac5555f4a460cafa9a2221667e8eb1f20c737c42d091095ad0512b10135e828bd49434c3e56b1d55910b10b1c23d43c8c1a5a424bf12b0bf3ad5f0c1a5a57cd34d5271092b253457d3515926a14ea0a562824d51307a9c23a4728e71414ad2915915f4ac8988c95f4d444d4109eabe3168c94142c55d294954f)

set_option maxHeartbeats 8000000 in
private theorem part139 : ClosedState 86 238 (0x20000000000000000080004200000000000000000000, 0x2288882000000002000001100000000000000000000) :=
  br 141 (k 7 10 0x1c22aa57d0b10b1c22123855f4a45b457d094d435c758639ce32489a8210b2d6b78c1858a9a938748d30e93ac708a69550de2d50957ce31832d6306a68b7a8217e26a738ab16aaf9f213d25a8892912957c3bcc1a9a1a65bc21273abea099a2922d485929109292af857d055050f) part138

set_option maxHeartbeats 8000000 in
private theorem part140 : ClosedState 86 238 (0x20000000000000000080004200000000000000000000, 0x2288082000000002000001100000000000000000000) :=
  br 155 (k 6 8 0x1ca0e538cd112b30c38c8788f91b39d4108317106d4ac7d0e318431c9097b37d0512519a43c5ace34a429a57caca5a2ac34c848e35ed0b) part139

set_option maxHeartbeats 8000000 in
private theorem part141 : ClosedState 86 238 (0x20000000000000000002004200000000000000000000, 0x22888a2000000002080001100000000000000000000) :=
  br 141 (k 7 15 0x38469935069a6a445271353dc4449aa3e50411e969550a75fc1562fc66aca07a9a94d47cb794f2828583b47714e0ea4d4bf0ed1ca8f84f8873dc156439aeb588f94f19a2ad7711f2de0e51f243aee1675acb7a3a081a4eaa9914a440cb39774d418e8f87f504e70ed2161268f8334688f91c21c27691e1bd0707519a1847298e18e59c579ce23e7b8499292fc39c5f8d34d55f) (k 8 15 0x3bc41c868fb206768b298309f12d53cb78bd10a1d56b0b11761d2304699daafa3a1ce57caa86b8ef17eb58c90f91652aa182af8ea7da5229221a4c44c4bf11e96827d2d3ec3543e460a4a5955f0ed1f62ad5542c5cc698bf1da464808ef1ae1aa869310e7156aaa22177216648708d51d657cfb1611094a4bf0c10f2086429a69a8688f91ca3bc3e43953560c39c43ad610e5343953557c5a4b585c9351354b4b9aee15647459d3539c2bc3b54d26aaf9d61ca10eb589694126abb837929046982394a09daafa061571dc638ef14e20e438435072ae22c538c725a6983d49a8d519a9697e24e31cab09688b1829396f03931d5f42d1f0e117a2aab285787f1be3bc5f86ba7a0df2d50d0e11d2aaa5221a4c4aaa2217e2ac698fb5343ec5f8d34d4534b28ef1622d69491d03d0625dd352e606d1ca9a8e72ee1ce42da7156aa81bd1d5051f1070e71de29c7b1822924747490d2f4a684a4e71ee41ce153d13)

set_option maxHeartbeats 8000000 in
private theorem part142 : ClosedState 86 238 (0x20000000000000000002004200000000000000000000, 0x2288882000000002080001100000000000000000000) :=
  br 149 (k 7 11 0x1c2838539de2de0dab39be12941c6f8948c93e44a46499ab98384f916b2ee888a79571de47d2911f2ce9a8708cd0cd3a48fa165f89a8ed1293343bd6b0cd9163350b34c34c788639075043d45a8bf4a40e237c839271d4f90bf16734d350c71be47c968d30df20e47c3b8d624c6446142d5f0df23e23e37c65a16444ab) part141

set_option maxHeartbeats 8000000 in
private theorem part143 : ClosedState 86 238 (0x20000000000000000002004200000000000000000000, 0x2288082000000002080001100000000000000000000) :=
  br 155 (k 6 13 0x2364548f90110d20e53caf8a795f3dc34486a3e4543dc9f47457c4d8ab3e41ca3a46b8d323e11a3955f3ec81a520d70e523cb117611627cf744417a3f8b10bf15f3d4758c22ad0b) part142

set_option maxHeartbeats 8000000 in
private theorem part144 : ClosedState 86 238 (0x20000000000000080000004200000000000000000000, 0x2288882000000002082003180000000000000000000) :=
  br 167 (k 7 12 0x7d17615e7b85f86f42c34c648bf2522ec808f61de1de8286ba4a60849480a06434eb06390d202348ac9352bc29c34a521614047b929385130598631f418c44480a1a3483ea520fa474c747c0ae2ed0d10d5242ec3849340d0f) (k 8 16 0x2b21ac499350fe1bc334bb9de2fc0c257b1e07f0de5044753518c2f47091d15523abb8949794d421d413bd6f0e914116aae860d553e43a5491412b286a1e15e21a8787f13521e1fc870e9384f70c71963347785a86f38421a668b517e888259554a41e4bb96b4d56708588a929564af0a73ac0c25787794e1dc9b13518e13629d092b243abe0cb166bc8ed0b32f25544347d955624c1a520af3042bc378bf16688ae223218243aca0a48fb24a609da2062cc86a223e55f0ef1be1dc2b88697a38440c8690eb583842ed053e44150d5652706f2de31c348f71350f618e5643f57c1a4af87a9250da3341ece526d290cd0cd0c760c9b18c1f23545c8cd2de4341bd1326c7515f3061ae9a83893523a44c7524c31c5647cb4618e335831350f757c3e55924e7d849a2610d2cd0b21d1f)

set_option maxHeartbeats 8000000 in
private theorem part145 : ClosedState 86 238 (0x20000000000000080000004200000000000000000000, 0x2288082000000002082003180000000000000000000) :=
  br 155 (k 6 12 0x438809c20729035550908190e47cd11592aa7d845a9e88838c3097e2b26fa0a0fe0ea6f880863ad61ecc1a3ea085948a97a1363a905474282595031412caae85787f4350b) part144

set_option maxHeartbeats 8000000 in
private theorem part146 : ClosedState 86 238 (0x20000000000000000000004200000000000000000000, 0x2288882000000082082003180000000000000000000) :=
  br 67 (k 6 11 0x10f13537c778bd1da1be1de3dc6f9591b43bcb335416aaf85890624e55cfb32c20a5885dd2b23e49c3c9da638564b133416a19a41a4e55ce1) (k 8 17 0x8f9571d237c1268c8fb3b469cbb8f724e6a9830f921224e53cf1109464878465093b54d11d1a621e748849be9487a864824a12969191091be464d311511d1ea6082b90a8797a1ee23e55cc910917e5e8bb8bf4643dcaba1e1920f54148312ceb0c9089a3e23c6f8f734c41cbb8771ee41829c938f73546497e0a711e968939aa324fb08f8f75dc37a321ee49c478ef4141f62b88f0ed1bd0f2e449c7a83ba225642f47a8cb1aa2bc3b83b9be31c1bd071ac20a3548f1070d549c6f2c434c6f8cb20e24e3d48d8ee498fa2be20e29ccb1c60ee29cef05743c324539be21e57cc726c55c31c3a4869be1ea55ce34a449c878df4143bc8f95f24e6a8af8df23e3bc3bc670fe5899a25a0dc3b866caf1be2b8828f511e2c23babe0ee5ac6987c8eb1c623d0f1deab8828a7a320deafa0e0da2143d8878855947695f3dce1)

set_option maxHeartbeats 8000000 in
private theorem part147 : ClosedState 86 238 (0x20000000000000000000004200000000000000000000, 0x2288082000000082082003180000000000000000000) :=
  br 155 (k 6 12 0x852ca7b8b28f91aa384468832bc1627b9960a69ee3f8af34c1e23dc74a56196818f92fc2563d4438f9354698e531c25263843a1e0611bc438572bc4a4748fe2fce3) part146

set_option maxHeartbeats 8000000 in
private theorem part148 : ClosedState 86 238 (0x20000000000000000000004200000000000000000000, 0x2288082000000002082003180000000000000000000) :=
  br 115 part145 part147

set_option maxHeartbeats 8000000 in
private theorem part149 : ClosedState 86 238 (0x20000000000000000000004200000000000000000000, 0x2288082000000002082003100000000000000000000) :=
  br 79 (k 8 12 0xe108716726e53ce14445bca789b8ea8e870870a6e1623b527101126468d341443c1ec668f91da938b995515512d1b4a42d624c40c3ad75212768f70b11da414d349c424728708e538c3ecd32062063ec699ee9b87686b907384388788b520a24cb59de2d669a56af841d5f15f1d621d0f0609ce3ac3b4d30e10f91daafa4a4152708790e10e66aae07f0ae184af9294b457c38d0f5543851920a9b834c5f8c911b3848b0e71da3ad2514d2b21f50f53d0b) part148

set_option maxHeartbeats 8000000 in
private theorem part150 : ClosedState 86 238 (0x20000000000000000000004200000000000000000000, 0x2288082000000002082001100000000000000000000) :=
  br 85 (k 8 13 0x928c71be27c2ee38d0f24e4dc6f86f90e8283e4d713e888bb9371ae27d1d08990d13721e47c27d273e5590234d120c53cb3a92888b396f21e53c9b86396747d1d39c0f72363a8b29252c4f90f706131c23c4f87718e878658d318e8f9374740ee27ce70f90f52fc73a4e4dc27cf74455f1251ea19a8281fcbb8ee87832c6697e8f8df0888fe24e43c7718f2f44549f0b919a37c3fa1a7384f85c9a61ea1dc3f9922566f83b9967b8738df19a1be3dc8d96f32c871091a69b8928f515f334438a531d0b) part149

set_option maxHeartbeats 8000000 in
private theorem part151 : ClosedState 86 238 (0x20000000000000000000004200000000000000000000, 0x2288082000000002080001100000000000000000000) :=
  br 97 part143 part150

set_option maxHeartbeats 8000000 in
private theorem part152 : ClosedState 86 238 (0x20000000000000000000004200000000000000000000, 0x2288082000000002000001100000000000000000000) :=
  br 103 part140 part151

set_option maxHeartbeats 8000000 in
private theorem part153 : ClosedState 86 238 (0x20000000000000000000004200000000000000000000, 0x2288082000000000000001100000000000000000000) :=
  br 109 part137 part152

set_option maxHeartbeats 8000000 in
private theorem part154 : ClosedState 86 238 (0x8000000020000000000004200000000000000000000, 0x22288082002000000000001100000000000000000000) :=
  br 115 (k 6 8 0xbd8eb15122a1f67b98630a22aac9770f73ac5ccfb1ec1fc5285893d1b263d111fe5583793d22a364808598b7ae221c7085996f45cf70e12a23bc4f8d738d6b) (k 8 16 0x31c4245aa221c62fd0508b1ae27d1d0f11ee162344788ab3e434d050f11ee2ca588d117288815c7d9f21f647c6b89f2942c48fa62b59861a62fc4b8728e121c25c778588f73ac698e527c378758ef2de1d6534692822de3647b8e33247c834ce31ee4f8960eb1665e8f91c23d83c54d2b24447c91d2a24642ec2fce349c2fc1c4e31fc5c4888f134cab0d30f93ec9889488ea3e3c44f48e9ee384c930c13e1c8718ef1d213e588e1202b98558bf12eb59268b82f45c8d922e49887846a6e618e108d1a645c709960c35ec498d607790d414949175ec7b0d914a23e454c31c24d8b188a88aa82172a69867d8789150d30fe94886a0a1f28b8e102ccb11f28b87c9863588a9011c24d845c6f11f21c8a9f6b58748f11173dc7086389f17145cd32acff)

set_option maxHeartbeats 8000000 in
private theorem part155 : ClosedState 86 238 (0x8000000020000000000004200000000000000000000, 0x22288082000000000000001100000000000000000000) :=
  br 133 (k 7 15 0x53423c43aee1ce11a15caf18e2c24649f05713e888748c329a1de708de12e498468a797a384ff0be88a15c3846f2957b03f93e21c1e23a48ea2e22e534b114d3846f04386f4a438458a9a504a564c0eb1149f09724c384529151bc1bc708758864383f9710971f28bb0ab584f87d88b13e2b87f90e12e3fc4f8f622e4a4438de3c894831d1f05f10e59ad6232928948e323e3fc25cef61c3bc2950510e2023e54d3ec51) part154

set_option maxHeartbeats 8000000 in
private theorem part156 : ClosedState 86 238 (0x8000020000000000000004200000000000000000000, 0x22288082022000002000001100000000000000000000) :=
  br 103 (k 7 14 0xd11d23e4668e11560632cc404b68ab1e4d30e92223447c8e10cd2acc90bb26a1621a43c91e828564b31928782b89090520240c4b47b90520245cb10f21da4f91e206334879172ad8f11122e4d4414878694a43dd370359ee3bcc70f715c40c708d728a4d41ad0538c5549f18608343cf90c6a0a43cab5ac1b28884f9da3e42944383f93e26a3d9c62f21b26987923c3a44f4d331c3347c90f2ad5f) (k 8 15 0x1ae7786b9e23ac41c848eb3b438c49a0a1963346c8c51a25acf90f11de34c71871966232758698e91ca26a24ccd4140e32cc7b0eb29a49838c78966b597a19638c598478930f61a43449f3aced12522a1ee3ec848eb23431cb78d224a32cb584791631cb10e908738c9290f11f1261d67b91a688749071ee1a67593e64838c8720e7084f8768f6212498388cd5442ec71a4e0f624cef087384f945c43c818e313e0e343c5fa0a13e7c83dc438cb4243dc6487299624e1fce311f34cb9177335170f10d31c632ced1c213e43c66a2211f21e659f2af9560bb126828f908398e20e43c7c9e22aced0e14d443c3348490321e9483346b176828768e52061922e468a1e2523146899a888a49271de7c87ca6abb85451f1da4f443d2920a252414a50651f64dcf91054c56b0e10d11c25c87894d24c334728b91a23853505f0b93ac788e10f14a4c945cc3)

set_option maxHeartbeats 8000000 in
private theorem part157 : ClosedState 86 238 (0x8000020000000000000004200000000000000000000, 0x22288082022000000000001100000000000000000000) :=
  br 109 (k 7 15 0x16f16623e3e4498cf35c15c4f9c627a778a28ed0bb41415e598cf5ad171271a24dc718c713e18a34d4556435c828828ed31c9b882a8ab283347190d3ec8793725a242524c91651863bc7911711f30cb909f19a38cd10831c21e23ecef3e54d0618693d433c38457a2e47c7b8d30731862bc5ca1e21e47cf15b41cc618af3bd290df96a16a33cd315511e2e45a87cad67d8348b941535) part156

set_option maxHeartbeats 8000000 in
private theorem part158 : ClosedState 86 238 (0x8000020000000000000004200000000000000000000, 0x22288082020000000000001100000000000000000000) :=
  br 133 (k 8 17 0xcf1f28484b86f26a26a5e8db0e91b6649721b64d41fc9f3347a823c9314d1bc679c219a3d4708588f91c2658c726a1ea384a29b64387b93d07f1e22bd290e5534a50cd0b88a713e668e10748a21c47d11f21e57cb949c12e5c8cd5dc3c47a8db29a2f42f449a0e1d2384cf2bc5dca6a9e27a1fcac95f294d31270e117225c930af19a4f86690917249c7b09f19e15c5794a2ee14e288b921ce308b14e27c27c5399629a0be4b9de31c57c7299e14f19e708f51724dcf740c23c1bc439e24dc6386694f144292294bca0a4f4748c21e25dc7110719b454529726187685ca9a11e2bc2e45789f3dc514719de8a81dc2f8c615c3789f10e8387494533c404b88ed3e563) part157

set_option maxHeartbeats 8000000 in
private theorem part159 : ClosedState 86 238 (0x8000000002000000000004200000000000000000000, 0x222880a2020000000000001100000000000000000000) :=
  br 155 (k 6 12 0x869490f909f10e86b0e21aa28698e105738c7f13d20a8c8808438c71fe19a4f85f0ae8684f8db5241dc1dce540d8b073871a029e88185785f4347da0abd8c28938b91d2868bda063e583) (k 8 15 0xaa8e11da0e721e5748495f58465d550db116a49c60832bc5b44f4ed58c4585e8b128a69a0e1b61b61ece11862c430ced1073240feb09f27d83b4eb09f334232a492d0f11f6729352c4394d903b89f3e46390329264817caf837aee59880a0e12ec285652d2321fe44476abe7589699ebd8878419e23ecaf82d55f1067583189f0b121c6396615f2d438d0f33d6b13d0872e48093507b09f0ee289fe26a3783789f3b413e584f90c7484c958c3c44f8698d294d282289b64d488b068f85a86f16138c2c43d9f62c6838588c90c93ac564af1da0de0c6768c958c3e41bc41b0ab586db068fa2e1b215e1ca3a48298622a494c94a429c2f8e91b2282106738fb15d0d0e51b23847a8739052323d4a72924048791e1d22c4648d31f620cb090107150417cb0a1e7f845c7290316632c778be1626150f3c54f)

set_option maxHeartbeats 8000000 in
private theorem part160 : ClosedState 86 238 (0x8000000000000000000004200000000000000000000, 0x222880a2022200000000001100000000000000000000) :=
  br 125 (k 8 16 0xde1b238cc90633b41e2769861922d657ced2ac38c3b47195e424699630ab60cff1411f22c46c8ed16b306538ac9c66d8b685585c8d15145715161c3b5790b18ff2c43246f15122a468a68649363183f88d2ac29ca7986bd836c378c911eb787694d3dc23ce30c74d57308d10e10e7f86f10d12e4c47f11d1d67b86394e0d27186d1f2b587186d89a9863a86189a95e2fc691f22ca30cff11ac1a2e08d21c378869fe29e434438e336c3b49a98621a558989f21620c6768f916b3245349a8f930c3e4db5cd0f07b0630deb583187b3b458c1b47cad6648908638cb2d67c8b997b2a258c46a2e558a085c91744431ca08d13b4584c1a6a23a31c31cab5acc30770f65ec21c31cab18911a8bad60f92ac30c8d60cff0d12e60d2c187f91710eb59b68f85152121a3e430c7f0e34145585948a9012bc2ac69a3e20a5b4b29feb18868c307f39c504a69b62ac2bd055ec1629090d0fe3643457b57d37) (k 8 15 0x4b85f4347793516714f4643448c90d2cc51453d0d29c4f4435492622625244face7183a825d7d08e4984f88c962235793bd170ef21a2e40d25aabe05710e6d8cf43c4d4bf0ff22e33c4f90610945c7c9568f880876867a7a404d349c43c8f833c7b9b63944047ba1a8288c9453fc2bc8a8f747435cf94dc33c55864a5213e2ad1109f1567684389f0f67f84f4948ff34d3718310d1da3bce70ef3fc3b4db1569381ec5597e10e2ac3da3e33c59cef0870db1ecff45c2e41a6c199e06319e21d1126aaf8ab0d32be3bcff1730571563fc47a9e22a2c43fcbb1da8389290d29c2c2b983886357c698ab47c29ccf043a3e3fc29ccf38c47c47c588cf5e4ef45c39c7f8828ff39433c7f9b63e5373ad63)

set_option maxHeartbeats 8000000 in
private theorem part161 : ClosedState 86 238 (0x8000000000000000000004200000000000000000000, 0x222880a2022000000000001100000000000000000000) :=
  br 129 (k 8 14 0x1d63fc5e4e124e1ca1f66d93547c3747d88d1562e273a6e0ab49c374558bf544374839311414dce111f4d4b90dd29e2ca1eca89b6294d10ab0f916216621aa89711e22ad1d09f23a3e421ccf4a42c45ca6a8f83ac464ff13138d670bf1872ad1f14523a4247093153c3e47b9f68b87c8ab0358632ad0949d6b11d17213e988e10f91925c430cb120227c558438f913e6da3e1ce57c6da6e11e2ac17ca695526a719270649624051f26e8482fd290fb38c2c4b894147c2ac6da6e72ae60f61bc6789ea9a2026e8ab0c919620a678e326a345170cf14145c558ff47c3fc1fce74dd7b) part160

set_option maxHeartbeats 8000000 in
private theorem part162 : ClosedState 86 238 (0x8000000000000000000004200000000000000000000, 0x222880a2020000000000001100000000000000000000) :=
  br 133 part159 part161

set_option maxHeartbeats 8000000 in
private theorem part163 : ClosedState 86 238 (0x8000000000000000000004200000000000000000000, 0x22288082020000000000001100000000000000000000) :=
  br 149 part158 part162

set_option maxHeartbeats 8000000 in
private theorem part164 : ClosedState 86 238 (0x8000000000000000000004200000000000000000000, 0x22288082000000000000001100000000000000000000) :=
  br 137 part155 part163

set_option maxHeartbeats 8000000 in
private theorem part165 : ClosedState 86 238 (0x800000002000000000004200000000000000000000, 0x2a288082008000000000001100000000000000000000) :=
  br 69 (k 7 14 0x14e41c588c11b21662b24d4e714a1ce184bd11b26e648829371f62c6739822b8828e524e27c20a394831852cce71be3dc4147a8e541c564949052be0ae86861294f10e51fa2527488290718644c52911106788758a5364454759371e26488a9051ca608ca17e29c738df22a1d63c9aa2562fc7d8a50e7564ab) (k 8 15 0x588a69c23ac6f818d772622a8868f72062d627a4357b31416632ce11de36d4530436c2ac76aaa1d23dc75a6a1192625e8630cb36c7798a212464649012226a8f222647476880889a2e5e89b886955154a29b62aa434628d53bcd91632aa29236481a6e7e85ad750611031de22a8a2f24c4d53c44dc364c39772c42925893523e2888c8d31643c457d110cf1b63bc5b0cf20e658f272afa1552f43845913e05f2c4ac8c94342f4738a09ca0a539cd10611370c22c9c21d63d45051f0e7434c915c39439c9b9a21fe2fc8c93720a1ca94982166648ca08739c9b843a320a20ae1bc613843c83c929324d51172ad25)

set_option maxHeartbeats 8000000 in
private theorem part166 : ClosedState 86 238 (0x800000002000000000004200000000000000000000, 0x2a288082000000000000001100000000000000000000) :=
  br 135 (k 6 11 0x16b2b2106768c914a30a7e865a8a14a2c4c282b9fa1e8564eb1594c4648712d4324588a530a1ce2c531154484a4865abe29a5844948aabe5652b15909757d8b0651da4748294508b17a8a8575acc1) part165

set_option maxHeartbeats 8000000 in
private theorem part167 : ClosedState 86 238 (0x800000020000000000004200000000000000000000, 0x2a288082002000000000001100000000000000000000) :=
  br 127 (k 7 14 0x166454f718607e9ee454729660de7483948aada22e2947f30c45c930f6588709410cf1764548f96625a3c45f8d31ce25c299152f419e47ca0a3634cc718422247d4129a29412e39d7b121232638bd4741ece130418963cf71292ec3d8f21b21613d45e9031032cccf0a28871c2599ee23a3ec3d89b47d6b) (k 8 17 0x748ef2cc608e51c21a61bc9a9ee1a69e8748e51de32c758748e52a253865a020ef4a4bb0cb1d61d61a4bd1aa7b8758529d26c89623e23a7b8698ef2cc29c7b92e13e13ea29d6384404a55ac23e698d90ef1f64048191f1b26a8b59c23d8868e11d20d25acef24c29c1ac9a99628a5c4eb0b88c716d394868d13dc9e8869714548086894ecd84382cc874349bad608747c4541946a9d6538f613721a5357b13721ab592673841c5ed155c4a693511126a26a395290e51e2b687b8e91823484f8c71a252aee2ee14e24c5da0e1ec1fc498bb295170e123a23a6e81bd2913e52ad66187094110d18292845c6389f1a25293530c39c5f4aca2e66c4a4790454d47b08f89f4748b93524c2b231d1f27a2028288091f5043d463a6a30a5b4615252fa1852aa7b87627d295accf)

set_option maxHeartbeats 8000000 in
private theorem part168 : ClosedState 86 238 (0x800000200000000000004200000000000000000000, 0x2a288082022000000000001100000000000000000000) :=
  br 127 (k 7 16 0x1151ca25a364819c205f57d1d0c712918e454cb126252454afa22208888cb3240fe1bd212922f447d751112922f48fa8a2b2504be9ca0e657d0522a1962f48b91f5543943958b4a4b10819110973d5211411c223e949ca13e1ccd908c9312fc62cef0872ccbd1c424c3187488f8cf484b30cf23e6d8c715f0ef166b597a3086786d8b31ca7a8af99623217eb595f2f479) (k 8 17 0x708d90a51ae23c365ab1ac384ac8bd2064a45dc419112067686a8d31c28085e9032c47f11106f20e5e8cb0d71f64045fa061ae3843d8a53642f4792ec0f2474c70971bc708b13dc1d28a8d92a22d6589262024249f0529aa05f364659da0c75e49e95147418e2f43849f5ac43c2f8f757d112ac4743dd0505f1967687b8688bd41d2907f1ee0a28f8f21ae1ba394758d747c394931691d67bad61071ae2ba454f74a43c4758ae9ee889050d718e72aee1112ec32cf71268b98608e8b12827789491f27a8484f93722e808528e52ea4f50709ea2e475031173dd7d0b10d141c809091921822c5050c90d22c51710527a8e8b9a829299e1661ee35ce10d72ac32cb98790c21265f58d2a28b8678b32ee828b5867a7a1eea8a3a10e49c6386388747c344a89eeac83a8588de2ee688b6a2e19e30879534db)

set_option maxHeartbeats 8000000 in
private theorem part169 : ClosedState 86 238 (0x800020000000000000004200000000000000000000, 0x2a288082222200002000003100000000000000000000) :=
  br 97 (k 6 10 0x498639da19e304ff10526a23e7685565426a4a4889de29a444fb0a718e7fada0ff20aa492d14d25a454bba22528375292023a43fcc93d417624d0f1015343b4889d645ce1) (k 8 15 0xe91828a87e8ef3648082c8791827b8658d93b43946b8ef11f0d915e7b8fb3247686097a3842ec359012956b0a71762943bc2f8a73068889b9152023bc5395e2028f8308768e54a4608e10bb4dccb18c29c7786a8e12bc4d476a3e3643bcbd1ec4dc768f71de14a6992605ea023f86394e1d62cc2fcb6ac67b815cbb20225a32c5e8658bd2ccf705f97a182638b347d6b11f1b23d8658bd0ed3244049484858947c53ac63188f8f71d226a18e0fa5e86e8d714a65a521ba3c47d8eb18e8f9621ca10e1fc379ee7087a8709d625c529b2c1845ca68e11827b90f24cff1ab0c21ee45c9307a8d931d6b09493520a58872a821093fc35cef06f3dd6b11726a49b2614e4dc8a90920a15e8b8af9fe2523fc578948ff2f445c7fa3e3d56b0828ff26a758f6b18384c494126e3dd1703c9ee82884a6a26a4149084b46c9492ba1bcf7384ff60ccf)

set_option maxHeartbeats 8000000 in
private theorem part170 : ClosedState 86 238 (0x800020000000000000004200000000000000000000, 0x2a288082222200002000001100000000000000000000) :=
  br 85 (k 5 8 0xa48cb0930931968b91143c45c31ced2227d88788f98e7f863867a2e22cf7) part169

set_option maxHeartbeats 8000000 in
private theorem part171 : ClosedState 86 238 (0x800020000000000000004200000000000000000000, 0x2a288082222200000000001100000000000000000000) :=
  br 109 (k 6 12 0x12e3bc7f860a2e22e25cbb0759be3fc34d1729c4443d4a70a722e35c933b45b4b58699592ce31d9314158ccf16b2ce6c87d9353dc31253421a688d94d4829eec183a83fc595b44d4389ea56449c7b8d34c51f) part170

set_option maxHeartbeats 8000000 in
private theorem part172 : ClosedState 86 238 (0x800000000000000000004200000000000000000000, 0x2a2880a2222200000000001100000000000000000000) :=
  br 125 (k 8 15 0xa88c10d71560ce1bcff07d31ccb14d3645c43e95939c3acac93129a9686394d2bc192618ab30636d2709085dabe1fd931b69b857880a8222e2ad592e21563fd5f47c20e4c4ed19236c15e4b4c715627c4a48089f3fc738db4dc354769151ca3449b88a9de13629457a028b857c1f461a523fccb0909111623454d37480a3eb1831c7290d13ec980de7bb262ad270a5163454558988a531c7b83a9311ad1709f22e22e3952909f3fc454608dd31cb88ab47c55468843a1a25a3d48898e1ba294db0db3fc36cab1011fa454888af45d0f5ac18e21e4f88a8909111da638d545c45ce55b445c609961d64544f8e722e7788a89713e808889561824c447d4136d73) (k 7 11 0xae1b667867a820ae51455a222be9a888935167135434e70e71ae3dcdb1112ad0f08697d13e8882b8c34d455a3e159434a2820ccf28a27c730678ed2226b9568b8888679de25a4188c9962024546da1e0c627c7ba3e7f8679410b321a7f9174dc2be738c315653457c4054d3fc9a82bc6b91f1c43fc57a4a11e2be7f94e2f277a2e1ee33ca08659fe1ce2bd174dd63)

set_option maxHeartbeats 8000000 in
private theorem part173 : ClosedState 86 238 (0x800000000000000000004200000000000000000000, 0x2a288082222200000000001100000000000000000000) :=
  br 149 part171 part172

set_option maxHeartbeats 8000000 in
private theorem part174 : ClosedState 86 238 (0x800000000000000000004200000000000000000000, 0x2a288082222000000000001100000000000000000000) :=
  br 129 (k 8 15 0x7d15e8b83787b4042f49ba2a0fe0fe8b95f4f424c6d8ab27a24232457a2e1b6a087f8c74d41967f89357d1f1351553127f8759b61f62ad2712128211688a6e0f71f690888a6e8b86787f0d65447b9c219e39c498739172945041d54d36c23c28a788e51ba378728fe888738a50b68a532d5f3fc155352c429a7b855941544d160c33c558a6a6e45c5048b9da0c9117156609ee1825d89899e8a84447f12518e67a7a1aa3043252547c4dc2ed4140436c63a6ab988a93d2021ae3ecc70bf1ae4f4ff0bf196988648379e231c2fc7317122255a4e08730449a1e18e2ac192be8bdb127f84f8ff0b3434b08ab4751f0cf0cf1ee4b4c74d56b0395773b412676a0a22a5ac29577444325350a4abe0cb5049a94d47c4d4f73fc3848285fa6a1fe20a76abe678809112ad2b) part173

set_option maxHeartbeats 8000000 in
private theorem part175 : ClosedState 86 238 (0x800000000000000000004200000000000000000000, 0x2a288082022000000000001100000000000000000000) :=
  br 141 part168 part174

set_option maxHeartbeats 8000000 in
private theorem part176 : ClosedState 86 238 (0x800000000000000000004200000000000000000000, 0x2a288082002000000000001100000000000000000000) :=
  br 137 part167 part175

set_option maxHeartbeats 8000000 in
private theorem part177 : ClosedState 86 238 (0x800000000000000000004200000000000000000000, 0x2a288082000000000000001100000000000000000000) :=
  br 133 part166 part176

set_option maxHeartbeats 8000000 in
private theorem part178 : ClosedState 86 238 (0x80000020000000000000004200000000000000000000, 0x2aa88082000000000000003182000000000000000000) :=
  br 103 (k 6 11 0x1c23447c8778711e43444a4d526a5a8778e912920a3a469083ac643c939f23541f2878ff1ec4dc17437a0e8590612519a8290f11f34d410bf14141447c9a8538b25a849d792da698688e91e48f) (k 8 15 0xbb4543e46f1091d61c61fc6c94a2586f8b18c129a778e91053ac414a503c9822cced0f12da1d62950903958cd518c2cc438a52b21273648f9c60d51c29a8a535c5f4539d63d88f8d90ed21c1e210e829622586c8a683c9da364d50d51b2a08c62061621c51f10338c1c4d91ecff0379de24e6f8658d53fc23c32c6f8d31bd0714d0de3fcc70a6a4e5dc7f88284d9de32c3f09b1ea3fc4b2f41c25986f90f1c23fc668ac98a7c837c669628a9071071fc870fb1c62fc38d5906a96510e7c9fe3d8638bf2f64643fc5f8af0c2818718bf1fc12cd32950b0f91c21823e440c5f1721821e51f3b43041e5211aa2067888a8c5344708689f237847cb92da304668f93fc37c3f8c8a165281bc69982384a706b14e43c6686b8a73e43347ca9a0ff5e42e8750de4d50714aa08b588297517542c8f9da20e194608791729a90e1aa3947096b083a16768819071f242ca5544c3)

set_option maxHeartbeats 8000000 in
private theorem part179 : ClosedState 86 238 (0x80000020000000000000004200000000000000000000, 0x2aa88082000000000000003102000000000000000000) :=
  br 79 (k 7 15 0x1e21f647c8387da4e43d590d7067a0e23e7d8f158c43c83ab207933d091c29483f86c8610de7d89397e21a5f4528d51c26986a81c9c25aa2e24a1f24556b06124e41d590612950b07490321252959109385050d722e4dc5dc4143a9d63546796d0d71a63146a8cf3bc5b4d926ebc81845aa2e0c26b9373443ac8184b06b42cb90cf0d345c9bad688858c349ae0713c43c86549c1c5090d143c8386a9050ca0ca5c9d61c235cb307933ced) part178

set_option maxHeartbeats 8000000 in
private theorem part180 : ClosedState 86 238 (0x80000020000000000000004200000000000000000000, 0x2aa88082000000000000001102000000000000000000) :=
  br 85 (k 7 11 0x3847885e91f242594ed27a1aa3857f0ed19a3fc184889c218231cf520c1ea7f88f8f53b43b5111273843d4f91c442cb988b8ff4b445c7f84389f3b51f0ff1dc4545a8d50ee8897206905a628ed1af1d437c390f55643146a8754f4cb) part179

set_option maxHeartbeats 8000000 in
private theorem part181 : ClosedState 86 238 (0x80000020000000000000004200000000000000000000, 0x2aa88082000000000000001100000000000000000000) :=
  br 73 (k 7 13 0x2126b870a0e4dc27c6a99e20e558a690f0eb354534839e22aced07797e43c33cd34d44dc534eb0b53a42c4709de306788d30f12ac3c4ed0ef1a64c47145c4dcc08769651aa3c4f52128289b9271de20e6589b90f0a51829390734d0b1350f1354828e51da0cf1825fa4a3342aa588b943cff) part180

set_option maxHeartbeats 8000000 in
private theorem part182 : ClosedState 86 238 (0x80000800000000000000004200000000000000000000, 0x2aa880a2000000000000001100000000000000000000) :=
  br 133 (k 6 10 0x344588388319822b26c85f9760eb5acb145c1821b4b143427c364af1a61163045311b212304698ff32d4905e85e8d34f458ad6ae8b08c70eb0b33fc0cc239451c6788a2867415b713d0f55d419d0570d7b) (k 8 15 0x1271fe1fe2ad710b313eae97b02596d2ecbd837ad62ad171171f2144504d317e22e3fc9710d1ca28259821ce345c22e47c873e42bc8f916b19d607f1bc438ab0f11c2498499861d26783c8d312e11e47c3f9862fc679d61b21e2868acaba06b3643f9f211e4647087f59ce70bf12e22a364b38de1962f43f90e17e2bc4387f39c414cf38c5ac908558c359c4755d3dd1b1830d70fe438394638d91a2a0830a0a1ca3648aaaa7387286a8e51a61aa3947f2cc60c773fc2bc1ac3a9ce3fc7b06f0fe1823951f07f23cc308aaaa16234470ad22f65c5051b21a68893e1c64547c8c72acfb0d11c21fc384588de20a1bc5f8c61624985ec8f86b32c7d93e1e21e28b83f83f9367c8308f1162829860d73c4378618f92fc4443594125cff0ff24e1fa1763449b4540e160d5538c7b93d39d03)

set_option maxHeartbeats 8000000 in
private theorem part183 : ClosedState 86 238 (0x80000000800000000000004200000000000000000000, 0x2aa888a2000200000000001100000000000000000000) :=
  br 133 (k 8 15 0x288ab0f23e421c45cab2ba788778e51f222e788908ef2c46f0439e20c25c4b915d0bd484b0971364534c10c1161364f928218e18eb19412c4ff03f9413ac1ecc11412e25eccf03d93d31cf95ac364748ef0b113e1450d24231613eb19f21666aab22b23a4378632d62d662d0d0972ea5644fae218e5ac6ad630c313ec9a4209718e5581f93ebd9da16622c0ee18d5d2f6c18b688748431433d4509734c484aeada9ea2224e3165c8778cb1a639c6118b2c439c7108b30493) (k 8 16 0xbd89f39c30c2e439a2219e9a96a09f4449a8ff2fc484335171f25587898306393e33c73ad62aa4545a88b0690de8b95608f14e738cf1862ac4447f9350e314e8b90e0589fe3e48890e59824276a9a3e45ad1127cb888893522c22c7f8ed18ceb58c5ac5acff1633545ac9287539c58c2e49a8589fec1858858a2ab590e2d65647f87f95926a738f603c8c73e46aab22d6768b69154449f0288f22e44a4638ff1da588504ed304688438aa98eb588a8e91a24f9860d51a232c9f0f91da454b981caf658d170792aa6388b2acfb0c196b2f41aa0cd630cb60c870f630621c3d9622b2504a68b10ee29a3a831d8311518eb590e11121c588c62b23fc9a8f673868894ad62825d4ed1410e27f9110ed28abd8a2ae21d23067c8b14d4cf0288711624d462c7931c62c65ace22cc306388b3e43e4184c73fc2f468a225586886b24d1b)

set_option maxHeartbeats 8000000 in
private theorem part184 : ClosedState 86 238 (0x80000000800000000000004200000000000000000000, 0x2aa888a2000000000000001100000000000000000000) :=
  br 129 (k 6 10 0x6889707b3c430c788de16a16c49c618de33c4a4875ac484588c11553ec32c608712fc42c3e4873c451415472986a09da0f9182438609410d521cb517e2425c43d94125cff0d10f13b46a8354f12c493) part183

set_option maxHeartbeats 8000000 in
private theorem part185 : ClosedState 86 238 (0x80000000000000000000004200000000000000000000, 0x2aa888a2800000000000001100000000000000000000) :=
  br 133 (k 7 14 0x13e182185614347a83695d17a2b27c8f51550ff58441a1a4c4e318b1ea434a493d0c74c4cb04f874ac664c2c97b2ba68c5f0b313e41826d792aa0e4cb041a420ba18c4faf65c94941c09f166738d920c64c7116d2621ecaa88b2e44f41dd5532cfb) (k 8 16 0x414ed0cb4d43b4ab0cb30c4988396310626c5e4aa9490793d4989961e23e47a9667f88b8458d120c6583d9667b836494ae62ee4c4cb39c26c21c7a9960bd21d731662e635c598a70aa9b216673a3217a34c5f8cb4f4988b38ab3d56b3ac1e24394d04b98e2cccf16129a2e6aa9ce1fe21c554cf1ce22e55ac67184989f1d624a7c8c10c133c4f5730c70b91266189294933d071732222a2b59ae1a20f63aca897a38423cb10f73fc3dc9f0f71552ece70738e11a2aa92527a6796626c434aa8678bd16221ca8a4a10e5c9c612e1ee618848b133c554ff27a65a060819aa378b590e26a5645acff1ec166438718f71ece707918241c43853a9a61831c7bab23b49f05d27a3b4658f52acfb)

set_option maxHeartbeats 8000000 in
private theorem part186 : ClosedState 86 238 (0x80000000000000000000004200000000000000000000, 0x2aa888a2000000000000001100000000000000000000) :=
  br 143 part184 part185

set_option maxHeartbeats 8000000 in
private theorem part187 : ClosedState 86 238 (0x80000000000000000000004200000000000000000000, 0x2aa880a2000000000000001100000000000000000000) :=
  br 155 part182 part186

set_option maxHeartbeats 8000000 in
private theorem part188 : ClosedState 86 238 (0x80000000000000000000004200000000000000000000, 0x2aa88082000000000000001100000000000000000000) :=
  br 149 part181 part187

set_option maxHeartbeats 8000000 in
private theorem part189 : ClosedState 86 238 (0x200000008000000000000004200000000000000000000, 0xaaa88882000000000000001100000000000000000000) :=
  br 166 (k 7 12 0x15144482876a363ec27c5584d482b069586e9051da8d99e2a2236b786a8af3ec4456545c60cb289f13d30c30c67a3634c29cfb3fc1ee15627ced1052c4fb08b46cbd9ce26a41427c558b10ff2f4889e21fe6a88891f3b447ce909b1727385e8ab3d50b) (k 8 15 0x658899f224a8582583a8bd20a4f87b04f4f9414e70df0961c639c7b45c1c63d87fb3617a4156b0dd2d69599e1ce33c3b8828cf1f24fa16053adeb396136c35e69cb92ad590f910742c4f8839b621a354e71861ea414ab0e326a1ea59861a0e4c4d30bd21627c738c31568481ac5587513e3bc42d1f1be9686b82f50b22e5c8959863698ea886a86e90730c2f23b56b33c31c30d2121a0ed1d2839b69486e8db11b1b66bccf4d436c6f8b599e8283d8b10d51bcff0589de2bcb28ff0ef1b62ec36c689653dc5cce32cd171292222c4ac88299e858949050c31629a85d8e30e31a2354b2a2e1c66d9662b2839f62b217a595170df4143dc71a225590e06344434c7d9113543ec59992222324f9062ade29c3d4658af38cdb0db18e18e6083d9f28583f8d719641c2a27c9073bc1a4b38cb37cc31612262267c9ce1f25bc8089486d31434d35161414414584e73544155533d41)

set_option maxHeartbeats 8000000 in
private theorem part190 : ClosedState 86 238 (0x200000000000000000000004200000000000000000000, 0xaaa8888a000080000000001100000000000000000000) :=
  br 139 (k 8 15 0x192354a886486f962858859561051fa37cb10ab3e42e4748f9354770fd1be3a460853a2a348a695926267841c7c8f11bc4b82c485a0e454434970bf0fe3d9720cf1deac8b92a21de4b8d33ac3bc3d90b16234458468ab2232a8a1208f36c2fd3530c38c3f8d319f31e85a625e88c871992344638d51560f62ac6909a8f618ceb1ae3063c46a86d18321c1a4631591ec559721a23e42e4c90b94d4c347c2e429d671561a6ac8638a71bc394304559da3f89a855a3e4786d83f8a730c5c8d50db1f2348718961bc319de0ab53431cb789b20ccf44436c4d46d8ea136318870db26a3d86a8f15b429c3f8d310b324624cf564af) (k 8 13 0xfb4447c843a0a1b642d590cf5042f4618cf4d44a42ca2ac8715e3d50b098a16ac93513515e1da29c2ba9a2de10e5c8af42c4f8ab5dcf704baee534578378633d430e7c94d21c35c7c84397742cab09e93131c5349890e15618e35d1126ac18438570bf35c638ab5ac4f47caee618c18aaa164d43bcd733d1f1831a628a9a87c9ee1774a40c53530c4d43b54d2b26dace08f2b2514b11452f4594a69591592bc9f14521c1ead39710d35dc2fc8284da22c198628a504564df0c51835b48591e282534ef36c55430c85a9a1a6a095933d07)

set_option maxHeartbeats 8000000 in
private theorem part191 : ClosedState 86 238 (0x200000000000000000000004200000000000000000000, 0xaaa8888a000000000000001100000000000000000000) :=
  br 127 (k 6 11 0x16b2163e5550c901f93542447cb921cfb1ea13e35427cfb53442cbf0870d519e324630f623229a594d513e2f221d0b2f429a6a9ea4b8658f50cf10e839770b113e2f4678f51f21e22c5912027785c9014d483) part190

set_option maxHeartbeats 8000000 in
private theorem part192 : ClosedState 86 238 (0x200000000000000000000004200000000000000000000, 0xaaa88882000000000000001100000000000000000000) :=
  br 147 part189 part191

set_option maxHeartbeats 8000000 in
private theorem part193 : ClosedState 86 238 (0x200000000000000000000004200000000000000000000, 0xaaa88082000000000000001100000000000000000000) :=
  br 155 (k 7 13 0x838eb5441fc6fa8220a474889561ea47c30d0509f4444ac888f5504c199e136544252a895e0f5504cf36c54438c5d8ab0e32f46786796b1b669ab220a16631c8099ea09ce1ae34c718b79ce1762222d6474bd38c5448a96539c6f02c47f1c6a88388ab564df080ab25f87d8d71d65bc6f9152025782f54509b162ac99e1162ca5c4ac9f60c61ecb29591515c4eb1592ec558acad68fa2e0ee2f41dc4f85d8eb1b65e9115142f48896521cff) part192

set_option maxHeartbeats 8000000 in
private theorem part194 : ClosedState 86 238 (0x800000000000000004200000000000000000000, 0x222aaa88082002000000000001100000000000000000000) :=
  br 187 (k 7 14 0x38d5110e2224984986d991202a0af628211e5445da2e344454c314107b11f096738c31a24586f8d31d639c7f90153439c6894d23a49af60c721e34cc362c0728b8c31a6424ab44c306318830d71ec60d512da34cbd838c6c8d111e21d833362b24147b39c2b2534d108f1a68b9b61031ae6291f10323e3e5411172ce47c738b15345047c8fe618ab46c24c3d9591363f4699190fe2b21a6565172826d8c307f2321b24049b3fd2b) (k 8 13 0x22e3fc2fc559f21c23f4e715129a618618e750445c7f89491730c7394109f0db25cfb5ec23a3e51710928245cbd9ce1f239c930971ec5ecae8c712d0fe3342a8ee22c8b9862ad130630f61fe504cf0c917a1f64547e8f95b4aca2e2b25345651736c1a61fd292823e48b9869587c85347f1a67383f94d30c38c758e91b23c4514e10f134c60d511315ecb6a2e8d8a68972821261f21567091939c2a26391f1622ca5b438c6b8f6bda2e898534a099e36c1b633d1d0cf4459b11d1c229ab683789b5ed1746c344a08949592826d8a88b89655141255916504a37a2e958aa87c93623a45c4d8de2fc5586f8e117e20a4ba5629a0de23c6f8e7504fb60c6d)

set_option maxHeartbeats 8000000 in
private theorem part195 : ClosedState 86 238 (0x800000000000000004200000000000000000000, 0x22aaa88082002000000000001100000000000000000000) :=
  br 185 (k 7 15 0xdf1ae0f6898ab1961ae8d82ad4d0df1ae4da0611f564d306b8f67583786f89f20ce308d9c634c6f8589d64985e8b313e15646c24ceb1fa4051714d2128890514d4a445c55ab21fa3d480905504cf0c92322ac6992920a3d41fc699ca1ae37c4d9f23dc3548f8bb9411fd03082a9a759861174647e8d317123a3f88d86111b15669a9a0c21b4728d911f1b23f9011011ed4109f09b1a68dab273834c8c8fd45c6f8970df19ea088b8df564db) part194

set_option maxHeartbeats 8000000 in
private theorem part196 : ClosedState 86 238 (0x800000000000000004200000000000000000000, 0x2aaa88082002000000000001100000000000000000000) :=
  br 181 (k 8 15 0x2f4b987da5a47c38c6f8fb1a68b88b872a22a286b8f522232c32c770df2de43c80863a3e6186b9b623e1bce719ea085d8789a613e3c46090f38c758369be2de8f84f9171012cc45d1f21a7386f87191f27cdb1562023ac7a8e70e704f47d4109b2128299eac8678e7067a8219e36d290cf1ee828788f71ce88a4e1962ec9e86b8db20a444f704fa263accf384424788788f54a43c4558d74448298a4383ac44ce111b226b69f223e7887091940436c6b86ba263acfd0651561be2ac379ea06f23e8b9fa1d618d094743e4718718f146c19478a122ce878d344430c6f90941493) part195

set_option maxHeartbeats 8000000 in
private theorem part197 : ClosedState 86 238 (0x2000000020000000000000004200000000000000000000, 0x2aaa88882002000000000001102000000000000000000) :=
  br 168 (k 5 7 0xac98215e35d1506b3e41be38c8f8f945cab10f1f24c4c3) (k 8 16 0xc13c45dcb516523e6e8c91a633c424608609f615e424c90af34d1706993119eb3a221f61e23b50f10318232c5d90f38443c4248a9f67788f8ed11f24e5d85a9094c43fc8f9661de8a87299e0b91ea87861956b7a2213e1764550f1153ec378788ed2ad1710f1fe1173ec879ee19267a0a2ee33d3521c34c8487d8df2cc34c27cfb21e38cc11131c223e579f222e43c3347a9de34c3e48284f8f93b52736c3e48b90f1be1be9395607c95e8b8bda3e1624d42acf943c45c87ade1f21a69e91f0dd1924d48298e5bc55a4e678768cf1051f2d183e50f22e0a65fd2717f22eb783fa362fe849c20fe38c588d917a33c7c9de7fab210f21c6b9350b919a13e6596545c2ac67a0a1622ca648608f71ca464669b21567a9fe4b832ced2021ea4b4889761928f86f8fb1a610e59c6b8cb43c35d1f30c37c6b8639da29cdb080a4e10625d6f2ce19a3951f33d41)

set_option maxHeartbeats 8000000 in
private theorem part198 : ClosedState 86 238 (0x2000000020000000000000004200000000000000000000, 0x2aaa88882002000000000001100000000000000000000) :=
  br 73 (k 6 9 0xed23e3bc6d8cf1455dc4c4454678768f94c51f0ab5bc47c4250f5dd110768a71864250f0cf2127ba0a1f245433c8aada0de8985c91351421234c9710919a7caee1e23b433cf94c517) part197

set_option maxHeartbeats 8000000 in
private theorem part199 : ClosedState 86 238 (0x20000000000000004200000000000000000000, 0x2aaa88882002000000000001100000000000000000000) :=
  br 181 part198 (k 8 17 0xbb8df1d23c47183497a3b4544438971366a87e89b3e417e4d5770e11aa3646f28ac183b470ada19227c6aaee1da23e64a8a318938f715926a718f617637c7187c8ed1ee18c8f996558949110b9156b282f5352ca0dec18ab5541ec31a820d91823246f080ada334bf09f1f255a9a13626a49c7b156419fe0e11112aa628d356444420d272aa1561a4c1a3234d4d0cd2ba0b61b23786118e9690930634d4107b1f217e23d834d4cf0fd0c914d10e27c534c73b421e439f2bb81dc93a9a0da1dc1dcb91ea425413fc324404658b919229a5f8d35dc5948fa628b834c5faee9a9861c23c45942e53549c59494864a6aa28c98949a6ac8668c118628a3d4988b9097435191191929a88c9111e2304d3534db)

set_option maxHeartbeats 8000000 in
private theorem part200 : ClosedState 86 238 (0x4200000000000000000000, 0x2aaa88882002000000000001100000000000000000000) :=
  br 149 part199 (k 8 17 0x3ac8b8e31e22fc558678ab0c130d4d0c315636c8b12e186a081dd1d12e1aa2c461861956a6831865a2e30d415ec2fc554cf1172ca504c31112ad7304d46c92e305171fe1da4d573061a6a0a725cdb1fec19f616555434c930bf1a6a688319b2ac29c29d4d60c564a48870f12b292849af22ca2ac4191629c2f49a8f93b4db1352ca1964d57729a6181bc5588a106544a49920af206cd8bbb46438868a49c6a68aa9668ba360eb1961961a4d512c12ebd8f624c32c459af17a558499350c11a62ad1730c2cc5593528207b20c464971a6504598ab45ccf44c13e3f88b17e4448e88308b164564a09f61f640c8b8d90bd1ee45cc90ff3843ecdb2cc3fc2f51726a22e3fc3c4db614c109f0db22e23a4faa221a3fc4d4a09f64382b8db11f27c4f48f9fe419d61c23b46492e1d621a3c42f4b29fe27c6d9061863b4898eb504f90aaa222aa9a8f91551067f8aa9012066399e09710e8882b2ad6b)

set_option maxHeartbeats 8000000 in
private theorem part201 : ClosedState 86 238 (0x4200000000000000000000, 0x2aaa88082002000000000001100000000000000000000) :=
  br 155 part196 part200

set_option maxHeartbeats 8000000 in
private theorem part202 : ClosedState 86 238 (0x4200000000000000000000, 0x2aaa88082000000000000001100000000000000000000) :=
  br 133 (k 8 16 0x3f88b04bade0de8f90e20a1c647c565171ee648bd6141b2a28a090f1b2418879411fc6bd5533c564a298214e13e1bc8b0c523e4989390f20cf904ba262b2232b795e28a43a2a1862e44647690525c4b48786da0aac83f8c39de47cd7816a1e43aee2a208333c498a4959324510b28872825649497638cb90ac94962c2e463a56608116d6aca29236d7d0758f51ce8aa9a3089488f8cb222a09592c423e262b292e19ea6845ce7156458a28ab21d8307716525c59462862a2a1969489497215e6c911162438738d31563045891e0f9304524b092922e2cc988c225245cb15740b2444309660af4a4889c611e3127388b98e4451322c3e48b8b7a56acaee0de1c244486a8a1d644c6088c8c11fa45d1f21aa486787db0e1261c265a8aaa8bb9851870da8b88f89f4344148b8af13e7c9060cd19eaa85891713e13e61a3e1923e43b9f64347f5ad37) part201

set_option maxHeartbeats 8000000 in
private theorem part203 : ClosedState 86 238 (0x4200000000000000000000, 0xaaa88082000000000000001100000000000000000000) :=
  br 177 part193 part202

set_option maxHeartbeats 8000000 in
private theorem part204 : ClosedState 86 238 (0x4200000000000000000000, 0x2aa88082000000000000001100000000000000000000) :=
  br 175 part188 part203

set_option maxHeartbeats 8000000 in
private theorem part205 : ClosedState 86 238 (0x4200000000000000000000, 0x2a288082000000000000001100000000000000000000) :=
  br 167 part177 part204

set_option maxHeartbeats 8000000 in
private theorem part206 : ClosedState 86 238 (0x4200000000000000000000, 0x22288082000000000000001100000000000000000000) :=
  br 171 part164 part205

set_option maxHeartbeats 8000000 in
private theorem part207 : ClosedState 86 238 (0x4200000000000000000000, 0x2288082000000000000001100000000000000000000) :=
  br 173 part153 part206

set_option maxHeartbeats 8000000 in
private theorem part208 : ClosedState 86 238 (0x4200000000000000000000, 0x2280082000000000000001100000000000000000000) :=
  br 159 part135 part207

set_option maxHeartbeats 8000000 in
private theorem part209 : ClosedState 86 238 (0x4200000000000000000000, 0x2080082000000000000001100000000000000000000) :=
  br 165 part115 part208

set_option maxHeartbeats 8000000 in
private theorem part210 : ClosedState 86 238 (0x4200000000000000000000, 0x2080080000000000000001100000000000000000000) :=
  br 145 part97 part209

set_option maxHeartbeats 8000000 in
private theorem part211 : ClosedState 86 238 (0x4200000000000000000000, 0x2000080000000000000001100000000000000000000) :=
  br 163 part56 part210

set_option maxHeartbeats 8000000 in
private theorem part212 : ClosedState 86 238 (0x4200000000000000000000, 0x80000000000000001100000000000000000000) :=
  br 169 part33 part211

def cells (c : ℕ → Fin 2) (i : ℕ) : Bool := decide (c (i + 1) = 0)

private lemma single_fact {f : ℕ → Bool} {v : Bool} {p : ℕ} (hp : f p = v) :
    Fact 238 f v 0 (Nat.shiftLeft 1 p) := by
  intro x _ h
  have h' : Bit (Nat.shiftLeft 1 p) x := by simpa [AtBit] using h
  obtain ⟨hle, hb1⟩ := bit_up.mp h'
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  rw [show x = p by omega]
  exact hp


private lemma fact_lor0 {f : ℕ → Bool} {v : Bool} {a b : ℕ}
    (ha : Fact 238 f v 0 a) (hb : Fact 238 f v 0 b) :
    Fact 238 f v 0 (Nat.lor a b) := by
  intro x hx h
  have h' : Bit (Nat.lor a b) x := by simpa [AtBit] using h
  rcases bit_or.mp h' with h1 | h2
  · exact ha x hx (by simpa [AtBit] using h1)
  · exact hb x hx (by simpa [AtBit] using h2)

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro c x y hlo hhi _ _ hr hb _ hs ⟨u,v,w⟩ h3 h16
  have hxq : x = 86 + 1 := by omega
  rcases hxq with rfl
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have hn : ¬ Goal 86 238 (cells c) := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        obtain ⟨i, hi, h1⟩ := h3 (a + 1) d (by omega) hd (by omega)
        have h := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
        have h0 : c (a + i * d + 1) = 0 := of_decide_eq_true h
        rw [show a + i * d + 1 = a + 1 + i * d by omega, h1] at h0
        exact h01 h0
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        obtain ⟨i, hi, h1⟩ := h16 (a + 1) d (by omega) hd (by omega)
        have h := hap ⟨i, by omega⟩ (by change i ≤ 15; omega)
        have h0 : ¬ c (a + i * d + 1) = 0 := of_decide_eq_false h
        rw [show a + i * d + 1 = a + 1 + i * d by omega] at h0
        exact h0 h1
    · apply hns
      refine ⟨rfl, by omega, fun z hz => ?_⟩
      have h := hs (z + 1) (by omega) (by omega)
      change decide (c (z + 1) = 0) = decide (c (237 - z + 1) = 0)
      rw [show 237 - z + 1 = 239 - (z + 1) by omega, h]
  have hfr : Fact 238 (cells c) true 0 0x4200000000000000000000 := by
    exact fact_lor0 (a := 1 <<< 86) (b := 1 <<< 81)
      (single_fact (decide_eq_true hr)) (single_fact (decide_eq_true w))
  have hfb : Fact 238 (cells c) false 0 0x80000000000000001100000000000000000000 := by
    have hb' : c (151 + 1) = 1 := hb
    exact fact_lor0 (a := 1 <<< 151) (b := Nat.lor (1 <<< 84) (1 <<< 80))
      (single_fact (decide_eq_false (fun h => h01 (hb'.symm.trans h))))
      (fact_lor0 (a := 1 <<< 84) (b := 1 <<< 80)
        (single_fact (decide_eq_false (fun h => h01 (u.symm.trans h))))
        (single_fact (decide_eq_false (fun h => h01 (v.symm.trans h)))))
  exact part212 (cells c) hn hfr hfb

end Outer87

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1.H3 :=
  Outer87.result
