import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1

def Avoid (c : ℕ → Bool) : Prop :=
  ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
    ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b

def Inward (c : ℕ → Bool) (k : ℕ) (b : Bool) : Prop :=
  c (128 + k) = b ∧ c (150 - k) = b ∧
    ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)

def Central (c : ℕ → Bool) (i : ℕ) : Prop :=
  c (138 - i) = c (139 + i) ∧
  (∀ j : ℕ, j < i → c (138 - j) ≠ c (139 + j)) ∧
  (c (138 - i) = true → i < 2) ∧
  (c (138 - i) = false → i = 3 → c 138 ≠ c 136) ∧
  (c (138 - i) = false → i = 4 → c 138 = c 137 ∧ c 136 = c 135 ∧ c 138 ≠ c 136)


-- The bitmask propagation checker adapts the Green14.W_3_15 certificate by Michael Siebert.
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


lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 279 s :=
  branch p h1 h2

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
lemma fact_zero {c : Nat → Bool} {v : Bool} : Fact 279 c v 0 0 := by
  intro x _ h
  simp [AtBit, Bit] at h
lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega


def prescribed (c : Nat → Bool) (l : List (Nat × Bool)) : Prop :=
  ∀ p ∈ l, c p.1 = p.2

def mask (b : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | (p, v) :: rest => if v = b then Nat.lor (mask b rest) (Nat.shiftLeft 1 p) else mask b rest

theorem mask_fact {c : Nat → Bool} {l : List (Nat × Bool)} (hl : prescribed c l) (b : Bool) :
    Fact 279 c b 0 (mask b l) := by
  induction l with
  | nil => exact fact_zero
  | cons head tail ih =>
    obtain ⟨p, v⟩ := head
    have hTail : prescribed c tail := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    by_cases he : v = b
    · have hp : c p = b := (hl (p, v) (List.mem_cons_self ..)).trans he
      simpa only [mask, if_pos he] using fact_bit (ih hTail) hp
    · simpa only [mask, if_neg he] using ih hTail

theorem close_prescribed {c : Nat → Bool} {l : List (Nat × Bool)} (hl : prescribed c l)
    (hn : ¬ Goal 279 c) (hc : ClosedState 279 (mask true l, mask false l)) : False :=
  hc c hn (mask_fact hl true) (mask_fact hl false)

theorem opposite {x y : Bool} (h : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp_all


-- Each table entry is a cell number or two child indices.
private structure Lanes where
  count : Nat
  red : Nat
  blue : Nat

private def compact : Nat → Nat → (Nat × Nat) → Lanes
  | 0, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false => ⟨1, s.1, s.2⟩
  | g + 1, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false =>
      let off := Nat.shiftLeft 560 g
      let keep := low off
      let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
      let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
      ⟨Nat.add l.count r.count, joinBits (Nat.mul 560 l.count) l.red r.red,
        joinBits (Nat.mul 560 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (560 * j) →
      Fact 279 c true j s.1 → Fact 279 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 279 c true k (compact g a s).red ∧
        Fact 279 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 560 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 560 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    change ∃ k < l.count + r.count, Fact 279 c true k (joinBits (560*l.count) l.red r.red) ∧
      Fact 279 c false k (joinBits (560*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (560*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 560*k+x < 560*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 560*k+x < 560*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 560*j' + x + off = 560*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (560*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 279 c v j m) :
          Fact 279 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (560*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 560*l.count ≤ 560*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (560*(l.count+k)+x-560*l.count) at hc
          rwa [show 560*(l.count+k)+x-560*l.count = 560*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 560*l.count ≤ 560*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (560*(l.count+k)+x-560*l.count) at hc
          rwa [show 560*(l.count+k)+x-560*l.count = 560*k+x by omega] at hc)

private def width (n : Nat) : Nat :=
  match Nat.ble n 1 with
  | true => 0
  | false => Nat.succ (Nat.log2 (Nat.sub n 1))

private lemma width_ge (n : Nat) : n ≤ 2 ^ width n := by
  by_cases hn : n ≤ 1
  · simpa [width, Nat.ble_eq.mpr hn] using hn
  · have hn' : Nat.ble n 1 = false := by
      cases h : Nat.ble n 1
      · rfl
      · exact False.elim (hn (Nat.ble_eq.mp h))
    have hlt := (Nat.log2_lt (n := n-1) (by omega)).mp (Nat.lt_succ_self (n-1).log2)
    simpa [width, hn'] using (show n ≤ 2 ^ ((n-1).log2+1) by omega)

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 560 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (560*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 560))⟩
  exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 9 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 279 g j c s)
    (ha : Bit a (560 * j)) : Bit (unresolved a s) (560 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (560 * j) = true from ha]
  cases eq : (diffuse 9 (Nat.land s.1 s.2)).testBit (560 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 9 (Nat.land s.1 s.2) (560 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 279 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 279)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 279 c true j r) (hb : Fact 279 c false j b) :
    StateOk 279 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_512 (by decide : 279 ≤ 279))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance (tiles g (low 279)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 560 g')))
        (splitLanes g' (tiles g' (low 279)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 279 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 279 g j c s → Bit a (560 * j) →
      trail rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance (tiles g (low 279)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    let u := active g' z.count
    have ht : StateOk 279 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (560 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
    have hclip : StateOk 279 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    obtain ⟨k', hk'', hbound, hst⟩ :=
      splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
        hclip.2.2.2.2.1 hclip.2.2.2.2.2
    have hact := active_step hk'' (active_bit hk' hk)
    rw [← tiles_shift_eq] at hact
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    exact ih _ _ _ _ hbound hst hact h

private def rejectFast (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail [3, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast g h code s = true) : ClosedState 279 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 279 ≤ 279) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn [3, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

private def readCell (table : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, _, bits => (0, bits)
  | fuel + 1, node, bits =>
    let entry := (table >>> (21 * node)) &&& 2097151
    if entry.testBit 20 then
      (entry &&& 511, bits)
    else
      let child := (entry >>> (if bits.testBit 0 then 10 else 0)) &&& 1023
      readCell table fuel child (bits >>> 1)

-- Reconstruct the branch code used by the kernel-checked propagation test.
private def unpack (table : Nat) : Nat → Nat → Nat × Nat × Nat
  | 0, bits => (0, 0, bits)
  | height + 1, bits =>
    if bits.testBit 0 then
      let (cell, next) := readCell table 24 0 (bits >>> 1)
      let (left, leftLen, afterLeft) := unpack table height next
      let (right, rightLen, rest) := unpack table height afterLeft
      (1 ||| (cell <<< 1) ||| (left <<< 10) ||| (right <<< (10 + leftLen)),
        10 + leftLen + rightLen, rest)
    else
      (0, 1, bits >>> 1)

private def cellTable : Nat := 0x10006180054c0034a000f10002c80010c0009600023000fd8007d1a869cd4b4c6a9a5356d24003ce0003e689a1346d01ac67e001486799d35ace1ae66cd7b346c19980053c0034200107000dd32aca4001f0c9b246599132ec819863e000d9000bd31ac64001c60007b000928004f98861cc4b0c629858003198460cc5b046398180057c00276000805f97d8003f97c5ecbfaf5000c0800599785dcbcaed000b4800654001acb9ae45d1718002ac00352000fa5b96d8006316c5acb7ad45c1692eab418059e00185000532cab24000f200074589618006f40024cafabc5815d8006d15c56e00188569598006395855cb1aad0006e800244001060008a549512a6a815453e001570005f29aa614e52caaa95000b78002894851e0016b000ea8007f4003d4a1a850001c8000c4000589fa7d0010227a9e1404eca0a7451139800791384de000644d9358001b1344ce000ee4c93180077c000a897a5d0002d25a9640020895a55000dc2529440026893a4c4c12528a9214648e00191000b82429040028a001384791d8002511c46c8fa34489192928c16645e000eb0007a80014400082001f9000fb222884003e6001f04390d21e8611242c89a15000268000ec0006883a0d0010020a824003c081a04421012128040039c7f9fd000e3800728fc3ec7e9f4450f922a7c4001d07b9ed000cc8001cc00360799e5000721e2780f43bc7a9dd000b080038400180759d43b0e91da7440025e0019a398e58003d8e438e0017d000501c2700e237e0014b000e01ba6e40026c6d9b5000671b26c4002d86b9ac378d51ce6a40030e0015a348d18005fc0035e000fd000228007b40005e00206328c9196644003b06398c330c519a624000d0619850003b182600ce2fe0008c2f8bd19e5e0d02ee000b1000521725c0ba2de0015d0004716a5a4002e85996500066800534002e45795c2c0ad162560b62ac69954458a98002e4002a200163000cf14a520a628c539450005d8002f4001ce001d70003313a4e4003884d935000e980013c003d04b92d000f112a4a09824c4c925000d51224809e23c4f91c2808d1424640018a000b2228898005dc001be001962188510e4208820c459050004f800368801fe0007f000a10fa3e4002603d8f41f87980060c00252000870002e80015c00092000461c8710e6380741be001c21b86d8006d86c1ac3a8d41d8690ee3407819e0013d000798006886418c328c50005b0c2304002aa000d21785d8006cc003a2001da16859800734000c600037000150aa2a4003b8298a5000290a22805613c2b89c1604d0b626400108258950004d0922405c11c2f88c198451022240013a000ac10841800350400fe000cb000378004c83c0ee001400e83907a1c4001501b86c0f835800344002f019865000648002b8300be001a7000df05a1640028c15855000490521402e09c1884c0d02580025c001d8118450005a0421040035a0006b00030800724000bc0d8340701903a0c01e05e0019c058158005901404c0f825000c98005601003e00099000448001f4000e0058140300901a044003140380c038050220202400c218042a001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

def case_4_0_1_0_0 : List (Nat × Bool) := [(128, false), (129, false), (134, false), (135, true), (136, true), (137, false), (138, false), (139, true), (140, true), (141, false), (142, false), (143, false), (149, false), (150, true), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_4_0_1_0_0_closed :
    ClosedState 279 (0x40198000000000000000000000000000000000, 0x4000000000000000000000000000000020e64300000000000000000000000000000000) :=
(br 125
(br 169
(br 177
(br 163
(pk 7 12 0x471ed0c9b4398503d61e344e2224703ee0fb3e077267fadf747ee277cf9098ad3bee4ead9fe7c0c64fdce67fbf0c0f9bc37fde7f0dec584e8b5a719c58e2211a61f83d2bf1f3efc3c50dffc4b911f9d6da03ee22bfc3f2f)
(pk 9 16 0xf53f194feaf3dc8a9b6c5b7bbf694138d14fe3e860990bde9a1a2d99e21ca187e3c41d0ff69438e9fd1cfed0d6df89fa6b89187c466ced9fe3de7e4dfb1636e105b85b0f46db844fe722e7eb43f7fbe06c1c646393866d4ecd843ff9b27f8fa73e01f4ecffdc591c11d9cfe0c0dbdd1859e3c39f8434ed9cfe0f3e3143f04f229784d0e7f0621c1edee233e63c32df0e470b3467b9fc1ede71ceaf1927b3e2cf3e2cc2f09a7c55ec4aa9becf987d52f8a81b7198ec4c7794ecd9c461b339f1d3fe9420c9378d5ff7ed3a237bb8877129dcbfffabfb720c4d985b9d180fcfc5d5df3fc5e0cb9c3e7c1cd2697bfed9f38d9e2ce8749262555ce03ee38d66e7268f7e9825abfb0fd99566ee27d06f72a1a709a4e73e9f81307c3b6cc7b930df07c3d18310fb6d9b9f0f7b8306f0e70b6bfc57b1f0ad0fd5072cc6130d5278f4c3f73fb373986abddf9108fc59fb4d1ff3fefb3f663bb9d56980fd4587a1065b603e72db5fb7d98e432e7df16f6274e5b73ee733f66aaaf2fbd))
(br 166
(pk 9 15 0xdf3dd99b4bcdf03cd993df6d866fb6bdf385e59bcdcef77a1674c8f7cf67193dce1ec5e12e7115fed77a86011b5ddb1d8d685d97f7e7423bb6397dc45e1b9cd1adce3985ac7730cf4a0ebb4ecfdac4fe0e62c15329aed3f2ea9a373fd84fe5f67bd838ba288fd9803f8dd2e8fb6fce2336dd89b778ee6e30c22da0b966450c2387cee24f3fc53b3d85671eff460f0c9d235d930c5b701e7f9500f3fb6886db813075de1f668f9c7d31e19f50f6b6e6110f8f1c36edb0eed1b998785de1e8f1cbb70f6463f87d991dfbf07d4c27fee472cd1b88076d1fdf860037bb1c31f2289f8f9177db5ec6391fecc70855871d768dc423c4cb51c31768c17f3238c3d0e3c2f6785cfbee61cfee62daf77bb7822bdb37389e33e9d7300f3f73b5c307f87)
(br 89
(br 108
(br 157
(pk 7 13 0x135e613ef3d3fb0918c6f5818fdb0f883d134bb099b602e7edb8424e17851dfd530897f70098e26c3d13a32dd577f876a237988e18da8e164347842421a31ea5ddf9408fce19614aaf30549a02f32a809d6f3469f6c633c8e195415f591f6ccc398af9afcaa9388e16468f01dcada98be173)
(pk 9 14 0x9b1cc70901dac46e7ca676c249f33d841c6353e8aa6939d2eb1c89722680403b58266ac2927c0e463589b6a070f28e59744ff8b07a2f08c9a1ff93f327237238ea9ac2fc22a9270935cb8c621b1b589f9a08ae7c319f0dc6c6e639b1ce393e162385a7d84622470bba239185c3f5839ba5d26654dc793e31f8c413a2e307973e51e7131395322ac76d4991ed641f0f29545d66629d5d8ec62f07e502ff598d2e0e450e07f671919371c58502aa1cea8e75671386b399181cec71d51b75509cfe39aaa39a11b6e237302c69f62484dc4e15c4de327e02ba1b742b551b1a3f1740a689fd54dff089c6ba8c9d94221636e221162424230be511ba4fe01c5b3c2629f0786168e7e11e89d18bc2c9fdb48e6f288b59f45b110b272b82e7e0dbb8838724d270b46118889caefab7b6a8442c71534670a7dab113ddb85666c3c2c991ea70d1c544917016e44461ee5913b33464c9f94d1fecdbf6ab9e1bf))
(br 106
(br 102
(pk 7 11 0x4703398580bc2734df125c0f9421c0c2c22ae8b5fa24ee32a4fb1c0c9aaf4733eba2f947ad7e9b5ecf798bff1c2e73f2982c8e4388f754f948931c034398e17ca449cf3e3ea1c47179b503e5224e6e20401dc5754dcc21cacc709f8f6981e1fc39df98bd91cc71cefc3f3edc439597e438d83f2a3)
(br 117
(pk 9 14 0x1f6e1dd8b6abbf6e1b07af5347c9c42a82ba6226d5733c40f5ec3d4cc9a9705a6f2e1c472e87ed20f4ef4c17eb039300ee215e0af29a6550a03bea1c2201c884c5f2822b72ef5d5ba7acaa2f713d72a18699101858bf976a03b0863883a40e8500e442ee85e07c38260efa87cf9746116db87dbc56ebc8f693b9811cc9a0313fcd27d85d5632d91f678b9d79cac22fd65b0b05a680f965c030b4d2fc16b6734fbaa72ad9cc5b0bab7f84160b01a6f2cb8e60f45fae7e21ce2039275d0b220b617ae545d104262c9ac3c2c4f1f947aebd8493b981b9f61873e5ebaf58069a2fbd3d72a2dbd8bc7978b0fadcc5b21d29aca2a5b0b5f90e953ec2f01adcb803b8f8a990aba62a1fd65f9cc77179cd614fa39d785f87a0a4fe1aac9cf121d74c4157c574152ff0f28b0e6e50b4280e875d263fc9569c2851415fd517f891503ddc39741b3c5774f2a54d2e21dea9140e7ba0d7a3)
(pk 8 13 0x32a09dce5217e41147a673eba112c2638e7316d34039d81ce35495f970993149d76fc0b81e85758529a2b0d50c4651c453147cae3b7887610b30995d3085aedf97e9b4deb185413bca885cf8c356fcbfe8640722a95ccbb92a1875fcfc8f0a6f2913f2788585c10a670f873ffe0b3b91207af32a96fcc06c60180b0e1672ad85dd979f8f3014fb05cbe782c872ebc449f222f0b33cb873e6f)))
(br 104
(pk 9 15 0x4cb2ed6d42de4cc6e2fd8469dc39080f3e08a104f0dfb0e5331fdb591217f54c25948ea89f2913f2ba3e4333cffa744dac7caee1ce530f3a8f863965c1146733e51e9124f3e2c4a95f0c6b268d8a63cbfb6de1188eec6bafe517e1c4e88b10bb3b9fc38234c2246e24d254c6e5fdb588d872898403fdf2e7c9e382613daa5489f95d3092a75ac0cdeb87111157ecd685193e6193cf8b1042fdb5aa44ff8a6645bdc49aecae09b8842e216893142fc385cafd1138279f4ca6719a015511275d798713bb2748489f30af716b5367e9f4fb2513ede601a153c407fb5d46b2885b78013adee8543cf789e28c08adee35ffbf582f0bf702d4efc848b0eda61d4caf6dfeb09f1c54c46abe50b6dbff10a77e4587791098b6f30e86fbe613e11b6b8acb7edbe173)
(pk 9 14 0x1dea94df2da8937b6f18aa6f262314e87e35aef4cdb461775d00f40ddf943bb6e3da4e530b92727576f1dd82f504d8a209de9fedc5141dff6e21bcf89fbb8477e5f9121edc5cfe3c67bdbceb5b6873bf6d3b88dee4a9d6b0663bceb1e505e7329f2e39eeff536b21c9d1190d3ba639f33a4b90d3451ff54327dbffa744d4c3dd0a462daf9429a311fbf2a1f0e7c53438f723a6e61f2954c09f2a68c0238c0627f27bd346e60b3fcac23cfa73f6b04c3f0591e3d4c73578952e0603fbaaf16479f9c64c275ea653bb84558a9ae5cff532aea64d8c940b339a0239b1fcc056b20631015f9cd3ec6233e6553439afd657ae819e1fc287f132ff5949fc22eb10986c5d034f1cd72e1dc7a02459c6037303df873ab80dad2a3e5fd8cfbf045dbd340c2307085c60edb9c6c38f7e93f5409f42cf44857a3030d6099a030ad1839764d613204126db4f1c3bd78475e03dbc04e14bcd328648c9b9dc9fe50bb465fa57ac0d849a614d4926ed0ac25c232d5d354d1f88045db1d1df88e6f1b9b8c3))))
(br 78
(br 117
(pk 9 15 0xb644eeb7bd53f6b67d2a1b9b3e9dc9b07e71c272f18115be6cf67287e85450e2566976bff478bf359cd259de115624e1cf299cac50b359cd242216e53d4c64ffe7e850e62f35a49ca22cf820beb5fff88458ac39672e35bd65df28bbba4fa7d5303ff99f33fa449f9a46a61f5c3bea77b7ffe21ce3c03fadca6b3bffe77be11ee6cfe11541c1647e553ba559fc771a40ffe39e77854c6903ffa143d73fff53f10165f631879197e55305faeedcfb33e0f60c2a5f11df3b3d7754d939fea63b96d296ffd4fc4089ffc1561c3827ca1f895ffd28502f9495110cac217ca73c39544cefeea372128ba8f2546262efc6916b3c38e3bf0ff5dd207256bc3d52cc36f9e46e33c45d80a363bf2ed9e1787ba00e4771b5812f97e2fc271d9c7816e313f0107477e1ed1b5a57323c0e771a459a6acd28f3f05aac3ff48b9f9875b91ec2a3980c2c177649f71adc8e040519dbbe1fc0fc136b2fafe3c364a4cc8f135323d4e7e47d27fa3c942b250db4cfc1d1f2c3)
(br 187
(pk 8 13 0x3149f9d6ddf04e542362dfb0ed611d3ee7a50c136926fbe33f8ca184d0c43e342a5f0fbbe7bf104dca1457aa1bd87430288ff6fe729f61c4d0dac7c496de18d8711b0ee79d81748496df13c76f0d94137ef9c89d0e37649f9fa9d66e79d8aa73716f84c317059e1472a8602ccef849267293f284ae07e5df4d84893a6c721bc232e349d0f957a5985c854a097fe217c227541bf5fdfaa04d269f61c2dcfe03a3bf1a498bdf0b76785e1c8c05f8b3e76a8f109fd247282db3b3f9b6bff2540be501acce55984a1b125980dca31434dd3e05c670f65aa0ca87cbce395879726cd27973a1e1e9f6b45)
(br 157
(pk 7 10 0x47b35b07e07c2f6c269bc5cf0c28c6c3e45461961b60b8bcfdf14d143e67b884c8fb79c3da981adacef42ed191d2708d271b08a722c676bf863949d191c3fe5036638405664921a6d2865e606f7ce708bb0b67dfc31773)
(br 127
(pk 7 10 0x1fecf8170d4f9c3bef910473e4ae110b77dfe50891acc8aad0ebd61d0f0f3edf4dcfcb3187a3df16f8730e9b23846c5ea61743cf85eba4e8eeba89873621a25ec03015f85efe7817861ddcf4f92acc7c3f1ec3bb091518ee028e01bdf289f)
(br 162
(pk 8 16 0x1b2cdca1f89d17394611673172605e545fe1e5065222316b397ffd233e74ba362e8b91b943f08dcc9d9ca12577943f0b28b9324b9dd88a9ac065c2c8d845c98c24d5673492cc8c0fd545ffcfce705c8a4d75846bff18654d6939fa52710acf1120495462a8c3f0b9d1f2806170b3c5c9b9430226b26059f84f3c2eb9b5c305041d18d808e1fc5cd2a0a39fb3c9a1b9cf8c2cf0db76c9da51c54cf3988ce6856b2e9e46796ee4e13bcf13b6173173a559180b762ad845975cf3f4c39b)
(pk 8 14 0x12708beaa930d84ae6892d98a652ce5423e2a2486030ad6629191fd6e627c23720155daba4df4e93f277a708452607391758749cf287e35b7c4fd18beba273a2fb92573678e40e1fc313b0dbd52df3e6c581f2a8399e9fb9a30aae72a9cc5ccf4a8db61bd9f4e6614361e8cc293893ddacc988dfe24eb3278791629650988eec3f1851b98b0e787858d61647fe8602e2eca3588c5d27279fa45042e93867b8aed585984e555170faea3866130f2913fee4431f0879d827c4362e24e0985a311cf09f0868f09d608997191a18173492cdf4c236719ca8c4f8462c0f9fffbe179ad0ccf21b986d2861fa5ccb333dce193a25b6d7744fecc17a2444d79e1bff9bbf))))))
(br 67
(br 173
(br 243
(pk 8 11 0x495f9de9c948debbb365d23614d3eb691d954e462363bb7e23f0edefdef861db7b1194a2ff082fc2bff130998f10a9a6b6d09e147a4efde87f4ae9261cf32342bb1e4f108bccdbed526e745fe1011945ddd226d29854e461dc2d1cddd14ec387cf8ee7980b0a52a9deefedc8c76d7b4da98bfdf1ccd98ee813e2f8f077a713ec2f5dd007e677534bfb05f1e1134ef5ddcfc3)
(br 254
(pk 9 16 0x4fa69fb5daa6d5d0154d3f627e9c43fdfaebcb30bd35664d196bd6141961a69fb2fee925376cdb49b61d789b6fdff1a153f6ba17f36fd81a526d95eb1c2a6a371d982a4d2fecdeb12537655fc72fc2db7924cf4da6859dfa6cdbf6dbc15f11be725559a766efee813498b5fb1acd7c162cf1f6f12dfa3862fc27e3ed34fda6d750eccd27239fd9a41fa7618c559ce88d8ba66c15af9f9b78cfb6e9c38e59f1ac5b622ecf9266c4bfb054255896525db361b44d25ad9fd20fdcd162eecfb6b9af04926b855563362fc661da430ec748b3773c85b9fd82c4fd89cb689f0460ad3acf0e11d9b852faadfcddd1a1fe6d4c2742795b5367253fbe2e2cc2f32a9c792fec34fec4d4e9deb2fd8779250f2a7fb630ee8cf2a6e6e82d874ea9e7e1dd8d6667fb211781dda53a7376be6c4f869b3ba10ecc5f37b48f36f9fc38fda1d36d16649e3c92394788f3b17dfdbc7226ce5887b098647a9ef8b8a7a50c2247a9a35977d243da49b619b4b7cd9ca510cf3be059372694e895fc4f2e46d6b215be6eedfe1)
(pk 8 11 0x30fee326a75becaf5aae4ee87b7ba115b71cab1129dcf116fc52b12bc4be2923bd392b5aabd7776cd8624bcada2f98e5f02db9f05f1e79a52e85e5f8f25e553fd89dc3a6b6cdc31998155f1ef4d0d773ce56d67ebc2fe7d2a61f68279ebba69da9b6abd0c5dfb67cbb0b18762cdcedda714db59f8f127359fba6da92594d6daa694046ffc66dfbbb874886c6104f286e313e7917c78ba1713f36088982a21cda24c25e2d342db16dc4c0b927091bf3ddb76fdf)))
(br 163
(pk 8 12 0x3ecf8beda22a187d777cde1159de96d5d1ae1e1c4a25c3fae88aba851793f4292a2aeb68b80493e5d25173f6d8736178a71729ee9bd8712ae85d3a866935b3e7b4398533309a750dbe2f3f17e226de49b6fce83ebaff4db90e4de55ff33e72df60c3a7c6fff936df7937e74f760c307c9575cf886b5fa9e929c32ff7c2f3cd5714985f79b00c3d7989f6ba97aae49e78f601ef8042fb1e288a073627c189ca28c61bb8f6874d743f)
(br 168
(pk 7 11 0x2bd54d6399d7f89eb2d79943dd7cfc6dfbe7b07fac2edfbe7b9be26f9ecf1739e2cc53acc7a61e875d63be0b3aa0f74ba7762a6506bd3587622b3fcdfba0ea73f73fb2cc15f660377628aba2e977de749e1780d18531955662faf3d6e5bae43f)
(br 158
(br 124
(pk 6 9 0x25704c7c8a63c3aa0712e178e0a2c5f0786039e5cfec1372615f8b27dd0ba4f3dce8ba2c1d4cf226038151fecf70c2461187455d4282d2b9972308947a6101cbe3c377)
(pk 9 13 0x3d9cb7c720932c48dfffaa1ee75ac9717819e95334b134ae94f3f0d18cfcb9a50d9f1ecfc37b7cf7b421d55945c35ceaca8692007bf6b11d5df39ff9be219f2785f87d217c5f31d5da54f3f0c86aa4bede1decaf3179765cdfbe37d654304b1239061f7e0fbe3e59516a893b5cd0477ed69389ecfe904cda58e4397d188221e9fcfc3003a386ba110b339f72134593c2f6381cee5d166f12409278f376fcc71895547dbf7f09300935c30278e6383a3bf1b431dd073ba31dd751cdfbe218f9dcd6f627c4a0180832d5c7957fe254793070ef1e13072b530022f2fc3cf85602eea15e7fc462311c710e0f4f4823740660f1ea70c554347e87f041a6c4ba011797c658f4d5327be115a588c4bed24b0dec1849d054ed330382f48eea60bba5305dd9fdcfb0573f5310d770fe4c2f63984ca8e5054c1c2b133153d28c55ba01b108757d523d4f3eba04164d0185e1fc22af4d0b0729aee99f856a662435a664c2b5d535041c62a7a51c87f73fb))
(br 148
(pk 8 15 0x17a2b6830b1b3b2ed43245cf8f742b5935d33fe2fde933c4632f9826db3fcd308d6c33458fff131611e3ef75fbb31dd34c28a78b12f9b1668c45312f15466833416553b97e79745db347fb721281693a4e939125777c42a64f1ff855ebb057026db3fef9ece47cdf507fea9be1927849a44e9e66dbffe6f8fb5cd033b535a757748c226477c2dc89741ee2ce8926b5d63939b39cfbf2bc9b18fedbf664d8198e2bc05cb4fec4c29e4729d6decc45fa578848ecdde6ee9be239b00bcc655fdd09fcd81bbc87f3f67b0b6c53a8a1ee7742ceffcdb59eb23f233f627f57fd3bcddb17c393dafabed8e73c077ec489f)
(pk 9 15 0x36808c53ada31ae8113e31589670c69267bc33103fb09b6fd9ff87e68583e49c03b6a742ccf263e33c1db7ff7c9d251e4c7fcc7377e3061b3eda369e7fc4d3ba4bf0f5e61de9c2f0fe598ef4e1685141ff22cd9bc38f726721767efada4e6c00d3725387fb02c0b9ffb93175ca193abb379e03aefef0e3fc2774f3fb0f70f9313fddfdd99bc239905e130fbd985cf71ff11ce78c66121d14987286ee3bfffef6f08c2c46b4416c30b2bb901341283fe2f84c0fc63f36ff7c3efb8100eb303fb1369461507fc4e6df8cfcf8cff709cd9b3fc4fb254bacd419bfde1daea84cc5b4195664c1248adf329303362ecd8530f93b3df3784cc55e1741c0ef97402f263362cc5f8784776bcba69cf8173fb0d7365d7213c07bbbe612dd4e1e8c295fe1f6b18e04df039cb4e1bb9e13c3fbf02cf33626eca4519da1969cf8d6739e313c9759fd208eceeb9fd816e43fc391))))))
(br 56
(br 210
(pk 9 15 0x21a9beef955c469e54a89fcdb5aa8b93686924339ff13f9b5301fbfe70b9140fdfd5711688f85c12a6215e2d2ff6b09d9b6bc3ca8a61971d20f85e1f28b6177e4db3e11dfb8d511f385debba6b2ff4ba66713922016d7a4e44fbf95063a10b3261d14236b49d2211acbf9f87cb84990dfec3879432145cc53cafeebfcc59d9b045039b00736e2892983b8ca4c175fcfe1b8f2826212327b89ec2322bc574924ce66e544f8d2df790850591d879a3a498bb69c391e193f042ffe92603a7ea70d9f1c6f3be7d304e54c13747294c10390d2a9cfc7191e1b494d149b8d504dc4a7be06342ffa3ca616924c42a9a3de74894ab931dc958fc671a7e0e5315ffe8f27a61f28a623cd1d2fa3ea9e923b904207bf72dd37feb8ca80e793e8573f53737bfb0f24a7b8608e1dd8c912bda6430c7fdc3e52aacc46f5dc44af4bd16862289bf663c3e5ba0c7e58627cd09e18e0f615238684425da35e91c4721c7dbdc43f)
(br 221
(pk 8 16 0x1187fe1f3e5b1c91dfb8dc6a8bf0b47ce0bc2c0f879502fb1c1c673f0c47b3e494633f8e6387d223b9cbe694616e794739c67ee509e9b6dce46b5eb0ed78e5c3e3aae7413dc4af729b471c537c61be7271aabd1708f7c86e23e18efa6ce7ffc414fcfc5c8b366298bce450c34f8245c1745aae234e1dc72a694300a6363b89ac7c3587f5924a2f2939a1a49dfb0e18c5ceebb3611f1406890877ee22323ef80a11d126b3bd3e0297d2bb18f9871bd179415fc642dbb10c5bea64f09b4cda309e9b72176ce6f0f2a27ca097c13d249d0cf63bb9e509dbba4e50d1211a111c1355c7cc7868d7a23c5dbc13ee85ba7f8a7223263e0dbf393f03d5470efdc43f)
(br 243
(br 124
(pk 7 10 0xff2287c65c8c7fdc308debb81f7ec8f49144f05de3f2a3874c27929b78278efb7e3e39fd9c4b1c45143bd5b8ce526e383e27dfa386e214d19cf282c6791b9c7c7c9cc390d047227859100aa83be9e2e6a9185e913f080186728c236781e258d651199989e385912788e19cd3dfdd)
(br 204
(pk 8 13 0x694da75d331ed4dc9ce4488dae183e49f8629e9e9981f4332ba4dbca9b9136dfff392d1551f9be24d9cb3e67d6146b43452fee822e2cf9f6ea72a34bfefdac477ec385e9089f3f0c13369462216e79708e372b883e451143e87cad7349849bf6defa5d29aefd2ecdb91f63c95744eb5b7d4c9dba93a44a1e34e63bfbb0dcc46c39125fca8bf46031fed737941b76674f7ee627c12894662b695386693c4e571187489f8c3c63f974c3268c1ac9e90ac47f2e987871bef27126e1c9f006b657deb6e1dcbd370e1b7031784cbbea653984f64e4784e9e94629bff7c4f43e3627283318d7cd1530262c268f96e9cab6a65b539f8c54da5194d93f88e65f98f2c373fb)
(br 174
(pk 6 8 0x5bb1d080b1db72784fdd30b17ac448c65447fe6c771bdec4d82e764f91855b6b736e4de3b1df0278f27c729cd76bd8edb8b71cd1395edbb1d1c3)
(pk 9 14 0x18432df61cf0f3616b30f573e7e127f3e82089c5cf13eb7058c22f0e35bd6168661e56dc7acca13dc473cb8b5e1ca1f281727fd756c3b0add56bd08aff6b39af1ca65e70af456b4330e728bc24c29c7ab755806a7af13e6163abdcc4da1e1d27c02ab72ed7e2e7ef93ce82ec3479e1cc2d1a27072650b4c2a362822e2c3a0108ffdf28929d6bbf73c21e85850b5df112463cabbfb32b6f5e1ce9bcb87124888d871164e1e488f2869dc384f53739e36a321f1603ee7952a8c461f11b58d72b870bf6bc2449e390d74d6398ff26621f6b2211230329afdb0ed7e2b897461233465447bf8784423c2bac38138f13dff85748df80398c318e1c61329875fe3abc9a311e536f5d3f68cc3a6c4f5d7efcc04fd8499b4eb5975fb71afc5255be5d4d2ff0f8886450fe7ccf1957b0afdac985d720e1ebff9f3fdac98ff6b6fbcfec5cff4872ab0e54f3c87c764e2dd8893ff422c77cc5229cd844c731eb9b39cfba0d79e27c164e1ce8239f99fcf861fe445561c3d1dfb6f33c58869fa3fdef8c398ebd17fb1743f8e9fb0f2663976fe1b9070885863aafeb9437333edf3d80bbf30b89c3e3a7e13d744f0f43739e67f27))))
(pk 8 14 0x1a50af427805377d0f8caf1a6bd8e37f8da66f88439d7b5b211c575c5cb5edf63f189f05119e95ead827a1b8a6ca2c7e3fdb6ec43ba9ce9c4fd898715f0fd14135453f71e7278baaf73ce8b7389b7e39b154ab4e7e73a899e2cff7ed7478bf609f88ca8cd36a6dc655d13e7371afd38a4e8bb4e8bcd98e7317c305587ffb8612fff3416e7ba617ae7f4f282f612662249ac2f3a05c0e657605cd64d3b9fa5d33950aa2fa677b871fbe5087cb34fffdef8516163a17102d9f0c6f7edec9d38a1b7e6e4f976531149263cba5d331a44f5dbf711acbfdf4d9be699bf137fa662285cc72fe9e974cc9e78bfbb24ae9877c184cb762e5397493874cdb991))))
(br 210
(br 45
(br 117
(pk 8 11 0x22533d50bfed653e5d2212ad8a7b71a48742916b9b00f4f7c4abadf691e3a459748c6e9f24bd7ff7db57abc7fd9fd20e2cdca55dbf7c1fbb9314c1c1092d37715a2855ba0fa5c40bc38e4e63532e9ddc59f1df7ea84a4cc70fc17a4ba55ff9574a0fcb0ccf9ebbab63bbc574ca01a6039e5754ca73fbd1fe3ba55d0709d39517a53714a12838acf3fe1300966442c1ee825030b1e85642a99b785a301d4d93d98bddeab9)
(pk 9 15 0x37e7472ce92c30ef3b362c4ee9436d1b5ad0e6f0e01f7cf63ded26d9f6fa9c337858521b68f5cfbe73cdede0c6d7a5b50c03ef8d73673fe04849716f89d9fb6cdb5893fbe729baa2e3ff7ce23f34a661e7e63f2c3536dcf817fff2955cfb7863b3edb4ff739663eba0e6fdf31dc44aa2816898631acceed60de1e80d504487b67d9dd0a9a33f179b1661661c2d174ae9fe31f94de7886245a4df9ca16ffdbf7c1dee913d7be959b36f5fb8886d22c846ff29bc11ff3c4ee3dc3e7f098e038038bbf1f22ef818e0f7fbe03b88ff38842c07c5d5df4d80f87953482c0c4e9b445dd8bf07c7df31dc794175f914676ffbfdf1553f179b6b9a4c0389977ff4a9805695fdd3b9ca4e2f6ac8c02e55f80753bf224f7d0c49f2363c30882ee55702a1e1c260470e0ea6e50cdf9f166c549f5bc6d95227dc9d8619f5d0247d73636534ea54599660377959b0e542bf49131de6dc404c5dfebada79b31fe3d4ebbcdb589f0e472f686ee2740e844d0e988a2686737439748020e03e3c34215406ee95c7c7724ec745dbdc43f))
(br 23
(br 124
(pk 7 11 0x182851927cea18e511c74aefb4c02b9249f3a1300c4fc3e52747b0bb9bd77024a4f35f49e34806024f94c77d2f1243e248ca2e2a10ab4d5eeed2fbfb0c7268c4723b318df457028f8643e4f026ef4c3e8a06c5dbdc422864e82c9e0b08bce91de1f2dd)
(pk 9 14 0xd7373a3dbc31627f0db40ae7f92ed6b439bc3877ab8adf4dbbe9bdbc35e96d430d73636b5ef9cff9650490dfe0579bc3b58e4a7e1d5172ab9c7e68b447c24e1f26f0f3f6b02c7cd7ce0fb4a983ed626dfe1f6b39c3ca85def89e2d8e049ff6bd24eefa4fca390d2445d0f0e21dcfb7895d2bae2df13cd3f69a182c8c4411d2e278a577fefb5df8d2321f27369374934cc235fe3cae237737c24a123d2938d6cf8df27c73616ef7dd330673edf862f97089a22bc389b3661f3e23b8d56f987e729c73e9268aaf36d72a349c5b51433edf9f8b86128f405fed6a68907724e4f7105b1e18d64d6679f358b24868a571ad27d21dcde02dbc358bc0761473a6a3f1780a2717bfcbee4c0bbfcaf775d9b08b36890eef649f2bdddc7942113dc4f60b91492ba1ad0bf4b301bbcdca89f04aff9b305ffa5adcabd29ef8fa49953c5f73e31b58452a0bddc93f2ef8fa77456faecd9317bf4327fa4f0ee15e9a296655fba5c44d82582f20adbee3e560c7929fe8f5305f2e986175e44fd686112cef58a5d36f77268662af7ed373fb))
(br 117
(pk 7 12 0xff5d0761e9fd9b9403d5dbddf7c1b9b1e22154f6a63ffd202dfed7367b2e842ffaebc5af49a5777de43ba1401d5e85d2dfba0eee4e07a695c4ba23a60380b0e179f119e48fbe532d85cfef423070d80f74073bd395720385967871fed64abaa6716f871598385dfd52e8f24c788ac1ffc35d5d2a9f2c3)
(br 124
(pk 7 12 0x4f3dcea189d1395c0e874cff07dec8a863c87271387ca224f772744c4ede8842e579d133c9df949e6913d2739ba02e4a0e46774207c990ce4f57085434c56324f10c9e029c4acddc9d1995c7c23fb8adc4b1d176f71)
(pk 9 15 0x2fff49571bf7c2154ffdbe9d3892c30ff3bb7e75b5ac2b873601f7d3672430483cb067edb36d67fa1a6ea8b8aae7df21815c47e684703a3efede16c3987e736a344e2a6890bfc486faada19409a54dbe89caf21dbfd1e509e0b2eb5cd937876fca86b8621edf4c67cd62c6bc3e91144517268b582e1cd9b7ad80efcfc393a9c2efcc771dfb7d1f6f61ecc2ea87207ba4b7e8db79c16039a40ffeda27dfca9c621b4b0e913a7e8c67cd7a42173f0c5f280b929910b0e8ba4e229d9d96fba459b077e5379febb7fbe47086f82c1749ed1e5624f102bb882f83f8ef8f8242cfc77ce493ff82ba5745aa31c2c7c9398e328593f9c33b860eb36f81fd0fe4d849f4a6e7f9d8245cdf6d43ff06949ffd0f95668ad73498464c843cafd9f26f6912fce655be6285f872144af45c4d812117bbfb7facba3bb908a55b6ca61c6fcf861e9fb1d7e45ee4f7c1c44987cfc31b09b0eff19d8bbfc216bdde6c63806ef364db8a24537b053e4c12ba0e778649f27b8f28158c95eee4f713d88a1b5d2cd3ada1b01bbcdca89f)))))
(br 45
(br 221
(pk 9 15 0x13a711b40e64c679df3902e496b9b1becfcfdbe6fce92c34d8b093a50c4eb6b5cde1cdf4d99f6fed26d9f53866f0b0a1eb9f7d37b78729baa095e9efd535ff849fdf6d43e55ea48ffdf388fcdf11ffa4e7085cf7749dc777293a18c711b943c39875315e644383c337e7c7fa4fd5918bfab23abef8da4bce214482e432b363617e920baecdca8217111efa48dfca05e6c6f4489f218924324bd8c2e7d27293f288a737a0f842b158e468bb79c8e401edeee31efc1e1b887e72b680bbf9501fdaa78e17cba45f90e3853c70bede8a07f1c9b27e1b88615577129df1f6f7218e8efcee39ecc03a380e39c1cee63e5478e6f0ffc7e507f9d6c3be3aa8c745e747b785fff22b9c7911838f8927716f03e3e10863e2253fff07ee83807ff31bbfb8bdf0bbef2b9dc455d7bb7c0bcd6baa3589db0a9c9eeb7dd1dd179c35a505a2ae95e55e35d1702b8f40aef2a431dd7f74f71764f85ade2e899b087639879fa3089f9c075e234259877161df1cdfca7885dfe3b85c7a17a27c3e1394df07f4ff8040b8b44cd8d66918dae19750c2f378701cc7e54d85f07866ff7cf93)
(br 98
(pk 7 10 0x929b1bd7e456c8687ce2fc3fb86536df439a08dfa1886c79b67f0ee64c5f915b5bc736f3286f6de062ff717a93fbe439b9a4db6f30a9cbe2f377e9ae7e23fc6f13df04bb5a145e6c39db7b13e1a70e37d950d9f18eb78aa9ae7ee7bc39b1b)
(pk 9 15 0x1fe1bc779b9d08b36535dfdb88053f0beaf0f67fcb0c72ce8e7dfdbca76173f8efb3e6f7ec252495f3fe5860e11a285176f9b7a6e747724a9c17761bdb8fdbd94d3fd29b0afe55367f48a6e71f7b176566e74d249fa66398cf27f5fa6fcd3b79a49577f61274aaf36e38a186adcf752a9b3946bd3d33348bba52767c639e2653dbb5cdce8739b67cc71e497f7cb0f0e693487ce77e2ff04bf2b9b04281eee9fd8491746cd7fea653fde90ba07f7be0b86c170ca42b5e39ee6de417ee3a40bc3be9224edfffe999102f363da6e7429f886d127b9fb0ddde5861e27386853643fdb8c9f0337fa45fe9a6ba0f7772e9331595ef707e5538603e9fd893e841cc8df893fbd213797de1b8817fe35e1ca65530d78097c5f1ac0fbf2c314ff6e39f02e05e1fe1cfc93e518d16389574d2776b4318ae67749f17711dc49d2550f58e3de9d55dc5c7301f5cacd96ce51663b3d6c026b178b1dd8e31f8d85ce2f97dcfd8582d8e6f05b1efc8ef93)))
(br 124
(pk 7 11 0x312e8dbddd758a283be1e749e09eeee43ff497dcf74771f27825745f2b927459d2573c8aa65c4b1dddc8ba2cc73dbb81e1f28bba4e50d1239268e32aa3b30242e31d5e0963ba0f7f0c6dc93b14214d11b0e3cae195d49cefca7bde93c3193c770bc331156571f11d34afbd18b5700c9d503e8f9d176f71)
(br 159
(pk 6 11 0xc643bf61d3653e95c0a77007bf711191f7ee8eec3a2a9a34d6f9c9dd27d8e4fe51c8ba9d395395cee4f61c3b8b915766e541ca3a9ee8063e89)
(pk 9 18 0x677c5c0529f174508a122754c279c9e190deffaadf719ac31dc4c7b7f38f808f973ffe4ecd8b095fe9dd2861aceec50e6f0e395cf876f37d3ada368bcd9bc1be89f097eaaf41c64693f84bfbf54df6bff0bfbe711f9be209e551739c7c318b87dad0a9be04b693c570e2dfaa9573873e218ffc2b8147c938096327f2af831f9dc687ca4f168b9cd62b8f92a6b17452fc1cb7edb8efc8424ec4b788d6f7f6f61c2ea80bdaff82ee974c70f2a089dca4ee32121b4975c8b1e2776d50c95745d95cee78b6a7749de4ee4bb27d1c6961d26afd1398e505a5273bb11ffe223a7edbddc7a8f9430f63a7e6b4a395d2544e12e93b81293b1464d36f0f51ede7c201f47b7ef88ebb710c385a2736f4747ce1bd870b44827b8b4b7d0c8d16c286b862d27c0819f6c495733fa5be89c0fefb4a185b0ea312a1ede51362ce373ae93cd20bcde1e5415cdfba30f76df35b3f4f90a630fae81d18e5318b5f8609ee236a5f0be5d22eb5cdd79b78505143ed687876ff38078639f6fdf36aecda1e7fee4c02c39080747beaf218434dcff0e439f037b6f0747bfce0f7e79fe1c851230a17b9180a9b39136735e2e09b907c3ca8f7df39bd1b)))))))))))
(br 157
(br 108
(br 183
(pk 8 12 0x534b0974dcadaee72a98e1d3128c13efdb547f1e55c6cdf927f17521a99eb53c98dbb13644b0736527460cd34e527bd7b4a64d24f0678b6b7eea120f9dc4d1f25a152fd7bb28fd669715cbfc236df847f29649cbf61d909aa0e6ee4189faec9eb713883a64c4f4dec827b3eb15c4631bd64f3a8b34b3a9b4a7f2fbb2f58ae14f64eae603cfdb4eafbd183c21231803f460ce6cc832f50766f5a58c41f86e57ac9a0c3454fb18273f7714a0d2e98534d06b60f98dfa3d902b98cc764f5a59eb6cf8bae76061660e599664e7eda463e27847fe28339bacf43bcb812ab8cbabd4daf67d4bbd7d63df3c4b18f3f9331b65246ef2e55c4f7dbd09bec1d345)
(br 102
(pk 8 13 0x15647a90902777840354ed386ed4aa8b3a274518b5ce788cff2dcf738ebf7b8469a1211b93deaffecc4d11e7f0727a8db4676ff073fc08b5fe9ea372a431c1d18e5b4ab3907527b93708775d93328be59729d3d09707636d1bca72380f2f1e1fe0e03cf1f53060fb640b974f4e273ffc12e5c591c318f863ff739e0a8cfa6ff19e9ee76093788e032ff3c2eee7e6c96bff68077b8ff395a2e5c0a24463b9e5b708a7ee620413939889e146dab416a0d8a385fd1f2187d62e638f5a04f5a693461195d64f6683fb8075a4dfc9eb29f7ad6a7b1e8c2d4f63d37b6ac230a79df8ba818eb3d13a2c308398c5d150231a7a0416d54c2fc70ba8e891398f560e7c88ae1fc998dd9b2629a8e8d6b973)
(br 156
(pk 7 13 0xdaa47add17fb69eb537ca2968ca7f9681e8b97ba93dc8e1bcab0136f9f6636cfe039d102dae5eea6acb81d42fd123a70baa2570b87c1c09de5b423f087e570192eb49755ff0b72a6fc29973ff3c4bbdd48c7297b9bf3e98a745194cf5398cfdb47bcb858117449b455b329a77b8ab76ea785dbd57aeaecd1c55077edee2ca6397503bd)
(br 84
(pk 8 11 0x638e5ccbb9fe57732eaa9e8979ff1cd4273f448274f3e89b973161eb07a7a016d3d7d17ae3e9e2d4549e1fc0f7385cc379b45c73f5cba387236f66035447d3c26e5cc0704e29e16f6a6e5139e36ebb1b7c29e8c41e0d5d42e5a03c4b188bb0e8272574fdb797aa095fe83cdba7ac4177a89ed1686375fa1626e5ced86f2573aa7ec47d9a73da4aeda75722df5a6d58deff1cd4d349fdb6202669cf68b30bff269ccb4737503fd720a82c09552d9a06a9ce52e7fbd)
(br 75
(pk 9 13 0xa73d448077e0ff75ab1bc1c9ad97adfefbb4b65dd57aceadae6f43f6a4bb55d9be89a7557fe5b7f54bd225ca5d8fb8e37849683a2d7f8b5cfecca7facd4c8e7b2e2f7fce65e88ecc893d6e62f4e7eba7328e67f88d8e98c6677b2ea09ecb89e503166f587edca9ad3ab1b9855d9adff895c0f66963fead6d6cb9f4c405acffeeddb3563e85b97bdb18cdf7b541500c9739a94f4a7007fabba78e9e8a4e6eb0600d553da71c8de03a99ab9aaab18fc4cf65c0cb1f76ab734601d36e4aa225cf1237966bf39d5e78f7fa9049a46316d23034f5cca42c28c4fa9b72c626e6168ae18f447727fb9727e739ed5b71a23ea9db0e46f23d9966172db61d52bbfcb6d85dfd50e4d4475701c1649dcb6cb8ea46a7831ca9c8db4da732b81dd58e4627da6fd4873761c8b299723f29eb0972b813f155a757211546b4eaa6f58a6337ac263c1753e11dba62355fac7523343f99e474eecfb560b91db739db9e1)
(pk 8 13 0xbf399cb76b64b9cc976789b698f44eb73bbc3c5b72b1351e4332ecf5b993171e1ca8ec40e00eee6a17fb0c4d42ffc779b36a39adbb85ae6ab1526e4bf368eee54812188bdf9dea9bc1abf6272e23ec52659729ef52c06ae40ea65d060be53dd0600dcfeef68747df71303829eacca533a81a7a0e07af5fedcdeafc34c70188e02162e09cbf2a2483169183113c7239b061a01e74f6c7231cbde5c230b0dbf5204c36ec099cd0e92c5cb91f94b6071313ed185c8f01c8e46921719807ab5b7583546fa26021889fb91dba605d56039889ad8f7df58755a09ad4b14d938ab7454c351a577700e1e6ec049ad08d6693817f5d63e2a1772e7873b))))))
(br 118
(br 106
(pk 9 14 0x3e67bb4b8c5cd1f28bf4f69e5598528e79ca12bf299cc88dcac5cd1cf5849e6b3d846761bfaa3938cfb4a21a5dabc648dced81f554d39d790e065621faf2a9154cc90e042a87e9b5e55cfe24a66715e65d167d5b78a531cd9cf58e613eea259d6699c39b392c555a13eeb6cc8e61b75bf3b95cce5be376470b5d4cdb146f4671cdd7158fd2fc53e4cee326206533151cf4619ae72821ce4d9e53871df6fd3d08c1fb6bb93d5eb9fe81b393c5fcfe5523b3d0e2824772b14789eb3976abebfb5e3994ca6f273c5440f7a4ff6c672296e991cf121eae28af734d59db6295ee7eb18abf19f65b62b6f55cb2b8874c55b33cbb55b647c20cff40ec9c851d1b6e523b1af2fd0e7290a29a603ce6ab6fc661433d6b98b33981f6c03c5a62adccafc54bf289acfc50b7e2b47d6de5773aa0a81a73214e515b481fc48716bc487c3c734f69e2d08f41635e8ff631d66471668cb403ad07e054cb832fb56522d4600c1f3efc2d46c70cd7930aa6194851f387fa6dbe7802891281a3b9c3)
(br 99
(pk 9 15 0x2dfb807e968540fc57ab80681577712c64ab30349fd06893a2e72f5d76631f139d81864c77b91b19281adbad662cc4f966c778a1c18f7ab89f7889cfe01b3d54cdb73d313fb306570ef121fcf4e7224130fd9e83035138e770c69f18b68c50fc960af60c87f15304ee11bde826090a21c4fbb907b6ae7393a7668a00c034482606ef4f8f7aa06bb806cf5d98a053d44b180efa27a0eeb04d0cbd5bfabfaa7d4f5134d2ad08e67d544afc26e148347e1f69c1dff39c48cac7224775507b0febde265c5013e5a1a1e95ec489996dcf462a0f891b79c891764c41c71ed3a2623c30dbd3e75ab8387b9310e90f69d7e90c389f74197687da5d90e8e99b704da29f0d7b84fd308c4f8cc9eee06ce2d88f3d0d7386dd0a85702be2af7e8a7c3555c48f6e763aaade31f8cf6570fa87558d4fad18a1aaa2142e01515635e26ab6632e763a28abf889a18bd32afc07e26851b72db154132afd8f5e861b6150ca184f43a606aaaed6c9da25ff3b3cd)
(br 176
(pk 8 13 0xaaaf0bb1059c138588b85bd9d98a65ec3292625dd5d881be8482b62fa3354676c4c51332b7d633b092d1699174b0b53d493e92b9cdf51fb4c84f495eafe2b78b5545c55d68ad2c19bd60965b5ec335ebcec25b874ce67eb1750c5270cee762062cc1a338418fbd3199e8a6623385b724f1e0f762c9c67e7c8740cc621a27c962667e93c1913172d0e8a3127f764e27f8a6dccb1035ce13193aec64bbf5818a66327fdbc4eef4c4da98cd9927f91ec03585544c5ecc62269381ae7c79a57b9caf73bb82e3debc4f6d9b1fd61ee8547eaa95c6d36ef7bb7b32a81efd81b078f4d6f45)
(pk 9 14 0x39b3e9b3f0a08c3fa70b65c1767730c43f53b33294e18e1b4ecfbf0c58e8e7be797e5333c329f8a318b6b6e49dcf08039cd6c305f499e4fd66cf4dc5451cc75435b1e0400fd6333a27a6c2333fdd0ba41cc33e14cf745ef55b74f44f5293d11b9ad03860e70d368fe5b43483e127aeb07386eb7b90f68ce3eac0e7eb9d1cf6f88da644b9ce681e83629624e6213daa62ae2683a613daee8a2300e6d0c4c0a95ecce696d25988db745f900a9e8261878d5e746414f8567676e70dd467bdcc48706064f631cc4f09a0ceaa66d07ea61213c959f0827d9893b9cf63f9c73df92e2d36bdd575453db4caef1dcd1c01bdd2c57bddcee6eb7a2384f4346dbb73878e73a1a9bac195e320fc2df591c1f84b0fc03f583a9833a4964e9e57aad543a8381cfe84035521d34553acd2acf6bc322dcec0e2fd))))
(br 158
(br 106
(pk 8 16 0x4661af1953d5602467553bb57b1c8f0c1b1351fc930a60600f4ed845a99dd682a184360ad5a691e5710e99dc43bb23fc90de277535a8ff63680cd0057f6878e03560d5e20a84527ce2dd8e0712eee1a30e2499942dcca185273185eee874ffe27e4fd914fb78632962c4d25c324e1b08e197787f6a65c4716e531a2269193407e2b72382a04c37fb4b0057f606238ddcddebf14261b3986913bb4673a9a630b9eac46e74321bf62d6e5219690154ae2c86a4c2e703f868eefe6fc3aff89bfe0b032795ffbbd)
(pk 8 13 0x6cce9080247338a14ec90c5df802adf9d349a55c0bce127391d3315cebf39ed3089647e7037f5a9c7b0ee6232ddfe9ada23a77f0c39f3b1461f14e7b442734bd2ea00664364eb9d143f04eec4d5526cfe5ce78773e949c423dc1cab98c573f5d9316527b89a325c470d2ae9b5607f87732105b6409558381fa6a988fe6eefe1826ab628e63197185ceef0ff2a7a7f60f915a41f0194e28730fb4873750ffba145203269f29fbbb64979d818fe2ce9192e2d73136fd2e05d1f7e774b87e3b9cfddedc0fc9d091cddd0b0c7cb98c232eca18b47ce6f90307e684642f7353e5cf9d884bc508d6bbb9c39ef58b5724a1ec843abf947b9ed7b))
(br 163
(pk 8 14 0x6786dca293bfeee7b9ccf2629d35789ccf71b7718a6a1b39fcd518899c98a471c8df3c2dddb45c0dc1eb77f92d09f2da7b8275330cc47723ffe748b733824551a898bf99d860b0079e3e10a0d57d92fceef71b59cdb3d0518b6d5c7cda728bce005779d6d1f2f4e6c56d635e4e92d4c5342c4a7a570112c5863caf9e171572da2bc2d9e3e57b9c5327b9c822bdb94d855821ceaf5d8bf79fbb845e88059e2fe4f703b1f6c37b33c7fb90bd50cbd8173db90986e6ddd27)
(br 168
(pk 8 11 0xabb643734bb00fee05e75ba600c1c3ec48732afc5bb273daea03735f4e61bdf69ba810eceef5453cb603f19fc0343d301d4c43a7f23cc6bc5337da7eb95ff6e4721c9b3e3554ff61ccfe2ab9af4b042a17ae74e49e1f8c459cf63d880a499d1f18a2803678fad8635ffb7218c7ce5ef43a7c9c8690b3faed356ce6c4e4c8a7bdc7c8a6c9d4f7456273cf4c1f192ad4ea7859a6991fc57919dad33b1f0060757e77fb72967c8379cd7cd103e733409482a0bd5b2967332114723f411caae479cd7ad42ed7b)
(pk 9 13 0x230622098d1c37d6cad8f143bb2a94fc2552353db743cf08fc59f8a2a91ba3e22d1b7aa4786db9086aeb6d272788f123e73c4b6ee3df416b1bc4f39ee61ba8237baef9df3576249d908c0708cb9f4862994a5b679d153ca48ccf744a54f238a92e1fdb97b218f167434a30e1d6c6e2e1e36d3d9b30efb572ecf1471e3370f0dd4b62da4d790a55cc9f30deca090e0c0ddf8b647aba18674f61f8b990c860fd3e883f35f60dd433a517eebe2339d46c39ecc39be7da5795759abdec8659d78eb8443fd8921f7b9fcb34684a75981e1feceada18ecec1e1bdc18b379a75ece4fdf886f5b07cfffd86dcd785501839569b943e2849cec72070cb9dc319dbd88cff0786d25510ec32b91b9fdcb877435982c098666616b3457b970184595c06521de1b481db7372946188c699b94baa110dd4b30187c868af707ce3e5894c850ff6437b3c5d49a433c87e751f3b0b365b0661b6c798bf2f6121c4f5e74cc734c2cceee7f60a8ee3729afaae70a6c43f1559f4deb723e7d736392dbe525ec55e9bae195ccec43a66249c26d1b6da48e61bdad734b))))))
(br 173
(br 162
(br 112
(br 177
(pk 5 9 0x4eaa99fd2756d7381bc767553ad59088e104fdb59d12f1cfa6c3)
(pk 9 14 0x2689aab5e9d36d0583d133ee14e140aa1cd13444157b9755e87d1ab8e0db99f469c4487348622ba115dbb7ab7631cdb766de89108c474e3c91badae7094e09f697aacec27ed0e9dc8c25e55692addcb910cfb66994bb0a7d374d249f099f2f8a82374f56dcfb58894d55b4c300f19f558a9aeefc45b5854b86775aa832b3ddb3ea916b15675956ed9fa51dd05855d9e5b6ab38bf088c9ba53b0f7c9fe4ba6b43049b2b3e2e6b0dbe7e1dd97495856567d0f4867eed361807e967dafe44a772fc0232bdd8f2f74ba75c21d15ded22126d313489b6be6ed94ba2186435de884ba3ba86e73f1590fe31390d9768d1617906bd21058836f233b9349765dc68b0bc9c86c8cf93a198e1e4c7c44c2d5ba0b877621dd1acbb569d36744fc9fc3aa2f638c6347ddedcaa0bcd178af67179d69d8e55179d70ca89b549226aaeae0de3aa8b8cecfb5a18c2b7ee0788d142993a1cfd8e1299d87c49b0eec215576096ff119fa7432de4c31f0feabb3b27af8aed032b27135f832e95dfeee9565585a6d5865d00f5bbace6d4ee7dac61cf0930eec0f2ff9d85))
(pk 9 15 0x14f995a25cea7aea3c9eefa20d566b1e3325879099a4d09a9a2e5abbead6b2687d9b4fb0ad4b13433aa20d68adf466ef6ba8daf953f1e9d0bb3a89758ab225e2fb4fe3e7e181196dd62268390a5867ba2341982fb566b0ff61f86b5d09a2a11494df9674f433b5b68439a2d606705252db569b5367aea7a9eb7401e455687f2020b1c23e5156732dd8f2aa6a5fec55ba0b86c1762058b82e8dcbf2da4eca4e99dbd4676b0f132c79692c8931126b879fd27c934891f2ce2a995b2a7726136556a7bf40cedfaea864b9f34112ef36750467baa70ad419d322e92c17a73509732ad9153f8836175d2585eab4e892630aec5455f8912b4ab559efd06c6489879f06cf261178ca6133accd4939e63c162f59f0a1785bca6a7975897344bb0ad4f48a8b37718fe20565c1d768c5a1e774cb2e5d90a0ce1b1e65c3ca3acbc88f12f19c67e2a866735474e74402b3f57b1c1cbb03958955abbfa19eebe9ca8a99d6e925c8a975f4bab41d0c1522a43d95056ee92fcbe8af619a2ba86b6b7a233b96ecd4232832a18e5ddd69855ece939e261fd6eebcd5fdb9))
(br 167
(br 106
(pk 8 15 0x4fb635eacd2f74717ecea11a7da9eed78b7b24a75188c95422f253ad85efd526fa9bba7d758ae195c299e6ef08756c9e6994dc618e74d238611c3aa08a321a6db6acb6115be893655c3bbab87e425d61442a5d4fbafaa1b6acaf5db6914a3ed3a3d54f374daeb85362ace39deb4c269b4353219fb526d8a9ce86fb4d9d286fd5a6c375033f62afea1ba956465791434b3d0abc26355df2add156178e0c3bd15ddb0babf41c5b6be6853c3ca196fae98e39beba8c88232e4ed7611235de1185c6bea9330ae90a015474c3ad9ed9ca7b613959eace8cd25cab232daadcb1188addde12e806e25d38dd974e2e5d7d5fd8a6df4652af2ec9dae8af0367b883a2bb150731be70fed64979bbf5667a261ad)
(br 178
(pk 8 14 0x13d02c3a427f2f1e61ab5bdf1bf6d8895076d1869a6e90f6d271c29eba81962dbd15d85db53c29e99dbe40e32e322a1776cbbe921b36502e063c02b6595d21b5b265c65963d7409caab2a1b34f0985751dbdf262dbd8f97899d75c51e478c24e569e923c5dcaad93d618fa7bffb055624ebc37669165baf21b3a2056db197655af718c755bb718c7a3853d951286db2358c3d1719b6eeaddf99b)
(br 186
(pk 8 11 0x37c170fdd1c224a2b65189c444ea6030d0a7a3a20fe1898625b7090c89c716da6854da268643a7c2ddc18df69da69861683b6f4400f84253d861fd5c79c2a9c5a9e8110dd5b253d93ac181aca9ef381a6f8df5bb336d8214dfe88cd340855a13ca1fc32e80fa403085406aa0eb53d86e356c6436d14c1fc3e70d656acb7644e0f69be3d9b6e79a17587a204d9e7a7369c5a5365dc3184e244f0d36dbd117442bd80ee30c3f26c34a15715ab2cdabf9)
(pk 9 13 0x13736d8056d0895c75b83154eb954d12b36864d75bbe32ae861d69cdf3ad5db2ac5babfb7a43124ea869bab5795e752ae6edb0eed0e2df2345d19b2aa0c7572efa1a6ceb54fa7ccd93675abf466f1dd832bbfa69a65a0ff0b9d0b8c53df26baa1c1e38752dcdb4ec2800a119a6bab4c54b6b6bc37fe954ab157ccddb4337cdffa3ebac383dadb87aceef813b27393d8f8620f9c5575ca931ac2dd2e2f5041a524c3710fc394e31e1cb1f561fc33abc9d0a2af84e70700b9c98ea6b27bbe19f0a7a5ae2eb364072153b53fa9b221b97f77441c3710fd138f2618f00fbe921c749577c98c44c490bb8b7d7473d397d3df59bb280aaecbe5e8b77caae3f40bef84ef8e6da655cf346790b8c0906bdfa365eccf29d261719886cf2acf8d9e4f7e5453ec294a7a3677cf67d437583e7a74f))))
(br 117
(br 158
(br 89
(pk 8 16 0x14ce26226539547e900498e36108fd74f4d957147ef832a309a4f98a38942f37fd6978f02016127e03ee38897e403b5c7a3ab8610a26f9d21b156eb537ae1e7c07b083281e0603a8293bc6bc53c2f34b9a9a4580378b8a9cd3ccc35647614be393b03c8e11bb0339a2df7c90b562cd9613c7d75e4bcd0595e979ac20588e155bcd2e9a9381a11d55e4f5e9a064b9acfee7d8c625eadd4d055cb82b57c435af0345f86572ac8e2bc0fab23bac03d7d501e0bf361d15e07d591d3b2a85582b558c965c8a92e0d17c7e10253c6a16282c6bc53c2f7c62075335ba058195e938af043a0d4bb9644d50a02ac297179c2aaabe6f889b760e1d077731bc4070cc57aca9a6ec935578f0d1b9)
(pk 8 13 0x250bba7a5bf2a432576fe18f05df13bd595dc87ab955ba879f01cc44cf214f21a6272a25ee89e7c6725c5f863f482f4719c5f8fab0123d4f3e9b0c67cce4406472e9852f1f569a3cc97cfdd251a541af1e70b3d573153c5c68637ce5b20e65eed595cba8fcf8104a1a8cd23cd3b6173563086832e1f2e44d48f1e52db24aba4d55c309709b2472fc32a99c47d375c8bf90465534433cc7b66ac55be7486c5dd7bdd36184ffe6ad5e9ae59c797c85d636cefca84edeb00cbdd1ca58e472af6378eccae27f564b977e5cb3d513b136ae5c0c531558caa0399ddf59560cb74aa5d034c8cbe7c7947d9560222b754f3f99892d995c1206dccfc06ac84092ec6a03f244349faedee0201ab55971248453e3c097e1d85))
(pk 8 14 0x7d72058369fb6e1942f31357c5cd7b7c53f7cdf67dc4bb550ddc2aa97c58b7bc556bdcdd03f3e9f5c59f4b29e49dfe314d6d883f01c9a42f5fa2dbcbd8fb85561fa586c1196ddb13c48dc73d0ca4aaec882f02b4ed9f53e98ddc0ed93180c4e559fa74f0153185e47c7377c034ca8c474f7d14f2d0553f31c23aedd6df19a683f47565331c3521358ccf7a68f3f0e0c37d1c5335470c7af7d4f8c396f8d67b75a1d59a54c455eb9ee7d66784685ab23855ddd257b91091e1868bb56734ecfc294e11d3d79eb43a7956579e5be87eb5a11d590e9e2dd5852e56e9ebd9cca231cd588c470e9e3856cd58e158bed3d781872d35e108155c39e89f))
(br 112
(pk 8 12 0x12dea776c956123640ebc84230ebf973564922a49af212e8950d12ec5643f95fb0a5591fe785671d73d0110c58cfc622a9ea100a7a5d16eb198432a020b9f2dace9ee7c33915baf9cf99d88ee342a0540d3fa81b1ad8f2e7c86e9f3e44676c92bd38c71780f57be69f85cecba862aa9ee93aa7862c436327da8354a0f0adace5d67db69ebe2a02e098bdda705bc98bcbe7c083686434b3d7289)
(br 152
(pk 9 15 0x395f4755d1e7dfc910cee9f24eca04e523ab738c5ba3586437ca4f3e61cec92f54dab73984e561ab73ce863f2815b22462d2488e83fa9a7c88e448b7963c086b8355b6e76229eb602b53d5d468e53c451233e8c8f2d8196b3ed70611c470ca440c7b9d9fe527be157152498e90fc7ce967c621718b3f3bbe3152c2da9c7883bbf9d962dfab802b6458a9d0a7c29e815b6292f620ce34d4190b6ec45da3a9c47f90b4f96f8cd3d8f2583fab39d9f16894bb7b1983fab532ac5ad933fccde5169f2965373a6ba84d07ab3854f79f7ca614d8d863ed7d8e9ee7e0d1c31184f51c305e2bbe437d7500625c1d6a7bbe8e12d7785a714c6502676e7010056a347024eb6a85e5ccf34cec17027ca30c2d95a047b3cd877c673bab0675a8e6c30dfc237c77989f6be1b9565c1bf751e65970244ba18dd9ba38b4ce979b15e519f2902aa2a97eec328bf9f550315088329933f0f1d567a0b6782f1d5eaa0b02fa529e8329899d56ec54014f5542fbd8ae7e2d9f0d3b154015ab762a879e09f79f6debc5dcf81a744b9)
(pk 9 16 0x61955b0db9881dca832556b8a5956322ae9ec59d0db8b4454f950785c49d13b2a2556d889f2af0785edd45a55826b6570836ea7853d8f0855a677aa9ca89fd229913a41f844d3c2d24d7ae8caae28b56d349b0696062dbe113ee729c1bab882fdf3931ce5b5283acbdb77c4fb4ba273e1c5be923ace54d8c63f1b9ca6277dcab93e63c6e7df8325759efd1cb64be1caf889c0632ddd3c33b72b426af04eeeedd3fcf9b8abb7fdc215ec64b4673b67c07df054df750b5e5be05cd58f76cb1f097c01b7dc99f93f7609b09856ef81470f75a03ab08dbeb48c962667e355dd91fe46c92c0c8ab395e176856ae5c8d6b99a739151b96c78f329d3d8eea13025fcfa105bbe6391b8d59b2abf90b525b45d99f1c5ee219cc65adb76ebf463b9c1fa9b889ac6e77508c63badd58c75a9bdc9e7e7a03f4d4626b888d4f75e70f34f69f4c5f79a3cfa18301f8b51d588c61abdf6d539e89f0b5b24a042edd71e23c05d7be1c2dd92e05691567720133b5d47bac965d91cbea76392e5f02e73e2c23cb5c4091e19c9b198eeef11ccfca7b4073f3d44c3))))))
(br 163
(br 177
(br 102
(pk 8 12 0xc11cfeea78a4071916e67e05f9f8b73f2da059dd15b43c67e022e77e5b7fe6d4c7ba0d9e9463e78c78367e0bdc47da18c4f83f023ee233c1da431a9f0718dccfdb42d7ba5c27e2a297185b18108fd7f4f8160773d3e0b13639f8164771bdd8c0b68fef8178eaf23b0e5229f2fcf13ae5877b9a8d22d87239152d24f85b187fdc088e09cb98e75a3d9d4fefb4198a91f6a7f111d8c2394a3f0e54587c7104477b8c763ff18eb59e1b520e1ca3b0e11fff9eeeb0311c13a97718e5f8f4da74f70ac275b8d85f11c4b875dc47e7131f6334cdc4a3f0363ff06531ce8b51c641e98cb427722e7f9f)
(pk 9 15 0x3567bddb4712bf9fccf3201e3df67c67f483532e3df7583f06f2fffe7e05ffe78649ff7cd5c849c739f4d8b24fad13697d4d8b11dee6a1a2bd1deee38fb093cfefc6d24fa4e4e313e4a9d06d3bfeeedb361136cd864366f4dcfdf447144ca9f9ab9cf97e9b71c7671bfee6f8cfc7db4ffa95f85399489a9fe3549f7daa25c1c9efb49ffee0fc739cef9a9be1b0bbfee0fe7f83033be71a7bdce4726b9e04fbdf7df78f1e98ff065bffe67c1d4f3c1d79f7fa9ef9160f8906471fb8decf01ffdf33dee47e039fa7c229cbfd2733c1bff9b065cb4a6c366df741e7d9cbc18762faee1f9c403d338927d269cf84c3609e7cd427e6d099e0147dbe73fb9ee39d5fa43edf22c429cb757c548b9350e56853f138165bc6af0d0af225f71e3df832bdc594872c166435ee06ee3e6f7b))
(br 181
(br 167
(pk 6 8 0x1c5360b79b3507f546fa6f1c2eca7da7be9b06b559c2c08cde385d945c39e9bda6cdf149a83faa3d91850740c09efa6cf6c6067362f65d9)
(br 127
(pk 8 13 0x970c0cdaa0b0433ccb8e4eb148e6a16e6add12bb05b71c350d89d543d967175411733974462a22a2f72f511f94506a1774d905e76061706389fabc82695fd76698a0910cbd588350bf572da2e8bbe33b030d55e536d3220dddb61b38777cb699ef941b6c367170ceddc0a0696f61b45c6622099ee229135a7be18ecbdd94070b04698365f2f26dac726777d19e3c523319e4cda96eb2759eb738e9c331db45e0670db5d6275b7d50c1b19adc0f45c5e466c6d0bdf338968386f62f452446c53ef11700c13a61703e2b1ca46e7e02a0569d8603a7abd4b173c67990ef75f436ce62b1c2c5c6dcc74af9e0f4cfc7220de2d335739f)
(pk 8 14 0x13f4b07e2740c44385d85f70d9787af0a4d0c5b93fe149f8f52c586b2233b6bf505d0c6c27c0cd82f02e3d0bc2f85671c87b540417f0a05c6c27c089613ecf1ea2cd88a0207ed29b17b280a359318a2f0b26e41b368bfdd9f360141b3c5f0f3f873dc39c8cd83fc712c8acfbd81c915ce471e9803d17d51ed90ccd148f3abdec67ee94d1618055b2c77d452758af703dd11997fb9f34a6c8ad9b28b810076433e9efa6c36f15738e0b99f4d9cb38083385d75ce7c5bcd865df8ad5036f15739e830cac5418582a114978acfe757bd88a94fbb0e0822b532616740ee4cfc1c3e140b8ef36ce433e4f918aef1572f639c8efa28453be1cd98fb28055cf8a69536f9301aee16fa5357994a61702e50f3e3d35)))
(br 189
(br 121
(pk 7 11 0xd34c1fbe59f6f9321037a6fffccf9b1ecde34d307e119b20cdfa66f04764a7e381fa60fe7467c3fa5be0fc99a87d8d94db11f217d29b1b06dbf264559f35d21bdec7c378a64d3637ec97e13351f099ca13a68771ffef86899f4d8de3fcc521351bd1fb199f0b79b379360b4d86cde65170aba5bf9e0fc84cfcd8df690be7cd45d7fef8222f366f8fbf1)
(br 171
(pk 8 12 0x18e7f90c0be7dbfffe27b8144332b3e47b3e2ffe960fc588ef73d90c53be08a585defa212dee0fd499f3de2d5639be867b0b811e23ad2e183f33ef62cde05cdfbe4b4da19cff8c743ff3916c621ff9c8be7c03d3f16c703026864cf3e49c49d1578ff8c14b229bcca0b817723045cde8a8f639d68f55268655739f10a873ca67d541e33fca6b42a9cae24f83ff1f609387da28864f3e0ca1811df13f0e9943463c3924ea49f8dc6b44e2c67dbed6197948ff81350deff18c2e4b43cf99f8fb2981822a68acf84f88aff0fc0a1)
(pk 9 16 0x1c8e44f7c1f85571fa841780b3c60a58b1712cc11780ebc05accf915ec2289f67a19b3fd1f66790803055cf8b3a6f87c99c9a9e22106c5e6c1c8b172a8080c5e0fbe0b0fbd9bc085139fd0a1ffa3c86579ed0fc3a3fd9f3543e5328df67f94ff0fa10314f8b7c0e7d94994139fca7dd060fffc02ed5ea8a024de7ba0fe8f929cf7b8b4b2f0d613fabc9b5e906e6c160be573fe93835c3bc48e2df0355fef9c443b9d9beba06b4f7d3606b4f7d362e135404fb3ee86d0a1be4e30b04f8d1f8e367859bd2a5395e3ec22e30206a47940f7cba729b49ffc26ff2184e0da189d30f8a62e02a0d8133c063effc1a9bdd61bc6b1fa1fc4fe054eb0302c840f8919e833e506eb9d099577d0ffd1f1f6314d54c1aa0e1899cc79f22744d0a3641c3108fffa3f0d10b0af0aff47e8f33cc9c5321ff95e3efc73ec6009f3c39174bff0f77cd37f9ce784c89a863ff0a4abf39e22e3a61a858b8164d070cde67bd5e2aa165304e077fbe0cbe4980ffea109f93aaffbf3e813f9ffd2df1ca65726a9394c720907e8f8606a185c03d4dbe8612f50321d537bd8b77f88954269d39457f8bbe4f631b7db455cf71fcc39bd9)))
(br 185
(br 98
(pk 6 9 0xff6ca187bc5af1c89a19363683bf136ce2f78b6497cef60b65d1d070c22e29ce4409b25a83bf157645eb3e7cbd62bdacb5e6f)
(br 76
(pk 7 9 0x37835a6ff1635f9d217ff3a5274373b64051fc518fc4809104327c7df30cceccec764968506f99d621fba38a4e9d686af77e8c9f1f37bd84b8633e1dfb887cbc5e489ce4c3788a3804279b)
(br 208
(pk 8 13 0x22b3e5572b915ecfd525f94d7a4e24f1196bdf31db2e247fec9282a375d8f9026380b90b496273a04e0501ffcfcbc300ee786742b931c2f7c1ce7efc30d7ceaf027728673aaef93bf1bfb23d8d90b2269c503f204c8ef857839dc150dec7c539711097c557c5445edc90ce422208f6455fee4397bcbc377097e533e937e748abfdca18bcf9a82d7e257fd155fd50458a75ec3173e74c425bfe55e449c269d17f2d606a4b13172e53c9d5d91dce7c39b14c4bd5729909b1c6c3385b89cf191598c0f878645a9cbc3cf8cf0e70722f7c7a612e5c4bff9e60c3cbc9c2c13a9f9f0f7c1b3118e389dcf7b91e1cd83119ceccf41c3d90c8b61e7cf143194b2f59e029131cf9177e21b386857e76861a8c29ea0aee3ef66f)
(pk 9 14 0x1150fd33c2c44857f3629ef87c177efbe0bd2af279f2bd3fb1445c9a816226416e5219fc3db912d8b89af3786bcf33c6fec92b583f364947ffbb1e5e186bcf095ac98d68697362c027d9861b7e7089b7cfc70479c879eb7394d75f7e6f98d9fbe052295ef633c9dd8f84d9ef64958c11257b05364d97b4d92dff38868aaaef9fe43d93290d151f25d9e234c4be76628885c55edc82d8e867222c531c3c4caa6e5ef1f67f8156165cf711b2e7cd406d8c8ae46799f7f4c0d5efc4914bf2efa6c67bb9b29b2d67d8c6d7fcb48b2f0ce2432c60fd94e716c3190c67582639f79decbd9bc1514888239f421ac9aa9fe5bc3045256b6caaa1939b1fe1f074862f4537fb83eb5cde289f18ad6534da10d6447bc521d927f29b640f57e29088c7d8848e03c8e389d91d761143fa4f6720165e1e7c7ca1cdb5b7c59a8d23e22bda188e7f96e47e457df98e4b0c8ae21f81))))
(br 180
(pk 8 14 0x33e05cfd153ec07e4d376571226d6e432577899dc90c3f13b3686b7e24c381621d6726eca33f123d0d10d4215b761dc496e2c1695c16532abb02dee076310ab2f8e7e3ec27e05402bf3c4e1f14df19dc820e7cf9c39a8778625773b2b29b0a524321fe59c599461d76cfa7d930a26141d3e5615c3a3967e24bffc07e9d936b70caf7178dbb90b62bdd298e3ec61c5b147a18736f1f62c5eb0a21d0db8f43533ec38b8fb19cb0a6519cbc721ab6e871750e3ecb0ab74fb036ec5731f66b2f15062f1aed6f3629df7f83f0c5a63e2984fbe62bde6cc50fe743dc5f4f7d364c2d2ddfe0fc59ee97530c771d1f92d95c6c2cae5b8e02ba57d97120a85af967257d9328b1b2973e789328f71f78a18e16ce21d2f04fd9d3ed3b3a2c3e5c5d6dd8bc4a9726f)
(pk 9 15 0x1bd9f421bdff7a57bff0e2bce270ffe7126f4b0ce0750cde0cedb37e26d018787f718a43f4af72259bc5d9957e1c3f00ba238efc856e3a20fc9a6cb7b287190dd252dc0cb85e6662f3787a19f331a83fbfe245b909769fbdcb735093ac2b8c098e9f8d41fdf8b2df87c33dfecb3e4b19fc390bb9bd1ff38c54b05fbe17b144bcfd6b9137ee72bb75b83f3781fa1072873f84cdf37a1b9fde5c7ce94d936d2c4e74d125c32f399013953faf738a6a8e718960fd087fa7f00b6ee65c84d40d8bc7bf18bcf74fe5e1e7c5322f453fb96d7bcb8bdc7be259eecef60f83ece1f9bd48077fd7e3937a190dbed85275d335b871addff3ab4007ff7d37c64fdc1178953e723d1d6015bd17b9378e99a1aefb936df26dbfc4ddb9366fdecfffd2c3709ffce92dc73865a6be7e39dc4cfcb7f9738af7353fc07b91f2bb3a7cb9450af0747c8fb659cdef61751675a6ca1f8b))))))
(br 159
(br 181
(pk 9 14 0x29e4f7d832108b360c5dc8b36fafdd78ef3d21b60f745189e5b66db9b0086c939fd76da0ff6434d99c077e5b33b483cae98db9b6945c3884b3018af1e908f57d3ca281b7361bf6cca15e85b67c9e442b13bd9a28fa636c0ff60f6b17e421b576af4ed8afbae49e0e5169aefec01f90ca196ec063c9a03dfb9865b26a9eaf1a9fb1adb4521268df841be6a5c3557db034b14dc46d1140fca3c861b597e9e86f0dfb0b8437afd3da794f231153d726a4614328c37f56130f7d49fb1e53a07420e3a64f9ed98fd89f342691b1fd86f1ac8ff7be1bdecb31d48db79be30312c1cbbb17bfd877724f0ce653681809d89eb26728b375e5d0fb368ad6044db7f1cdf0b88beb3da58c5f5be04cf265177d9b6b9a1c67f4214c72a6af0f51fa2b68dfa6324f779edb0b739c705b9483a4db5b39be3eb5b6e6fe384e11f4ceea35ec81833e39ec189cd3d3fe3ba83b3dbf95)
(br 189
(pk 9 16 0x629093dfb18a61b64f1190fee5716d3d27a6e4f8b784f581a7a30b143f4b6125b7420649edff5cdb6c5075239aafb604f8f7d6dd0e109314842797492f57ccd82bf5feeda296d06062190f121cc7d984747e5b4642c73d0d0ca027bf4f6190625ffefd0e41aff0835b623e286f8330a18ffc20e852c03a149f27a09864f461b3424f0850e9aefedc5480701a04fdffc79747d093484fd837e6ffb12bb7e43572e7c8ca018f85dd947738bca31d673d3e80dc27b378e2723dd7806efec00bae15d02718b6e4df72eb676d7cddb00c025ff85d42e7bb603f3fbdbfcc7759edf87552b31b2f67504b6ddc42708d2ea319bff1e48c62db8716dcf2a418e9c7136cf2a2a1951be6a5dbf09736d907efc0c05e6edb145f98906ba818ccf8512c2f344d8bb648f75bfc21208ca40becb86407fd0fe295e797d05bc13b113af9b26aacd6d84eb6e796cca87d0c04d34a8d28518b4d78c83fea145007e4975fe92fda50dd423e5c3ebf86b61aa0c19b6477f877cbf1095f8af900768c7ebe4f36c1e0139e58db21959bff6b)
(br 177
(pk 9 13 0xeee4d447570d45fba9df0f88b74d23c3093e87348e1a23bbf19563a8ca93ec4acc0e247c1d0c323cb7f60e95671285dc13e4fbe8a632fb27c78a1a1dda885855e0e84de1467b23ec1f1907f6685dc1e38f890c3a8cf675b61d6da39c6fab70601295b07c8a09e66dd9a10d711cb7ca6ea2bdc6c5be53491cb6b393ccec7c427501fdb3f8bf75f157e398e752cc0c313393c677f40e9384fac71ed8fb4eb5e7de30db0a832f7750ce457fa33d9943de3be9be427bb307433bad1e3ce17babd8b68eafd83e3853279ec7ecca6422dd4d4fbafd0db4403292cd09ec6f9bcf6738e233a9edee0e5ef6dd7eb120dceb2dc7b03b9c72bc8e5b01b16d63add4ce5d487eacc376a1d7362cd8fbf4c610378f7db4279cb6b88e362daff9b464da11c6423e45397b7795)
(pk 9 16 0x86959a378fdef89b562d030c1ba6fd00fccd83e4dab0759ac605c4010fc306f0fc30def6960de47571a9b2268147e1bf0c3df136189ee2a41bcc413df388fa3825dd8df13d95112c672d0dc26f00d8727c028fc7e6f284f07d6385b26f09988636b9aff636caccc6984d4f29a768ff7be2289daf37bd89d7acce754ec46ee7bec9ef6613407de74f2461ba6b16de6e578c7b049f5dbbcf1b0d5c726bbe6d313d5e3be27f758de6c7adb21a04758ce5baae6c62f75e1d1639b7a7beda744ce9fe6c4decbdcd950c566fb340db869d668091b16d9b2bff6e2316f867fa31451f73b4b13407e462796d9fffcd825cdb649bbe122989a6acd15b2df758b7b7ffff6d76c37867598670dfb34042bedb19b7edc49b1d5fe45fa7edb4eaff26a7e479bb61f6b1fb36e27811b2773515f37f6e41b21a4b7b9a6fe5c50f696da5581d1fefd96d5b5811acd43fcb77c074b5237ffc8a1fb437b0503a5f289b3fc097603f63ec55c37d69636b9b2e07d77341ff0d683d58c3566b03f0cab8b43f0f7cab0fb5b6e4d0f9af1c6bd95200b0f1c57b6e4617647ffece71e6f28d957d3ce47d9b6c9ec53dac7509dfe395bf))))
(br 151
(br 168
(pk 7 13 0x4b07e6f83fe70dbf63e93c2f71fed14df0e41ff603a5ffe135ee1c52dbeafb6cf9c97feea88a0b4967c390fc2c57a58364b534ee77bf341f8af0fd9cca0d83f4533f3e4f0c51471bca58b727df4248a077929ec77cab0fc314b29eb6628a3ed3d777dc41e67f7d16789e42ca278d9d3cf1af17459741b9fc5287a784b5d5bebe572cc2d5f3f73fba7)
(pk 9 14 0x20581a9f3e06799cf81a9c5a6816fb4ffb7209a75f39f016d33e0633c885d039f9fa79b0ba44987972d2076f9be86d6bbf3fe8f31b97d43cffecff229f6d8e41958e9736df226b9a23c0f6b37ce473fe175cff9774f36445cb82d03fb0b01ecf014fdefce1c4b70b279b4e7390de7a7ef706cc40cd81817aa5509bee7c5d0d9cbee7c0fec078ba706522cf1540fcf9243909e7eae29a4e2cf9ff0c2d7fd567c7fa3f3ec64ae54fecfd8391301c245cfbe24808666e6ec72a40ffdd380c5cba1c84e73fc4b951849fce842ad2c4f7c7f98ce48b3619fe84c200a1975c838328b4d0143d3fe3945fdcb8e739ce65e18059f7190cba27d8464d0dcad2534bfc7fa94392a1aeb18197fdd51bf2e0c99f75d2847ba90bf565b8b0eb9f4de309616e1039f4d430c469a2686e559f4206ebdb38a4f03e5))
(br 167
(br 177
(pk 8 13 0xe44fb322638c91554309a6d0c6dcb2f956225b84e783da107b436ea55ff0bc2cf02f0807da8d8c7a79eea3c6a99f4ff7a467ff86df40584e5be2af6107aa55a7fb727f984cf16c7673acd83e16e1a920f98e93062bdcb8ff6f72a4321c183f0238f6247cebe2aa4355fd984e7832f2aa18b7084a0e57b0e943fd873885afd27227910fc436390decab63cec6890c0dc7fb755e0dcb2183f19d0ff61186b9e0f8dc45558516ff6352560e7f02f0aace7832f10eac559923b61674f9fde80d01cd73b0ff07a649ce25663fe20f7c4a9ca7666a648b96248448d55f7fc49d0c2cab7d4a82c3487570ad2980ea6abe205a987fb4184e11027111188c1868226a83e7007fc226a1f49ff92ab70d5e3df)
(br 185
(br 123
(pk 8 13 0x871854a3a9564633115a1f56baa6ffc1aff9ff0c115bd2afa115a4abeffe9043a4a20e542356e76753ba828eadad910d2b645a860e95b29dab637f84a5ba5b29d34936856fffca8fdff956e35d8b1a7fdbe93b67e5e4e364e3fa0433e937f64fa7898a19abaf385a31fde93d809d90454f2dd8d6bff7e56980163a600aaedc736df8a827fb39507587c7fc4abef89fe43fb153a2e2e35da989c33e898155de93ea754f7d8d68b0a03ac3f5d66863189ac3268b6188c2b18b5297655c76726e22521a99abd9668a822eb70ac65affdf1f)
(br 183
(pk 8 12 0xe0a1f84b1b6beb89b66cdab299c53272afba4269b534333beb91b66dbe189bc6304efd31a4abbe4c0dfa9becbb2433c40ad91b3b66d0df46c21d3d96fbe9a90c87b249df60dd411090e30cce621b0938dcab68292adf20ce5276cbc9c9fd065db1c411282765f6993c08569fb3716c871075d441d320f7c11ef9c60ecc18c15759d41f7c4e76168e920f7c9d9441b6bd8d9a6faea14e38a7fd8371671f)
(br 193
(pk 8 11 0x37c1f0744c47dbd9bd0c2c865efd26dbfb27fb7c4d36873f1b29886fa947d5a463ee21f98e393dec83fc1f8eac477cd49fdd15dacc43d963ede51ed372a713e936ff9549ebc6fffcb83ed90100aedd78e6821ecd304e95be1f2a609df5ca1a56726a55be18de3be1390da69ff8f149c43a69407da7fb538744b5ec4b8d1f6b0a04e3d10e895af5d93fbd1282561427e471f7b542a8fc436939f138c12fa5d82771e3b190d2927975bfb)
(br 73
(pk 7 12 0x10c2247be21bf60ed9e5049d6ef90dcbb3f263b647f89ed9df22364c6a6b5d49a07fdc318a193a2db5ecc27fb64896e9bbfca6d1888efde9bcbbfa1910a0506c9eea09b693dc438de2c765ec178d9fffb9b365fe131104f73ed3f32708afff8ed2cafaff04e7fbed375df95)
(pk 9 16 0x863e0fbe9e32aea1d6e26393c63beed3eb8ba828cf4d7172af7850db3486f4dbca31c153f7e2506bd86544d631d48c138bc538304ebfe2a7f7ffc13d7b4c751d7c55f2a06881c9b1343d9da2cc7dc630a07cc3fe30a83d6107df59c1eb0d9458510ffe9866cbd1254274a55a54df72a558deabe18963085311943a609c3eda94754da18282986274db46f1e2c466549b257ffc906869a1eecc33b217c48fc6141efe5b79463cfdb654860fe3beb8b383b688730c75df24e30b91d77db48884eb7a06f05bfdce1225d81524e5941db6af95f4a66385d3887e24375a524e27816fbc4b69f5f139f7894a57b096f2aa636350de20be86f7d837567045ca546f06f6775037e1228337c2775ad36936d32a3ab4a6d0c15be08e913d0c599141efd3089855e5bb1d672a1130ace55d613ff83a69454ea21bf60efae5875954372ff8ea8649d9c39072f7e9a4df072f7eff99e986175950eb84884e1865748071961ffdf06fc25f75b2b13b5)))))
(br 181
(br 121
(pk 7 10 0x174b30b2635043d5d193b8e160d8de7a9ae38385dddf1b46cc70b490112635c71042eecd985ce37c1c6c6a249be3635c70b750a7a4f69b95092837bda0ab4c9b1846830d2ffa81784871949df05c2498e9efb4ddd9)
(br 193
(pk 7 11 0x1a85322710dbcb899b9fd8fa04ee4441c31befecb622fa6b4f7c4337740bfbe6a5d0fd8c729b3a83ff1d93889be9f69ef8a660b7d19cd83f06c7ddf3507e2e03f43fd84d0df46bbe43067e2179bd93e8d5d424110bc77dba39d99b388732a22366991b1df5d46c230fb614fc1071c2c16f3f630e657c4d7b3fb1d1699b3567)
(pk 9 13 0xf10dbab6e532dc525bcdd9157b4f6bb7a788259e29a6ecf3aeca941788cf074bb53095dc77d713e9366db20b4d8e306ead626b890c6bbe0d6754fba936861791ef8b09e1c45db5ceb781383f6d5337c4f0b231e5d3a89f2b8e18e0eda756dcd6e737c4f3acafd0ebce9511369bedb689d49e6f8b90cfa0b27be7b7edaf6472397ccd8de2789a6f1c130dd90f6f1d9d963e3b67c5f5d4d927f3ed1a71c3d3485be9cba8ea2f088b2647614e426fa9d9ff1e6cfdbdca9574d23c17075ce11dd882215341f1c4186b9feb88f63eb8b65b5d42653fde91ce20bebe42e6dad9c0b33fec0df8e16ce43363906de2ea5d4e908bceb372a06f2263be79d9c1b75da419488b9c1c9aa6db72ef1c2d18924e94c349e5e099a2b1e0de9be70bf175df26c4e93d084f7504db4538f3927dd93f91fbe4f3b8e4d024921ae7fae32be1)))
(br 193
(br 89
(br 182
(pk 5 9 0x10dbf846f9cfd7fe1951f2e5a50f0e394337978269d7fef83f43e3)
(br 119
(pk 7 11 0x388f6bbb2023c72ab6464dfb2d9d7eef84c225baac8d6ccbc5fb7ddf176e276c26bb232a18ebb22464dc7083246f1df09b8cfe5b1904f09785e1913b7b50c82fdabc7eb8d7b9)
(pk 9 12 0x254eae431af55decc247bf6cff2ebc7f65786fc25ddb2644af61234272ae87509c8c477c1f8ea2286f7c65e9c72adf433fdb455c37b6f8950ff6d639099bc7f7741b7083fda9acbcf14b8139c5bea34fe3211d4d78b37e85e23225d2eb6de9bc6bc39c75e076693b05f4f7188e14fe55c6c3be6171ca9c6fdb88c3b4e37127efd8470efed4c2ea47c69730916b1c5be4b91b9bb560f1f6788cefb955c19726f34b7f4a153a9c96da4e47cd5f7f0ff8ffd25333b9fda9b1ba9c941dfff1bc533af1c337d4ca6e423e387fbd908e5c38d78e4d4716fe14b911c508d6ba0f9f21f354aef90dc78c1cdf3883f1c47262dbbf6c30f4475bbb6c521008df8a98dd78e6fd6dcc38713dbf75e35826e5c413726df7f0db0e2c25e841c5fb3dd7db1edbe61dfb04ebb5bc32e2df26357fb90c5c9ecdf8488fae2da7b30e38fdd209db7ddf26803fb37e7e5bc3561bf8498d48b99703ef638aea989c36f8fa37e175e3c7)))
(br 81
(pk 9 16 0x16f913f9549c957286130a16db7489f5ac05b9bad9959b0474a185b8a9172e22889f6e7ccd767d3fd36fbb4c3aedace289c396943753d8f6727101f68b822c5e8e1f76e1b66dd5b2c9cb6434543e379b7ffa33f0fae3a471e361d76fad6db367cb91ceb646bb7139718f849db749cff937b24c22a93beb931db2f97b093be8bcdd0669f2ff5d09be9cefae52743012a647fe36f3c37d7508849f9d36566c63a577d750b8f99573a4e5e3643219c5c9a417b912bfe71d21e27ba8672db8384c5b5be6ce5271a7fce50c5872a7ca39690da99c6c654d7b3699827f876b534ae93894ce2fb0c41004ffe4a7271c33443c9cffa140b2371f2c309990d28b9f73f63bbf3fb3e4e35b7466da426ba89a754d8c3ef90a515a624ebb73fcb91caeb9c93847e749f24e989c623f2a7b2f7ca31133e845c673ddb13e88bccd9b21f7b6b35)
(br 65
(pk 9 16 0xbc32a4df4062470937172089a86e6c10a43d9431a15e3fbf914f09b51b78885fdca827fb6b6d308b440e64986f080ffb956d72255889fbc8c4d5e2da3cd05ac373621538d7c7883b4fec39076934a981fc4a08d62b877ffc217fdf411a66231b8fec08e1261f58de34c216d3325fe41ff6e41e4e45bdc4e1188b98a93c23c9c8b0ab97f838bb76378bed3fd96cc2b35b16e2ac489aef8356142130c749ab5cddd3e457e2fd1a803a9fd7fcd09da7f188919aef8beff07e37b91f31db439c26344e3c8a6dfc3fefa36393eadb9c8c4422e35b63be6f9a5bec5acd5d46b394d96c8c44f17139caa7f3be12a8444e77f88f8e11b3e9e226e47cfd0e7221664bb5b127b3e3389f127be9b9a1335aebe94c4d75ca6c2eb9ab1c84d1db1d153e6f184cc48ef9a94cff359a7be4acd9a4b78f2bafa0ea6e7f62ea9fece43fd9)
(br 121
(pk 7 11 0x7cecb7dfe9b136c5f2d31510ad3e15c7c63ff3481647cee3dfd93e42ed933a411bb3606f09d97fefe1263ff4975fe27be6cbfd742ef99b1b177489bba4413e35b3643e8c71bc91df350ffbba43f)
(pk 9 14 0xc60e1f81f8c60ffb10c18531cd83309913ed30410b71137bccb8b7be830a18fec6ac7be0350d83a386da947113b34138886f5b0b9f94d1b6ef84abc866fa957d31b5989304145683349d433108ef9a86e6c5c72a9861e1f28887ffb174372a86f96d9b1b4de9b01ff2b6c3045c686f163fb7b1c61623f21aa189a7e13364e219bdce8e990e6f7f6402f661e1c6f00e63c721a6f65f46c3286187d986d67d31df35751f5e3be1906655caea4e31a9b6ba9c4efed9fcab7df66c9b18f7d7cd2c3a56c2a6f9be7576ed2fa07dfe270f884fc8f084f8f7cf138d8a47f2df9ba0cd26c49f94228634bc89a1a1505ac19b6fa3153d3bc603e0fc7563123be6a00fb595532301d4c5e23be7d9b36a36bcbf2ba938d836ba1f8799b10d368c4a9adf204434dfc9ca3a7d294cc1395bc3e6c2ae4216c2a6b86a6df070d6df26ba5d1342a9bee9f101cc39865749417d0417c83b901c8618e403ca697d436b5ebced411f1c30892e22e58be8748c4f27237e98e3c7e502c15bca69ae308af54d2a235e8448e7f71fcb965d43420ec7fbff)))))
(br 121
(pk 8 12 0x3f1b70d53fe55e883df07ea43ec3aefaf443ca72e103692137954d277c0de360e49c2dd42421ff6fa6eed0e9064ab94e3567282ceb2b84bd0da9357ca1211ef8cfc70b955edd6240d83fab08f7c63a4b8c19b2ba714206e983e1f86c6bea0fdb6ac1388db4e3139503e92e3061f6558714aa4862710dbab4a1a60ff086cf1fa9c632319be932ba3f093b2d29b6d388b97ada71750372a71efb646f095490dcd8b96c6f75099a1a3a89b8a6cc1bd836bb3607e69093e7)
(pk 9 14 0xe65d6dc4d69514cba4b9de212a921a6b73ec87d8219573b96e853d375b2d7c284acda99cf8ba9ca24843a1a13f9c7d6d13df6b33d8e3a9adcb561bf8f4c8e0c2784f494c3f42c4c788cdb5609c6d95832ac8c46858908eacdb2a09d6e20f7db4710db637b9d2ae14fac4887f16e1aeda55cf0621ba91a1d9a655b95b2e70fc6db66d3693cebf475e70ab231724869d5ced67cf2803ceefb68d7b32b3424865b04e30a9e6f07832dc6d3c5d45f3486f4a1d0287c5ba7f578c2af55aee876d104cd01d1e1f43ca210160af89e26310cfe12ba2142a0eb096678886ef0a3a85b9430ee94da1c2c48e5213abc421b45c3b843af44e30be526cba050b1886ce8765433c2f7ccf9b16f03a1b4feecc55c37186949fda0e7f97106021c73b072b66430147ecf0a21efa6cda9c3bfb42a11aae691eb6d2a469506acdf8f9f9e233c9e90980f3bbe3ccdcae16bff))))))
(br 177
(pk 7 12 0x1a4679b393d9fe30b3c67ffd99fec36ea84fbe19ee5b4cf3af49791f6a089ff84d0ddc4319fff1b3aa186cea9118f565ba9c845b5984e36cd93f19f6c3f7aa06f488dc837b48e1c3dc8efa1c1e7c78fd22b6a1b887b39179ef567f19bd)
(br 185
(pk 8 11 0x3fdfb228259933e1d5cf89614c3cf896ffdf831ee73fb538d3fbe51685a457eeae7c2702558f6866f31bc7fc938f25a964509cab259c9f231eadcc30fdb1ff914054b37f2cd04dad0c6b219edbe6f0155d92dc9fe9d3ddbfeec70c0fdc8e5eebbd357ca1cb384e2c0221e7cd68e739ac7b91c3cfc182c039177cf66f39e5350e7c1830b5fe31e922927c4f3e048637e0f291a1)
(br 189
(pk 9 13 0x3280eaa2e37c1cbc88aa9fe7c0bf7c1c884e26c3ff3f844573ffb2f2209f83d3115ff479948f2803efa6c882f227fa3d0daff61381032d5df136db6dad06bd007e4c2e47f81157fec63fc8a4b46e61f2cd148fdb933e614b22ab2f14e38495dd247ef85375c80e26b2819789bbd26f9325ec2aeb9ff1ff3f7392c7cbc497fee6699f12c721fff8e47947e95dfdd5f28612f0bb933e4467ffce3df0449cd8eb33fff0dac271634ff80e6226864b8f7380d8ccfe4c0dd325c329fef3e01ec366c733e21e7d1a983422900ea42c8fbe390a5cd31cbde1e7c33e53731f75488962927f9f73c308a96cfbd9ce03f1ca46381e74fae731b10893f7df8333e291cb7db7a63e59f03651657fa3c0b3e478bbf252967fbf7e25d67e2ae4ca3589649f9c4512d0ffdccd14c0fd2e7001873f93cfa1e535)
(br 193
(br 162
(pk 8 12 0xda1b26fa8a3fc1cb5f4ab09cde51ee356b63e7e1849cefcaba03a580f0c3f2cc197e7947393da2ed3ff923ffe51ce4dad270ce4c359d2585e5dbb091ffcf8117cb1f94279f22ad7fe1e7c479ba97fbd22ecca19ff18795dce75b05eb3ffc2c75bf12dd15012dffcfc013286732d244d73e03861e0f66b774b6b317de8c7015329100a994058f37942f0cb4e1b2d6932b1d66072cf091cffedc86f010bc0b9966b9c4b2d899f28ff7744eff96e3586d60666d62b9f101065017de89a9b4009ad3ceadc3dcbf4ffe7c2eccb6c5e744657c8c29b8f3fd9919b)
(br 152
(pk 8 13 0x6fa2a5c865c506dcce7752e58bfb02edb82f9f021c8e56171c39071c9ddfeb0a651eeb0b660864f3fee14bc9dcc7da399f2994de4022df727be194c400fc8df66793bccd8a4f2718d1f612bb6ed3fbb3a65d3b968b3ba772da66732b9227394c2de9b937ce71c0201f7cf66f67c4c2e1e520ae73ede6461fe6436e8aee1f76ee4ca7443125ef9ecdecf8b761ec76112bb1cde61ec7fd987b1e2a0a80abccc3eedc8ccae63ec89a439450bbd92c1e52dfe1737832e89491237200ff96b1ef8f97293cde5)
(pk 8 13 0x2972f733e0ca0e17df05e6c888703fe258e177f6f707e653deca479409bf6f7ba4b9b0ba4c884fc44b1309b3cbd8ae50f3e7edeecf0b8ba4c27ef98c283a5d9ef84e04cb59ee73e2ee7ef8224c17431b9b063cfdd1d15a4ae41def565d3192ba2ba7fc8a4b6622ae463ba31ff928391fd8df43f707e5aba5d8fb02b1523ed28cfb7eedd8c4a47da4fb1eed5fef9467bdf3edf0899f3fdacbbbe12731ff92aefce7cd8e5367fb4b5a1826a6e50df73e31aeeffec27027c9765bb963818d692c154373fb1fb3393fa1a2994ff631e3fe30f8a5a1c7d8744caf603b1d41df17379fb1c65bf931b5cda18172dfa49c23839142e2585e6c53e630828abc7fe1d9ef84f347ed8d9f2183f37a1)))
(pk 8 11 0x6fbf61154c304e18e47f68633e729686df69790bdc80f0ff6871631d854a10a58e179f1c88b9f3309d43f77b0f644e71cc71611493bf34ca6a3f79f349c8dabb8f364463a194e3a1dd739fb6b4531eca358ca1d37d8a86a861bc2f09f4530ff71e4335dd10c4cdefa16113517cfa1c089d086e86c67364fdc847e67fdc067e5b90f38196ecbcdb85910bc2ef44d03dee7ed9c43fd82fee218b9a8b362df3ed787))))))))))))
(br 121
(br 173
(br 117
(br 101
(pk 9 13 0x9277e32ab940d418bba4f77f27ce8b3b2ef7eeded364556abc61135aed5738eadd128473b11d77c67a8221a2da6ef281f90f62606bcc0f3da11ac194df20aca5dc1d866a6973b0624a5a24c76d75e0c74c3507d70451a9efdd0c6cca431925ac274e686f839577b1dd5f1dfdb2bce346211ed8aaf47e0201c9b30b48abd8a57e760cc121eab49ef8926213f9d7e30d08eccd7423db8e6c1804420ab087b2d01c2af3e78c8824e1a6616957b8c893033e330968d78478c1c53d75bda588035ee3210c4935ef529e3bbd6afc6f63bbf950d44a490231423a5adcac2729f2451db30657be2aecb40acdf13c4363c5ac7618cee0cc4f48d61fda24d07eb78e5d3e2c6bc0f6f90eb18aac768969dc5a16d783adec4369b3cc11b17bc44662de105f6f4d883378a9bce9bb87)
(br 104
(pk 9 14 0x14bad14aac8c472eee2117d66eebb227c96c9f01cf1548cb81121f90238d595566ccc0a97c26606fe8ee91e11230b00b6bf20664527c6b5342c75694c3dc7d5842db85ca8215b9982cf2f77f77c2168b5dd76fe8f18d1e066db88efe8fbae35f7e05899e48abc8e11c45850a0296c6ae8be18d9a3a5cc3de1a8b44f7cf2463c08168c09b26fd1acebc16af1542c8efd6e1bf863054bfc204eec8b165c8c0229d9d3c0359a14ec4685a302ddf086ca88464a151ebb610b70a5d7644164327de40ccb6eb8d5f282acbace98ef6279ba2af7d78b355819dd2ee9d572bc9abb94d7458558f75e43117f8abcdd4681199b274b999a5d3588a6c6355e066a7f279bb8a3942211e533e9dd7935050d6f208567766ef7746b109bca22aee8505477bce50ff1b4c2308c43fd9bccaa537dbb9655c5ef6259bcc198854f4c441533c4efcefe77a9c19d588ddbcdd63395549ad6f53e4ba727067f36895e3bcab95f2b78f911ef4df162a6268a9a7ab793045f2d66788d30c6d6a7e222af1a784a619888aa33299a988b1dd795b87)
(pk 9 14 0xa7a3cec6777e3b18817f28f8c11b35fc55afe3b49f31e3631f34cf7a75783b95066a6bf81daeefe72a141503b9517abf8ec9b53d8b58bb634c93e42fcf1849042a4f180e54ce71c7df8d6e5635ec7922db13184de2a617fa0d5e543ccd130eab9ca797b42bc5758f24366207138f4a9e4c6edd103df82c8e55c7f282cab81efefe2ec0ef263e20363c039193316318cf993e53712fc6b5364e464d2f1836a6078d0c58c7ab1135beeefad02ae86eb26d85dc7a60da1325ee560c7c98f185bc74ca61d48708eb5f2a362d16bd919d4e3a7921dcc61153d0884236c31e662d55037f460e0c57c45c65fdc68d8c025ff1c32afe8c1698a6c6eb76fc231b11f242277da2535a23110b63ba5f858b46d5e2ef8c8d855f9218eaa7cb240dfacd8c2361bf5b76fe0093310c62d9ab3f7c9053d8b1af88806cd2f7411af1b95e5d7)))
(br 152
(br 82
(pk 9 15 0x7469c5dd74261fca8c0bb646147df1f6f7584875d37d125c8d870f2269c50da0cf65ac59d3c8f977c3b14ec34f23116b718c22d6d3c8c47977cc96f8ec72efabc1733a40c781d90f4444ba24be75cc2bbbe8c4ff7d77076c5d88f7e0c830b1b7a233e9ec5a60dc148ec288e57e28580a1731e9c881448462204a7766157bc42be2a046f4b7f973e08fc4f9119172e13d455cf9119f229bcb5e19ebba633e7db53daa64af11846cc585456a8f2bb27734e5aff16bd25d9e46b1afc4153682e9384c55d9938db76c75bd3b766c18b4f411163a68b82217cfd5167a51564823e8392d206bdac77870af2223dba407f3f112b2553d45c873e3b0256c8cd1a9e1df053c3b688d521d203644179fe7c7655df321123993aecaa4647198e8a363858891c87d403afd1ef9542284f52996f3d41f3b028d9a6220402aaf61e881cb7dfa3d7bacb)
(br 114
(pk 8 13 0x11fa2890dbd11b6d4f5842e6d46ed48a24e3291b2a592d64f4a76df810472936e61020085d1d8a33e88e8c78140a8d2db156dc8a273e15f34476411d925df1d123c8d789bd1114f4cedb6364976823b44a744c98ae7eab38db3459b96372246bd4676cd1dc97a0d7e1bf7aa6f6d38a7c24d9b80e331a47a2308c99f6b3f545c02864dfd78ccaa449d468ccdda23c0a6f9f750dd34d90bbcb245041d3389b5724e48ce8ae9af6bc38a41a33e82acb3e55cce8d6119da11f68acb3e11da2f8e238cf5e53e7dbeea2244534df6d2bc8a6d5dec9eb7c3aa7a64ce770ea3619173bc573e4d2530a68cdb23833454948edaa05c0299d930bbab2277d5841b239f42cb)
(br 110
(pk 8 12 0x2385d61e8dfa33a2c3d3f119d161e8556e8468e17b214497515186eb8d2446074bee305e52253061def74518ababc1c8dd1d123be468c3d17981e460ed8f5e50b8178372ed00bde7194cbb57bb834606d762a0d85d76ae4569c53ba691b05239f1a4894e464da7f894f0abc8a883a7877c53d0b6999a6a38d1ea4222a05cfa60eda20fd4aae89d79d8eb053a29b020cb4c0543404656107e8aadfa300fd15519e07d3a100edbad863ab89ff9c540a744080d056ffe5191bacb)
(br 98
(pk 9 15 0xabb6235709a236d9f7ad5ebc8523cb78c61198756fbbaf2750a921876fc448674f6bd2ec2f9bf225588ed5e7c9edb12e0a2fb0c55b701520984925f03ed91565918311557e7f14c9565598ee89a35e32f92aeeb5830f19a3b5787290cf564d1b189ba8efc2ffa34e064cfd1c3997342fdd187a335e1dcb57ea46ae98736ec3ccb23ccb8d19a208d554f56c1ba8daf18767d1f5ec3c6cb4cd5ef3eccf984bf57d1187e1ccbaa6488223618c66428cf8cd99913ad35eb90e9dc6ebc53aac1bf523f442feac8fca2357833ab23b5bac6584756c6cfbe48dd13794cb0c6cfe66977c918d11ecf9123996bb55b0e6417496c6b3aa3aecbfba0caee7df3840723dea633d995d49124ea5acfa3cbb3b82323f9f6a09938cc29d56ad197c8b1b3f744923ee8ba331ecf9123d76bf8ee146c577c490d849f91270e744891c4724a1708d2472246325f28ead6d8a7c98c332de067f223744f99fcd1d29d1180a097a98cce8ab2711aafe6ef0e5b17fd155a32ab49123b2ee956470ab4d05c38bbc3999b2d9d188ed25bd3a2e758d9b)
(pk 8 12 0x690da6eaccb06725a4cf719c7571e693ab2c1c1b5d00ba79555c7be9bf927a0cb1f84c3cb562eaa9cbdf4ddb18eabbe9b19f4f03f4b2c88f9d29b1971e282e18c2315ba00548c540f74234ea88d1177346e0a8af899e7588dd6b0b32211bb3f5daaf974e1c3de4a6da49b53658e5f553cf9be49235be34fa83fab8f32c1c2bf3e0a9bc50afe505819dfbd6aeea9e91d6e8a68922e1d69af6eeb37879d)))))
(br 112
(br 162
(pk 9 16 0x19385240bfa814468bd0674698a99f1ea22e5ba216f7ba2e045122ed64c173a86c750bdd35bc9b22535be4117953f774895620b7dddd795041d9ad84b4cdea555fd6fba4c5ed12ab9cbf02a76e88caf1d775aeec35be51a49713845593e94edd0543585d1af124b89cce0bb19bedf4b14edde8831c967df26b07449313c9d7251b2a6b67f3b1d67a0f7d2c9d89a5e46b3a9e676e8114fba9e29d1adf2c74b64312549a7541af78a345ca0909e5f20b7e9a7d8dd72d8c493b803746669a0b1b6883619b4b6e539777f4d132eead6f11a9d9a449ce9b7f2bd769722a8d4f70911dc9a9eda2115d866d2dba3044b276918efee8b466a7a193da244b1c6d56705bc66f5ba4d12144bb3a76345beed049755c3308a24f22363aad6f1b171d155c2cd61414c6054632ae2b27eeee879ab7bb1d6f9c4ea68aaf744abaabf384902ce99c3b2df5f412dbdc2de9dab99ebc4573e0cd6fba4dac46988299cab176ec8bc879aa36ebb442cf1e6696b3a22f3f05f3c0207b3d0ac28067dfbb4a336805349a8e82e96b9f84ef441e7446f4f43ce2745c7cb1254e99f77488ebd67fb634d24fc9862176b1d8c4956fe429b3a2aa34eedafc5)
(br 155
(pk 9 13 0xdac6befe9472c2c23aaed03edd11136fae045fc475c3e40aa91db7f74667a4365b23a6ed08b3c4fcadcb30a6e66118a96efebc11b467a9bb6a976474d193b4ddbf4dccc366d36e49ee86efd4f4f5cb46ce5799c7469cdb5618d19af5e0548dd752bc237e5f97e5743a309548dd01146c6e8220ddfdb72276d7b960449b6d7b08c2e25781d22c4cf611b11d9ee8954af79f448844abeba9fbb550b11d542e837f47751a045c64e3c74917b11af933ce9e6c22e7c898ac2606e8174e8edf234ca9c5f2c49d0c9d1bcd8be44eefa86e2bc7626f931e8cd0e29d0da50c2af023b30aa91bcc04f371622e1d136e17864f82bc209988b88ee8eb999aa85e9028eedfc0049b5df374c7a20eef98d157b119eafa70ac0dccc6ddae051ddd215b332bc08ec8a1)
(br 153
(pk 6 8 0x4d2bcbb9bc64218d7ed369b4045c763d4ce3d81b72c08bf9acc8816f72ebf688537330958925ec058add249285c5d2486c5f240a3)
(pk 9 13 0x12a92015ac8e42177689e39b42ed6439f226293af6c7045ec0eb1e9c116d7bc224895ad5453f191a2c72271e48b8117d7602e305d3ac9af2a89d80b1c5c02d774580571c11bbe6af61437f2573b8776dc28512b6f386dd899c6dc763bd1aac11fb0ef7dddd0e335bfc606d9db26dab29eb6ab23a721e736a4f9be2dc65d6fb6b6b7c36e5a2761e6dc75de668fd189217159776b6f7f5bc0517d762ed856bdc62e22622774ea34ba3750811934f05d8bd885089889dd2b15e3b0a0b6f5ebadfe883b0d90a61193d7dd23b654daab10b6e349b5b377846dc2696b009a70a1ba6cf19136b648506db4dbb3ce64b678c2b35c4293c821cb692267db751fc89e8ec174f588d66ca127aea4f5199f9c7b0bec557338bb6462d96f81e32557f5d93d025ff6b7df294f267316de71ecd713338b9bef9d927a078e688be46490ecc5a5b57c2275b975e0146380cd755f1adc4e0a82e1d5275f8d0a4e88c22460327c462323b5b2c9cf55531d56fe57919108ed18b248df2539d1bf88c8c540eb8aabee72db113ec88c5f218afb9d57331881474fdd63bf))))
(br 162
(br 77
(br 114
(pk 7 10 0x66637628da83a0654a099edbab24686f681b46e664eed0c7998dc950225e83b45f1c64a773e9a2aec9f6ba8d399b15151b9e28fc0c2809b59f370759d88fd9ebc274d3e2ce8fc6fced60db4966c72ccb34dc734a740a83f33630170dc6a7b2a57b5836d9cf813a21bd799f39d1bd1078739ba348fc1e9e91d95a7e2a1)
(br 124
(pk 7 11 0x42918ee4fc9e836f9078dca6f902879c454b48ab3b5d7e785aaca7558ccc50711214f9bb21794840e67d39d1f6e42993a68b1969f6e4553f2d1bcd13ede9e2b1bba4172301315f202536090a47493462e924e5a8c667a4a7c5cb50b18d)
(br 104
(br 170
(pk 6 11 0x2329ef74ece729a68364d63d10791a12cce89acdf3c33e99677fbacce9dd107cd59a7a3216d3237add8d118bd6344606eb0acce9ccce6b5f3cfc2135cd113b379426774eedaf)
(pk 9 14 0x15ee73586e9ee3975f33a137967e3d51dab13db34d238f2e55888eb5fc45ebcac7abba3aa9990332de1a2abafbb0198bcb99cba5df929c6b271305c57f7a5cbfbe470eb1a5e6b39de971bdd5b43a193d43309bb8d9de9757802b2f5602aefaf758ba23567788d79bad0ebb32cc26b375dd94e53b318be5d73a3e51b664f5ceeba7d8dcb08c8588f9622730a235753b662bcce2e8d9a3ad56b323e7e50d6e59d1ac98b0c9d9c22a65fd93dd790f933bcd594caf55b59882c89b81771399cf119a60f3344f1f9636b9ab43946245eb7455f284c8b5d78374d57acf947c9116887db1134619391dd7c847c5aeecb3739664ef446b9a0f29cdd091a78a746378ac2ac6e8b0af88c6ce78dd6b1e24f3f8f20935d12245dbf2bd1d6b6385eaca70859fabd8f6644224ed560d9341d06ee99c3ed1edccc6cf39ac01543ce16b5d7b136aaf3a29bce3605fa21562e9ecbe393d14d3db3a7d09912a9f3698ab23a9191d1ba19ec69b5ca6d4eeb24825bc5df6e317c93a1662fb74ec8c44ab23399f6f9232eb4796d4e94d1508bcb1046ed5ecf023772e8c6bab198a6f3f6ec9ee81))
(pk 6 7 0x2de516f6baba98ced14d68d7e2e7a73a531b15eeb55a699bb0cceed751d1027bb1d562999222dea6c7a0ed8d))))
(pk 8 14 0xc518f24af7c877478dbe79cf92fd8ed95bee8ced18c63af27e6cf3aefe463628c6c564e8af89f25ac753369b3f22d12bd766987d8a6867a6405f17e4ee0b99cee4b9de3f68d84534648578b3b194f58dcb2d1118b8a7b2673953b63186688cadccc17364b42ff257b9dac176cd30227a9b3f26d3c53365ae7e0d8dd0f389ed33267601de56bafc563a4e7579123169f899d85a45eb154f4c8673bbc5b48b646f3e117babdb29e833c55eaf155cf82e7724e250b99d9fd278927d963ccc0bb25b32a089122e439f0c6cf83ae76b021e2af6b3ba57489a8ff671476099e56877ba33b4ba0b9756ce89d3c81c9750358178e4b145cc931b176447e119da3b49))
(br 167
(br 87
(br 93
(pk 7 10 0x39df688c442d32a6e2ead9044075aea2febe03a4f97fdb57ca03b64ee904c600e277f5bd68b7a3f6a3df3948cab97c01d188d5fa28413bb148594f5f578394f11e39529b688f091abc89d655d2fd10771db199af8c399a31d117728abf453a84487f64b184c8587fca3037fd7)
(br 174
(pk 7 12 0x1c6d94d4f9519eafc26660253c376c7bf94e741d9ae5dc196b8838b1d5ceba8f62601d7009eb562ac2eed8f7f9ddf12a55c2ca7e75c296b1d8260402c2b556461ac7012fa9e75b1ef85395d712b105fcbdec8b652be558594bacab0b230d53c26ddaae4fa9e6376e1e6ac7cbda9caafe85c9)
(pk 9 14 0x9a3299cd732703af83f188be67dac9bb369ec36d5a3f17fe8993576c842d7c7b9e8ecdf3dbe45af95bd703b7cec8846c1de488d5652c3d5fb7cfb298d924e06ed6d5eabda24ef71e6c810b5b55bdb5fe4dadf46cf55bc9d5e648bbf994d70edb5bee384648132548ea03b8a8ba775c5b1d91e4bd83b36576448c4ea4ec9325f22e7c94b2764082e6485d4c821c43b752b14f9d648bfcebb8ead7170b6f955915332ecbde1cec11af7273b0bfa55ef2405d725405d57cda088b9272136d5c78da3b10b972a648027bc70b23d7bfe136b241b64992063c64b6992f63b9522a0edb7241da775eff5e851ac9aab57bd8638aa7a1b1d8171de48afda6d1af2477b208893f416353e772d2ae16a7ecbd87bcf4b9b25a23eae3d968b53eaf0847cafb4a6a7ecafb5ef8055ea7c1b1c4f75ebe5a57cf449d1e5a110ee570ba99)))
(pk 9 15 0x310de95d053c44c91b9f7c19076763bd92bc4f6bc88235e46874823a4adcb05bd1dd017488cbb2ea3bf8b9b2310de95d2b047aed237e7e47b2be69076322edf047cf5719399d97139a59d8f330ba0fbe171154afbe311709f77f1146ab760388a4e67aedc62edc7f25db2d1a5c5c9a2649979d96c87e641bbae3e50b9423c22167991aebc5caf6799db09133c448c47bea6cb2be7a9749a43b26908c2e3d7226971b7e4f84af5dfb447391e765f63f91ceafcec7450e135eeb2c5523b67cf1e4ec81001c3f2af044e54784e535d7b129e00cb95e02c29ec9f22358b33a405cd217a7db3853d6238ea9195e165b022a98733bf8ab7f028d6fbbae4a8449f8baa020b7bc9efe1e4f7f6580f1e028c5e82c441ea97f6b3226aa80dd976c7223098796569e5b5fd1f186d513a9e8eeefad11d6b8d6bbbf6c4d5dafe5176d63386f1e0c5d91fbef2713f8353a6f399c477e42ed8fbf7f3be3ab7dd23a2df75a4ce1baf467ca3cbfe1e2aed61baf31d2e57a5d8e2e55df6ca3a64df08d863bf3748ed))
(pk 6 10 0x5b3141c1fb112a891d80ee688d5a98e21dca8e36dd42aedbdd08e103c61ba891b701cf60fd123d3c443b955b08eafc29a0b913e77fd7))))))
(br 153
(br 155
(br 162
(pk 8 12 0x1b5d14e80ed0d8369d1cf3769314c84987e8a7567c00b1a122a11022e7f94e2eee7f86ca73514e2e39d45093cf80a1b03336d8b3c7226bb4763a2ff4f73d344ebe73e7904cf36c445cd4797c8790ed3b4117021939ce3b5d910bb35a702e0ad93a89cdb7b66caac718f5663cd2adcb0d44d56026389edf79e879052ecd90bfc9e49867d741733904788083f0536479024d8c15e0a4e6ed1542e4604365773ea987937a21e8b91d99a911373300a360fc4c639301ecf0fe9811051bba050e9)
(pk 9 14 0x35c61ccca2eb1f24d74e523d71143b17037f009ee8fd12010c772ca2eb0af460ea606fe6dbd9e8506689812d1319866ec833b202ff219a64d744d056c8d81d231831fc816ce90fc23cd0a37fba0148d1854ba8d313e407ba85638fb1345cddb2075d08cf93184986f6856512686f6b38af02dd308a2db369c67a6828c2e2276be834f8cf8a8141b6764cee811729dec020e22f7f00b646dff841d84717022fe225b812fe792ddfea2567bcf2febaff06d75fe315190422f65d028bb7f028b9b2175a3ea075c0503b17a714e022e78ba8047dfe6e01288f937fa74176c8ec027563d100b651e6a10045c44ba2c5d6c8d8c57f11d7421fe2284acf79e899b19cf6a637d4dffee5d0fb0141d0764eadd4e9f3c2963d33d96e00b33c7017af03d1a722692e89ec8053c8ec47c222043fcc8073bd90440ddf30226749148dd74e82ed91d804ea6e13479a0bbae27d12748a1fd3c11a07a3ae8c9b6914f03c157911bcc0fd722012347cc8a83c9dc24e8de68ee9c22011da74d7479ea135))
(br 113
(pk 8 13 0x4e8d9c24c362cd3a36f111a74ce5fc4733298d6f13a76cc788d804111b1edfc2151efe527a40db6e1c0645c822b5f05dae1b021775d0f9976e460adee51261758f942fae2c26f10ef0f677f00ec0e668405f5c08b44ff8037f004564f3dae03d268c2e05ee86daf7fb30456e8b87c0392da4dae13c3db9b2acb60ba981a71ad4cf175ef18e07a0a058f62a469c53adc1db68cd4ca64c342dd4fbd3d33c44136d8f6b3dc469af994690cd1e263b6b8b8640ff124c32c76ced6b0655fb5ec884cb7145ae1913ff3642d6e3b0674b5cd70b1d914205125d0f7d92ff8b0ae931afe28d05e535)
(pk 9 15 0x145aebf7f08ca7afd70d8b0a42a78cff366c6a037d29b0ec883a06f69744d67a774a6fc4ccdb46c14a7ba26326d449af7da4c4d1d822991d9135a7c3871a8b0a1037a43b5d87463682276c849fc84b77646a7f26ed80e87a2f7a7c26ba33633cdc8d9826445d3e1c0b450a8a324f499e3b3e54f936d1d70324f48764d53e1171876f9b475c29fd70d8f4059a92841b06d9dbe41442b3ba7d1e3253e3e4f48c22c77871749b3cc9d728235c4e55419aba2c4fe3273bc24c1302dd31d70dd9cddfc690ed767e221fe9bbf888bd70d9415302c0e3b8f7c9aec71a63daef9c20edf2b7226a8902076d752b6e50673602e49c2274d4d709944d7e78dcf346ba48ffd7164fe61191d9f24c325bae9a42093fabd4c7822f126574b70d6175f25c3f244d51239c326a9b175874b6a6dcff208a1f19264d35d29b9fc88699fe6a100ec5d4cd47a134df387b987593416d1d9f33736de1c097a098f805bb55f79aa6c14e9ddc2e0a263e669341413351f21f2613637f8d67f23a432c9738ec9a233787b3d9)))
(br 169
(br 155
(pk 9 13 0x388b8af228fc2afe52bc8c8fe57700a9d120fd5d2ba6d2a8ec050aec446af67957535a6776074e8e546af33c0b6adf775c36a50050eb457478aa03859e24e776d2d47777cb361678448c51d74223210b598cfa8b691cf4d735dbe8cc2d71611eba1ba8fc61b6225535dbfca6716532335d9fab3d758aa44802a0f54951730f28b0f9448377749548908d8d86eeb9b5611da18fb00aa68a1f28521f5db4570303fe5d0076bc14e506ebeeed0baa75126da79df09acf43bc77c53ef8af0553da443e42c5d4c840a9d12229fff2232385acd5e11d348d0eaf022b846af0746d0758826d7ed0751417975c0077d92959f15c0c91cfd3bd9bc10f545c3e06cc45cf93cffca8ee03a010b4483ded1076680ca8bb3f4e02f9e57a10759f0022e0eb3e4422164f4da17074071c2bf5c0a144828279f0136ca8bfa711cb7f95d9f21f6cfd70244cf0b4a88b682c451817ee111b67d56730847f1502d799ec2aa6f35d9e55c37e23b3c7b933df3e54f744826d279cf2aeb86c881170aa4493c227f2208811c4d2473346af2d101c3ae145182bd2473d0dd9b)
(br 167
(br 93
(pk 8 13 0x2ef9498fad03e48b76c740206c0e634661e5da729842d185bc98c44ff7556ef8ce2de08935073c5bc6c5c5a2ee3b8ded9b0f3364d8100aab0ad0ef151b5ddf29d0513a0e15a4149ceffe3601728c7014555489db8afc5231e48ff87e017d4225a20354034f8aa5f7916c6598b7ad0ac30a8b7eb2650291e017e5193377fde91181c44232655d245ce72ab9d8918bee73acbfc69fd5aa5f2498bfeab9d368d1f8bee705ccca75447156483bedff6051085e6c9988c0bfca2a45240b18ab27cc4e71c646a8e20291479991d38d129522a23f9220641088c65bc0e8cb646222e04d6f4623cbb4aa02089cb5e460402fdd56314d6e04f951810999dcc6d66afc82c89231844d1f288dfb05885193aab7add7)
(br 117
(pk 8 11 0xe36b553edce3621dbb895aa003af1d8b2312d9b5e4872a5413956fd5ff394cf1ec6c2dfaa9515e07ca0c5eca3867b83cac7555f8a2b109184685274c07728dcfe3bc7bcef082bff4284754edfe5df487f92f292a53df0080c0303ef9c603cbff558c13fd50772fc8ab4d44f6efae08e9f2954afe51b11955b5951889b5e488510a63aa014d5561950a2ee1331c29f85abd18cc4cb7bff0a1431d508c9bba1f94625bc226384af05a3058448c2ddf0a1472919343b5e900be361e523da87b23222ae6888d0fcaee504770be3023779f9343b59aca7eef127d2bbc49f26168cda81e327eef3bc078cedce318d1a1eaefad)
(br 181
(pk 7 10 0x4ddc4f086c2babc642602bbf3ed19c6d26eed63686cb700a27b48bb84792639df6b58d608ebbda252416f2aee13418e8a7f2683220923bc90ef6880e94dcfdac1dc76d236510111c21663b4e7930f927a43f0442dc4fae8917)
(br 189
(pk 8 12 0x31a275c37d27448d8f924e10ff2c7a444a54aa189028963d7ff14df3fe0848e9be49b1954929b7b1f18b5cf638d9faed289093ae7b4d9aed3b59534889490d7aac49336e20649e909fd0ac526cf9b41b58b9ca4489bb5ace3210289552aedff7a8497b1f1fe04039ac894901c4dae4fe0fff6cae2b8df07fca21395b49f38da920b936b042da4f083bcf44c783601d706c0bd74fc0573c5db4a6f94fc18b1ebd3edbfe0bb2463275ef5db52512e705)
(pk 8 13 0x771357ed62968c4912e701646e5dfff22568df2bf4a8968e546afda4f087bb33feacda7be783185cf3f23ac2d3ca1f8cf07e497b08b7dcee326afe51ca03abfe49d703f4180639dee0f6845ca6f9331b49c74af4926c0f5ddc64b6d53b92a38d99d5e5d71ac92f62a83855533db3fb945ba48e3aa4f7d68e753c72d15e1785cfca20cb77c3b6b3dc79ae35d9e1b9572bb841ed107b7334a6671de70575807c929f6c66b8be760c4a4e92359122e35835e393d24484eb13b5d75b8437eaa4f84488ed75d6cf4017c3b52613266496246d047beb42e4f0b593d44c78890533c1f84c37b42224f28daa5476a89ea524a275c03b1caa44c9fdf2a9adbef62aa7bb527a89d75a2b81)))))
(br 113
(pk 9 14 0x2ce7e02c56da646012f99ed61707d74012622a070ef81303f1810c6f503775f94593acf06d84983633361021be5d718408ed0865098106d546b02061ee2d1f82d3da709dff030baf805dd4211517745c98144cd847ce2f9541c0742b827f4f931f5fa60f86da592ce0618fee7185b167edbce8fee80c07d0819ed7c15d742d6386d748b1699ec0a247b1aedb4cf76c7bc5833b707aacccc1ed0269d6d44dd18aeeb31b9b00fee11bd4e563ccc0ae63770b4aea236a63ff1ea0f7409300f776ef8aaa6f502b81e5ff057770deb9bc2838b9e05e136808462edb744fdb408ffb9302e424df29d04fdd3af9c51b174b4373a49f0146f681b428ca9c02b300488d82867231e4f49fec90b804022c73bc5fed601aa17f72607c983207ff3c5788b9d7b20b682757146c7787)
(br 119
(pk 8 14 0x72862fc927fc7cffa250814513fe1bd76f9dba6c07457fc2fa43b05c9336716f8df5a1702df3aedf4910a8230b5d0fcffa240d3e578c8979c0301007dd7d1208c1dff2d39ce7512d47e0d96b2417448159ed40583ae759e1cff269a79f0fca4fd3d02d1faf80fdae845af60513f2229ae074050b481744cdb897a27e069ea2434f3e1f9428b39edcaeb77050e50ca3f5992a05147cf280a5431677ca2202119527a70e0b5b013b7349876296f28e5d262888eddc0c86ccef927a43b95ff6fc783e75c1ea8d763e50222689d735c0087ecfd20124eba27fd080b8b016045ea9ae16c542899b1bec916466711f97d8a84edc06c5c120d9828d83fe5450221f9208dff8c44422e50fc02f91b05d2058aa65c56709912cf11179bc3dd)
(pk 9 14 0x5f2e9bd365d2f52a57914269b9fde2bad74f870ba4c37361b75d0fc6f09cd91536d33f1579b69952d13fffbe5743f1efb5014bff20889cdddd716890c3f2afd2229275c693143f451880bf3ae30a2ae8c3775d250849d70f9d745055d37f29b57436133e674c43f11222198f3587d0a32cee9f2e80e81fdde519075743d951745a241413326b08519a7d17ff4813310527fa7e5429f9a4d9ed61eecf11104986eecd86592c23bc381170a7ae9b3b70b1a5ae76e9b1bc7277c8899b1bc448899b72a2802a85b51246bd72ff83a0a25cedc3d0b21a72a86328d523d757842af452bdf217a42bd15ef5f94df83fd872bc7e54cefae729ac7181df1bfcbae2cd76f80ea24edc113ae0a6f0ee0100a3a7ca2bdb523e51b0d763e509b5a57243bd30b7d57104282a2c2762cc755a10590f8cbabc2662633ba1f9749de31c9d931635d27c9a54c6045507348bf11db86b9dc8dc9c9805de9ac687dffdad03)))))
(br 177
(br 155
(pk 8 13 0x1b51adf3d8aaebff0a404eb5473a335cb5d768b447e12d4fd19d77c8d37ce322d995a3b69e253fa15ecea5a64aaa73a9133be6a0fc5a4ac7a9f0b9629919ee3d4e23c34b4352d0f84b9dd4cb7e36cd827a63c0db69107f4e478f707eb771204539a63c4c8e3d33fd4c2dd9d4e9ea8a7221637a6ded12468ea2d4dc755321181ceaa73f051b14d149f38c72d673691e679ee038e0ba69a242376d336bade8da36098d5b54ece11751d8224c75115a2afdcd74e7f0e08a9babfc8d225ce04cf94dfe070875222981449a85bb17125118753f88d30fc11204eecfffa6a3a1)
(br 167
(pk 9 14 0x69953889ba747ed35dce008680512b4b39f948d74bf653bf6651fbd7e3770077db402b6e708913c7ae67804fdb96474e3d33fc7effd8c6d6fbac6157e9fdbb877351f003aefdff9a47ce377a60c2172bfbd249d9c71e387d27cc96d2575c1af1ef8df9737e9a3a04571a5cb1bea793c7fb5b549b696b86ac204d76141f385bae01539afc60049c7f3cd10075c939df3bdf03fbe3127ec3e474b8a3309921f832f4443f01faf428b4c81270264891ef8c70289357ec07c88de6fa4b9e3c8f255ddce2bc0b9d120a34caaf7f6650029224c78051e255dc72749f3163fda5df11241bf72b923ac04aa6a3fc61131e7ecc96d0112aa7a3f010d22525540348983551ad3e3ec62482afbd8e2465950c75d064bce4193a6afd8a7fb1ae90d769b5cfaec606c6bbe9382384951bcca133124c6121bc172a7192749f0249f3684ee375ed5892d8de2dd4f8a6988ca869be49f6392772c956b9c78eaad75)
(pk 8 13 0x63829d446238f3a869fe6391c78f646bf679f0e775df0eb3ae264a74eb9f49e0c1fb46c486f0740429ab5e9fb04f2aee066faa809c5271ef4c75e1ca452df0d5d60aff47c6a30d5ec427b29909ec1554639ec860d7ecc463fd190b1c7ba363bac14da9d1190ffaf8195442ab87039f971ec8418e63a4e2317c81bc8fcc6eba12ae37815ec0ad11f7ee7b13a1b5be383b71ab6adc346d227b045489dc735a66d4786d381abd90c78630986d3e3ebe0231f845a4698fff5d0816231e02ad7b16bfc4c3542c3836d28f38c1eef8cb4ff98e3e211864f8f5691a6073e013380606e3d7c6b917f81d89ff86d3af93508a2b88a9d050fc0a1014118f2d01f968d417e40bda4e89)))
(br 185
(br 155
(pk 9 13 0x58de00ad3867cdecd4350f66f01535a72a9ef673c75846f2ed01d0953115aea0decb7c5a127f3cb4cecbd9bef446d903357d97b0881219abed0cbc77d9f7513f81af3a7cf9121d75c1e9d1460c92969176baef86c81fb4cbd91358306764319d12a75149d31235bbd445cb1bd70c883114d6132abecbd9ae1c75d9f3a35c09d79dc52bd118b643623748779e440fcaaacd9b14c47cc0541413110eccbc76419d9611a5ae4402911d82a0edd40deba3cf9a8c43bb3efb7054c4cf9dd8477e233e44a9e90ecc9846b8aec261a6af44833a4da8ec0575e540ffa101fb44eeff1ad53b8f40a81f61fe715d8413d261ff0f9ce0a0cefb68da07deba537d69336b7c43ebff8ae04269b6f934d896ada24d8179c892572d115a0fb77321d09009c8743ef9c4b54ee8fc46048fc9f390fa1fd0a80ada10ec62154af5ff18877423b11b94334f7c98ae3fd27395ce1323f44a51d673b94e58f40541f66b28fc87d0fe1cf4c9e43aef8764af1dd6155446af42ac34e5a211e72c2a0967154477c5775bf)
(br 163
(br 101
(pk 8 14 0x31429e669ca8647c07df3d1a7ccf61e888b5aa8ccc5110fc61d2d7a7ce611917d840734b58b027a5afe23c44f499432a35b941df0e9008c8ed0e7ffc0ca5228f6d6458a01d4f7cf61d85f22a9812fccbc498f81f298cb18af15c22bec24c0847eb0a5f09b582834b5930105ac98efc4efff9f350abaf94f06945feb0a133c57de79f61ff1af9f5b863d7a68fc633b853e7d7ab8e8e0bbc9da28478a3f0425368b3fa20cc434d1fd5decedc9d06ffc446d1f7b9b1e44c091f1576b2286c833bf38622d266d7866880d914c4f963d713ab79b426f8b47decedc5504c24c6d7be1a833832d7b326f)
(pk 8 16 0x5bbe48a109ad8edab79b169bc9f90817a5aeb6543db186b9f308a6331531e7c666667d1238dd0a4ffe2343f546f07c6f8a83e3b77f8368d3783a468de691bdbecfc570ad22849f21d0365b2a37a362a07b21621bda9ad1ab41d1ed1414638d802842a799b1f3a5d703ed64df2073e4d57fbe712fc439098affe75d692e4d9f3fe45429382608939b059a8f81113d7355a08eb85a6d8a1a95fae87ff3e2b8122a0de0aa9f05369cac48d70ed082ac672b1c318d5893dd3e3e1850caa4e0062a8514530d10081a76f4f823ef0b3c0ba5ae1da10224d3adac53557836879405736e95fc63edafff3ebe067053783d82bb8af3285aa9b71d9cd73e45a7))
(br 147
(pk 7 13 0x4765548fceb2f99c6f9a83f7eead8c37d6d56c9b25ebb9bf56acda050890ecf3fc80fdb4572f98e465ebb99fcfb23e088ee53e9c7b4c01f7aeeffe19eeffb2fe90f984ccc1f6c3cfb2843679ce377d70ef4cb750efedec6662bb5cb471aed8c6bff86da5dff75656fc1df9d9f015df79cf7e67d7f8e67c7767e5cd753bf77f54bf4687)
(br 167
(br 99
(pk 7 13 0x43ad3d8f7367384c875a7b022b9b453e4cd609635f0d435087579acafb5d47b36ef87673ad11f25f636b10abb80fdce1988b58ec2d1a66b32c30b76b0a4642a5f1ad540846a20233e317cdb07cfbe4c6d2150a4257c2a9a93e31c4e5f33be1410cc6aa7d0a906be1229f73a150257eaef66f087da959bd9)
(br 148
(pk 9 13 0x2dd96220c37b3be0b796b16f86f675c06cc424d70db6a0abe310c4676a6b5b84ceea06c576c99c6d6c8d80563aeeb3635c5738caac76da60048a9f3aaa1308075c636ddfe5308c664c4b44c7be4d314a2331db5ec9bed2da2150477db45761021af080577f8cc25335ef99d95a4c0f45702ac2359aeb41ea4f54d635dbe49f6b4f8150a9b5c2047a8f44a7735a15056daee076eed7876418db493b13b55fff3d462ff6486f5cf66c8e562f6253b954986cc75c6c96bfdac5bb5071075d8275a94e88ca315d827130ee7e3d8ca1104e1d94adc1577c3344059331df1ddec05bb5f50753ff64eb835b94981f7c60a53b8ec55217293ab89fca24c13b17e4a78acb44b68b158ecf18f6649fec91d9fe7b3af1eb8b40a637a99e2252ab2aca67f149ec1b561d055085adc2efa50bfb)
(pk 9 13 0x1b679b4045342830500fddd4d0a0f6498719197f7cd66a1c6854bfbe67ff1adbe37dffc6f26971fd86b8ae119107662328423df83d93393e7631b77d3629bd442aac6c51adebb49ec89b24e2b8119be70517e5702e91fb55d327cda9558c0bae49ffcdf177a64f92725c3d0570f7c7fb61daebad1cbfb61087df6ba6f8c5712b7ff75411912127ce12b4937f9a7f6d7b2046b09764bfbe0d9ae6cda4fdd171912abfc4519a9b21ffa592d6bd38cd11848dfe5fd2c90da17f757f22f42d697b3a1b134238568460f686706dd76cd82dfde48634c5a07daea2d57b9ca096fcbf64e97ae757ed322bdc607fd9acad7393f6d8363b2f6364ef8406cc41d4f64ebce10a8ead93be1623baaabcc3d11577cd57fb278ff7cbae36a7731b6ff831ebf1a53a87b291309099b4c44fa2076b10a87b2de970812bfce5e9cee2702c351322d784bd5f325303885555e4c42df557ae703968885584d794b446a636b27c7b3be6f)))
(pk 7 11 0xad8a7b002b2bcbfb53a11a8e535810d703cad28415794d7f204d41cbae0e9ac14de05a5df05d58696be503f235c5877ff2acfe4f4a12a9c6c96b04e065472eb9bff6b4e53950a6d27394d7230ed08d6670d90cd8d7a7cd705539bca60280b586fec283dae530605812f9dc020a43ca6b9f)))))
(br 181
(br 155
(pk 9 13 0x1af4e9e7b379a5be7b1bfeee8d33dd6e6a2bc071c798113ec8559980e38f357817b351b5bf8e33ccbd9bc882236cfa7457b0b96470b7531bcfeb823053a2d2075c53c8c475c11051306e901e223bcf9a873ce98b8813ba63d10ec318a89e9223cd9e9d31d75bb8a54355e1d96e0db963e6e98f448a6facda10d73d91a78d93d84f691119ee5669b48c4636ef88f5c1f9f1b5ef4c1fa247b0e8eddf6b9ec1e4644d60c0d58c4c1c55350d59e6c08d52335d2099d306bea4dadc5535228cd29d2dc5b88f450eb8263b08832e2110b4493d206d5ec21db89c02da00aa3579135bbae5d554a9122319c0a90aaed7919b172e822aa2e3604aeeb9746bb491dd175576d7913575175dc893d46bdd57aa911b7a25b88a26ae08932f630addebaeba23110b7a844aa8eafbe6f1b46df2df088443317bb3637d7489ceaf2bc660fea8f5614d95426ba5489173d48c02aa46dbae1155088d51efd327b37e06a0ba4359b1d41b9b130074d402013517e8832d796e0d6eaec0a30d35e5b9ad523b409b68884c453a6b766c8a814779f3dcb7194afbf012bcb7015cf0987f551387)
(br 167
(br 101
(br 123
(pk 7 12 0xa0b4873ce8eda43f18334c38cd4c55f7cf7060a4c9af198f61c761fa495edf1ec19a9fbf066f0be9ac3f217d5ec6c4612261cc9e70fcbb0088d7858cc76da11004658e988c16c6da1473c08cf7c06dd2d91813198a31a3d8408ec31fce9141f92dfb63a4c067925bc7607493108c2bd8ad242b7c8480e19a21dd8a63a6290115bce7643862b13ce9bbfb)
(pk 9 17 0x271d6b8055bdaf4cea9b2ae9b7b35cd7a6197508fc292504cbd9a4d769aa0d9fb1ae92aebd318c643a4dd5d54081aaa5bb0f3fc8366f420d44d6f5d362f748821e7f61773f65f26b08b08d0ec23d75cf5fdcff570d11dd18c03fa847eb573785a3ea63a64d37ce08746b63f76c39687465233e88166f4dadea81bfd5ce8cba03df50d73aa8109da239d1aab18039ec2aa6b4c3186aab9dd427f0cddc9385cef6477c19610d738ea7b7ec610d73cdb0a8830dc78769b6ba16d3d9d42e1212476d70d89262bbfbc115e2e39c15424c882e7ed06f6331a6e8761e9ae1d95e290548a6a13f6497bf527f5d96ecf2a913f6833120dae1b22c5a78f67c924c5775c3684d3872a8560a9258a3d4c6cfdf18f5c42e755d205b49d395298427b0d1ef9e68361daeb7cf79e53125eaa6f7fb1ec13e729a661cc7743fbd061c9bb87e37849d707669e88ccd7639f23d220fc5c350cbe49863936304d774f35df1498db42ec09167931cebac74f0de6baf4caf73b43f94dce0fd7c0ec44d41fa0f3b0764d8de44e783c2f689))
(br 95
(pk 8 13 0x6a0fc2d1c3875e81f96c9b5968ca9875785796eb7867871b11eb3639135da3b071490d08a546d741d9aba8448d8712cfe40ad1194053f556b065af010b44e1c19cf0b4fcb466ca93175840ab3da449ae9023572483513232f742dcf235ba71b621416ff2e27449bcaf0851d98ae9308abd3409c3b535ba4caeb81b6badd34af5d1ace244931ab5d8c18dd86c8819936b3781b9acf6b93459abd8e173498ee36d742857ebb3c89415bdd959b)
(pk 9 13 0x3181a8991460e0d8d66c115d7cc566ce28c49f0389cd41b5a9a4977f2634791036efce3bb7c1abbd5071cf6880b3409ef8cbb8160dac02adf4e3a2ae6f61c4af151b0ab1531ae9135750df8ec7955d44799f6c55666a0f33f672633821eec2c363c0749f0b01c2d287f47e2a838464f81bbfb630d71d0d41f8c635ccc0b63099b596bfddd1adceea0a08828457646426a61dce1f83886679ba4cc2252c70b2355cbfeca66b06f6c75df48c9fd86a3cfedceea05ef95e0720e4fed07693f9292193fb8f4eb692a20c0f8e93fb524bd2f4452a1743ae7750506bb59217b5792da952da54152463fb777b0882463e70d42295426d22bf28c5347e11dd81008228422eb3799846aa0e4a808891d33afed8ee8318c6451dd1c446d83d83aec138287b215f326bd8e55246d0d8ae6d1922bcaa48951bfd8c673a5508c6e74a83dd77d7)))
(pk 9 13 0xc39ae1b37863b966bf4489a9331360ff1430ff4d15366bdd4791491ae44cd936d702f5d126f036db89fdac5e1caa6bdd3a27441d8ed705b5ee9ae8f61e9802e96bb6e17f2893597020e59450b6e1ca653e999ee0c53c529892ea7b369d48c29c2f7571b58b4c98f5191edc736550c186831f3e1c0809cad33b7136d71716e612232f6296284ca5af4fa66f1ec3d9a8f7d1198c537b0e35a6298c50524b5e1c3f1a5aff2c71ae0f77cde479cb2dc7bf26ac3d306f1ae17b0ded6440a2764c38f89c1eaa6a2a9a80f1ef6160d873782c6a05cd8d62a61c0db6913505ccc7aebae85d3604d3af5d7173504e0d85954d70e0413f704e996f8a1641bc41627be14f534c2fae6f33dae1b1745c36466c7718af6dbb20edb58e6d4e9151d8b9b5ed6e04d151d8b832afdaf6445b8639995db3b4d900765777c999eda6923af4cd5139f)))
(br 167
(br 101
(br 163
(pk 8 12 0x33eed4f62441caaedce8fcf0e8131c6305a8a3f1247a4fc0887447e9fa3eea8171b1275cda6a17f96fb69f2d7fe2efa2076d67bcf07636ebbcf35198e72693e4a8dee7d727ecf1abd99e35d34ce33179c3f0d11060ef3fa214eb87ba7b173c021bf5d0b9e981d8f87e1f6017cbfc35df18c6bae3118be4de49f53d25ec628d49bfea8cf6b7c802c635d70e55101631aef85babd3f62f621da7ce32133dca5207685c6063ccf29bfd0ca8d7ce16fbeba3e405094b3c5c353db693337e1)
(br 123
(pk 8 13 0x69c501ae77b4eb4fc948dff906458f75e3d90fc8939336826d2924bfc30a9abef8c53a11a7ec69f0cc32e3497b8304d1198f558ed243f3e432632a1f268b19342d9e034f94f990cd8cb647b77c0f98f4907b63a71909bec62b25714764c2de63622496cb792c45b7ca48c4f22b09c33447c9e74dd02ca77c014aadb17b2d8c562272a3be3fd8ba8cdf0c8eed86f5daac1ddbaa6d13e500ef21da935)
(pk 9 17 0x14eae31fecc92923fbd09bf7ca6fb9462df63086f4a60ed0ca82f952431bd75d7adf379b456f99b20c38d5e8fe690de8af678f62d8b9d906c50b3b714f6253d713e30762b7a89b1463f209e93d86302527bd7a6865400ebb0a13e5b6686995016d9a4c57b8e5557fbe5d0fe2af063f68fc86f5ca62a153dfb01d8b4f9b466f5e8a3a7443336c77c3a09c18621dbda110e83e718bb6cd95090d05b07f52dd1886f403eb989ae9b5331136dc71aedb87aeb83a9432a0f9b6ac272bcb740fca7fb3e43fca13188c89b182612197fa989a7f635d3789fdc734b6e3351fdf0cb143610fc98a9bfd7537ae318c78a62e0a7eda4c6294eedcaf333e3c15d4fd8ff72b5407310edaeda1d49fded4f8307686ae63a9e6933362d50736b7d8e0f98ea9a50d30058b3462a3f6143ca4ca6197b14f6ddf136826fc1bd8f9bc0fbabe575be7b9be7)))
(br 119
(pk 7 11 0x71055811a83dddf7f84d8bb8b7c21729d6ef3ade04d27247fe9ba01dec4c449aef8a7c4f3c03fac1b8c7992ff1122e24819bfd12abd2710d4f7bf1e6bb485c02710734b5f96efc8ea025272c177b06c49293deb9480dd64974369200ddffa7838845605c08ae9e4c6ba9268baa892f63b26da42aff85e6ae9341954cff95d4d9d43b1bc595)
(br 65
(pk 8 12 0x3584e5554763c8984dc4cf952266cff24be4e7051bee79a4c9b6107dce759a3639f7c8ce255dd60cb6524787d5635aa91dbdf11aad6e6cd769ce7c8424e545dea14a14fdace56dabf92249aa7c10ed4d64ff72bfe3e7fd363e3bf94c48139538a15586b9c0b93315b4d5131fa4170682e890c44ea82ee36ca605cea1a3fd0a24082e10ed54153ff520ab5ec5f2496fdbdb2ae7d7)
(br 77
(pk 8 12 0xeadaf6437a0db6baeb935b5ec6b85a48bca8d7491764b6ca8c93aa485c3757ca35c3edfb1345d9275bd00992d2da1babe5da8a7aebd348667ae84d357f3ca6910eb810d0ec82dbae1f610ebfee56e86ba172b681f84204a75db43eee8098a834b1d70d88776aebce2546a9f9489d31139fcd8b9154dbe44dce4760c9f949aed1743c8b9fb9ca58c29429a9f81a83a4fcfeadcff22efec4e574b580e0dee7d7a6012485c3f3e43601d76d008713eba6cde0b67b8e545c9f9931e6486db6552434401ff07a021724ebd3e89)
(pk 9 13 0xff0354fd7157fb093fbd7e5325a5ec0fcfd8b7829febff8ccf5eed509392248f9fbd2d638912333bb2a2ab1c1cbad66bbaed36a740cd3e1253ed6448fbd8ab4912724a7d27c0e3e1eceb0627b41eeda48aa0f749b25525b5d75e874185083c70d11d51e261ac7830ab6f7cd41ce70abffba8f0fc55839a8ff421605ddab2563ff7a435156a65be4fec6dc764992df16920b18e44a4c18921f89fb5b9489351f7b14dcac492b542171d3e891354dfedb2a92e71c4dbce3ca994442aa6399b6caddd747e26c07262b80ec735010ef39138e217299f8e2091efddd7384d0e13585a7cd485fb137fe66139d070ba87f67fe7c9fd2679121ac7dfbb3137ce0f8523f4fbf68f6b2271dec4a913fe16e457d54ee93347438a910aef2912325778d9e432a93ae040fcaf21489cfa081a26a0fc7c7c9c52a4f48ff0fc3635254e24c760922671422144ad8b71395d711210cafa99e1b19f2baeb79bba3c927c859d3100fa6b591204989503ffa4622667b899e621b959b1c6c431b1b62d842078d06c57409c854995d7a7c5e948e3074f80e3616e29a4a195189bf5cab357517)))))
(br 163
(br 119
(pk 7 11 0x2ebe4a083bcfbe45dca35db3f29535c3b30e7c07131e1d6c2a9c207fd09744961d74183f5267c441f86a1324a7f65ecedc950108b15fe847ca4bdcd92ec50475d09ecd27b0ecf96f818f1151d842b3b1d98a226575f22e5d09aee906527bfcb9f35)
(br 113
(pk 8 11 0x719088c9f07a06736d6e5f70de174d8d94cbb152990b1836ba2fae3185db4422647c72dd4db0bde1bcf6054889fca47687640bff89f93222c08dd8a94d8cf91317d73523c1db5c5c6b8b93257a6334fae83501a7c99b2213daad3ec676e119b0f71e635d29f35c6d745cde1a0de12ff06a9b8add095e2ad663ec1a1861499a2a1704834df1e1dbd30bd5dfe0b931ac2e120766a3d9be3c4546cff6b050d107b5305351bc76e1745cd8de2e0b0a699ecedc7f889ef6574d4bb371f7e265)
(pk 9 13 0x6bf76b9ae0fdfe8429d3e17aec908bd9bc22d70dcd9a4747e75c3b2e8b085d27b0175cd77cf44051178901dc7cff84b71e913e46bfc87d83f4f83b8f35c0ed37508d20eba3e67f57ae8bc535044d5364229a1729f26d113507ef6921ab58379a9161210d81dc79be7bf93507e1ee3c3d889a8a60fd7f90d1498fb00a6432bbf22171858da266a431e10eb8a2c135f94971b1443d12dc7a227188b1207ac244863ecde4cc26c87edf5c1f9ca2dce53dc73ec89f26b4da9865ef14d70ed09ab1837eb83f4d87b3784ae4d828a5b9aa6c88ba16e467f579a83fc51ae27840ede44c69f90ef3b1934dd3529ae87e845c0cbdfcae8837b6bd30987e2545c466c67bd898662214d5c29c710b3ded2699db87b3169fe88c2f61e90910875c11cf21045c75721d752c5a66f0dd9)))
(pk 8 14 0x33e07644743e3d9d405a7e221b3cfc189520d0ff8d44208cd84ebd378ba44ba5dd736a6bff1ac2374d31e6bca26ee9ac270210e13946c04e2e46e521d71de1705b5c8f29a8d60893170247360d8077dae6f10f28db76e467b2183b301b35ff868841ef9bcc7729bed220c347614999cb1f66b1e4d9153788fb8a9a8aa76e3788a899eb9af8dd329ae6bf29a5061da10170213cd801fc515ba7b833b73c4dbea173941de3882134e8b00523ca5d17d735ccf3e10a6c18ba459f35552545d67f3333e522ffc5d2ee96fe7cd7952797)))))))))
(br 153
(br 126
(br 162
(br 111
(pk 8 15 0xb807e5603b3925a02df4d16825af99a1d48d667588e9d963a97a58ccc89d6a61155ddb9ed01966b9d4e445b3d658a6d90b91b30bb7bd32d0fc01e9b6bacd2f00b330b52d4e9f2ac4458f7198b78675776e7a40fc0fe9c53e0aa76585c504854ecb0b80a2fa7ad90b1e9842045f417325c787790b1f3b31e82e64bba0eb059a26aa812f2993794ef4d2f21735a1c9cb6744d17268b7ef21e553198bd2ad087e018e941537ccd076dd9fa16e6ad16cb6233766cc0b7518eb4097ff93ad919028e5a53ab4194ea11088bbf94a7479787e4f)
(br 115
(pk 7 10 0x210b53ad8db4e5bef1441c3eedf449ffde6932693488584fe68869c994e27ed8139c9bde4d3bd3568b539de2642a7b6237281278c2a78f3094fa554fdd1fb0811b7fc2dd5684b8f05d39d49e5e13768b7b95a2d8139d68cdd90b447285af5d08b6b1f0ad490c71e6390a4db45746b63f8ad06778e496be66ecfd73)
(pk 9 13 0x14114509fe0233d38ee326d1a0c7978b346364066a12e9ce9bb25db3ef2eacc888f07404bf946329d24f12d1b54d685ff956a700e23a42e682978519a9e8bc9a9eb9cced2b45e9628bdc5e28cda60c736985bcf6d8bdce2296a67b4159626ad6d06e9a5629e92f4dbb29f881526d7ad0ab325355f8dda776828237446d91d6c6e595ec25e19dce9774d3e5d72b525cc5bd914f6d3d65812bab40b2227466689bb48b2c19ccb34bd2cd913a657596364f751a416aa0b9ab4bc5a2d69af017a68deef4a986e0af893a3760b4d782b9b582edaff115599971e4f3fc435703426cb05f273bd9364b6164f7511e5e39ed2dacc2c2fff27803544d7fdb00911704ff339aa8cb028764b629d352d962597823b5cdd4c88a19645d4da3a8a0b1a1050c6ce424f641b178b44f29acb421e52c2dd49fce3b)))
(br 157
(pk 9 14 0x2f484d729ed15a288a751f6348d3ad58e2476d0896df0c6d9cba8725583ff954845db0e9b77b8f7ec6dead0306dc0dd48ca61d937d09be855b7aec612ad98c53469ffe75c3b025a318a0a9fd8d2d88d4f14fabb1f3eb96c7606845591b4dcb6606c399be2ea1d864b1fb1a077bb218e1aea4627f0be755ad8792df9cd7b616040fc2663f40d080d23557671e1760647e521fa23ecd35fe751668fca07e750372b77a230b18f2bbe8ba8e46afd710db1afeb160436b7cdfd7472e8bf58c5fe326b9e5bf3f88e2a6bb7f2796cefe4f3695e0cf0abedd4ccf76614db64d397aead6805b18420a9329d5f9c0146436c4714f4d5a8dceb877b202dcad15eba1a39f36309b6d68a6b5b4a7b2c7571b6686eab8f00ab339b6c5da776b3311b3323f63e7057518f664221ba37f3b6d4615788344bb55cd29fccfd655a3c0576068a9f5347e6eb403f290a9b6ec855ad83d5f999565bccdc9cd266603b34f85accfd6258672668b143a023ed7ade66c43b29edbb058d73)
(br 107
(br 168
(pk 7 9 0x7b9f508f585d14b4eb35b21a4797a9c5f5712ecdf5c58b24e4cbaba759782961b7511ecea70bcdb86dd16cfd653d087f5e3dc1f9dea76ddff5e43744f47d4293d7fb1f74d5a4eb05f4bae43f8d)
(pk 9 14 0x77846629c06961d4047600c0707a3ae44a09c4b44b750963b6b826e4f3ad3d19a1e5f44e9e0c25ef2e78f00fbe753bb84e83b23b364b703627b27947d3910fc5dbb1ecdee6b9aec20feccff30ad0d83f6b97d78abb275d345debaf3e89ae35e5e8e16b5e7f2ae5d7fdd9f7dcc9615a5a67af5e3269c05fe5b36d89fb7c30d063dfedf1d930ba07d66723cbd685a012dbbeb12b04bea70760aba2fae2cd77d0b08abcb42657b087f1ebacb308618f1d836d723413089a5b8efa8f1e93ab7712f437f176b372fa1f5689dd84c07ce2c5999605f70db8132d686c26ff2d2af775c13f70b45702966c25b775c5816020a7fafcdbf801fa5f0fc02e70bd965f02db2727327d0fe7f2611fe996c400d99afa3f9cf303f5bb2c165dd7bf9143ca30a31763a8194f7acd1d4e0c91dd8e8ff832c3d17523ab916d82aeea476e7f9e8754797ed86c9147623f651d04e20453c7b64029d1b34f873b29c53c7e1148096ec79fd0a4d366acc76ca3c4e7f53ccb2d089f))
(pk 9 14 0x558dd93ac318af6478b7dd4731ab40cf74d236ecbc2f85ad6045c57b08c3351d6bad02052fbf8d9468b80c00c6fb97a245fd697ae603ad1f566e23a69782f8f1eaaadbd8d10ae700fc148f5b7b1a8a0eb7a448180a0b7f42d6c6de88df73ba24bffe7a10bae6b14df3af1a09a68ec8da604feb8ca37e7644aaad6f640c258ecea4756b487dbb103c6a556d7f3beb978196a27319c6873018e81feb85a6583f4b3996dd07e4b8d38b11fe09254775c5a7303fa63983fbb1a850b5c46580599f28e77a5501a71a0f4f1294e351d006b4b607ee29aa6011697f2c69b31d0703f3945f1d38939ffe8d70ed14d72823b0766574113775c0ec91d16a582e777d6b9af5e8a752f2e9681a9a4df114e9ee984026477b26b9ae055e8f17fd7ba8a18877348fc119fd5f3d1e5e238828362ed926a9ae8a4e5b3323af4eeacb0954c2565dd78864a4765bb278853ba5acbd70ed2c4b8e88d1578b70ca999db1346e1131ccd3b1a211af65bab9a4a1))))
(br 124
(br 101
(br 162
(pk 8 14 0x27557bb0c6b0768d53070216ec24f43134d554228a196b249a4c3ec8632c98f2784f4d33b13e1c69cf7868b7612744e68c29fdce4c881e50a2039e00bce9aff62041514d0a3ce2de9d369c3056aa9a02bfc4e82a209a8aac08ec2b26a9c6663a64d098653930987271998d574e89d3024f4272a9916583b18c684f3583b13d1f88d550e37bca6e535ded983334013586193e86a8d88cfa657b0a99ac38d13456f301425a2d63b3973)
(br 157
(pk 8 15 0x983b1f3918a1a343b11ac43b3c89dd94c9f80a9ee1447e1ac653d3f6b9ee9e0e623d90f5d199e3b052184774c75c471dd5c1d93e70c51fe83ba4a1a314a189e7892868ee5cc468a51a31a71e040ed483b728a51b4109d301b416dc0c528d5d2369811f07c4f08c3b53f5eae0f24f27ca27f3d54eb93b1a01c4f46cfe46534c63230a2c48e341da9a081076a7918c5570993c46a7c6d327f31231353ca626a791b1eb8048ed488c4e8231a63e0629e0a231331d71d103d48ec0ec8c15f54f8d73e74200d88f7264f034a7b30766279731889ff6ec032faccc48d59898ec7c3edee93c01925eebdf40193c9b9bd)
(pk 9 14 0x3db98a78f9414a3e329c72f77a55cbba635df657e31f43e53c627c7229f584cf273ca09b2e9decd27855a3032ac1d9cb5d1dcc0213fa4d26d326a91f55f188e2ceecbb288069e8e4cd72204eed565d73665583d13f9c13dddc81f78e7869a0711c8c988974650dcb9f285302299ec0898f94c497b659c91449a8863b07756e7136192428cd04f28cffce4f94551f1edc0f1e69cfe31d852181c07de50c56d63b5229888f9754f9c431f528929e39d367f2630f391e50229810290c053948d030c264fe7630c86ca71bf4530209e4f94098493ef47c0c076a51d8f29e23ca038884352923bab73b9801a796e496231866380bcd37940353b9d8f4c610373851a701d3a7889327886ff53028394c0f7d1edd4e18069bfec6343bc30130d4c934f0abd3b3c070e9f4d41261415103238a096f07b6e7db802c68fdbaaef6e309479e9d3d88066979d391d7063fe05078f52483c27ac80f05323fd1e4f55c8f4913c20293a4f13e73fc4c0182aa80b0c8f27e43a134335c0a067301e05e74aee3cce71e41e0a79d5cd4050c99e6a9c033cf393cc23292963b65a1)))
(br 89
(pk 9 16 0x7ceb81357787d4561016340a108862844634722b8422204151202de88626e47b1f5151a27777a029e8af62460d0a78f1a050ede045131a6b2351d2358fd108f5118d44affae5ff1cbb61d7f0f9e318bdc45127cbff0f1a53ed60414ef211850dfd871088b7f00d16d4de351dc3818f2f0967a2f29f0521844c426650b0e4f4f51142c3a502015299d2d842f1107a51629fd87038891e7a2d150588897a13dc5e3de7a8e30f62844512088100ea15ecf63c1780d35089a853d14fa1111888ffa2409875ebac163596230c70aad08cb3521832e48cc576ef6f61c47ede65b0e53c01354de54f453d0de8d2ba6e9bb7935caa64387fa6111b8f9446cf01dbcab26a334abed1c3c38d096fa84026a64e1e3a5fc8c23864b423da19a8cf876b731f7944acb1082264bf8f666829409875fc038e2fe2fe5d7088950afe468108afeeb65828431e90b2c235570fd0437bc6165dfc8d2f0859646bd65e0cb1ea517bd77f031e061dd7ca1bdf74a0bcc2144c7d0a7a4dbfede4f)
(br 107
(br 85
(pk 9 14 0x14f9d87cba1fa084297f97e93dc71dc2ff2fd1cbf58fccfba1d38cc3d3a7a4f73b108efc946f2fd27f5f53a7a521da1c7b44e3217285f53ce9ca995c29e39e508438e03d8aa35084f8fef281187ef111df7a22a57f3297653d5e797231cb722638f34e7f10c671d56033d08892ff95ca0fd3bd7dfcfa04fed3c450f28874e50404ca53842aa6431069f3b1c89d07ee1cbc17cf45108cfe5391e187f979343afbf9ce0997d385e470e13a1d9e41ec71357f1213c231a9c214c7c4e1c44428aba4da2e20ae2613d1357f133ae2703b135149a08119eaf61022bd8e27c4d38b718e0368bc9cf22823b1357a8cf4fa14abc4f89863521bc9783a859629d56008ee8227c44074bebbef0c8a201c7e308e7e7110f278c267246bc72c913f9fd928e9eedf7f2ac729fd4f11a714428f12f7e35f13a2272f653ce44fd75e1e574643bf5b94bf9b7a0edf7a436de6dea609bf83e193bb90ed4c8839471505e850834c22770be74224f968387b3)
(br 105
(pk 8 13 0x88369daf06f0f11d8e5f87661355f4e0a5e728045ee542bd09bcb7f5efb8057f29a1239c64fe879436f53d997e9e36f5d0ae85f7bd27f4076ce27b78be028344c0bc49c3a67e7dbc0c043951c9e91b3bf826649d7f93aa6fa42af130342de94df4bd72931915eff2becdd65981050afa09dc0cb35f0115f8c7c29d066888655ebe04a9808234cc7110909204238eaf274e8457d994c84469c3390d3808ae09f19d66a79a29f1cb7014221fb8672646bc16fecb2821796eb329c0ae4ef75da60be83ca5321728ee29f9c0a334f8545791a1574af33410360a17ace9d74893009fe5e3b13fa76de4fe981259bdc5e11d98bc25edc01b45b79ee02016b209082e4e0b4f895d8787)
(pk 8 11 0x4c42967c74c13fa72a6643b4d4f4cabd7c3285965066f2af4134e81423e5e026703f67c633d785e0257d999bf85e1c9d0a396cccce8cb394234ecc9e1c14e52f8840c26f1f2d982684956604572fecf10818464ffcb7f2744ef6cf6f07746f7e1ce72f899cf87427791a9d3a8513426a35f9ca7918f9dee548135f42224e899c915fad7bf81f3db88a1520461fbd7abf994472ec054eab13e46aafbc434743477d399fce3234fe71c56bc46fe137d1b77d39af72de8225fdde22ee5dbdd7a4cef9de543c3d9dd)))
(pk 9 13 0x42c390d7ad214d8e9c3c68fb1a1dff90c7cb18d0d4e586f62ad4f7babf0e3dbbe58fd04d091aa744affae8a17ffac3a28427dc3da261c5fd09ae3db45245fd0b0e0b4e3ede95ec2ab10dc4c767b7f23ad3871140b4f1e6b83b5eede22444ff8faabe304fcf5d621a71ae0fbde79f2e27d6671f10aaffa84085ab8fbddeede8a06baee36f7b1b7b88d4f21db0e0a694330e31ecf6ffa61c53c3b106ae38663f45998d98deec63c331e7dbdec163421864b7d6b10f0a7a1cfcac3a154cbff61987d2c71d35c6239d5684b3e5fa1871ae96219f99edfae0b1a77476eb982105d70fae243738e692f685878f04453e0a84f95302fd0214e18294e08586539458d3e53cea1fa18d0bdc7c69f2050217dc161b885e11e1cf57f7286eaf14ca7b1874e21a49f2276894e7ad3e8d0502875ca68f07664c44d1635e4f44a1dc269c42c7a1861269c3e529251e0407d3a1357b0af029fc03ed172a9d3d08a60151f4e5f870070e47b142bd8dfa8acb))))
(br 118
(br 157
(pk 9 13 0x6deae039eb2ac1c8eaefa962aeae9fbadb0dc1a07cc634080d139fc0d476c745b763d5a1031af194b2daae34e4ca4687c46ddb1fb7a12dfc16fd745b609be514a767aacfa4fe4edde90c261315cda1cfe43f9bfd98b9ca425db5c147da7c5c861931fd33d56af860519e470ece9f178f0dc18e6dbdaba578c577d69a63fa231f4e4dd36bcc70d68172b3905bc15edb63c86f5a6fd4799da82e6ac8f7dbb119ec2e01575fac3133816be6db5a9653aad359d8f6e51efa2bc8ff463fad1f561586632af23ddaafea1b9176bbf453c2bb06976e8cdabdb5a5d95ea72385bebabfa6662eebc0acdb638526653df733e7051f492559b6d96c8ff668f7b74f1c7d73a350fdc8c86e7854f5a9956e71be1b6fdc0d79a31edce76c6eae647865748fb31040fcd2ed98a0b1609d1327ac8eaedbcae1889b7d4fdc8fae29d57749a18990375fa6bb1c6fad470af9a55e15aba2d5d309287d9777c0db0991c2653d7ba35e7f37d1c414f6cefe18ad0ba65b613b3df0c56beacc0ef406afb9c9fc3b27f230d16b6f6c36e132dd71f7d03424f)
(br 112
(pk 9 16 0x34d2dc0b89a74943f9e4ffae26b4885d7a7c1409346986929d33c5e9cd713c6bbe44fe896f4e73ba02b094fbd445cc5b888b7bb4f9f1886bb10ee9fe8862969d5b8175d2b311257749113fa1a48573a2380a8c278ac2fe6c5f66ba966fa658875c490b83382a9d4f8b859d7b8ed1279305c0154e045e9f864abacbcf124b31793c3113b45960bcaf222de8d0a71820d7b117d745398a7c5c32c9f7465808bf3c2145cda023e029085eeeb82e0099c16eb9e7efe228af4d27fbf87d16cc57adbebab99c627ffa31249144c1343775ed85a24c7c5b71fac8eed993c5f188033fa9e2f4e11c47b4408690ac4c5e9f0286182e730adf45b8bad10069c9e86e87d6d9fc7d9fe6db3ccb73e84d2ba7c5c34e685d59627c029799ecb0840c26da225e6b81cf8e767a1ba89)
(br 107
(br 172
(pk 7 12 0x311885a13ec682045fb603308c23d2dcbc1f26ceb33e5c70ca9e23ccce9c6f597f0080f8db763f41f2e9179c5fd1411bfad0211b123db07a8d71978ea4503d7135d404538047a0a7510fe1117956c2f36109f8f5d19e95140dfc614fe224c27c3113e891f5e9c4698e034e8a53bacdb443164e319d5b80a4da70952ca7aeea06cb)
(pk 9 14 0x621f2cc054f6c0275f28a60ab3339662f33c8d974f7f064105d60a32d7d4f7a1cabd0332dd65e996bf82ad1686247fbc61c996b6f4e30b75ed85ab60cf76b6c78fe818063a2669d9627dd40f9d6651eb47d991ebbf7dc0317803ef17a6fd5a16fd59a59747b3dfd6040f50dc7ee1ed175c43f71175e7fb30228b4e33c791ef72d04e9e6b5c7a2d67adcbefe176e5d4a70c75dd78c8607d751ff1d98eb3e9ecda2757bb73a29a7b305f5d68740aeba197bba8828f26a9e2a19ee80dfaea8f5ac460f44104b306ddf59eceabf6c4f85e4d035983e5f05e5fa7fd00d1c443ac7e6f1827eed72cd8ed7ba23178642776ce7f055c8b8db702b6ffcb5e14e9232cb34da7092545339686753ace681f33fb8cb59cd1eb8d1498a6c9d3ae3d705fee9a0f5c7ae65ad0500fd9be96fbb3fd60c7075d3a71ad7b338ae31c63c3658ce29d96b387ee4cb63c3259facf72f9791e750ea8f46fbfd0ca3596b6f4462d471d40d663a91f67c614c64f5d7afda232c4a33662b9694e57a31677f53bdc780dd705bd5e7f65badb13f3d))
(br 172
(pk 9 14 0x5a72a28ea0b516ff8e17f42a29d75cbc0cdfc6de3abba496318629d19af619530db75731ecd374b42d13e3481d733c4c22f60519f4e2e5a64a7ccfd2d72dba8a134ccf3daf4e73224fe07dcf4e24c706d0e9440b4e73cecc5d5961d585684f8560be6a3ab52c73005f5a9b98e627dd43e7ad1d4ba7975f2259912e9e4c3a8184b46d781ee6019cc7300ad0e60a5aebeb2de9ec7e8c38efa09e38092f3e6780ec73a89acf6dc8c1568199f2d0093fdff1cbf80b4ffa5e30f025fde330a2d15bea98af73a2702b0a9f2d3c1767c760157faf18c0a5b57158cb974f4d17f1767c7606b0a36ddccbb7638514514d9de1cf9300e51712a6c4829f31e1fd449847ea70161a7c1fa25bd3c559d1a783985cec5b700a644b8f19f4f89e911f5729f322630ff4fa89ea579f1d8b4cf96a6151cf607b30a6df49a55716e6639bd8083a365c3)
(pk 8 12 0x3aade300a5bc7ca579195632ce51b8d6b989f67191b98c72f59867812fd3e2880d3b2d16fe31d7f5acf85ffdcbca707efe2d13e9acb0e4da8dd5cd1c31efe5ea7b1d5568b5159f12851a7cfdfd96b339e785eb9ad1967300186aa8fee478af7bfadcd56f56c695619676627191dcd689fedb2c316582f6d0501ce5b58c8d192aec56b9deba8472cc47877f5efb91ae79ffb3d)))))
(br 162
(pk 9 14 0x15ef17cb9a9c57bc49ec80aa705eef0539b3e74a71ee5e22433f8672f6ca9c377bb9f880a115393b3f42d793cf8d90d01c78cd1e53a0be37609be20af3344c742cfe3eb118f6d79781bcd052ed24268ca3705f10546d9d1693a0ac6bdcdd48f398261a18e6b9ec85bdea7678d3344d63356789a2d8ea64d537d635a5e454a7372681d9d92ad1c2d59e60da73ddd14ecd6314d6ecb9ba97f1cac72f01a7d66a7bf85eef006fec6b405dae5532f2cfbfc7dc55b183bd3ee5f79a82f5fd66c63acff0742f034fb654f9e691679d9671502f8b9e7e183eff83a57b49e3a467fa0eff9f5d669fe34bcb6cfe866a7ce7829d11ff3f8c53b4f8273f841672f0a7de4a7c9abd0a2cd340b4fc30d59e13e4a4e8669a210567de9874fff8110a0b874e2e6d17a6816562f29feb69bb989fd0cbdde0b94f0ca7e773c13af433e82f671bacf6f8b9e7e6c0bf74d2cc35cff790935ee352f1b2040a9a67fcdcc04b57d97b71045380e7e2a0bb3e6f9e3b)
(br 152
(pk 9 14 0x6c93dfbb01f7fef877b204bb2cd845c00d67bff5f3b334df003bfee00eca38756009eedbb275d98d91d818d959edab1ec2ce9f61022e0eca206b0a5f02ffe0465d99b6c1d5694d37640fbc29f2561c77d08f62f616eab3f91ea477b205088c05b61f5b63f7d363acb51d6c81076754d9d68edb471d1c20d3a28e96814223db2f98623caf16bad18cdea8eedab7300f1f5b63eecbce896e160ff32afd9e249b0f7b2df8fc244438f015866cd90a7663c7684099e179fe3081c70cec91da05b64c803b31e6ce48ec08bad9c5f4785b18a0ffa188b7c2e9f1ff9e2385876d2841db4b6bdd848ec93cfa247fec80fb649d3c0c11fff7cd91f1c4808b6ef7fecd01f02cfef9106c8be1ba9b3bf566d00363c63e13d22d6cefdd9a432beed08fd93280e1e7fbc3ada51c230b49834c51f7e3d3425df474365ec8c7813651e23a9b0dd4228626ad26ba89dace3f6efd581969ab30f79848ed15fb48e1e7dcc01e7cc4165f1131d200bc98bda1e5)
(pk 9 16 0x9fe764137cec818ff027cecd980f84ecf780dab598b716fd1f3b23fc6718236375ab73e504ff4f81ff1c646e6b6fe14fe7c094fb65120b9208e31056838a7c27cf9dc1369f02035a0befe44e7c01add927be09e7c27fa7c0159938f17004429793cfdfcd933f3e891d8cf2f1be9ffb810dba7fee131d74fb673f3e04e3c8a2e137311e4a1313a5e274f92ef811edc8ac792a753417a6fb91efb9ad1ff688ac2f0f54ef58113f03be4fdc9d3ddeb0045e85c31eb41963cbf9e17b9e7efe0b668167c1d6ad9f5a27de11c6f1e09dbab7fdeacef27405015a27ebcfb991e008564fc0fbe7c98428f534273a07a045f1eb42f05fee46b42fcfa6b9dff9618b3fc0a1ca0764e60174fb670ffe7c9a74c417bb84f6413e294d73018bdd451728565a2c731cc9d3c8f3f0c34b9a74c568e65bb20e71ec40956b9dfca4068e1bd82f053b85db2364ee061367b64a7db227c080a308bb3e2cee5ffe639b206730b33c02bfa6b980db705ba6827fabb069f791581d93989f530c76847fbe9799e179f010ff020100ffdb173989f16659853939fe68119e13e07fc5ce629f173393b9e275b62a3d7ea05cf3f7f9b))))))
(br 157
(br 124
(br 118
(br 117
(pk 7 11 0x11e5fcb780dddcc49046c6b377bfa3efcf94303c9603dc9a54d0c0c9d9e35cb1b990d8a72afbffa18e2806f41635f8acf7306ddca1b990efeec9a23aa338188518c92e50dcefeb43baf69ae96906bd174cece9e80eae09e2714ba674f49fd2ff1e04ee96bee2af57e03724f)
(br 105
(pk 9 13 0x33c8497bfb14422de877f04cedcc5323e15f8acf5e933e61b9b317085191f2cc62869ca21698c89809338b663e11b157fb38f789c9e611caff8e395ff5c14d5e999e42c5a7eb157a6cf7f04d6b9012214c6aef655d9c4ccf21290ce2fac7ddce5431cfeec5a65a21442d339498055c4a1715ca8abd66732123157a26ce1a09eb8a6ceee3def485063b89a3b3e71f2781872b42f416cc8fc5622cefe13722e10b1408c79cbd62b98a91e722600abf1e737ac521065ce268fc063167fb3bff2a4e092e44c87ef9e02e4d0d9f56fe13b19516398e07b102968f5549ea4e0339c0f62692929dcedb91c14e9052d1e8048e0685a78015041e15e78b8ed0832262e22aa6064f0c54e9e72f63dca41beb5b7a04fa62d864315fba145a8600e9ec77b6306cb)
(pk 8 13 0x1cefeb19667d022e39a5afc675fce5f4c2726711dfc4661bf62afef13b6e7d3933aff6893c076298a46f9bf8c31e637293c7c81049579c1711a7f4231f2dff5c098d49c0300a68bae95e65b6a11d97822398a0607e8cf65abc23b3dcd2e23c1cc50811cd1c311a338a725794b3c8d0dccbd1188ff486e5ceec39936f7d674ce344499e5247731d330701a1c2cb4b3e8020e0bb1464857c9319f84e6bfe14f5dd4fa5c0f4972125cc4bafd773c84093d238990aaf852442c59608efee926ffae939857f308c55eafc1d619a9e89acb5fdfed1056e5f4651aba938629943fa6102635964ae0246e47ac24f599ddcbd0d1f0327ad)))
(br 103
(br 173
(pk 7 13 0x464d7376396580e630d963143c39c99d857fa61f04868e34fa092639da1e1015831acbd75a19f0864c5875a32c7b233cf3987329ae1d83b658182814d78a70b2d87738ec522d18e76cb5dd7ab8c15bf7640920ea456f572338240263589c95e1cfa6760ad9cedd0dc8563143b470eeffb)
(pk 9 13 0x30b9c52e705b9decb6f416c3b9c35c8c1cdea5082df4af18dd37b0f8a3917a43b3ce39d874384b446c5076c39cde9949e317fd0c8fbb114dec386f61c61d0e110af7fc9ee717a52c3dd610dee530e173dde9873157a6f7daa21c2122f6ecc515636f50787ffd9b33fc2372bb11a141f39c81d8fbe4e5edf5143137895ef4a433e283dcfeddc6b91876857a83057de727f2329720c8173b06c64c48d6b839184857e2da66c92748cc60c314e868c6b39bf642146bd62862338abd43720e5139e02a6ba34208fede34c714326231397d18e0c6de9bc3931bd23bb5a060a4563b39172874a667cccc2a753558e0bb642d33a4a1b97b185fe5a16b0e9b25164e95ea8626c8ec15034495e22bcd2548f63d89e123ba2f3a108fe63dd3b3c1241e9ea4d935e189e7be7831ff209493a72624e98e0ad148aa42a764767db884075e1e59f9c9e093b23b7c9e44972f77acb))
(br 158
(br 93
(pk 8 12 0x137d7c85f23f9732e3927fbf90d99ceb305ae726e5cc72632dbfd910816472e422e18a6fd913a6f7d0ba2bfecc61dce0a7200a7666672ce0160adfae71a18c84c539b3d90d4bfb1aedc89b0ebfad2fe728e392198ee56b651b987dd92630d3c6131ad6ca3862fec2328b2fe61555a55d946e6fff610af85a464eec0922f38e62609a7568b73e1c23288bf8ba4b48a2fb9c8c0b975a27af7f49cb31f4e6cc5b9c61b307df49b0e84020d712d9005874ea2d9e28463899fd7c47f3024eb5c60cae63aec1446e79fe2b677f0461785ce5fd86ce2a230858f39c2a412bb91784bfa35b7e4f)
(br 73
(pk 9 14 0x63e97d7093ae329397f018164723bf94f0debfa3bfc24f04f9d0d8c761dce198a9739b0f8230ee68e341732c2100c8efec2852f58b1a30f3a4e898f8be03617277d324f063bfa487279d7d2793a4ee1e3527ff16b9c7dbaae4d08c6e62f9854b279d19ce73cfec28587001cfc999bd27f2dc52782bb9d852717623dcd190c3190647f15ec430283885473fb9ce8d8786e61eff6f3b7a0f303c0cdec3cee2c6ec98a0b7ea15b2085b34bc798d27bfbe5f4f7231689e2f0f924c1cd0a07a78982c8e39fb85b8bc382a2fce71ec384f2dbfcfc16b64df7e16b66edcc01efc06b44f3bdfd1c3fd88c2149e49fa661181c34e84663a57c25f738e7b30517d8ebb738193c98bee7047e51d9e71974f26c3a139cfa4f46849c3675f23fc6ccfe064f277a35d3a263eeba744d1fa4f2e7d00606ec97c9e5fc0693ce8776ca3f17c073f93c545)
(br 83
(pk 8 14 0x670304c177f84462139c2064f0bfe1279875cf1192fe0b29bf4be17293806239910e106c925f8e65d7f32829bf73344854914918de130e30acd1c2c92e4ca4ffe21bdb81785ce0ce1b90f6e716521270b9dcce739c9a1d70177ee7c223184b41516bd2101f8a064fd9085190309ed9199d994127b6499cf38f5d235f08c747ec202b4fe726c3a11ce287381facce0b73e104f9c6411d0a4d0ce58b76f660468543264f1665a85d71849b9c7bf816e7257b316949ed1fa4f2e8a6c88c03c2237d456c98700fc47cdd88efe3651e1f0e9262ff6605bb1d4f5a1b4659a3a141516e4716e53344363983c2923cd1c3f8e6bfa5d0b85c873065177e438473970b46a03730278406aab442bedd57ffbf2cc5ab3bfbfa387fb)
(pk 9 14 0x727aeb8e639b0feac1238d1ae2e1b05918646762c5ba6df91ca70a4b949cc3b5c4916dfc0b4997725fc867f168d4926401a4e0b172d01646045cc12aacd1a4f2e431bfe1f5682e5a4b9aeb8b17dce0124e5a86172e1ec5deb90162e056601ab45b9d27c382e49c49e5d1a28bd2330a350dcd6823c91190e92d2611d50b2ec8ee6bd02cb70dfdca4e0075b0d1895c922c0bc2a42d0182a10fedd6e44f851b9bffd85ee2ec91405563e746430f640096dfc1ae74653d0a2eb88d7a2cd149d1317fecfe00e74ce28456289af90cce0fb64b584340d097e42670faa79361d086ccfe4ef5179c9e430150c23436339c173b03006739d0bb7bb1b9c367365f44f01cee280509198ac391cbff800e1f9c06852e4605e77151442629ce680107424ee281853d561b9b151ad8d0869e7336714649156b64fa4f2661c0339a11ccbf638415ad913d1c3fdd3))))
(br 163
(pk 9 15 0x7dc92e261fd708e16e642c18d016420634e52702e04fa176080b2ccf4b8cf0b8d11c8d1646a90107aa3102b48631bae8527ff1ece44c0b422e0105948b804a42ded270d7c232018d17015af0c13d733a3508494372f6cb4500c092c6c57b72c3849d2268a486dc8cffa4e33bfc1661530c03196e7c252848652c2ceff73a3f61cca1f03dce11383a182a2c658cb0fb9c9a1cfea82b89232dcfe216b2e1e1d70c4ab9939c609ede7e070d9c290b2743b4364cfc0c16ab8e61d5cec2162cf1bdce7385ef640f9ca1d519c0ecc4677cd5c7ce5ec0c171ec2f8461179749c864fd4e162e1b3845c6089b87427b30f5c42e74f54e455c851cf2ec6ea7163b7b65a2bb817dce857af762b1d936442bd65a28493de1ec842c452cff745d70c398828622ffecb39815b2f3ca58a18fcda58a9f81987c114815a7b843c3a8bdf9ccfa702b83a900752aa840867fac3b3ca5cc731e6857b3f8cf05407dc79a17dc503d98da62107c1773b216aab0a1058c714845caa176b81403d8ef762b38e5ee8e17f5ce3402fa3e7ff4b5c4708daa2feb0e2e310598a7faf80f1607eb9d874293dd)
(br 168
(pk 8 12 0x2344f257726c817737fc6861f64c3b9e341d27aa53aa914b45fc9f663c85afadb9e5c9f5ceab1ae7eb1e48a093d57fd9954b5ce34b361cbf264f421e27196025ef57e763b229ecb450b50bf4f2e8bfc0653d0931e40617eb3a7a1ff9d2785dd913c998fec16a14d953c1d83f45529d9788c56c89f664f597fe09ed94ffdc5a27b67140e7422aed99ccff7b94461ea9cf1407b211ee665d3ded8c6d31ff543917451967fd9afc4f57fb3c38166e53ecc064cd93cfac9e3fc19b3174502bb0499254f57aa3d2173a900c7124c92e587c513f64762282cf0ffe72651f40c73b2ce09a2d3aa0761a371e41e31a687f6125c872063e10ae49e395a20b390c8764f07c1464ec1ab81ec833b635e3b773fb0e566938abe4862d5c7ccb62f93903457b77)
(pk 8 13 0x61c0a62fd11b0f0c33d869ef72986318a5ef0d879c9233b033390642c5fa316788fbb46c3c38d06232677b81f380246c57bb1ab8c525ef642d86797d18ba423772d877f6c8d98d16c30c59fb22321d2b784695ecb24d986dbe1ff60b44d2555c8d354091730ee70511d87629872162b6e0390a3964ec167009f22d4d6fd8d08ff463be915776cb384623bb3531b65186346ce7c9dd1595db7aa134493347d6862cbb2fd0cc6aa36dd6b9118b599b16a872a672d190ade2d3336295ebb46c5b7c39558ef779acc8d4d8f497ef32a98e62c661ccfd6b6fffb17fd28d0f531ad02bfeb8b57f0b70ee70b75efe8cfa09ebdfcc94eb481bb387aa0e308f926f503ae2e93dd))))))
(br 127
(br 158
(pk 9 14 0x369c81ad18a0696086e88145173e9dc8606abb200fa2a6b416d5e9d3c1c73ce807d1007d100d851e9ec508860616275d10361e700caf16975a2742452474dd6fc131702f8465a37380f6984066123b31293f8120560c56cf9c9e229852e2cc21e987cd1c093b95f3f29fb97e27e146b6ffae7aacd4cf7fa06a4606b5c85b0c5311d8ec8747040d4d6eba11b2967d36b95b7a978d17a96c55f86206bfd717672d56bc7479f5ce774508e6f48d579180281c6a5e2ec80c6be7ec37f4ba321019a38632194297e97722c46c513fbd232bdee5fd182a3a2f7c55ffcf3b3140fbbb66f48c9f859193af7107cd9c46e28bf8827be2d788553bd5850c54d0e1035af60e5aea7544342bf8bb7f89d99d5f321af402ae714342cebefe6fde80c51ebc1523738aee0611e29aea68423b1189cde918e7140f6430b997628d70157764d7b08182e99406e6ec37f0fe4eaf0716611dc2c1a033c4060f0cc92bdc93f86f600e5bccae54f6407d7477ffb)
(br 163
(pk 9 12 0xc74d54cf3e54e7e63ed0186184050b69577c535af50494fb1c303d900b749e9573cda104061ad33dbe1bedb4f063d5496e7c3d965872f752422fd301864213854e050bf9e470b538bb2c53558d9e8b77aa9a1659844f3e98a73d67c31eaa78398a10333c3f7eb461e70b2184700f9e1fac18bf2a81d30b40dee2d270f3ca643a794d8a1d9d7085967aa573159e437e309473c8597747a9ce78da6d19adc57e2b3ccb735416f54978a32f3c5c3dd473e180ce5f01f95bcee2a1d99b19eafa729fce05af8afa7673294e19dce7804a50e11b674629ab3c6618a17bb3d8b4cc56798657735404b3c8fd2be1064c4257c315ef567483623ba57739d862f3ecd69be4e5b5066113ec9c5790b139d876d043296ce06210cabb7ba5c5829b3a83d15572bfcf4f472861b61b38c26553cef6479b399dec8f896a65eb176c681ad7b)
(pk 9 15 0x55d0dec3e46d572199e3486f607eb07b203767874193c236706a1b67298130f5c41b3bdec8466a30db29a3d741badf88ca78a10c0d6b6634c2157a60e85064e9c8edd5e4e96c6e2a5dec2281b6401f44a60e845b0697d704603ed851d3e0c40cf995f5cf74d08067b83d90745181a14193f9d2cc2ba231b24503f51b2750322f460d2e009e9812f675d91dd2bfed770df818c5ee999acff77f0f13cd9dd976c846528719de1b6160d45c2ee96c2dd4775d185dceaba13c36d561627fa63be147b39d8164346eed90936657fddfd51d42345279dc867b2cc46f729031987b03f504fa67517cb7230b781d1b69d709b46b5424350855d103557bceeff679f7c67b900c01a7ab59673ecd30f7a6b4116ad321b309e2133ec94c84dae568d9a6df06dcba81c68ab7e09d5d9093b25a1458bb25f85ad006b59f2bd5156fdd5cfeca6725f829e65f2aba576fd34baa397b9eb06394b03d90b3aa5b5dabc0f657e252498abc776cd373fb17f65afc3f6ee6763296e5ee2bed87d880a3b996a660fd5f681ad7bbd)))
(br 126
(br 109
(br 173
(pk 8 13 0x5d0ab4ed8ab4db70eb41c3a675d317219ad8ab6429ecb398c639e80c81c5ef9c5c85d9d00e32f1df16e49eb2fd6b52473aecc52d4b4f4632d5b9049fd7b0e53372718b5ee761e77682b393ed6929eaf62ceb8cd0cb73a58e739d8f498b889d6580b9f6fac6d61d9cda0661d680721d06f8ada30fe256033b4c143392ad6f9e45ac5d939d766ca593ae22d31ef86731df95ebbd9db34ba6108d96649c576af3b2eb15a32f6fac5ae76ca9e16b5e9e8416f440357ded8c3ad3c9877b91edbba757)
(pk 8 12 0xb1575b6efc02b2c425bc203278abec89e976c32db36c65d3831af6d077fb44d41d5f7f9c49cb40d0daa8cb5b0cb9b87395b4c7f9273cb18537ffb8382dcaddf16afc72bf071e3fe5a53abec84186f9c145d8b6be69ef4eaecbda0ab81d3d91685baf3679eafb59647b9c16d7b2e693d2ef4530ced9c8834d630e7f19a0a30986adb395a02e9bf20c78de9360c8eae2593d194927a43575ad2cb027d9f7e831c9949a738e0196a0d964f1687bb9e0d7ec59d319a2d7293b88a7ce13d2cb439c04b69e0e63ae2582d0d01d924f3413dc92c0f146d6592719649e687bb2ce40c14fdeafb3ce363df9db227a59875d99639035b7a5d87382e936ec806c605b95b34e72fb09cf346c6d5de89ce848c2dee8bd7bfe5))
(br 105
(pk 8 11 0x165a245ae2168088f49c079f7c3152732e692ec572e28cda6d2244481c68c7b62d099ce0d27e39dc0dc59c13c7717d1eff6f421e7224b6b49aaee2ee06224dbf44490ebec842dbce016d44968db7a33d126dbd058d2ae6126d22360f6b8b2e98217139d8aee0616b899f7f04f9ccf4d46ad3c8b7fdbd658df2744ecc1b7a00f9ca08980c7cbd65b893fd603ebfad030b49af45a859600ef40695c46cb265b7f21278a7ee6d214b0bbbd396281a5d6c6a5e5e6ffaff84993406e71b1850a698515bfa883659cd06fdd36cd86fe13424f6297ac531587619a559700cdae1bf97f8aad49c6d00d5ebab4095d39c12949f7f2242df3f84f2da7a1d7e5)
(br 101
(pk 8 12 0x8361308669a0b72e6ff1c9282425d3e19c694fb7c3332cb77db5c9303b6fd3f5733c63d76d0f7fb1b7a236f56c63bfdfffaa12dfe8cdaffaa7f898ed9cff2ed4fbff0e3ddcdce55bd1cf1410fef54a7ffcaa735a0e0e6e764ecfb7e96c8c658e73e9e7380bddcc89cf18cb60c745eee76c9ebd304fd7468a7f4744e5ba2cba7d3d724e1db98fff914d8c05ffae62808ec7300540f89c50b2ab0a880c6a2416b0e7fb1fb1a1ddea100672e65f90a885ecd00f497372bab4bd215d27873f2bb8a6d39d1cda0e7b92cff25cdc52100c9aa6ce25b24aabb3396b6d3fae71a29e5526c627805694c4c8c9aa6cb30f382d5e0711c9b97315e5a05b44fbfd7e5)
(br 97
(pk 7 11 0xda3d75e4f19e42b6062bd8576febf27eb8f73ed321bd03d0236ddde90f289f1a21098086cf9d735cf902c3a144832ba4f1cad0c975f38a6307d29a00dddc8d842c672317caedff5f9527)
(br 93
(pk 8 12 0x33a9f1561a63eb5ae604e41fa2d1c2f5ad658e7bf5fc835fd197a5ff17d62d0b5191effca0c7ea3d7fc2849e283ca7931390390753b6b409049a7f0987d6b59627a5eb86bd500ad01d579da9d50cee54d6fd1f5b59ccec04c6b415cc731cd8c1cda26373670660b72a6b433b21d3282b2c1959cb49f1a611cf4b5caa7880ae77f168063c7b918cd3b577c058d17f026355d7070e61bd22347efb5c093144ea863d7bfe43a6b899af2b968e759933e9cee7a4237b93df3e44c2793af7fb479527)
(pk 9 15 0x16d9cabe10cee5eb0cee446cff5e1cecb6728f322daad576700e67cee9f0ceccf6c9b9176ab19731f47f17d6061cd18c2e7ca421be639daaee632bdf5b2c00e9f5fd0957460066e2afe2103f59348c672bc857a857d3cccb081f293c73015ca67384edc23a6423901d4ce5cbab9db9db084557b91a9f05bdd9febc2e79db2c04dfd7e4fd71a4c4bb7af68ab6f7dcc9e92c5e90b897ac5e50301dae09ebc70f2f4c65faf6988daa790d330e968f31d2e60a5b1ef7b3d1eb3deaa0c85c460b6d521bd18b14daf560def281847f5993b0457838bda7c2a01a6f2860dee769efae875b45a9b055653da3e2732defebaf29db21a08074b1c40b05b58896df29e068ed03d312dbe23ed53f591ef153298116f53da23a9b27738ee7f4317d642e22f4e58a07ca4f8d0024c53dd1bf03e7655fc51a05fb97873b2605b3d2f7f53e2fe16fb74ae4c55a7b6c8ff5c83d5df1c89e393e864679926f17253f1b541c195fc9e85c47d097c8160365bea3c2304e1bf93d1a251eb7630e76337f2607df02f3b25c8f84176bfe77849a30177e97c32b84647734d02c8ee65791d36fe97c292e79527))))))
(br 118
(br 117
(br 107
(pk 7 13 0x29884625e9743593db5dfd19cb7853d7259b96fe2da9c09b330b272db662add39086b97e852e595f096dfa7a197157f721f61ca915757db629086843848b6629a822b7225704e18f7dbf2cefedb84686e58f2fdcbf57fdf094b79472a19d41aa6943bdfd8b18850c4682bca314c66a9bafd3950c62f2834150c55e86b38add42906f44a7a4bf836ed1b903)
(br 89
(pk 9 13 0x7539085d28d282fae6ac9ac37f2bc7dbb6cd24618b5eedb5bcd2877f19f619e4755c8373ef448dcdb3494169735619d0e6b0dffc433b31db019db63f5d43188efe852bf174867fbd598afe470caf7d6795e46cf86e5b734875aac667678fac623155d4c61563ba83296791cc58c628e180713505e2e41a069dc41c2318f3635d18563426727509835411849e3a34bbe5ea988ad286418eb7b34bd2319d599d9880e4a6247be00dcec990b4d16d8af520d189f55f6f1446318a9e2ea16fe8aed8d7b38c6af8d6125730a6074a6364e7d57badeb90475e439b5864539673cc57de8df43777d5b6bd51ea5bf8189bf403bac86d336ac5511d3df08e9a6badb0bb0383daba386318e526977c3147a5bc4d9c46c563d37f034c2e64d291567329b6cfc26d4e606e4e01b0a3c018351a5774b886a426afb65042689d1847e06b657a30d11188eec5dd7b091db0d16d196dd6aeab9bf)
(pk 8 13 0x104c77f14dcae431d3df4310b174fd2d9c8511f67f04b1d5bfeb8af78a4872a6bfe77751e5d83353cec1c4ce5cb025f2538dccc34d791dce2fd0dbd519da503012af4a4925d5e4776d8cfbaafbfeb827be33b94329846af63bf8a5ceb95614d0b8eba62b948c56539db92ceffa5ddcc29b99fc39511d733bb04f7c6372b7821d59fdf2c60e398077d39ddaa08d9e9818cf5791b1acc294918bf253754d9cfa01d310b3fe403539dbb98a7cb9052e70a4867a9989b9a662be7ecafa41dc9492e5482972746dd533ca37f63d7bf)))
(br 109
(br 106
(pk 7 12 0x7d0d032789eaaa4e1f40c9e27cfa22ae8114cc9bf4c9358adc51f46727ad1680f3ef45b2918bf6a89f33d84cf01d581a6d59cc7355568496378ebdf823b3e9f857401f08b7b3bdd78cad093865698dee7a9219395eb6ec49339be8d5ae4e0c98ad3398aa7615b64ed7abf40188ebb14db7cf72711c8c32a79f556c373)
(br 187
(pk 8 12 0x16fc9381b06bd2d3981824f7bef3d1e37e9ef3b18b40834e6aa069ce6c5c01ad0ba5867ab97607b5cd7e49c735535c27ce7362eb789b0e75733b58ed8f1621700d3d051193d4786e702e31caf57dbe22298a352c0d27465b58d6de832d385b558efc38917e9c058d3284807bce9cc68d030154c49430d014475743a745836587b18e0d9639d2bed024f10bb5eab1df8630d19dae650a6ce1a19e0dae12064f1f18d680a199dcc0383234cf7a20cb7332d812bc5b7a4741d3c2dbd2191b7ae78318f3aaa6773f70708ee62d0d739cdb7b61596de8563393e0c159699dcc2b13e0c33a3496565b7beec42dbd087190332cb60c4f4e1d052d16c686557436373003832d67bfda03c8e01aab6ee2457827c965a643556de2fd)
(pk 9 16 0x7b15b4beb147d6103da24e32c93fb9a42ee7e233f08f7cecc4ce7dc20633b3736ddbafc7d8d62e6b442019b6feae070b43557e88c5a176d318f11d8bf43ecae5b84076dcc4f9b4c6ba4933bc4bb552573ed5bf13dfa4f13e5f9f408c6cb156fcc6dad62453b2d7e196bfa74f41d2d990327803a765afe7f196fa561a018c77e65f3892fa1718925f4adcc279f6fce627c235cdf4090c65745ea0c0c63735d8d33b431955c4f61b9a56584f5512d5cdffb6d680a47beb9c1f032784f7d65827fd13e0951a06bfb646aeb2d680a4919662fd4ae6c9cab8abed0b8ab6d6df8c61876d5ed9b79dcc9e92484235b0c3ddcc8d07b6aecbf119e5d318301cf162859633d93a68892635dabdb7dd7a6043f4ab214fed81ad0035bd71f27a5a629681fd278454b4f4b418f381a9c479e33bab988ba0e73a9d3d634f189a5151eba16585acec0571d3d1edaedbcec61699442a06738cb3d6593d27a9212b68199e6c5da5ae8c76d5ed97ac75b31d6c55d0af55f4f076d0145b7a427bdb62c5fae7eb)))
(br 105
(br 155
(pk 9 15 0x14dd15d00d34ab86aead13569ec2e9653e5996cd09e5b4c9fd3f7b96c9e5beb2cd545f4714566f7cf17266792b80826d70d478413c9b3c026247afce67b5c1d98b5db7a733d8463ae062498acd9e2ed231d7789c4cb429d71a75ddcb47a35c53c9e78874739698f44cfd28c0fd62141e920b940c98c701019323cf061fd1fc9331d7a6841ce0407850a9c1f10f485c3e3bcf027850af429f25a793cfa63e464b45626879ee51208d0d9895c346d0503440da7e57d85a704f47e6d13e571882f384f3dd895743da063d8154c7b07a467b490d4327576464301fbd38861a2343e727360c21b96d35fdd1cbe2ee1e860f27c2868e24ebb5987a039f9346679f262bbae4ae0319e67a202bb570956c300b680c0ba1e111b3fd6b49d50f6bb067457568f759fac84db4c5f17277b7f)
(br 119
(pk 7 10 0x1ce46aa62cd3925c271e2d724e925ae5991f9300c8d8ab6ffca0c97fc50cb95a2aef99a02cf5f283092dbfa3ce58bd80d260139d9330466bc4b815b0489fccd156570293b32d1ca0a5a032e598cec9d5a7efe35d254114fad2d95b149b917)
(br 185
(pk 8 14 0xb734ab7f36d32db0fac5b5d9cafe4f1c215fd6c996c3ebf97ff5d5f5c7ca51571f674320dae2642b276b89969574a13f91d5dd6b7db013ef75719384389fda5ace3f4c7b430f7ae29ed3d89f9fd063dd8e87065a13ece3384d57a68616c318bd8c3f934355e9e7604fa31362fca5bf9b43b0779d936275e3216898f82663d1f9421333b0340f4fccdbc53ddb4da5ab6f76784d5f8b5421adf76bf2dffd616c327cec85a662fad6b693013e8eff0dcbb8af4fe5bca10ebb3d07ce31c4d9c26d3f58c8ce0d13c717b4dca4f7d65b8a9eb2123106cc42eb84966216389acf3c1cb43666783043ca04a2beb264ebdd8ebf3809a613e2ff82068a30a09a6ce0c89e7b5cb427fd6ee3e4f)
(pk 8 15 0x42bf827cb71413bf90b3c276f1cbf8bfadef9b6216781b6d7fb0a913ae024960a07b8a024caa83bf8ab8ada0335eb261baa81b351b365509cfe83bfade2ff8a2fe4f0f2da9afe850fe42bc120eafe770518cd81054f96fc56d263e5e94115856c55bc9a1b9b317073db62868c55fc24f5a9b95dc83e7b31f14fb9c9a4db642e70d0ee0db6c50ca15fdcf663e17fb313e535fe0e3db7009a7c3426336614153b3a7e3c73899ce13e595c06ceffbe4f))))
(br 89
(br 119
(pk 7 13 0x7d26ad145433623226bacb2ff1e6100d3797e93c728f9177d9aa663ea4be5769f010fe73c26362bb7fd70984c27354cc7b722a4c465db61946ae80c5be8e1020f4f8c49a4cf61713b577d2a919307bfef82b6232158f75e13715ec97e55334916c9ac32b991be0e8cbd5fc3377ca1726191246797eb9)
(br 111
(pk 7 13 0x23ccb2e9a5b1123e01edbe5ae96066d7c811cbdd328c73db68f730e7d14d31aea7acb27aba215e89ed3ec62bc080f5edb4f7140cda067b5894fb9239341f94854ccec613323aaee80715cfe8976783823077d429e818844f512c6cb0db851d9e464780e19bc7ed78449ef2e053d3ea9827693d0198a3637386578c5059a65808c482099612064f)
(pk 9 14 0xcd78460f0df43287f5f29a72db86405bab788cc34fbd6ba9a7d73bf56395ebfa318f08c2e6726fa86e6ec321333b19af675d19daed78db99aa33b758cae9f5ce1b60cec9aaf6c438ca18fb383e2533af486ac4fe479ddb53301d8a626107d6cc59f3ba7c118fa12ae638a11a7fcec66dfac323380733e76336c9a1b9030320743759ca5086e5122553e24aeb97321c21901a8d0985a42367e126bae7eb658d272fb840d2de19a2ea3bf80faae7277d677ae683e9f5b70db6cfbfc231cc27b9353f33eb33996d9973d08e185764d96bf47cb7fb445fc8dedcfabfa3d897a187dcc2ba8effca4f7c7ad8a18c2c404f08123e5863132cb0cec57a339900c3fa3950a23a1c395dcf72b809943720493d770bd0db448c28e58a1abf776706244f98a466eee10ac56248c27d63e064f)))
(pk 8 12 0xf2fae33b39aa0082486aebd980afacb0e54d8c07158b9f2fbae089dac6176705c0ad7097329f3e5c88f1f36fd6722ee63e85c62722915fae57c27d03b485c39eb85c2439face657aacb4b1cf7e08d4e4e987da609f25b9a7673292b9199c14e3df657b45088f7da7063e8cace236fc789bed31158f188a7d9393fbd114b9dcae657bfc23d6cb599080a0160ecf9cd71190bdc47d765f2dfc9e2104d6f31d51f4c7548424aa6f9378813d96f9264632df20795c2de764df25b7d16fec6b49f3ae0f569fe88e6066e65b6bd3e0eeb0cb00fceb957140998d5d72ae9b44428a7fdd9e6159b9cd94fef804461303575c5c30f46c5730096d8f7cab8aac79984c940eb8383182be98ae7a44c6165be93c236323ebf2dfd27)))))
(br 108
(br 109
(pk 8 13 0x16cd2696839061385b31cfefb346152e74184ef23a36c028ebf41812f12d0aa6a5bf766696ec40327a55068198ff605db01e782a83ad8d6c8b492fac7343c58e7a13a79fb7f106e0dc231fede35b20e7ec8d9eb1ad00eb634060b5bc234ccaa035b2de1e886a2dadaaabc20e630d3ef38069d6ca7a78c6cdcedcc2ad4f5ae652aae700f552b82367e1077dbade882adb0bc246b52b86dfb9)
(br 158
(pk 8 14 0x5fc8d1e2ff8463f14697f05a5d26ece83976bf87b1996a9e739aa308d73f47dce7a7deb1184615b762c4623bb73b989feedce9a472e3dd3fb2ca794fa7dee7b97fd536ec9bcf7a19388bce0b2fa6a4fb89d227173f8bb5a2d73ae93d1dfc984d7a676e6149aa299d82e5c8e5247dfafe8d00d7ff1fd803079e3564551a5ea5fc44c59357f0e60f32396a7c0f4755b9a6afd2f852425e699034644c16272e13bfe195c5db9afe5faff9dbc51a8d6b9)
(pk 9 13 0x318c6c39dad18ee8cec08cdd62d84bc4c631ad9a5b04d6cfc06fe18d2f7f09702c39dd3e2aee7a7c02cfbfdd9d095cd4c963264f4cf5b788b78657e88c3f6ff401b270b768b6a665733c0935a18eabb62aed9496ef59392ef125f0caeb7f6e40998d9b997f452ae1ce6b18391cb2dcc5b0bbf39e77849ad09974ee3311ae6e7f51758c3c58d76aadbf8bfb994f9779c9c791e7724b642fffb1873b27544902c3444f573b29fe28d735ae41d182273d06b609c2257d3c66ea9928fba196039ebfa5c22408d5ca2839e76fb77462a00f854fb9491f6f3a29f9d478397e614484e47575a2e0c8ecf2f9310c4791ddb023bf730bc37ffd839858a73f0b9c44af56ce664760668dce1adb631e2f59e4d16b4678591a6afccf44ad3511422a0ef9c2399f2071676e32b52446525b0bbd2fc4a77aa2480bb60a8aa1a8f3b73c23105a5d9e53ef569dbfedc8e424b9160e5cd35573b359d7b)))
(br 158
(pk 9 13 0x5993bf84d149261b19ff166c37f09fffec2ff851b1e4ea68273b5407b21a9490afe5ff15140b5d93118a387c3fff21cf7fc38bf8a39c6cc5352fee73a5fc11f334edfdcc6a067557ffdb1baaab3614b92e926a01b08c8d80d634b895d0af11b1912e278525692ee712eb7092e6a8a0594cd1167152d69c55fcbf8de43a01e29cc1524cd1af7881b072fec54718b9d98a9795d7fd285fd8b462cd61228bfa3aed69309262c6cd2d125c277eb70ff8477f2d16b14151682c8d4e12c2a46171bfb01bfb2ac92bb5a1138b2dc8e5cab2973df86714d7e5c88f0e75e4642cb04d9f867ef937f62248c4d5b246ad9d08c326292e43118a15cfec8f188c90ae515dc31052486a8a31230b7a9fc232e568468d6230fe0b9a42e173fbf97b0ff26842310afeabd6e80c31428bce01974ebce235f2b4f523bae60b292f91988b7e461a7919689f76fd9624846b5cdce22bfcb65c1611d57f86a16268a5b2e470591dcfe5c8b71c9288c4d691f0b9c3968c1eacc1eacff645af0fdd993c314723135b85ceee2d1856b13fcab8c6fb5f93fb22848555f3df9f331198cabcead196fa5a4fbb7fd7)
(pk 8 11 0xe884afe131e424c223bf666b3bf8b879097518992eb187e4c24ed52aa3070bdff49ea5facc0a336f7f29e5b09b2d7faa029044efe5fcc7928c1c0900dfd922e75d705b67ff8b8cfff420d81ab54f0570542ee4833243282d5f6dca75689457b12492b926db9fdbdbbde82490af6e449d73141b1972a0b0f552e26e524645cc3a1ff0e4732e2e3947bda2867b2ffdf404b0b2f5c30adc63544e6d1e2e06ffc079d0d588c26226cb7dd701e3135eaaddeaff9b437430934729149ccbecfd71486a8e4ae7f8ad273dc8cf1aff8cfffd702c95f3c164735ff727f8cfffd70991a95c3503fee45ea9759dec8ccbbea067853d8f00f67e2b0ffe09ffeb8556baddeb7411d89a86dafff36841165f144933c0b4935452d72f7f289)))))))
(br 117
(br 169
(br 173
(br 119
(pk 8 13 0x4d1933f0d604bebc012f4d3b75d1beb4491caed6d7aef986b5dcd0b06cc96272ba8c57aef995f37949a7b8310e8e436696bdd4187b72d78078c57a318dadcb7726cc316bcc4c52fcbb9af311d775f2a3cf0f9f5af97224b95f23962aba79fca3d2ce396f8e5c900ebb7ee875df80f1872b1c90f7e63ddfeb88e59bbb9af4a09e4976e4d2f6695d978395be6391cb4b25197d789284095193df2ab7df2f133ddf2b96b884d6044225020676949a3df157caaae56b96231d155858ecf9479247e901697e592256bc2d6b97bbf26cb4cf9545e0ee5c90675d9b6495a3cba04e57c97e90b6ec494788cacce0b5b2a2a85adcf8492f2d777387187c91ec5fbe2d2517ebc1e1)
(br 113
(pk 6 10 0x29e930e021de4ae80b0bebd875a01bb921ec465e59f7f88077c0578e3c59e1e9c318e17ec28f317d78e5758d6f6171815bca8371)
(br 89
(br 118
(pk 8 12 0x2998c2ae4ccc607d62148c215aebd74217711d7b3810ab7d510ae4f5feb0af7742802675522477f8748bf77a9bb8ef19bd59ca6fa9427683053115a9a3671575346940cef134c463bfab8bf318cd1fa54d1f88c4af4d4604f94d574a8cbfc2078e1a3cc5acc355ae8468627d284cc5f84cf2361f584754040743ab1cb012ac41c23e557186a93224353134696fc35f1cddf15423ab84ba2355e1033470eecc7cfbf10db70476386bbbe046778a18458a283caf5b6e08fad0eec2f4361d72718bf5413963eb18b798c1cfbe2db8b6940ea84281cb78c3ca0743f101df8ce33a18189f17bbd7b9)
(pk 8 12 0x71fb91aaf4d7499c6c44dc70ee94c77e3dce346c638fdc06e3477ec7274cc46398aff8eec304fe5745fa3628888d8a224c5d9311c3d3d20c70cc22cc2860377e5119eb638b02d1957099c55016117eb6dcaaf375c82bfd71e018eb5df1bc5758d882c17c6792600d3b7ac22c50855d637ce1de408ec3cd163c963a40bc98b311288c2c998df8c7c4250225bf79a6f1ef98711e0c035f806e3f34d4605aa88f367e61dbe04a64df523fc51a7d9f42f8f13215300c2c7dfe1008df78a353054c953eff5831f984fa9fb805e2ef53c38aa02e59084f9576fa27157e57ca147181a68d2c36b))
(pk 9 15 0x21a98c45db461fd21886ce49a600c56ee90ac9075c082675d24be6ef4b88c2cccacaf59e28e4af2bc4fc37b17927c0fe198ae48672f66133b14f7a433d5538aaf661f0f7955873317c5643f85389f86fa1b22a7babe9c2bf94bcf7874b5f61469257b1edd62d17b666c508f4b3d50d62c552b12b7ce5eefd87c212df85787b3f905f0c86f61b6bc1bb81998b59ba6fc789318531d5e36fe63153bb675563d3579e31e4919eaf79b89e6e8a68f86536262b8883b0a26880796e98711639873111bba64fd76af1e73fc514cf3740b5b7e2a2eca6f2f11c8bba393aebc5243334754c38eddd66b2797a913ddbbfc8bb54359e70ee5bb175ac5e484cc48f1c6476293ee3be12816094f483f864372058111dd649f0591f49878777f231de6f724fddc38301374bdf58bc1339bbe51882f4d0155620187ee579e27953bbc3b5e4fd136a6c4a6928f29803c678a53397a928c2d7bc4b45242178e3ccec4f2d79223cbe8c0ed1853cd6768a511541f0c2bd4c72ce7e858f6b860f6e4183c7c3df1dd5ee5ece35797e09ba12749eef35784576aa1ea0ee27ab81bbb0a299dbb8c23bf2138c5a2e3f5ab81bbf283d763))))
(br 168
(pk 9 16 0xe50b5b13fae8b0df9bee26e4934bfc6ba722f956d272db942c7aed93c03b671754f6b62bd1c9bde578be549cca077c621ba0133df5b9485c426a639fa1b1c6e87b72c4f1cb0e1da8f788fc90e41c3bff0d8e4e3767f9f395543b1444f0fce5c9393d84ac4f22ee489eaf0fc3b9850c927f2857e4a8b59efbca1d1be1d9e54456d639e53dcfd8293d98f70ef24cf99dbc4871dbbb9567f745772e1e92addf1ddf4f2215aa144f7662d1ef18edd5e8a727290e4f1ee395cb7eec4f9a55b243627944947aafef1ec7b13cc93240ee4375e2bdcf8f28edc35ef9c50f3f1ec4f7f86d921de08188a2bcc9d8e491ef70296abc1db86d5e938eeaf625a8a08932787e1f5893dc42799f1b0f18fcfe4bfc761761efbe49ee3289e7bbb8c7e9db90e3933f935fde2a90e0ece35e8a3b83d7127b270464b59c4ee3ffdcc939aff12bdee87492f)
(br 158
(br 119
(br 106
(pk 7 10 0xb3178b66e1c264601acf6a3d8bd152fc5eb566ee0d993a4c99fe7ebc179debc5b350e05eb493b501c4c42927240e26b42d268c93be26e1e2dc3895135a2fe6d111acc8e0be2a0bf9b447fabcaf8a97944ca2fd2ecce545e26b5dc0587aaf2332ad045c4a32fcfe1)
(pk 9 13 0x38cab1848e7e2c8e7fa1d247893e3be38c5e032d630c6f6e248cc26bf245a4f1ddf20c692d6bb93a4c3c5bc64631cddf62211bec9e35b98a1686148f07e4418f4ff929c616abc94903f5d23f48477d93de1ed92a6623f4b24595623879fbc97612dda32ed8fc6249193b16b5908f9265c22dba157332d44fc62c63169c646c776479a7cb0abc57da2850cc19ebc289970cd136a777cf8c781734478b08b03ed1dd91c31925ad56bf27489ffe80564ef90d96a288c0555df2630c9c413e58c24f3762ec591c8e7f923b9e25dfc82c85de7f049f935977b44b44bb28b59dccb87487e4cb32cd545abc00a031ebb8262a4f1085abdec1637c583daf031dd8556fd684fe2d34456aefbc7998630da495746b40bc2af4fe7c9dd24af1ddf20e95f9f465ffe23098b35b91898097b7bbe330aa85ac6128f341efddedc8caa46ab93af1edcaf238af026ee7f025699fbb19e498bc9d7))
(br 113
(pk 9 13 0x772d7d006af19fea15e202f6af13ba17ff48160389981ba30a5cca026301ad019fb80a144c038101ecd138b45a2b4713098268fdc7747c3f85ef70e1ddf020e658f2ccc39a40e2099400d6cfc01ad2bcbd18b45bb53dc1a3ea050bff0c2ceebfc019ffe9fec7be46266305becb91fb84dddf50e099c280a3a78eb45d10bfe2ed3e6326d6157928c4fc89d1b8c9a1c1c0101b1a304702c69f7e62f08c2c08c6062f97f58611c5feac70f5633b81e9c54f5535df902eed5e7aa384723f508c0a1d5e0f92798bcf30b3cd1865ef17b384cc0401231ee663ea1cbf080323329f24285705aedd8cf90ae42933022f975ae4a63265fd5fe4b9dcff11c25e00d31554e5cc97cd9ffb183ba2a3dccca6f910fe01115ccfcc5ec60bce32664c17f6e10aaec902c72eb75cde3cc8eaa5f4b8bec60b79fd8f2e060aacc71aefa85ebaa6fbb0a7a887ea2774f5fa43216e915f55743f518c9f4e7f127df709a5576bb18ba87eb2290c06e32197f55a045a011780ef77a995670c0159dd085770413b935ba4b3099c8823d4098ac9d6fdaf71)
(br 107
(pk 7 11 0xb30eeb342852ed38a969132442ae96fd0073f9f56bb931872dfab303355c4c5bedd02f241a25afa122ce2a30df8bd6bbc32cc611780d6bba6b908d2a3c59815ddae4c23865600685ddae31d9d3043ac3f4035364ff58ed70335c2293ee4e4ed102945ef58df0746d41d5d0202668e36942a9bb88536b364fb5eff0ad71)
(br 89
(br 167
(pk 9 14 0x1193fabc86c76ff1d500f3406d601005de4fc0ed746db88e4f88d5e2ea9760275b595e24fdd83a025e9f605bbc7124fb6a770fb46130711f1c308757ade232763ba1c1c3ba4fbea7dddb90d85163cd1124a7e165d8885f799987aaa0742d1e96715e4d760889efb2593857cfcc70fb075180610eaf1e83ecaf35d0e0ea337d92c9ea87581d6badce3abde03b6a7180371c315eab86fae41dbe6d75db7219cb5f1c554622e393e05284d5e0614487f74489d5fb5f107426d289c1f68cb7772f5d2eb484c0efa925d69770995eab23862ad5eeee5a5c6d11c999c31cb7c6668dde2f866bb1c8e9f8809771cb1d27dc5c3b54173ec0c2f8dd1f51396fdab9098af5bc2b7dbb72e208fc6986627a592ce4d7f8e39fcc4af5d0489a3867fe9119e46703be9331c96b0020edf6b910b05aafbc31e19cb5c375e8d2e1)
(pk 9 13 0x2bcb7778af3295e1ebb95e4369038344ee8707518d621f35533335aaac2954d60449f02ef24fa307457b8b25de21524195ad0caf4fe860ea3674fb1e743a5785d5f595408cfe43d53dc2dac08f19fc874910de3768e5c77a3abc9211a14713bebb10e51dee020f0e913d7bb9951a1c27d8ca21a6d711d87abe287f771e4ec3d1bbdfedf777883a30fefaa444d1a662149fcc3b3458df221889a2707d8251995af095e160bef2182f0f4cb5e0f45a32a87d519ad65526b58103443d6666314c7aeece21d08cef3270280fce53b42fd23aedc6463d11d7643e727c431874e5a31e82fbddde4e084ccfeb6ec7021ed311843e66624095e03e65309bc48503b888c87771ebbf5d29565ba7ec710e094156317be27aa6b0227ebb03a12195dc27e033f9310a9b0dac584fe86d6043be396e020aa19703))
(pk 9 15 0x11e0264b4a4d0e89a46f70b57e93c4f13cc30db255f1e3ec746ba1d0d5ef5faa283a693dcb7429be8672436ffc873848757a4e1fc42af429674f4b5ed12cc2df0acc7a4fe2396f8458c2aaab3c98e9c390ce462f633acdc4e96bd79942ee7f579890fa4362377c30536153f7d6b90ce4ffd225397b2cc5faf5e7d6b8d74af62c1e92e0aa103770139203f7a8ae1fd0d892075774b5c5797b1432976afc2389afc5d21863e1bd8af0199de105b0d3e0185aad9f4b5f614251eb3f013f1e8c3f86f6599ff84b361a7ccfa425397bd7f904f7c7ac37b7f86c3ce29ecb329e76ff70e80a03a7cff67d2d79fddc93e01f8e7f00947cfe0ef507f0ce413303f182776e30ff24162f779197ceb0beaf6383a0a59abd557627f5f578ba1d0235be9abcc5dc0a062ec5fb531d27d25666b550448d669f774f95dff03a457b9118264f8469fc38eec8ea9ac139296cc46af12a981bbbd9545eb32f85ba7e469455234af6ff17818145d81d3ecf96d52924fb755ee81d763bf)))))
(br 148
(pk 9 16 0x51115edae1332a9b728bdfeb5b1d8c43071c72e3258d2b5810c621d25af5a10d8dae0c0a066496659a174801f267f670c47bfecc768338e7cd71940118ddf590db00d0d67064f0e5bf6dc63903b7d27b4e3b38b32dddc0efa31d6e7826ad07c783862d6b984fad702076ef5eb3278cf59a8b1f4a113fef80f0c53b3c442ee8042d2748b3c969325a588942e1bd90caaa76108b16cf49a442170deddc047090a4cc748032662cf0981c885ef9359e16264d0180b1806038177a586b5aefcd73e4255a7b0b7fc8838af71cfec5338c5d2094096cffbed6308510bc33fe96ba12600b17fd1e136fa50d895fe1b9fc072bdec358111f5ef76f247657822b7085a2dafaace088f9d2df5d8bc22d479debdedcdf8479219c06a8233fb5876ec28c59e2a1d22bc42da29402c5ff30a5d6851bf02e7fc517e9ab71d9c072880e8b1c49dbe2a3727f9286d66c91de1d27)
(br 178
(pk 9 17 0xccc06a85a05ac35a4ea67fa99e2af5d721de7ecc30b95a2bc8549c6d4c1d97663aee7f1698d7e96b2f14d8caac3cc246cf30dd930f107a0d7ad1ddae63a9cf425a618bbb3ad27885612bc8de2c368857b3a15dc30c9f359215dd9d68d7638981235559805548d66869e91ae855479015ae57b9071c59c13f5e9cfe00501c3d368c0200da3850e90b7630848c1d4c0ebfc8af5dd50af73559c2153b4449f0385b96967c2b6e87191b189e2d4f5669fcb499ce1fc16b93b8b5eae7977a6599758c234f5558f49e223ba09b9c2b42d72ba93838482abf44e3634ad25af7be099eddc269389fc765bfe5d00862ffbb99401bbd39fc7f90aba8c3380a4bfcef87e4770f2621a236e16ef856e96bbf12700818ee49cbb57eb978df690ee37ae15e1e8d9783dc5739f13c06dce7cd693c54d735c0827d78baa79f24e06ccaf0e73e711ee2835abd274826a6d7cfff83b99d36e467279f1b2f9fc550172d20d649d2810306d4c3bb5ebc4dcb48077ca630f3964c1c61776bd7b897ad438f61df3e1ee03772edece993dc43629e7cbfbbae0188cbca679278631e18e1eaba5537bdf83)
(br 193
(br 118
(pk 8 14 0xcbf5ae31b33178d2075eb3438d64058c0735abd4dae9450eb180578c0cb9de020090dae723d4a38cdbb481970343ad14c0c7d0317d78b40e7c2df74e35bc1016766777826e89eb94bf42994f8381bbae1764d190a7a16f47748677ef85eef4f74fd18ca6a22fd77708e1a4f9c94f5c2bf1527c8f4ad95eb64391b915ee5be8627f86d7e36304e98c7e3218657ad90ee528874d21cfd6bd301374ab2357b90710c32bc7d135dd7db0855f8ba50d9cb6865b21dca54fb04695777da426b6ec7e32149f8619c19f6af07b6e70adbf)
(pk 9 13 0xfae3ed338c2ded2ae8e34a2343038e5eefc5eee09b91cad255d49c230f4ba1ee48a6e41e939fecc5999dce288d7618b3f57bfdc8389f8be1a9fbe1c4fcc99b261d85aff8a98e30ada083836facee527cf8037457a1cfc04dffa949f8bc4fe0591e967bf3290c8a4d0e7f6fbe42586a6457b25c17ff99446428ad3d206ee22a772613df129ef2f0c0232abc8d361b4b258c5386d2df7713e19f4a190e5c87612f1c6b6c44c0b26fa776393a6132eb3b0fce9001e3273f84d1ef88c04460216718591cfe9472c870c3bf5a01230bc5aff5d024c0bc91fef74285eb3f1d23dece187787cf8579794127927fcd9fe3b009933f3fc173ffce9005e5414fc9fa823b2d30ae9c616b646025a97245785cfcff78aeb0fce908dc6977efd276b))
(pk 8 14 0xb02c7647928629c8c9b648bba2f9d60293a441c35300715a3214c43b877e62988af61d851be2c8c073f98226217ffe6ff4bb90da497098c70f1c4112f922bd358c31cd2397860e2190e32d7a5ddc2c260198257936704d198e1d20b1193df0854658547bfc127b7135346e59340616c661d3f8c713530bc2034602961dfad1661774070bdf059ff67a4a664a0ca7c3a9d992eb3170cc97f8ef3e34e28abd3871beb6c557b4df966ef0c75f370ec4ff690562f24d26964d7e1c7626810b004af51c9b313f9fff3a47ca5df2d2ccb726fd064d27)))))))
(br 173
(br 118
(br 113
(pk 7 13 0x77ad25853aba33d5092c71aed577df51ebeee3a70e0cc2237d4f5a70ddf54bef315b1479fa88e67742f3145f1bf4e3798bc11c2bdef26155d9af5746b4318bcb618628cee8bcaa2f3b89add2482c52dfb5e3ccbefa2b17a9c318a5b5e5f16e385f874a110df7d45dd37d5555c5774faabc783315bead16be89755e2b756f08a9f181e5)
(br 89
(br 167
(pk 8 10 0xa60e311e357c255d8caba4f98fd7516d578423f61a7f19ea46a6a6f5073ab1dd14c2613bb238408f2a993e34bbe5da5c8c034b82a93e46428cdf51f5e1193086ae4f90b8748531e38d89ea9b4f9512a5dbe4de30207e4d6107e0e4d34b8d0a6f83a3ab864b88edaf4af0d1d64b82a232901e1282507c40e729d56faf2200cf14652ee00d195e78a32947f77de31f7c670c85e575918df078f33c7d19ddbad58fa16f07ec5b701d78bb03d78e5862a7e2f9bbdfc237ead5f0eab9)
(pk 9 14 0x7b731faa600ec531e3fb5714fe35ddf2eabcfaaff13c42b98be4ab777dc8ab95731faea2af5617dda983de5c1cebf67a0c68ff8d8e2f46cddf05db1cd15707a79be47d5d1d58a6623f59587062aedf86d271956473d74f0713dfba53c8c01a384eec4da791f1d5c267adeb4f11e6efc30992e85d32a0078d2f0da63cf300e9e23d795f342bc8e5ef377d3c2662971e35e8d6fa1c9f9b76219855e0f4f1377da64fd595e63bdd76af6dcbab79378cc75d91f7c0fd1bff48c7dbb2ef3305447860351c63f42144ea9df4d79848d5ebd30af55ee4e2f434bdef770ac4c77a3b11849ef88eaf2387774f1f4af86db82630fe4eec8aac8fbe05cf28ab23cf23a9e2de0372423398c67663eb33d50ab572e4bbdd8a46316fd5f58121ba55aaa7a679491c7ad573c8e053ddf08e9e070c159890df7d6ea227df3ebd647aea6239be86a694ab9702552abd647be873de30675d0675731faea23f7ac034788fd568f237d01e3abc300e065bc5bc476287f5c893e337d394db80dca3f4d789f))
(pk 8 13 0x53c855e212b62804850c9ea489b14ce5b7ceeadd6306b2eb23e57c2630e404af632356e8616dc089e9123734c00557f2532be108cf526fc31dd15e7374493be195c0608efee8c5baa62082beed501b1c559f945571bd5f29e811bee310eed4e0cbce45b7256c5770c5d50c38d9eecbc04f738e9e038a0a78b8d0df271a5e3487063a8cf99b1487f23de1b1dbf0672c6818e574eae34ad275cec1229bab398adf43f90a79ddd1ca9b3c6d51d5e201eae2ae0ef7dfe311c857e83868d9eb1fd0ee5e253c5c807ba040946fd0c495cbe81b18baa45f0610a91f4c6bc9227a4cf5a99d7ef183e73c0facfae6eb189f0c6122edb01cc34dca914d29748ed595c71919e81bfd7)))
(br 124
(br 162
(pk 9 14 0x46235a23770470d2eb4d95784cd4190c9631a6bac6117725e91f447ec6e9740634030f64d2c910c35b544fe1cf4422f0ee5335b1e90af659d3d0857c98e90d88c3bc46eddf2b95a2bf48afd21a9e88d08c441c2def59fbddd9118670796d7e9621d8cfb5bc5572b91cb56af861dc074372e10907746afef4364d588a0cbaa787cd9c770715b97d5300f9222c408212082a6cf0eaec8c64b1df643bf2aa86cd325d5632b8ee86a65388b108e9d562207fcb3a7ba40388dd176aa9fa0d18ce2cf9029138cc0ec3df593cb570c43617713b5d80f5e314601ebc88331f23316072aa16aeeb95a6a1572418c8abbd325d518cbb54d6c6771985bc334623f2cfa40d4d19cd6650ac5d9580a3c25d2e80e4974bb8a2b018dabb22a9185477455c92e7da68ecb5ad625d2ed394da4430a8353555a8c67538b1341677ef5a109d6371ddf3deb7089ace13e4356d186db85056842abd6b666e493dd20b6bdac33d5013b244092d2822b7db81f5467d2c9477588283859cc2aa3bd578535545ad10aaaefcae527)
(pk 9 14 0x86b46226a78486790a70cf2c614e0e198ad0ef85f51ca0b23bfd23ce4852f21de835a8c3b35866539453675d7c93027f8c16dd6b43832e8af6bc925deb1fa12a57aa557c90e3d692b96dd0958cd32b8444c8c71d3c8e1ad4f6987d11562e9bac6d9aa27cd93651b2b9ac8984ce386a71e1551c3f95bca0416b6e03637d7285f01b1a3c1c02aa40301e5f707276dc0e5d3d89f157695abb7ff200d4b7e01faad3d74810bc2ad55351e4e06c68fe54605b0e3c1427792fabad20b7cd851f0d93ca8508d1615da3f974b648bc8c633e492cbdd91dd583c995ec62bbb851b2c57d6dc8a9ddf467d935aa058dd6aa9e6f4c22a1fd8c96a9561dfdd00f540729af052ce7b43af775ea58249e58c6712a3c93852708c8f0c4c4baa915d91c8642d59a930a4eda53f23a76c3d773449a2fb7862822b110d0668fd31a2d6fc8aab3a78aa8cd45d9112aadf88e069155cd10d844bf53eac8e85c2364368caac25a033cd586a8f0ddcd93b8944ac6771f26a7995ea82c227791feb64d59ca78891c77aac591f850022fbd7a7991911dc8503c77798ef8759ab23bac230b6dcbb2ad3b35aab6ef2b9))
(br 123
(br 113
(pk 6 9 0x1ebc96319cc74fc5cba4c99b2630f923b0eb8f2ee988d081af317d3fa9c74e9e530bfd475bd54cd70e2e96badeb25c0723bbdd611f7deee3f5c7f2c3)
(br 89
(pk 8 11 0x994e3c4c8feb1129f0616d29153bfcec8f18d88b6a68eddbcf88239331faab010580d83c29a2aefeadbe3098bac2abf2044ba14299bab05eb27c78b0c9ff9ab324443956faf26f953456a95459c2aaf894ee88a5de70fa438de40fbe62d2319344f57ae3d8e4bd894f6ea604fbac8ea653ca789ff588dee47838f1d1429a19a3d1a9a5c67effac4f8f5ba9288fe4758f3eb8fe50200bef18eb7ad341c3acd23f9427fdc4de56f9c603efc79eb257ab4a6fca3ab3e41ab64c63375864b1d590bbc97d431ba89bd6699e3c91a17bd3c3c3)
(pk 8 14 0x64879a6c9d27cf1df83bc9327ea1a5193f5d486d2220f2f1c3e943a6ee3498ee9dc199be452a4e0776df40f3be1d914a1343a77e43324f356fa27c5378e90ec19a99e7270fb21a8f50ed29929af20152c9b434ac9f90d5f3f6ac13e26efc1db03cec7de14ea02b78a5d5f87d2ee088470e7530e08b1bcd3d3749634e1c1dc74c3be4c63dbef1d3d9aa1f3b2df831bff401f9d37f86571761eddeac44f27e818f26db0fb23b0ab63c916c152dec132bd8f288e9d4c2cf0cd937e13ef21dd585f996ecee628bc2f4dbb00f5dcd18e988a7dd519f1518a1069c4431d58ab164805ab2ac1ef308b254eafcdd1150669a751347e31e4b1afc3e967)))
(br 158
(pk 9 12 0xc3fcb1c93b898ee065d3e497bb1ececfe9053c45373308a6ad9508c59eb4f4dbb2616c7a6b1df04d1c04b196cd0ea067b1d44c4bcdc95b2acfeb82f46b3018bb5a679a276317d0346229a774655cbb9613b7723475a03de65588cbacf3e16697ab9daa8ca03462eeaa6cbad156232eb3cff882a5d9cb3d9d123d04068bc556347eb4bb5a1a8a8bd9d66ee06d8c46ced92a9197acf3f5e7a92aaa3c6962face1786aaa2ffa1bcf8f326deabcaf0b464d97071f6bc2c8d1cc3fbe86776b6342bd9c891c4a57b4bebbb6423f486fe59c777d3eb3e7cd43c9dd1f9d8ee67642fcb3bd88aac8d575903556fb75bc460390b56e584d1c3f9155f4478f780d23ac817de22119a387f55dd85dd3c1a669517de099d51e677c28b37d766a1a8eb70b9)
(pk 8 15 0xaf12888ce4c1b11ef7923b0e8d7b0ad3a35e0ebb5a5da9aace01ebeaa547924a780e44af5516b5ec3eb3d575732a16c7824098a66b6de76f916877cef0b9aa089e4c52808d2e1aa8fcec3b70070babaca3f0ad72f6188332d19dad077385d77c625b2155a3745ea19ea8ce62eaeb0ea1205737f2ce615a46edf82223cbc988f5a9a1adb63be4abe8f79275d783020be59c67d75f2ce367be48eac422f233875227c88df28f3a8cceff567ba11cfe91921b95022671b8fcf8ecaa1d52812e0acda086e976c93f6393b27e44ec7fc9dd1a0d5072abe8add568563a29a3b9941d684757159e54aa0b3b86e2a1791e8cd2d90dd56701b22ef2f06db244e8c505acad89a3aca8289cefbd5ad9aa0f9f7387)))))
(br 181
(br 167
(br 123
(pk 8 12 0x6c28048567fa6e93f29a3a657704f83d0fb61099bc48e8f6c5a6ee01634fb182629321d3772994d3ec4d8c3764053e9acc37764815b15de99ac80a90ad85417640f3b07732c7b24070143ffa03f052dd89e5f4874d1d056c5c3aac3faa431e21fe294decca03f2b29bde1d909106e2c91194f3b29aed3e8fdf46501a1509fb6e8fc75036330efa9529be819482e91877da65229c90ecc9537bd967)
(pk 8 13 0x63a618deacf360c70ecaa9c87e3e657d2d701fec862f67d67720328387f56e855d9722e93db21fd3bd0c59cea3380fb30c1de9e22c5eca6773c50ff272addebca8ee1dd7453137729b24331363d9ab9d83ad5fa5d09feab1d3d995f7cbb0695e677769e876ee5314eed9ce4a61ccaeea29dd9cb3e1ba394a83b07f1f0c1cb7c1dcb10ec55bc7832195c0fc9f853d0d2bc75bb558ce09279c9786727925d4ca9ede974bbe221ada9dd3ab19be0fd0ddeafd0a6abdd93c109d657c201049e253e096395cef56e8ea429e96ffbae318145d9de989fdd0e69bbd5cec43908ee074901c18e9f0718ce5d6add2ea3d55f4ba137df105287776781b9a72b810e857710a4386a4826e6987222a7540a39117c996e98af94f7eb3e971))
(pk 9 14 0x3e8f2d2fa962f7eb4b882efeb8c1aab0e2a917ede8ab4381bb8fac3a5af47201fd0cee714451f446ecbd66027e9960dc49e12abd671bfea8a1a0203d90d39f0b3bafa69039f711379f09f143892c8bf4bb296298a2b049946669f8baa09b5a2885417548b67b225a98259958809674f7eaeb893c630ec14f21b345a67a90ff5c73f7beb0797b4b2ac05c403fe8c3a280f4b58bd16aa35211a50dad870e3e9db8d40ddcc5291f4e557a6f507fd712a8e8fba986550ca449a1c0811267286872184e2c638be0c050855a60cac7a6fa5ee4d4315ca18bc5ba18bdacca2df333251ea65b81c3e7e5c62d7391cb3887077d307f57ef1a0e9e389acf64abef1949f6dd78d41df2bd522ef871d57a84d2c0d765421aa1361d1431cd26bea9f06af26a9e53abc62bddfbc0c27dd98c6061e5f63a313c8ae268a05af6403aba176dfacb38659a1a1d065b621b33e919dcb74c0c1e5d10d755e655f065ef43a9712789f))
(br 177
(br 118
(pk 8 12 0x75d5b6b4bc19635c67d0927832ad235c6f7fb9f156b5f59f438302a93a7c62ad58e30795862144ca789e10aa0f41af4372b42363a994f8d283b2578d88ab5295864f2bcabcf1d4579959c675aa647498a2f15754a6dfbdf131e18ea86a781c0d2ade96ec79fd8bc7f6fc23431c68c62ea18ca927d2e061ad031f6a90c8e0c5afaab577e47aaca6e4477bb16bcabe80c0ec8ec447fa46b7af1aeb3b6599eff4f5ebca966d753c618afcc169b39508e54e54c32789f)
(pk 8 13 0x3e9e44f3d9c85f8bea9ed4dc867720c4cae5ec5f5e2ac9fc6ee7194c0e71fd027a67b3aaacfe0eb57e807ffd7e31ffaefb0d8c09d5cc698f62f9a2533df8809ce54c377bf1cad809dc813d5813dbf101d558d1542645c852abf6ed3e20940ad8689f1dfa4fbe1cb143a630c2710f5cf610ae3d71ecc7a1d3186b44f818e30380ef8e30b63018605863ff0747ee35563ad3c4623c4275aea290b86111542753c4549e242a1ad07004b6af1eb992311d60f0deefe547b9fec2f1430708c5e23ae87060100c2d1aa80f432f09ce146eaa2ab9fac92a949f59c7a96ff7c67f1ffae0399dcc6872025e4252aa478efffa4aa4f0a4f2f9f))
(br 159
(br 123
(pk 8 13 0x38d07f592ce31883a7f52bfc45254e3ab77c326c2991d6c998f1ef8f5ef60c3fa2392f5695d2ee70a454ea34fa9d5d63278cdfb6ebf5324245386eac621d08ae2d23afe8ccc61b278d8a64db6347e3d849f023e933cbe69f1efb247757918104ebfbc6bf17eef198287de323ef41d3869453717f8c9cf2f92691d568521f48efa69a0143ef9349b2a4d533780aa61c3ac67fc7dcd0236e77ef0de0201c0d5a3872eb42ae3bb6690ef147f80ff152b3457ec56c7fdb1dd78c5fa8703353627f9f5ff343273597f81274f7c33be93310fc136704d5f2ac477c60a66f7cbb80a2d23a697bc9a292d95bf01f82bfc04ada637c5a4d8e6f1c3d9)
(br 118
(pk 8 13 0x7d01275d74ac629b9694338c3943a1f79577e71b156dde67affaee3acfa5fb918b9ef71c56a8240955ce362d5751c639ef6ddae53dabbdc677eb2bfaa1cafead43fbb9f4251f8b6c421fbd8ba49555c308d576a1d687deb6bf777275670af728727cbf436f81e21e9adbb8ce7538f7c06eb30fe86fafc9f2b04ea0753d74a2dd541c81e7eebab071a77f46dd0dc8fb0c258e687ba53e278ad5032eb4069aeea57a3b6133bc23f9bc686c4d74b2a779dc77d331a78b4ce4c26635e14ddfbe1b919cb50c2af8a8371988695e4383dd41c74d2ade5fa4f)
(pk 8 15 0x37ada5ddc3937adec81774f27c6c5fa11f7afeac14f7a9b265ef5fbbc325b92bc3bb94704f64041638631c32193bb57eca8803b28fc609f94b1d77558e6cb90c29865df1abc03c307e1336fc3bb96480f75c1fa681fb5d354f0dd9e30ee0f73b315a14d8c0cc7aeeb4460fb30fbcdfca3bddcefd918db3fe18ffc94317fa57713b2304504d3aba19e549de18d8cde5d9e3df005ca07d94d9687baf3e969b2f7c6c45af911c83f720e7f53d0a5b67afebc55ff3b9d403ff9ec5a053bd34a2eea831aa4d6cb9be2993f9d9e3d70f5ff3aeb85123e377bb8ff776d41247e03be9dd9ce300dfbbd2823c3c4ed127eef2309975a2988c1fbd7e1449b04c40e5dabd1f1ecc395)))
(br 147
(pk 6 9 0x2ad5995ca9832d5ef82daa0e2d7b05ed59fb96795298240a693157bf5dc4abb92a9813f49ee37e0bf3edf0079fd8bf462bb9de4f725eb145dba9e87df4f3ee287)
(br 167
(br 123
(pk 9 14 0x1d6940cd92b4950a436c828093aad9a0c6977d9216bfd1c316817352e4624e974297ffd93a464a1a54ae24fc36fad0965c95e984ae49c0f876b37fc0fc8628effc2792218152bd8c462aad3543fbb89bb50caa6ee12e5f429395fff493419a510cacf1c54dff314d2c526874f64d23ff48bb70eb3b31992ffe325df260c73724eaff02b109aff079fc0275a785b84bfd8c35b2a095de1b2413c918e1f927c4c0fb5677845dcfc04eac734655386b41935f344632d62f1b10b45b5e6496f1b17b1889b3b0c6024cc78f7ca62d16b10fc19424998b5fe4a0f0f64de1c50d6ed26ca187e29e84b741b14ef21bd5dd336a6949c04829fe04d21d60ac6a238d5e1fe2ec86f9c592d3876a219bdbfe23250c24eb34b7ea1fd8d68af5e843ac6bb3a385d668367175918bffe334bdef00e93fcabdab32fd)
(br 118
(pk 8 12 0xa695c84afe277bbb9d24335c1daedc63277741b19529864f4d56ee33a5724f15703c30ee33d2694321b4d5fc84f056ee33824c64a0f0cc5d32a07d9d6ef309288d572ec4803aeb3added43392a187d886056acbbef75bb9ac98c4642a29a1ddb1a3f10e464297b4dae9452c52eeac8e5eab95a62827cd693ab5d0884ab5da1c9ad7e3aa78812c64a156655377012e36375104778159cd702a516f2e7787d9d60e83daadf0d12aebb3109176099a32d5ade509b5ee5beab1573f96badefd)
(br 148
(pk 8 11 0xe36298a0fb2757b1ef7cc72ab9765364c13bb0abb24c5ac78ce338d07d171aacd1967f38cbf4f070eac64bb8c2d682f64278614ade015f11fad16cae2f9d42431203ed58cc2b40a1ef64ea64ebb3af12c65a120e88fc5153ceb615791fd0ebb813aec51215712ccf8c2d4b2f575cf526c7b1d9ca7bd71d6b55ef614e157f2b9773a8b43db9771093f62f2ff9f456d775da8c91d9d42d13f940396e95ecebae12392bdc6f1d919ffc3e27973133f85a4a21d23f02715de2e43b04ecd787d8173f85db95a520edeebe7f5527)
(pk 9 15 0x6fd9156b42b671df5ef6e40a13fab77b9328147649a7f37935cd31299d96817d14889f494464eab914c0ffe4a38c8e9ec84a12f67510c860eec823f4ac60238694bec484ec84446c213bbddf5d484dc77a4b9180ea5d8c71ac2918d74b2fd117b3f8a6ee12bbc8c2765ffc6856a9bf7c8677035c33f2f91ffe96fb2462556180fc9bec96b886a609a78a25be287ff42d7ced554c243b1429d2855785b56aa651ecb55faeee612d7a9290c52ab42822efc2054caee1fb910e987ff8f44d92d7f9d4078f5d563a3841ef64b6994f6394ebf191012be4eaf1855fd116f1ed66992728627eef758c6eab4754d23046ef848ffabc7f9dfb3ae0fcf1df01c1fc3090742dc21d6b61b24435a2d4afaffe7f99c0a3acae36e043fe1d75b4cff071cdfbff2bef8428c7fe4bae7f92ef89403ed4956c309a1d325bed735ce5935e5795f760fe19b23bddcc7aec92d18f664eca2b0a97e3aa6fe5))))
(pk 9 18 0x21e55e9c404f5183f52dac7d07e437d75bfdac95185565557cabd42395b35770aa9a426f315d12193691aa687d9d6e8919bc4d89011ca1b4d5b47e4ab04d173f7791c33784816277642efcadf08c4c268384c19f40e1613c30998a0c018613ebca8bb18e556ea8ab7d86122edd8ef89cc73182a6943d5024a92a43fbcabd42e21858f0d34866f26d5c18f64d217126aad2afb9255a690ac3a44dcecbbe3df0020b567bbe8955d8b32817bc8427feebb639b0f9486d2009343fa876b5a0b4ee0e7bdf00aa85b542d9cff64c1ca8c97fcd21dac1cbc9eac39697bef3d431fcff8ff9539aa64bfdacff3ea57242668ff951e6ad0f2a4e6ba190c6609e49ef0df7d44332b5ffcfa5a13954d2f7ab075a3efd7bcfa078fae2c905abe51194df4b6188c1e2daa1381156324e56f7f28c9468611b383c271635d8b066a037ae7f86dd193e7fb1dd127ca2383439f))))))))
(br 113
(br 118
(br 177
(pk 9 14 0x536d0f82665759d7dc02a9ceb3a1f2dcf066edc8dfae6119791f8a3a98b4d7f9d0e653058d19dcf1cea5fcbcc822e62f59f8ed05f32e2b1c8e8f6a6bf663e2fe7597fc76705ec56d8eba8e6759eaa7b54f1a3ab1d7f1ffa6d18e0e8c8f11dfecc4606598bcea03e711868c7f71917de35715faa98e3c75a8c75a3aea193d40c7bb1deb1df1dae70c08e2a3a1f608d9f180f7dc151e0c87e994e5f876619738da650c7a5f7f0193e0ccf00a2941045ccca98a706f6abb43980d51cd0ce87b052f808f8fb7f739156bf68db061082b99900c7fe9ea678f9ce6c11ffb9cd1c7bb9a9f3c3d4eb32f7c720ce68fb467a901f79ee22b85687ba77c6e6061a243219223dc649b3ef47561421cef485b43d77a53d0adb9990eb2ffb909d47fe878dfc859e3f361cd4f9e39ed0b512aa2891e7dfc01ae5b9a33aa186cb)
(br 169
(pk 8 11 0x3ef2fb8ee0f45ef5a1fb804655bc2b59e309378815ae399ee22209ef3fa24170442e871f3e8ac23ebba11273270c0cd82e13bae0b7409fdba898c6580e78f80a5799175cf27c7fe99e73196730518e5f736781238600cfe03327c8815a65802ae83a63d3b0b2f3c9e8408a0a224fdc6d32e60980f4f8fa98457c04a3f29dcf1cf1e7ce782fae5e013ccb701f9c54381f0208fc5c98cceee7e28c608fbed07c097c0cba71c33088211c470fc8c55f47ee6890be3eba86219eeab0741432fa871e5e39cbfeef3c505de39ecced1854cf12f79e3976f76163afc373833b7)
(br 181
(pk 7 10 0x2faefb2e2750c4116eda231505cf5860bdd028932e6c730bd8e6391d0dce0cc72dc0f25708ba81e159bb1f9c0f05585184a6eb0cc25bfd03f854e8765b8c88a5a0c11a6639441f9e4f65a1)
(pk 9 14 0xe3817b6b3d7c34480e317edf4893f6c2fa3f5980f469f0034f8389c740303fd60a64677f6e03c8eaf00fae28afc52d0280c9f8d5f2353deac7099125a047ad3d8e0350fe7af3b148984289a250665d3c65a3a64180b94af23016dcc253f9ccb2f9181cbf4f63b091c1f89de11ac3d14ec0a25138cf93e1d97c4481233d48e91c188ef529aff29134f3a2a647eb341e382c300b08893a1e34fc540b7597368455598b9f2528d9d29f3913ba7d05db4905b56f71995dbb7274674e85e982efa7d7508a5807b1e998e441c3aeb8e7b8eed32638a58a2163ec2d304cc9191148faab8cb3bab6c76e95652f17191c32071f708669f894df4678f1c19f16d131ecc6e315752fa3259ed3d98fc63abf0e0c1310958ba74478cf4e745529c82cfb4159f6f4d4b3ca62b222e0500ce89ca3fd8d2ec02da8eaf6794c2e022bc8edc738d9ef611c5c02d3d24b114239623e6602db54c84ccf29a611f17e84422cf296733ca69e399e06673d147aa0be8ffa22fb3e988a1ba066a6a4a7bdd54051cf3557b94e78a6a4f6da038e9b14a9f015f86893b7))))
(br 127
(br 169
(br 93
(pk 8 13 0xd8388e23153e81fdc4f666b3e50e746bd11b31b26da0acce4ffdd4cc3363f13686d07fe2d18ab6a728595b699c98278826714fdd66319dc0f8e373a53a5dce29f173b9964c65e7a0fd45500a2458eeef11d84ef05e5fdc09ee16454c6e3f3ccf9444aab2d6c3058658cb67466b64e05e6602dab786599cc7b46b0ba18b36b73d3e05e3450c17439fa141736b2c4f6727ee0b0eb16655b012a88b2f3c02427d0119c8ccb8a234316ef1c3d993aaf216d658dcd809e8d0e2dc8f0ebdb30448d6f8a31fcd6ceb3cc4616b72e65016232ef3e50885a24086561eaa16cb0efaaa723c52194f0f66658dcfcb332c0bf2888cb31c47956f6867324f2672877e55bcb616cb5b8416c508c5ade66552a97f0f0b6580e7b9)
(br 181
(pk 8 12 0xdf02eda8973c33685c8aa68fb51253e786df26196030c4484f3332c045f3cc387ddfda8619f6a1e490c98f60cf53d5cf0c8bae1961b41ce94c070e2f014dbea98db90859d7d0d8a6c723011b7229b194c6c2f7c98ccc5e8a3ba98d81e808b95e5e892cf9f5c571ae895e8162fdf089f58627f0c65f44fd175c999ee45c6b99c26d7e79b0c98a0e64e1780d182e04777dd772360ccd0d15120439431b67b5c7a420be1e1e9d3e09ce823269d6d8a8af26da9d671b36bd82f1e909f4369d0440d32145d705)
(pk 8 11 0x166e5ae44ff537bc3115cad046982e19ea17be4c170b91578da9be56bd618f95af545d74482e7f914a70fdc32af10a33840e9345f749f2663d7e1867b5a0385dea36ab4265bfef5862ae2e53135a8bafca31dee5e65827ee32c465e3673eba3f130bef2e319deee45b3166f71d1738b542d72d72216b5d8c7b8b97448194bb95a23b8d5fafca0457099ee5bd9c6775809102f75b391facf9c6cdaf629abc04634b83a45ce3ed3e72a9a9f59930374fd7a2eb8280b8f58e6b9879346876637c37ee11f90b182c865f5d848fb02a219714f8158d1f81a2427e3db686c71b49918467b660362c1821c0aabc7a0152617533d91b31ae3d26dae322e0da33da1d3ec2cb5f)))
(br 177
(pk 8 14 0xb3865f0bdae59b1e1ff8882f8f5384622c7b3179fec747e1785fbe7b31c8e1af9eec7a7830117c0467b0efb5c0b6ddf33dc83cbc01ace9f118be5f1f0c025faa13cb82d47e217bcb822a1fbfaa68d30755c6cf538e9c33d9cb22162f23b95affa7c08430253e06c67129753e15fd47a868bd157c3e89c319f51ee4cd9c41bdd9c8a0d886a69d3e1a10f5fd40d385b3a3220cdbeecf2f3def8b714cb9dc4fc5836a49982d9f8b0b67eda4fdb46d4868bc18dc4e8d10cbad0d81871e89022ea36065d5ce7bdc16baeba1234f71efb47b9fbae3c1ee7f4f9ea8fe257caa7b0a69d7226239e11f7c7a74480ae11751b67b0b923ca7ab0f0ecb)
(br 155
(pk 8 14 0xf713df3d8ba6f8cc641fd11ee79f44f7b5ae448c860790fd4469e26c0f9d113a994dd4a68e18893f90abcc521cb5bba34f0380e44151e236ea01dcb7448e8f5d087b1776f460c7458e1ec155d61a7d179398e197cf45b7739e3dc0f0e4cbdf44e24eb6665e392156d03f1c88e5ee39470e8bc9dce79b5367445cda5e7b235e38923f2f1614dca773c7b15ef3356131d54f79ee48d55de3ae274644f3e1cc29d10b7d9aa220a87b72233fa7a242886800aac2f46826102bb356d9b41ad0586a81e5e2bd4c57d133c744d6a853ebcd4bcc8360e44d92dc0ac15cf17b6a26185e035ba1b6d5b8ccda9d7354bada1b233787)
(br 171
(pk 8 11 0x3a27b8151629fbb148cd4f713114d8176dd8e16e4530c01515c5c5243e8fa8175c0bf71ef8a63911b0442dec3211c77d0b173502b94fa2a18b98fea05d744811c9ae8672a42f686d74056ba906f14c731fdc5a25063936bdcbb558b4c47ce98e63c1b176bd919a86ada86167b80bdd9fb9c5c39946108b5c52e4d42741feec205f5c8814386b87275be866d36b5c1e42c3f446ddf6b91832f)
(br 185
(pk 6 10 0x7a93fa7a18586b856729eaf29e1f6ccc1ab3ec80e1015841530be8c2f7b2d7308133cc204233fa7802b0cf79ebdaf585004bd0c2f431b1e6e5ae874c6b80a9aa9e0f5782a15)
(br 179
(pk 8 12 0x23c9b6ef8370cbd2fb081ee403d5e854263242a19eec381ea7f7e1771550d7d998b08a5f1b77c4c4b871e1a92c36260a4ccca37c98fb4fa3f7c986a4b728730a10aa7584d4360457b09141edc7114f50357c1eabd0dde02854073e436ef869f0a6856340d9b69933450502f8c21e985d151a53ce7bc42a1e8115f5c229d6d234118aa2eb8fac70b7206fdc22d30b91d73dd87874f82e1a92dae3d218e58a223d5fb4407abc05aec7044a3ae3d2f8ae21d)
(br 203
(pk 7 11 0x2eb0b919e4db419d54688b69a85b09a86c943fa59b2ba4eab96703d4533cee7a9dc986a3b8826cae93aa33cd71dc877038db5c18f1eea3cd77e981e916f99e4d12d1f929f42a28a46cc703999b0b1d6fbae4aba9f0d9688850047b57a7d175c5cc220c2cd404c93b1af600f1a0c39cf11d3f9c8f40549ae9f92c5c3)
(pk 9 14 0x1eaece9cadde6a785517358aeba2c0cd13a981549be864321b6ed7522eb9c5157dc0f5175c588a7a9aee8571540b748ac3b20ad854539d04e6e4fb5c53d72ec9f523c7a253aa7bc52ab5c5b273d426454c63913507ae894fcf5798e1e91522766c42927c0ed9a6e7145d550548ef76b8b9f86391353dde6e75dc51cec23d57a9da08b58d7be8647e1093ef7a6449fbdf146cba03c898a234c8d6285bd9a8235847a45c74cbb744f742b8c5c177ac3d7022299c35a2b8e63b3e66218c2a3dc2c1517ba2e9153ec67ccc2f99c7a2f68829a77473b397c3445d33fae663149a190cb0aa1a7db9d9c5385dc29c22ecae777a82a33b52c5011e8bec821d30cf9d9c5059f3307a02b2b8b887f15ec399984ce2bc98a6345ac5f4fe5babea89fa7f436d52c5e889fb6a90cb698698e59cd42f1d3ec86df0989cfb8d16b0ccf6153f91c70cf99d50f78a19c9b7c7b42b999b28f1ec1539f7d1e70d405d17336122679e2b73961ef0cfa6673562cc2844831152579a906e7c5da3d26665))))))))
(br 119
(br 169
(pk 9 13 0x44af55406c9b5df3a509f235932570172325f2fb723e5d70cba0af4015f32d84984422be2f81d71d985ee3dc777aaa473d30ae83b055b38df24ae46b301bbae87fc739791e02e4112fd717c024ebfd8ee91e032adc77372ce2d6282da7f0a5c0a57171aebe5d01cea3ce68512015f46c47742fdf833b70373a2759c034f88a99c44cb1e117a829305c31f0979916bfc2e362d01167411eacc5f8e22638881c27f984440e7c78ce63932ad8ff40247a9f012653e8ffa65cdc93ac904c5dfef5064986c441408ce613df253d2f089cbd3f28fb930a0fb97b1c6d1f85ecf224d622063c9d036c92f8f008b86747e0222701a7c2f5980b263c99926705731de1c62b98e601a7c98ee17df028262e773384e81138a84d9c1453e4c01da7cedc0aee7ba7411269dc3f8e723260acee63600ace6b9d127feddf22217d7314ce0525c092eb3314edc0b8732c9dd9b)
(br 177
(pk 8 15 0x23403841e13996bd13a193d4e637e88fcebff9850365ac61cbdfe9efff1a0512112aabe2dd065f0328d44b920e3ae730a18f1a89021cf0e6bc1a38a86f86d6b98137d72b402797026ba3f59ff8ae0e70e1cdcfd23512c3a0e8222548f7261bbdff9851eec2ff44b0e04bc30ec573fe20d8bfe02e1c6dbe8c1cff23c057c933d40a03ffe774811233055b888c4814b79d044e289aa240ff8ec5f399fe075d08330d40b3a09c7be9eb3ba4225d627e4dce6c06d12bd26fa0d42f263677fd8f0bc4d89a25567e08aa8da37372ce0470ee5be61c3530ebdfaffaa611ca6d9cc73a0b41e0de263d71b75)
(br 147
(pk 7 11 0x7f71308e3a9d00e051b75d783047a2bb7b9417c975f2339d2a844849e916e94e99c0e366786516651af9197d070bab0c8078a898d91723b8022e2fab22a0bc79123d08ef0e7b9d6c9391cbdca42dee71c7239ab3f6708fd6f22726ce67e479ca3c4c76c908eb9cf455408b89d3081e3b4d88b5c154289)
(pk 9 14 0x672607e2e905f57930368c4c475c9d648ec29fca67263969fae211dac2828673ad3cd90987792892155a5d073bea1baaabc11c7e92611d3a0abbc763312e676c938e82ec52311396fe511ba1fc85fa0b8df19e533fdcec2319d1cf52fd5f295e10b1f85131573c295e579cec8f58a81634e8a9e4223842247b5aacb813511af9217e8f90d8cdea0a3651fc2808884267e8a3a220a4caf2bd7647deaa4e86cb3edf2a099ab02f1a042d62b2706ca781eab5782d578e85e14320bc681fa1105e6705f78ced9abc2889c09926e402223398eaae5ea07861a7c5c0c54339956c176c92e2616bc2f2513bdc0847e973295513f0a4c42d906c667445920a3bc3847ec20558512fea53dee2f75836e7852eb64e584f508b5aacb810444267017851d111170374e893ff71b263e7d43610814ea331ac87d6ecee1c08c546d740acb9b))))
(br 169
(pk 8 16 0x1179314f935dd212e07dd9e3b04481733fdac88f0bbd8bd0be22cfdc9f88ef7bb4fc41359a7f940fb59a7c44c7b182eb3318bee544da204a21cbeecf23f08108d0bfe5e4c9f8033f2673308e623ce607944d0a4ef787fdc8d6c305fc24c3b317e98e30811d91c34236f880f6cc5e44c59f9309fd9be93021f768585e167a82e850f83ec6049fb8ba6517e7810aabb59cc5bb1502b815a76102e6899b0855d9d3d4ce0159d3e215ce457c5cc982e9962a1e8a7ebd740930ce6529e773c73acf68798caaace78a1567b62a0bbe4b3ba05ce6c55c2b87cce0ff39ffe24c760659d16274594d1e5e11387c5855d13f2b6a7f1e195674e2cc4153f74980e96777c7dc4e8105e058d754f9e14e7f6706012ed3915f1738787)
(br 173
(br 162
(pk 8 12 0x67537d08c0fa67a8bb31f8d3da29e7a9f57867b27ba42a2674149f80546cfe73bd4eaf6722a05f1263dc224fc470fe2e33e92653e7abe40a2b505b72ebd5133a3d433f74e9ea2315ba110514f7512f1631efeb3fe757be42255fc8295ef13c55470bcef3a7e888c559f6cd9b5571d1691138ca86153f11024c9d1369050ab82ceb6b2401260575f39156d0288f88eca77985ef96de899eaf2bdefc294ebb6394fbd4b6bc0bac022f29f3e982cc1d0518e370543c2a2acec536315968bc02c751ef5534576ac2f88b4cfa65594d564fcdbf9f66ca5cca31abc8d2feb7787f1df1ec91d95ea6cf230ee337d7cbd6af49ac3)
(pk 8 13 0x7cce8c5af264482f758f347ec23a80a7fef5653e0361ef38c8fc26664c0df8c07c280adf594f8986353eb4a7fd45d9305478635aa7eebad125318f4db29d8a7b1ca69e114f3a91e4f8991c18578153de6c327ca791393e5430c53d07b26cb8d1396be8a7b3d774c338cad6c8ce4793cba5e233475ea07807ad99738118e2a53010660d1e0caee0e982b24c6b4ce3ce0e98663e2af600b186e47118a99c65d5ea2697052274ed01585b217648ec13fe8c78edb408eef8f64a3758afda6964a38ef28f33d9575305175d65dd3e15194df226f5298280a64fa328fb60e19a90c082f6ef926da09dd015e9d2f3a6733325c0dd16325f3ebc6eb0045c0dd87c6bcba076919b))
(pk 7 12 0x3d77d3f002cce7eeb2689218610c0a0227fd10bdb5d627fa5774c9fbb3d138736b851761adc4421d879705c133ba22333336d179874fdb51a29fbdbb6ec2f0a3191a2222081f544809e5c2e812289c24cb34300827225879dcf9b))))))
(br 169
(br 119
(pk 9 14 0x2a8269a0fc2642e9c3b5b7c17236131c45089e1349e9268ec7bd785876d33a2822ee70f2a10a384438e388a12f0c7177c8b01aa9ae5d1210a7bf42144a48922e396cc21952cdadc3a016672ffe1ad127cf2b1435d5e9a1249e52786664e680512869f5f03f599ec67578040e9db90b880e876f061f3fe5a4ea5c5c9d628bd9c1dc3ca96895e4f04567436c9b327af8af2f15ec798560a17babdcf3a1b09bc85ae4e65b393cf707e5055e63340fc628f9f0e0ef28842d1af2fa7c71146bdee7ccea7e7fabf049e98e76eeb670b4071c02034264bd8bfcb2e8905002c54f68ff9c04c3bfdac7b97847eb308932050da2210261f8159b9f0ed67b97308d2131de19500525c40210a9db12048fe55bf153d80e95e4f015850984e76163a3f59e1f9402217fdae9f1871db97a7a7f93dc38e24f1adce27bacca39d072a30fe5e7b13f94d638b49a41e89fca7135e11c43f27b0768a3f678f25ccb599a4e2d7a7d821269f4bacc0276e06c998e1c5c73acc9e29f4be664bb0a3f04fccd8a51b342738b5cf2e2889e47f6787e5108cf02ffc3b5dd)
(br 155
(pk 9 16 0x220a4c1ef89af310af264f075dc2fc3010cfa62fd73dcf46102851203a2189ebe2c138f421103ca2e8169f132e80a112249887f2518933c5754cf08c3d4298eb91a7c5c6b917b00a5a0041da7c5f3c8e1ea8c1d2ff2802cfa7ea8cf2361624052f45ba1e9f6111d383a4f017879eab3734117b00556b32203a7bacd899fd849e5516a24ab9f0e7a2359aa8c2b3475596e462deeaaa3f2ac8d75340655a69196e0a0e8f960ebda295ea052eb08b864cb3db7234feba61e533c893c225a294894902647a46dd544f99f750a13cb48e982b1724bd6692a4482c30267b0918db810b7d731f3c8d3a1710af44984a6d3af7457cfff509eb33ae857cf6d15d4d0511d91a11085c882c448d5fca05891085ae89e9750da2251733912bc875dbd1745abf941d27f4cc7b88d329d4c0b452d5022ba9f7c08e070d3e008b847af0b2fa74482391a1c0ac221c43b0d3a7d5e07975d7453e044f06c4cf2abbe5399d7513366f)
(br 179
(pk 9 15 0xe9983f1853ff29d3338d52cdca4d67e1dac714fe89171ac43d7608990bae0fc9e53379c50f5c1fed554d7ca53388de136b44ad39c29b5ceddc5dc6b35cdeb42de53de5c4765c38d3e2f545acf6b22408ae7babc4dafbd2bc0fd9c6f32807e92651bc1637d3e8911f82736fb688089a069f6b2bc0f45a2420c8af4edc85c4d6ee08af5c410abc8a55c42461c6f328e32a134651e80ebef41d27d3886c3b590c3d7f844cf4833b77130e713e96bdef43961c39850f287eee21c8536b7f9c0eeb7970b3cc247e309958eb39ec1b8826ee11710c9b44b6822203ca1f93e3c2bd2eb3e52bd13ae0f7e5163272dfa7ba6ed07463ca8ec0050eafe507457d3a275fa667b3e93f83b31af18fbbb8f6d74482361f9e82235991e50fc5ed3844853d579ef7ae57715706f72dc46834f5d7ce4d27a4f6d111f98e9b063d008193cd707e9a7b9eec71eaac63d30badf0676e9b0742390c333daf36897105)
(br 107
(pk 9 14 0x59a33380dbe30e836bed6f91065b67381ca8f704fdecfd64203bd04c369b66048122bae8b440aea5d7e5073930a0fac9bbaed980ef45f17c2686ee2d3462a3f139fcfe13c95f1d6eeba2c0b2375889411102ddc3a6d98e323112da7d1e075740f287e2ed9b6847be036de75e84c0a0931c19393fa87677401d030503da7d84a7c0a0eacc0ebf29bc0821f41bb88c43ebd7094e5d711e3816bdd61cb3a728fd795ed7f5af887b54cda86a642ee41a683b4e1cebe3ed735c2fb1253fce3e8fc432613e2081eb1d87957a85062f5891074fcf3d4db327a1db84a689a120f5dc1d0a68735eb27aaf7726f3d38ce0edd5e1eb93d3bd60e8283393104b41e91b1d6613f3d8f0a717afba652e8881d36a029283aba5d9fcc71c642b0e0aafae93e30d3fb5135b5d749f075756f28171)
(pk 8 15 0x27e8fc0932b58e26b07e08cd83f37dd26c6f03f35c1fff844dec48842c6f6b5f2cdbe04c0b673686e2e998231127665ad6098adea1066c15d4fe289cfe09cfee2df9bb3aa9513e13f1621a313e9a53ea727e9526233fb5877871c492cae35fd086d6b4ff1bcf7ae7c8465cf94ec3e1f8b448423788f99dd35cf66b1c4d73fd986bff61c57eb9acde94358b1bd8e1bf5c224ae1157eb85a7d86222846f0bc3b0ab305d43d335994cdfae10b0dec2ce6c3719fe9f084bb0f5cd62161fa664fe1142e209fd13d335538fa3ae6b37cbf28117095126bd374cc029ae2113ca05379ac3d9db9eb0eddd6213d67add676ee20a4d87b449c43d3b721a77703)))))
(br 109
(br 177
(br 118
(pk 9 15 0x3dc2d127ad328da63052d0563ad8e9f06fc6b7eb9865430aae5d58887dab562295e3c203a4f9271789382295c2b4cb9e7186561e633ea55a49cfc9d8dd623f36e18e803bda4bea1b9ab0e5a5318eb19586ac8b99f49411090478ca7090d39a494e7d4af18b7b6c75efc73bad4c537dc517b8c9e0d18bea4e13495da0a76e2d2ae5b56e78631927468b41a2f6285b0d2531ad75d3ea63dc1d8adb1dfae65b55b9c38ed8693fe7a631d8adab6be30b9d58654df79e3a55dce46fe0c19fada3ea4cd9c80762fde33eb6c318a4f80ddafd188aab642c53203b5d4c4931f762f1fd38d56722a9ebabf749f6d39bb71cb186e6b493e2ac0e3ec3db6bed5b9956552ad5fd0e7562add7070d68e6ab2bdf80ad57a7d698ccfb5304023155d4ce4352449311fd70c9eca44db609206bd0d6e25338f4357f27c9e27c034631bee310bb73262b635cfe8b42d6247acb7a797e78c49fc2247ce4ff76ee591f5c53e7449f318dfa4929e46235b0c45cd08c611d7398d25b0c473efc53ed100db642663442d537d4d934247d9a1b6c5506cd2dd0cfe2dc06a9e75a3b982de9ff44f16eb50c313ecb)
(pk 9 14 0x32c67b2dedf40335c9e18fd3da181b5a2d30ff163af7e09f32c627b431f6ff427a7f5efc07eff5c886584f318b67f11bfd7ff090f713e5af64fe38ffde21b43bf196433127836637e27f5e9ca9fe319ae4f13e111958e0ca44c6e753ebdf96c9f8af199fdf9100329f106cd7b86ef43119b627d97b4f10f7e2fb7abfdf0c4144925bf04faf58712476ee605cee4b5cc7fc440b49277fdcdfad027cb4c97e2cbfd727865afcc6926239845eb46b2c55a7cc77eb49d0b06d0665275963ceb93c24bf125cc65954ede4155efd8712ab67276ee6bd5a0ce1c0298e75274d30952f06c1b0e09e0627c52af088460cca0d8abc389f27f068e59183c70892ebdf8954e92ab7578318f3b877308b9ce6115785b5f7a6f079e72df0ebd6b84f93d97b4156e692ffbf1066494cb39ed0e7082356646389f0db2aaa2384c77ffe3688b9846fcedd6eff4cc5a18d6b9089ce0cb633b728efd1cc1222921cdcf5655dce44792d7de31684e96fd27))
(br 118
(br 112
(pk 7 10 0x11a4152211c6cd39c02f3a153c41d0314ec3e22ab193a47ebf569f1f441c212318634fb2356e8564af111c32b85662159ed6f6d696dbb36f8b8d8caf316d71fd67bf62954d2daf17d551b59df57e0602c600d56589f)
(pk 9 15 0x3181267fa677a429f5678b9af18ecb31dca32ef8d6878ad630cee3053180c5df1adfb063d60f578329d3d72a65ade1418caad257950784af04fa0cc8b40199f58558ebd7ac97a5f7382a983d3c01af5ebedc5b0102d3e01ceaa9e6af9a664f8276b4088fca7c181fcf8bf4a7a4f809fc20446c3e272a9a688d359606b42d13e11e76cbd30d089401af61aa01b2c09f77496bea8ab318a8adb70cae55c93eda64c424af6131333193ed8ab38c327cc432bbb60c2af7d572d80d8e107b731b381daf1b527ede1320dbd7db29f31aaf5774c233b1e35a06774ce156bb5ace652f8127d171c86972452a4aa1af1dee48557467d3eb953ef89c39e148fb75e7756043a1ae15de113910fe0843443b4f815b85244a255561cec2963671e35632d18657707b4e310b8ccec34f8c6db07f4aa5d4d1c6f1bb54062bd76060eb18bb93e727883a9415b9176950740c63e36729f1563353ff54c10a519c7801996fd59579ee70ad877e19cca2acbb521b69ebd76cf2332b39b5f449eacdb888094a7dd7b8cbe47547b012923c2efa84da17392386fc46a3a11d73fd051f63a93b3994fa8e888445c2293e1833b7))
(br 126
(pk 9 13 0x1d68d579b4da8562cd3dd5e4ed3f9c2776b16693a4b0bc8d2ba617845c9f6b39948d0daa69fcd4fb6713a9a37f11926d783a0cb9a4fb673280a91aaf2f0c836dad35e8d9a8556865b6592c2ce194329d2ed3b5eba8546b25b3845ca4ea3a22732b85689384efaf3b338bb3ad201f75e50aad1276c8d29dc393b2ab70a10a708d9c2ce5d1955e671880da756fbb8729f474c65455dd11058cefb9c2b6fd24462d42539699c1108db39ba9f639465faa5588d56956d73b395ecf230ba7328ab113933db1682ddb6d4f5bce6983391da4ea4e10d5f6473575567649a1d2988ade62b65403d3c5a2ca4ab55b623bf84da8f3685e413691e2e15ecd5caba9e535b8d0b7d3c4757d905c9d49c43b38424050362b496d31456db57d925527670870a6957f35d94f211943c3bee4422a55784c3c671153ab90a3950a757c31eb60c5d258b82ea6259769ddb86573dd54e59b211c3b58a12368294db48dc5d90bc2bba93b389fcd1e488f6e2374d646564a740715b9951578e9ced19d554f804145db3b6721abd35b873b7)
(br 123
(pk 9 13 0x2fcbaf153c3be9874ea4e7d43d911f66a223b533123c4557b5a436d585effd4ddf8d961c762eb198e9298c7bedbf45d796d36bedfcdd595c6ca99a88706f58da6a3c73b8756c6269adb314d962da158d58b9dfd03135ce55d8c0a6a134a46414dae7046ff0d5cd7640c68fc9b15e7350c963178d7954d8bf4fa73abed330af35aaf326889962b87d27d3eaacabe15558c08ed631b66fdbf13ba473cd04534d55f5424f3444cb1506657cd55c9c3cdb3863f44781ee331913100f32c3b4d4bf1a9be63f429ceaa94eec68832aaf880fba620a8110cd9de2056202edafc3e901c46da9bc30a4d7ad0a5f9b42d7e33537ac75bd756af230d7ad84c6537acc627c7470df818f38c168e633deac661c6c6339a71faf94f5a989f3694eee0fe9554f9ee1973c8e98942cc6a6a7d68885157ab5531d3ea6f2eb1553edb21941d11f95642f28566e1e1ad)
(pk 8 12 0x3118b3ac29212596e7d7033116719fe92461dedc5f917d6704b270459fc58804c6c532de66c792fc454f98c2431b2c7b731fab75ee9c822b4922a96e1e74187ed524df85a6385fdab877230eb98ac3ce84822f217f84898b3b360481dee1246d36475eeca88d9a8ebe807a798a77093a62b4114d6219125356b92692096beb183354d872623b70d4cbfb54529d30b1093e889198805e16780ccc5447417f493841dcadbfdf)))))
(pk 0 0 0x0)))))))))

def case_4_0_1_0_1 : List (Nat × Bool) := [(128, false), (129, false), (134, false), (135, false), (136, false), (137, true), (138, true), (139, false), (140, false), (141, true), (142, true), (143, false), (149, false), (150, true), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_4_0_1_0_1_closed :
    ClosedState 279 (0x40660000000000000000000000000000000000, 0x400000000000000000000000000000002099c300000000000000000000000000000000) :=
(br 119
(br 120
(br 91
(br 167
(br 108
(pk 7 12 0x32562c2769fb1c9d05f317d18f3326391cecdc508908220a758be89d4ff5865eebb9a60aec0f4d6b8b11e2adefa2fbcd0f7a931c56158c8bfe926d7348af04e4c715b48cbc8b0c85f7da104d44f70457fd7bbc117f17f997cf79af38b2a11e90fa796ba35a96fb88da4c1d75259)
(pk 9 13 0x2b7d0aec14e81777db290a7ea741e1e7bcfa6e1f7bedceab31a1177a95648cce19c6f222c9f44ccac85647acfdfee0ae6719d6a5a6e03c6b67bf92a01e54ac4dbbed91948678f4ae299ba2fb04ba339cd9c56f6e3bcce5f9ffa17e0db3bd349731fcc104b7dc8af654066dcd43c5f5a599dd738c41978aed85eabbd182ab076b8ab954193524782f07887af868468343dcc2f292d5dc2de0ea49d839e6553b5738d762f01df16710f2d65eecd0265aa270c97c5f17f04bc079595adddb01c7d07ad4b23dd442c178ac14160f72cf715916cf2a5a2fa60dd81f6ca24ab96fa0e7a832c9ccf688eecf8104c9d440f68fd260bc6ecefbaea7bc2d7dc5a3f54416bde0e2d15d0bd9eef0433aaeee33926d1fa55c8f418f4be66d82faaea279168371cadff485a55c665471a11378e54ac5832ab967d96f1651f41520ceab9b8b01a7739bce683383ce66fdea43b9ce6e3cae91481915d06545ebb9))
(br 161
(br 175
(pk 8 13 0x1e6f2fa0396de5f67634159238232790cea4673e99d496467564bfbe85733848b8f29d159320733aff775c5078544addbf982ce5b19cacdd9572be1d0a73b0ca56ae5b304641d3a26cf76e1903c78a99714cc4d59075ab376306fb135201d3a260f9567b44463b8254809608f47be0ddb8e6567dca7040e2303c9d06d89d29981ca4249d1377119481c0727412cfdd22eca4d5c60bd71766ad717255e45dca8e5a9d2e411fbfd3cafb05847eed25907845a44623d26a19697d60a91485bf49e582f73ce828cb3ae3cefe5205e9295f7761a96e3bae88c1e066d73c84b12732c94fbcddf)
(pk 9 13 0x1a549e2ac8abb7ee959370e1d770a46775d66bafb5b07977279ca1ee337956349e5f5440f1aaf35da57a0f46f6d0f11b6fcefe5e08bb9eeac879d64f30bab26e16f4b8d83e611397f4b5d0f09bc1f3718c3fddae2fa6ed9641d1879bbc45f741af997cf31eadbbdfc526090f02ca4dd59d723f7c4f37cb8d27287a5c43cb6c5f315de232703c68b7ae33b55eedc1cf2aba77ee94d97617a7ba4f2e42c9488b177d8919df98f329167eba8c9c2ca55e49e0b3cb928279274f3efbe2ff76e6b215c838ff0e84d3bf74bb85fd2a9dd29bab99c2cb894db05a4a44d81cf25960b49b9377f97235a46a34cba7a5929dfba21e9d60be8f33215e1e1979720dc1c43de68f321641e99e54a48f4dfdf7278a4243b8a35291e4b3e7be21e3cca356f757b1c0b7bcab7d7fc3a2d990a52ac11ebc59c2903966aedfbb701c4ca58e5b23c10255703bc674325307f74b9cd))
(br 160
(pk 9 14 0x13436fe57b8d341892b3f5a6740fee5791875a3df0def17c8c9bc60dcbe8c34019a4fc1abfef2e1cbdc0cf7fe81c70b06513ea685bdc2acea20e1bb9d21599511def359d9592fa6d3c0935b3e088e72c1cced37eebf780e4d193ef9d7e85f1ba88ef4603afaa29a0e1924aaee749c49c291ff7a69de9bee1a78513c09b982ef3aafebcba9060a774a35ae9b2741ee943e6dfc3c8f2079d8d00377822b265f4a4bfae09fd2ecd45f0219df41c59f7f49a9d3de0bf3aea01e0dbf86b50513bbcdcc101f414708e757f5c52f52745feffba40b75932fac1d79b97b629f47e93c8515f238bea7851e4922d16b207e95b673702b87ba90767fa4bbf6f21a9e77c4eb8cd5c86a3df0f104a53d06582677d43de66fae133c851670700ebe523c81fd4d71303d040781ca6ea1e192914e09ae99a01c8ef3d2af044ea26095e5f1053bd70b7a8e9f71a833ae2f81fa6d87d515bd7392dbe9f41cfa4ce74a9ef73)
(pk 9 15 0x4b96c6770c2be9784f2558260b3a5cbe9fa42615d82d719cbe23cbe9522d94ba96ca74983fb18e53a59f8c77db3edf14a63417edcd11397614e95f64e235c73bfb0bbd72fa934f1b3f783abb90f2694e95f970be1bdbd2036bdf5bf1a5df1aeb7eda7be26e9e812ce3dd217f480e8f754df1807f1391ad775d0f2ec85bf1b347db6392882f4d3c0bd2728789b699a03b4aff1cb8df3905e9a79fb6fc69784efee3460db11d7391829d1977dbd23df15563df048eff9dfcd438922479737c7bbc8e5a39096efaea052f0f7225b94ca8f32f05ff56e01d2f5d919d072f089ff5d6c1d2f37daee68feb1ee0f586dce85f0ad1ca654104656c17c129bb2d94fdd72747ba3bc976352923ebeff7ab20f15fc79517c3ce3ca91cbcd24b9c643f49a5db1e548fa4befb007a5cacba92e0d27fd0ac65f433bed049725e616d105eef4bda37d8cefaa24c67193270cf688cea24dce9522344ffa11cbeac8bf8bfd6ef4d7d8d79c51d51a3771b49a48e93dcd7f1c6521eb4b99777f9a01e52eb01348257d7f2f0fb76bf9f6763417cbeec7d26a74f7db83))))
(br 94
(br 152
(pk 8 11 0x2296e3c4bc232eea558e88d6ffbb3e6ba36df78d32e53c03e0f1f7de9a42f0de5cacb497987cbd50eef18d9aea30f9717a5c5e77fadf229a6f090ee93dc882fbbe306eb71b75db81337776fbd6a398f73242c1973dcdf8e91adf396bf7bdb8beaf2311813ef6f3e5908d6fa1c3c029782ff5d25ebcc5f1a1130fc55eebe08c3c8af4593063536853900e11d7c3cf732469ef1a245534eebd17ddfd21b77f)
(br 170
(pk 8 13 0xfb760fee34179cf2a3bff684b7f6360c3abbb5c0709b15f7d743c7788bcc692e9b7a21e0b7f3777522935df1b6d6a47444062f5bbab3e3a8deaa0beefbf5c79f7bcf3b7a85e72c8dd9ceb379cfc39fdc5e471de43ce3958eae1446a17edd8272c2d750be34c7bb05f8fbef21925c5ef2c1d715a39ee6b83bc9c697e09e7f6ec46e085e9779fd5bdb0f3750195e73ecf1de71e6069efacb68ebcfbc04fac04adcbb4758e4779df1e5f5d4bd0ab21e66873a6dfe7eb781bfe6b3f5bcdd93057e24d4577cf173a682f67daeb9bc22cd131bed91a9f9765f229bef49a2763b98e2f3ccbe47e3bbcfe4d8a96bcef85df34df5c6a1bf)
(pk 9 14 0x17f79a69b92eea1b8ea372f0e7077ae3239c6254ef35de4b9352ef387b3e59f7d208abc8e27c45ec1f75a8c3d8e6e0bf1c2b17e1e6fbf23910c137df9d4b716f8f7a1ad2f7f26b9afc4bad437ef08e7e5bc25d6af6e137f17f9aebee59d706bef097a87896ad57dd5ae97358bc57eaf5a3a4748d2dc8ea283931eb7991359debfaf41c03ddb97f485e2b5eeb8497abf2fcb54537e0878eb217f8c592b2eac179075632d4b236ab51befc0906e128fbf8ab689bd0f0bd59d7321791b7f117d623f49159f1145b1a0e4c7b7135c4e2d7bf4843da56a564ef2d2c89a59799beb8489779b96418b2045fddd2e564bc9a2b25e2f88cb88f119a75bbad5d443cac8dac796df8bfda97e1a8a770eebebfa5cacbcdd4dff48d3e5d446978b243db70bc45020e21ebf0b2ea05fdebffecacc6bc8ad0db)))
(br 106
(pk 8 11 0x1b83a97a9971cfd4ddc4aa9642f73ad57e0b3ea29ab00ff55bc7aca931492eb50cf1d4b96427bc955791c097712aa2163597bf8f25f856ab971e5561a5f97f797e25c14efa09a8c12caff5cf26f06abf2b061e2e56fce3358a8846a472f05884d65efeb45fafddf76e39523837ef2befe472b1608cb3574191fbc9a897e5fddeb5172a164ef1663a559d5dc097adea3ae1e60b8c8f572ea7488c19eef0548c1522c61e525947d73bc532e4277b986ba95980e0dd9570e6e4f83c611cb9837660f1ad460ddb7c1baa8b437f3517)
(br 115
(pk 7 10 0xa498526e14b98bd6cdd9fbc17a997831662d83cdc1c3383c99672e590f5b9f4b3a5c60a3d9dde5994d5af59c092d9bf7839e4b226cc92092eef53a4f3061ce32ac8448ec1df79c517)
(br 127
(pk 9 14 0x15916dae337eef8a85679c9e7889e60a68978f278b6acbabc97f17f4b9a9642b3c877becf22bc1314f24eff7ee83055979f116a2c8c59521565d4c54b8c1c552306fd091cc12fd091c5979df0c8595fc78a0bc57a1a37c5778f99eeb6471edff27012590deff0f0a51ef65f075c5c1ee4484f37e3c9663c5eb06ecb457cbd3051f7e14df8b252b7062cafc98bd5f1f2a6ff062a1a2ff6a16a3aeff6be335140b3154b8bde7e7d85953317a2cb6be22fca76b3450413763db82459f717c1d70b21640383564141ba592e81cb9c67939c7138579aeeb58f2f41483cb9641e56c8ad62a5e8f1775ac78904ac81807f24d47e144b70a79d13ad4061e2f5e179d59b65bc583264f05e17cbe0c17066f9775aa5d4bcc1adfc4bd55a8775b295f042652f9783e315488292de5eae28065b21e74bc1ab206626079a4bfa8b653e6975f2cbafd)
(br 109
(pk 9 13 0x1be37fdca46604499c78b6c511f70918ab62c9335edd31dc4aed7a3dba0d7c45dfe8a204c786d4b31ebd8a91e1af12b6e335217b7418b5bd770f60f1eeaedfbb7f17af7478a22ed26a5fc8f9a7732b8de64d2fa9fab506e2ea7842ab8a293897721149d64f83faacf383c51c1d35eebe8183c8681afe3cdd04f4db64ecbe1ea6b0b3e06a7ec185f537beb05211775ad5c5aef87919b155911a5216c0ceb53b5775f830d4bd218d79dfc5541c6b8cf947bcc8f79df6a56a115b109e7571559fa2b220d2404d5fab512a0f1e77cab84c9507bb16f6aab91cca496d7bf6ffa4bcdaf890af5039dccbe44c1591665785477bd3595b11d6c85593bbdbbc934422fd658797a118f045490af789109c4a6a9837707b7f72261e2fd66adb155eb879c497a94190ab2552fa6c5fbd2cfd0b79b4d136b53ca0f590a7d64791d073414c1af7efa87df752835ef12ee29e9b239786e23adf874523353c2f0b752b7ee61ea7f1fd7b755ab2133caf55659ba239077f20cdc8f2d9481c5356792ca0c295b3cd5bdf507d8352352397aac7cd3c65f4a6f7892fe997)
(pk 7 9 0x13c090b235199eb278238f0ce12590255932fbaf745fdf6350b2adf63dc7f55715af5c7f4572e7d158b3e612306acbf5bcc106bf456d6241fac19709bf85ec82b6649075df4bf2bd6d7a4771df657eb17)))))))
(br 116
(br 121
(br 167
(pk 9 15 0x162ac76125d60f8ef041f0deeadf9e5d25a187c1fc759209e6e8f2774b06e87934e6520257d7f77f30ee9aa445d63e8424bcf6807f794b1496b591f0794b2dcfd71aef93ca5ee9243396bac5a675f1f43c3c8fb5c2977731e076493b8683b9723c2937d73bdd10e07f86455c622a1ab401fd20b8c3bf3267752cab214d057f30dcbeb379b16fe5597cf9389fccf34d8f32826a909ab924ba09454ab0b110dd64ba11bb733c4530a510bb450f0e39516220b59a6a1905d63e573f1243e863ca19110fab36ae9e669b50855f1b98f03e6e6b25a0375933ee9b8ec3cc7d0f1879420fe56068d79a77ba36b348485562befbe63c9315156a4df8f77da79c31e6334780f67bac3120d2b3d69a335f15607f8f0bef3679b9b4567942ab43dcc7d6fc70ad571d6126b23db848bfc7c548a91e0e4fc6e328c4825d63332211b86e77198e606a6bad578f791f03b9755c43d69240dc24ac376b2093ade6331f8606809f3860da87656f91c6afe64cee9ac8cf75809f37710a842eb5fc6fe7ac95875dd2d43c7d2ed85a067595aeb798eb06fac992b089eee675afe608cabf81af373ab8f1f00377a3c1b99f3d726671adcb9b475958fdd9b)
(pk 8 13 0x1ceb30fbcc0b0fbccad379e19fe3750c4f6ea1f9877f31fb6219e757e26d77087993bade4798799423e07f8f680fc7b5de290e8e2c10fcddd9a0dc847c92196bdd6d1f2c1ba1f6dc3cc1093eee210f37177ddc48c39735bf82b39258186e15b69082777730030ff98da07ce07c03dbe735defe873cc8443f3bf886330794b5df3c11752db78c2fed158f2b6c4bbf790c5d03aaa6fee1ba186852e3aa3700d0959e60ae650c3ced390f80643e1d5c8f3913c3e86573f0e157c7c43e1db9707f))
(br 123
(br 103
(br 167
(br 112
(pk 7 10 0x90417342bab17f8f3eaadb7c471cd2aefe1cb7104dd2b379047d4784aea3cadf75906ef9ba0ad83aeb5c42b6dab75e787bfc8ac58f9f7223bc14f7fa2be3950c814b43dbb8fd06e65c62895772dc6e25601b7ff11b8238790eed56f775e0db)
(pk 9 13 0x8548fde681fc5d47825e5b48f03cbeab2acbe07a1eb47ba1c851dfc32da6b290487bc8167167a1eb4dc33bea108548fb81204aace247ee425334673c99e43d69be3848204aac76f1c1cf00f0f9b83f8523ced51fc61b83f8b47684212910f1bac4d6bad1092eeb271b89be38841fe300d793e4a6ef1cd03f807f8e5416c3d081fd4cc03d3424abeb31e67b8c85c6fe025e4b4e338ee96a998f26b2906ef9865c6e26f3f2b10c0a642104c540733b04dde4865277a6afee217de4a50865820737fa109e247a104fc8126ef2339c7e464eb43dde428f5a6d4f94799fe2e22fa1065b50937fb344c20d03c0299c12f15f9aab10a81ec2ab2fbac79118481e2f81e8478a3fe8c8be8f03d6b8aaefe4361798cfacbbc60fd3dde47b74355ad43cdeae0ec53e6e9a2c1e1519c0a5fca63c6747bac3afe46f7759268f9e33961d81fd658207839b93556ef1d61d9baf87d3703d56c1071d71f7f092e807bad6a3cce2ff3f0f442be64bbc6144cb8c7d55dd60ee5b895db))
(pk 7 11 0x1595eb637f30374ecaf8c1fc7b83facc067b8dd56425d7db66a158788ade577ced8cae96a3d893e5b6ac3ce3db7070f35e30377947db12081ee887e9a80fe027e80f215a6bce025e56cb6138856cd6cd0f0ad0c55cceefba3bedad3e4f6e2fc3fa6ae37f))
(pk 8 12 0x4382b678662ae83f23eda15bc5c44dfd013363ee6fc33c250efc4367be855edcf5b8fbf9b11f7e0252433aae3cd09afd04f1e0fee7bc426090df807a155a1c1bdf83fe60fe01fddd1e5591df858bf1f2b9f807f598f0d12b8863c7db6826a1ddc7b41ac790f23cb7bb91547f18fd78128f1b43e5b560f84827e31682b9fad9b59ec1ab8f219f2c11f09bf36c6cd8645bbf2b33d578f0d5c85a6a046b6ae09d2f6c16f7d5cbfee075ddb350986e37f))
(br 125
(pk 9 14 0x78df96a9716d2f7e4baaeb5d267aae55e3c5bab86b2e17a5d27492e9a55b70efe31ccf21398fdf8270b7bb86bf50c8a9f2865eb4af191cd68958d432d242855d0669a9157cd5e3c7efee41c4dfd7cacc303ecf9fb4975ea1fb62af74e247cd49fb14441f5d012f2ba04e3ef138f21961f92907cdf59b655cd27cdb1b8f9aad66855c7956375a3e43193cdd1e49a3ca1558fa1e38f25a03fc300913b75959267e603ff8dd0230ab62a6fc2a5fc0fe5f1beb222a64330c88ae1fc6c77903a11f2b1d65ffc5563edfd56372fe04be42256eb2fe42abf1bbe60caf8f28a3ade3766974b40e9e5f22b9a2d37d645d867cde50aac7ed855db57cd5c783e03c071fab2ae1fbf81f1630d5edcdbba6fd2c2adb864b03f54bc42ab552ad5748af69552f1f0450e07f86e607db6a8478f90c695bc878949aa0ff2f1d)
(br 115
(pk 5 9 0x34bc83f81bed3bbe6d89213a3d374a1caa09c09e183fb996c493baac397)
(br 109
(pk 6 8 0x69aa3c8caae6eb4e325ed1c68a26bbaac6fd1f5b41e53cf5905f65dbe0bde655978f4af57bab5)
(pk 9 16 0x29dadf96a9716efc97482abad74895c2eefedabcbf8fd77add0ade209d1e4bfae9176d974d61f787195957d37e5a807f5fad16fa82bbf65fa2c7f7b902b47f9842a4c4a1bb85f79a11bf1807ddd20fe1cf1edf2fa13cce2d7372e80c1fd651f347397d09b4f2d73700daca3e6e383703e093755e0e78030907f01d8a07f03307f7183323e411da9420e25179a93710812eee311478fb6bacaac71b277175e38598fa1558be533410af9488a999c4de7e563bee8526eab1f38c16048a7dd0f35df1fa42fb0fc9482115ad5d453738579a3cf51e8b57fbc2b10b06ae451a4d253e266e3e63ddc583b5abdd05f624291beb25757558f822438782b0cc243895dd229bfd05f19c66b575c41f79eb30dd76efc5b17caeacab8e35b8fabf31c629b7e75438910c3a45b9efd8a1f5a7dfe49f9e642a13bdd4a7b6e68ba066db88256b8745fb8c247c4f56fe9e41c5836dc65777cc70ebcc0ad6d57fa1215ad1fd64fa5a670ce1fbf0701cad14dc2d450aee809ce23d3ac5dd5c7d974242b34d58a4e30cdd9c1c59e1a3c027a7cc874244cfceed5cd3bfdeb54b))))))
(br 112
(br 123
(br 169
(br 152
(pk 7 12 0x8ffa862dfb423a523f891b7c4472b078a246a1fddc9c1b992cc8f0d621b8cbbee9eff4998bbcf4361e60a35cd04092500fd5cfe4a37c1f30973c257be0a3aacb225166124a60824ddc816598fe0a77c6304c426345c7c974105414a330fcc8f06495cb1cb255d83fccfaabe36260807bcd34ddb70917d340f4aab6259067c13e7ea5a1b8859848bc6db)
(pk 9 14 0xa22fcf23c8f5a512c8c109179e2174a870fa9ddf81397e94b217889efc60c6d593556032ca1f6813929c4165cb03037c1f338978e151846b4562d339f7e10e47c10976966b4b382ab8c88f3d2a2543843a5da2fbff71e6218ae6a1df59e0ac96e25d374540cb21f6ee410249433a5fa1c56b6e1e1b95e78bbfa322b12b0f15e79f5576df72cdfa8eb85070769c6560a29403c3e124a13be362c12b024975f3efd7a2c048b8bce605e2b07dcb46830db574a2555c540f95be9f4c84a8e7df9b43045c2b12b963e8c39612396973efd1a87bec33c0f6203dc4ac7131fa0f9568f35d0df52df86579b133c650df5c51a5e6b8d732fac42f167db3cadae9686e28d72c197dd72ecb78b42504bd73cad7d992697c36e170937fac42d32950ca319e952b7d4b437146a8db))
(pk 9 13 0x2c05338ce15de66402967e8055b2ca9e877319dc603dc667cf18ec3c67b6eb0ebd77d712f056cf7df307d5f336c67438dbd119cf75a8df87b9640c27db0b26a1f6f506193dfe9670f034621aa52ca270f75b09cb287731c6cf4a5b33d57c267adbad2b0e96dc4beeacbccf2ac0cfa32db760fb6fba8dfc7cd144cf5b11d7304ce31f3c2d2ed16f8c2db659112b095ee6bc82da3acad466827e8d19b9ec724128ca8eb36f4f824eb0ed446b3b5177cc32facf75b8b976cac460b23a1d5b0c8973ccf5b5a2b51d70ce174bb4dd2c2f2af8c631a017a225a1ddb8dc42ed9ec5c6db7dc18271445e08cbe656a273e886beb43e99dd6128f2fbb2ac944b12ed23fe8514b71c25f0f717a150d368e5bddc4f7fa0f75e79f4147ee785eb82cac259b9e6cf2f7cbea756894dc5f84861596a5afdb950dabe0355a88a217eecbeddedf807af812471b818cf4ae666651134e697688a82641fa86a21cd2ed17c4ae6b75fdc437dd70e6193175b075d68512fca839993704f9e576c46f7599eeb323b1206e9a94e39e1a5d8dce3543a39e6ee62585bee3efbdb624e6be6a59ef))
(br 122
(br 156
(pk 9 12 0x6d73047df4b7f0e8b98bcfaa267b6bd5acd1d1738311e3e678bf7ab3a782fe894473320bc1e17b6f6fcefec40060fda1f2f0bef47d0bae819280a1f2d00de6c4befe2ebc496693425f32fbfad63407d19785f7ab60dcbc255f1791c1f0bc2f8eb39bfac7bc787c17b858f09017b1678e9b9915aae3d6d162482ab8aeeb6a59ae60eb6703c1f39f0a7994fba3e84b122db114fb3899dd734a02588f162abdd759ab50cf344d07cc4ba065e126e16b340dfd58a3cbdd4da799cd6e688f3162455ee87cc7ccbd2dff48799585dcb03375cb16030c83ea36c4a17f3c7e0c0f95b6975f4c43e2ebead5b7dc5f1e0b2d4b67d8f2f19fe28d01d39f981afa075d6a296682b170b45ad96e7eb78bc46a7bdc8f069ce6a505dea257a8e6a7c5c5707d9c1786ad37f5867173cee89f9e60f97b968c2d4799c7c9f8bdb5bc0dd150f95f996cba8d0fa8cd051ba0607eef99784815f985c03ee9a47e3d19c28353f7b9f5ee237d32e5e78623e17025774db4b7fbf)
(br 168
(pk 7 13 0x2aa68cef15ddb19e0e6bbc2aaaeff4f91e5f489ace4eddfc677836f6cbdb66df85af185eb7760b72f4d4a9711d092697d2e90b7ed45cc832651de66ff3c23c859abf84812ebf5899e5db8df59ec634bf2ec6747e9678bfb6667e176e3b2dfaff561cc14ceec66e9cd6b341456c1d67cbce373f5a5c2ed9d9e5d8cbadf66dfa51f)
(br 176
(pk 9 13 0x478c9345ec7e8030d67dceef17189cd3425e35fcbc7c7db99608752564ff400f88bfedc2fc119bb1f6f76026eccb1d3062fff4193a53239398fdd2231bacde66655deab33f6525049bafe594947f3c4d373ac6103cdc3755c647e542692dd0f9905c779ea2562fe5fe3c624124aab758fbbc32837ac0dbfbbc945d68bf8492974644d25fb1a24799c3ac257f189bdd0c98a5bbd21ba686ebfa6fd559373c9abf8eb37bb1f2fbf05f2ef13bd7f090ca51ea8f7c82588bb6219313cfe978f771a3fe92b92b92f99997baea3e7e8f547bc6d17c87274a65885d9baacbc2faa03c8f4af2f7f1f5883b7d78cb93d579e32ecf34289d6f1ab9574ec4a89c0925bbefbba40375df792b1057de3b090bb13309efbbe62fe1bbadd97170562fd9cc8cefa734b34d2049281377f44a6266fe3eb5)
(pk 8 14 0x32e5dd06e09bbde1f157e1507df28f49f27cf7c6ad4638abf0ae9195da8df85f73019f4561799d27d158be252fc719bf03378fd1e25fb6360c26dfc75971287c29f7f25628d752f8301a074bce3da1d12fc701d06aec3ad3f2b32a294190bdd0f8ed44eb6b23e191772cddc656282c1ab07e0d68e5944e34a4d26f184edb288c5e16a3f73e8069b990ecac0ec3e573f510567d01e5e8f7c4aab048b956051b44ae41317d4a215f4247dcbbf85e13b0d13bda03cc3a5fee22bf4fa2eda7d06e3b2b4ed44f325178744afcca2289783c31194a25da15988c897ebc45c35cbefbfcf))))
(br 152
(pk 7 11 0x2f81e8eab718c3f06f4872e91ab79b575d415b7d8375c478b8ce28d0d01b1e8d2df9dd1e61ec7bc5cd2dfc714682ed596d2f9e08c102bc43634860ad2efb8dfc7378867f19a8e91a322fc34ed0582905b457be94cf0ae1b8967bc02aa39a38565b5abef70661ba9c4ba4f4be1a17c3d28a6a3b9a51e782066ea5919e47bdf7ee8dfba5b0dc6febd97)
(pk 9 14 0xdc1e35e8e6871297442b047c398f8371c624b340fe09cf1e780ceb2091f7251950a22e8b87c95cb3743df8359f343843f8b133a5ee8d64125f8b32aef975a2389732df8971df1b041b929920f3c4af143b1170637ff5855ad252ccb86ebf97cbe870cb9e372fcfccaac0f5cceb16e580dd0e32e5b10ed45837e3e4b8f321dcd2ec49f6c7316455946f5c616f1f2507c9544146ecbe124b35c60fa6a3c124d4b079f7e1cb2530423db0a1a20a7608f95e8882a39f7e146fc17fc3f07cc1bb977f9e8725c33b049669bfdee64bbbcbf8e79e5f4a28770f397577e59f7128e49426aad3bc138dc88551cfbf1577f7a0c4ddcc3e4578791a2e59b987f2344aeaefd0e2f68b67ad36f4ad2e2556d9e21d9e6e561bad6dbf0c896fe16e0650464b6df78569e8bfdb5b2e19f699e46565b7e5902d6f3c2d05612cdc75bf6e7df875f12508b984b7f0a2966dfa1c16dfa5f0f10e16dd8097275132c1b65905ad928454c93c43ceaf99e139349b7e5fd37d6efbbbd62250e743db29f7ac411d2b9a7a30464b6df785b32b65cb225d6dfc3d7))))
(br 108
(br 152
(br 121
(pk 9 13 0x33c8e288891c3438a530467efe6799dcab1c9441a8e5913d1c78921e3d1a1c57c12c686a1e570e2c16d4211f04a38a505c4956872ffbf9dfe68e267895e61dfcce23347a7651f711a1eed7c14b4fcf3dc55bbe791fcc347306a55d25e761cc161af74a3317c4a2bc14ec84a3e6ee212384bf35dba502976e1af719e081acf90bba93ce341fc4e819e15ba9df32662490c740cdb4571c48cac9dcfbb839e7839ddba3f187437ccbf8235cc8ad440cd4114b3fdd76eb2fa34a59ef04aa7afaa83f8ca6d0a4414a14f78a452be3281d2c896febe4e609b54160aa94964e30fdc024755176e61d4a0f2723e6ee7b9ef9e28a3b8dfc0fa3d74de5d7111d9e52469477ad0928f526f4e9d4d7c14ee765f11d3d2f9837f72711d052af93819a822b6ba394c32c868473b8472167e0dffcc2d029591f4160bddc4a70f97)
(pk 9 14 0x6931164dd344705c9ea49ba682f4349ab1d1493bee1dd45ee8e712bb23cd02872a24725085c94453cdbd5c1f307fef08805f9dd94bdc247bdd5d8627cd2cdef1ef5634d59194cd268dc2e4416377b8c1f79bde961c4d59f497367a0bcb84ebbfb91755aba2bb7b91a93cc8c3412bb897cc157c06ebbdcbe9a04f312a74eebe0fec5066262823efa2382b92751e2ed5050dc7c174785fc7e3e0ccbe0aa704679b9488ef71e68fba23868ae3cd1cacca15989ee0df377af9665c0cf8950574942e1ab37ba381ab37b9b88e28e1fc7991c5f5c5246b33cc1a8ef70a52af82f788e2230f0b89a3cfe0bb0f2afbf38fa26a25deb976aa5f17d55c2fb82f7e2ab226862f7a781732f7528727e95c8a8f0b937dc4113b8fc2e8c888c445905960fbc789d60fb8bc17165826f2bcb95652f72ec7723f79ad7ef5a8945e13b28fbae84a87128820a7b85eda282171f37268837423cfe4efb84a20974967fc3ccf238682e0f980526e15034ab598bb92685c9bee504f75591ee86e096461ef70680d1110415298206bdc212382f988375c4cf0b0885e859ec5c3c9a0b9747e125152505041ba1ac6fe6f))
(br 160
(br 164
(br 127
(pk 8 11 0x1e51c4b9e0ae2a0667a8dfc95e65105c06e5488e3900a779e36a7651f30d175b5dc5bf9a7a1a1dcb7a0a94b6504aa57c060a2dc3ea8a5056a3c2a4db44a250b958a3f5b5c83fbc3907b3c72f733c3f83b419815b43bdb7f37201a7ada79b9e2549e62522af803ca46e56e48abce7875a7da7f0695b6a90ce96bf3d51bf33c3747144e41e6d05db5f492e54fb945f4e41f4f5e44d44a4e4a59e3e05c12b03f43a3e494785c3574575f272eb689946411cfd6d144ad49f4f32dca3767a99f67d6d3cc2ba3c7c06bdcb7c1297bbcf04b7199e602f779b280741abe0a942395be9e412e0ed14cae79007749257651b548fc397)
(pk 8 13 0x2b3c908be3ccf404571e4a73e7998b6924ac2733e2b42ee4e9250c4f4bec6f267ed12e418e812d4f98ebcf2fe099e4fea7aedd1de43cf0aa899f1497c8f411440486415ba5034797b83528ae415f034482b75f5a03156614b716e9f9874ea1a039e930a033852dce154f73417ba4105bf89035076a9971c28e1768a257e79e07c976823f6d4ece41e563ad6af86381e56e5819b4da70a514fcadca9bf04f406ebbf4b3a81891e413ca88e158a9738e9e614f9a36a9e6ab3d1c2a23aa935114955453a475b8a0b6e510f331517589496db95b907f7e3f))
(br 188
(pk 9 15 0x7bcb8b7bdfbc2ec7d28ce8f1df7735ee5bfa2f74aebf211f2ccf779f79084e6f1efde0de5bfbcb9777f65c10c81e1bd7e079457c4aab0246f252dfdf764f5de7309dc91d3a8f7bfb2a1cbb2edee067eebb4bde12bdc6fde9e90a59d41d6e267af7f30dbcd5a83747aedee8c871454f1baedcdf82546721753dedc7b7256d8f970b7a54310c56a330a9e65f01e563cefcbe04e0519a543463962543bb1884ee7bcdff479b1f834de9a239831d595cc4788f328e0ca3adc8f4600ef440357c9e9ef7475b90cce09bc02a52d16e034721b6b07decb2e268dd294f12d826e3ac21c8d2d82dabfd10518f259960b6fbaecde6d25129913520919960b6fbaeecb7e2ecc8271b0a5f23bdd766413f0a8374a027dc250b8492d1cbef3379c56e04e11fb4de7984f9a6627af3472f8be6eb7c1063f6333fd2d2515b8b04f704e15b8e73ec06ddc4cfbaef1fad51f7eb88ecba7a10ec18eb98951d2589625263dd76945beeb8a360f7e9)
(pk 8 14 0x27a4b16abf1cb227ef460492c944eecef1de951d73472fe970951d375fdcccf9296f067854b795df97f024968f3c8afbc9ecb87795a512925c44820567cf2576573473bd7f4b832d3208b292dde8f32e895df89625a3cbffa192b3785bfe8ada52ad51eb831f9bad67a079d7478e93ad7b2b993d0795fb2a1bfc706e6f2680f6dc7fde279596786f47cb8faa0b4b8bcd1e1cbc7fc2a311bf51e3bd066f78ef6085e5efeb50d7f31f73fbd287972c72d8e9bb460ed3ca41d31d1dee5b1cc731de422755d07076d95cc1c7e897a64108f37cb80f0f307a32366fd0e28f46f3d7ef5a968ef4a3c99e4aab43946ca12a3d157937edbff7)))
(br 164
(br 104
(pk 6 9 0xa20f0284797a1c1782e0dfc479e4998a3c1f2ebfba80f9d1565c4711fbc1f1d04751ef4b)
(br 184
(pk 8 12 0x2b37aa93fba2f270faca068084a044edeebef16cbde0965c9d8287c01d06a505bec0fe66c5b2dfcbec193aa7fc4cb81a5f17dcd12414eadf651bc0f1e4a213f7815d94c89d37857d10bcb295b14c92e7b80d0ec77f3142762deebec1ea7cc4b3f74cfce856c5014b650585ef2f709fbfcddc4779c945e397b84e41432ca56158cc13e15430de86b721a88cf8b72ee6767bd057d9ee1380550466312eebeecb83de18fc1a6f0330db295816e68223d6e1985efb19980eca8e897bddc37928905ee6f1f128942e0bdf66f05035ee2574b7dd97065d485a9d0bf3928953a30a50f29052a77cc7728279010070c82946765ef8d)
(pk 8 13 0x21b2b98726d39b2a1bf0970becf4b7f67fcddc166d3ca14788f4a877fbf085dc3694a7636eda8f17b9437f8f573bccec2d2e9fb1eca17f2ca07f7ade39afe853b0456ca060d0bdfe7eee36f44ef4b8bc113f02ec197179bc97542ca8f554ee5d09d12118fd083ce242701a4cde660988be941477cfd97bd483cd4b9dd6030dceb1c48247c0a969df98eb03e3cde23dc8bee71497c1cddf89e7738e3ade60f4fd7cc2f3163ac0648277f3529dd950821b280c1e7473c0d7122c06803ba1ff3b281b1f3fbf81ac2678beee3a39e1653e7650de0dceb79a9308b420fefbf2b)))
(br 156
(pk 9 14 0x1e6018b08e06798c5d447f9a5007f9a5472fbec0f4a51c53c2a9f42a158b74484a71fccd24717c7a50528f4f0dd4f3045d1fa7d621182a51c17982a6684a5e43528fa63a3ce68842136afb375bd8e383712b859a667cea51ecae617dcfcac17f991a094bdcbf3bed1c11e6bcc4708e8fccbd2e9bf89496bf8a45622bfcfcab799cf1c2923dcd291eea4d4b11e9a96ffa56a2ac2f0452160bb2a3d6f135e62d1e843decaa447d945296fb11f650cbdd2d3bae11f6525becba4a5beca8fbed19485951e8dcb42ab2b9f9d125bdd3a0bfdd3b3485564a9654792d08a4594251e8557d111e728476560aca45f47b09d77da514ff30b9d68ff58374247bdc87e82e95cc418a12f8fbecde558a4dc1f251f938b067566e8f7bed118565294377bedbeecab7e386ec10f3c71615a57c19abf8522f9abfc7934622b374b4ee9bf)
(pk 9 15 0x73cfeae2af38bf1c00bc497d2a7704050b95844be9d790143f1530f25c06172b4ecfe8e05bdc7b8838a11e4bd1190cba3aea238551a2a2724dc20e4dccb0b962cf3c52b9f8db9ec5007355667fd511e42c393ce79baac444ebce2d5c373c82c4a713755ade13ec3ad9d7d4433edb3f39a89baafa2578e13f266b8577df0a8789c34ceef04f2974df9544a8f9a11b9fdc38bcfdf1eae2b2fc5616eb79e4578e4b8f39aef5fd29ae97a4583081e2091fd2feae2bc722b501f37f98be2fc74fc3cc0ddef28e09c4a8f2d277e89a951e47d97684ae1777dae429720b7904105ec59d47bc84ecafb5ce3d5c25328f1e78a193a58befceca8f72d18be4d1cbf5a3c5b9052f6e2c799b9b6cab79e71c0beb4a49e2afb1e6e153ca5a3c2f8dc8db755d95cb00fef3cceb77a1d0f375a9cf895b43ee76522a2cae5df65945dbd95cb526e8f18b65bfade17c5afb0b57f16e4769d95dfa1)))))
(br 104
(br 125
(br 169
(pk 9 13 0x1b5049897fa92e2e1655610eab624ce3ca09cc55d0557b4417887f0bd2faced47c1aadcd2d978957393325576681fd574a88e0f4907f4aadbcc8fe25e5e893f423a4ae83fcb849e22f4b84c2f105244b8837407f631f3a12f1e17a6b2e122f48e5e7123797a7d2432f50cdd9572d83e541acbe0dd712ac1fc123a0c1b87d89e26bc07f991c1fc47bd12441a4a341e1bd5c3ce57371f9517cc4631a0b7415a32b869cc7c3047cc88c6506c1bb0f138c8f86e07d5e56ecd1f41e4d462ec34e6090faf82c1fc621ea317a7b1e5f418be7d1fc1439e6160dc7c0f79cd037070d39afcadf9343503fadaf9880f70e86e9223adaac5f17fd0b718c8680d304d57b8782c8e0ff765d28f1ab9e60f12816941fd880d16831644a374381fc8f02899bced8f96cf262ba257cd280f1eb83fb1931f10bdbb0dc96564130495749f9289ca9331f9a1aaad7a07fe74b)
(pk 9 16 0x16d824baae55e54f14be087317a7d97fe29e832fa595ecbb3dd039a5d48f964099cc7efe55c97abf0cf7655f6745d39a3cf79db602ca4628d2f0914cd3ac105586eeead40e36d4bec7a74a78a53ec3f76eb06b097f06fc4f50689c608c91e7f41e1e53c8e2158352e77a113b125f294f57a006d83a0cddba3eecb8be97bf3e86e9eeb81223bde3cc8838f609824741c301d06e141330563c7d4b9964e32f85f1f8338de60dca78de63e11f57bb84bf7e0ddcc1238523c7de2702e4164e29241398bcdeaf756b2a9668ab16fcea82ccf46b3577db899812954f83f836c4a1e45ad8943f07777b356a16d0f56374d0940f3d0196fccab8958cd055c99f9a537ba099c797c1339a2f576c19b1eeb36a6e3f7e960260c70a0903d1c03c626da383faf40c59c9286126f06ab051471b86e13807f12aa3e0febd11c493ca3c2707a621f03cdd0e5e1574a796084aa4bf0cb68362337a0a6ae94c129670ce328fa091e53688f9666b9906092124a8ff70ded83738a39ef1e7b9ee8eab5bc1c3c048b88c283a39cd4a01da0aa8ce6e1ce82daab347c09b69be1fc7121b9da4a92c861d2fb98a453062fa39b9e1d1b98742897b9d3ed7a5faa0ff2f1d))
(br 131
(br 175
(br 164
(pk 8 14 0x2b5df52582b514b0b62fa11d44c7854839d08ffa2b1da34158be7c9d8b9090290829da998a259629431fa8e9eb3a33a509f276762964c0dceb4ace009370799d8a58269656288514a9dbb70246295b72f1ebee0ac244d2caf4ab5b60b91bea019c2f9c79fb33bc4622f46849e6f117c7ce95733b38758a5815ccfa3fc58a5d64f5310c54fd1768262f59d24117862ce777594fc31d0cf0c1b8b296294483577db8f3abdd2ae0b5a81e2b2929e07c82c52c27)
(pk 8 12 0x11a3544b25520c4a43a8e68259b8e3eea4314bbbb67b85976536d138a2b65b0a2be473289c28aae3a0d45ebe78814a5d71bb20cb7561454f7307af102a7b9a52584e12bbc59d28c1f14bdd71537a176ae3125fb75e8674bfb91c37b665138e48d34677ec0ff701e6719cc98a886a5db8108d89555adbbb0f34b6235c6753d8a5047b1fb76e7852ec8c32bb7db6e200fbace7981f577ec1ca883d884e3752590ce03d2eec9d259e2941eb0fa84a4b4874eb370a376e1e97db09da96100f4a722cabbd3cd2c4d3a4a0f0c80f5a94fb88f75b097896bf6efc2580d668c8e0cad43d01677eeed57f72e92bdc8c6e0f4ce07dda901e2592a8957f70253a8e92c94ded964276bb510dd1e03d292d484e9ce0e0f3727433a8a525afdb8395))
(br 167
(pk 8 11 0x18f38cebe304563e4398d5829f359db019642c8cea403f803bac99db1f02663eabf980ee958906ac0fe1440f798499dd76c0659626e0be545b95179eeb62f43ce84bdb339955df5765925ef6eb88ba6775a5714fb3bbb1e14fbb1e0a81bb8eaf74c7cc47a5742a3994f9887758fa50e303dd63e1657ac4739208fbac06ce21d6dc60b3e4569db7e603ba0fbcdce030902c7c9de0a941807a1c536dcfee14deadf1c7a5cd)
(br 161
(pk 9 13 0x2c8bc6a3dd0e2c95713b69741ceaf45b5ea5eeb880553d79dd176db122e83d338fc7b59734b3418848b9c61f2624ed85a7b56639497c2fa9b757cc3dedaf53d090a5076d3dba1eea4071383b6e78f9a1acf9843f0a8385b07f9b5970eb103133e6abdb0c759e31f189c720a9f188563fac9cea7c5d9c9e83204b17cb04576fccf3608bdd374b0ab2fb136c625fe301fc5356833c57654bc8f18bd7c4ba62127d176f6d57e1d2fcb896f1e705f6ca5f55719b6972c8b6162f6201e5eb78e5f07ff3aa05fabbd23c2e15e0de3ce73883a7f897f1212ce803eeb9ed9eb2f2a38f333cee914ab17aa738ab6d3d73a89ce0f0600ff36b2120258aaf752cdc25a3d3b6caa4b4e8c65d069e96442a53c96642ec79178925f59fb7a0be3c960971fac91e62676d93b3d43cd75)
(pk 8 12 0xc415f5918ea42152f4ac1832faa2798720f7984ea4b26d1e7746755c7d2a1e3e689aaaa7999a4753c6306c1555226a50a57cde54f1193380f2bcce1e81f669271b12c86e1b932ab9d88c737521491d4423a883e4114f493111c6e139783f85e52c497a759ca7b10a51eae138da9d09c15c676296686320b684931b31298cd53c28ab81e9262012c6d1178624998517a49892e3a9671479d82ce23bcfb60a765f03c570b456f60a4167453743c74482e154f718e3ee595e8292f07948341ff590525f7a179483ffa8590a48e5f7b76e3c7c3abe08ffb74c4b2bd9a2902baad88a5f5eb74b2157d5885c1fcddd430faa124dd36560c1bb3aa8377355b314b8d89642499dccbe315b03d89251e31a7cd10eea886a4be53d6ca6af0a0ff1d97))))
(br 115
(pk 8 11 0x125591dcc474a3e192ad554f52c473838c837974d77a90a58e6ee62d81e92251f2f05f523e941c2953362188492990bb2f321cd299d493bd832d8526e07c1849c101e1f832f124c15b470eaa40791c921f37830c69e1f609823bab2e66631138318262256713b444b208285f6fbc1fc304be0c18b3b0668a791fd611eb7b1199a9412fb91e6f0a7a9f262b7b04f54525506239f32ab78924b82ce0b92449b4462c124c82da310f81e5e126ee687)
(br 118
(pk 6 9 0x30a5f081fde01e5f7fba55d857f49bf12e60aae94f9bb7233247aedeae5f7403d87bcef55aa97a5d256b6c2ad56da482fb6ab268be3c674bdfddbd)
(pk 9 14 0x1c2a3c51e5e2e9797cab7f55cbdb5a8f1e75fc532e5d194797c187d78ddcd0a5360c957daa5e0be3c2f83bf8a57f3e8a5897fac5f5591ca791f0f148cbe92a47bb4fcbde8f1312f09ab79791ef4b611d24c4ee7caae5d55dde3cbefe1780f40f952fbf91f356a87157cc20d6eaf8a3cbcf323cbefe2380f23c18f7aa3723db2e88e6d5d8307add3f2e0fe07ed14af740e260f958078f15da3c2a6be08f13dcbea6d13097cac79dfd34be5f6c078c3cbd1ad86ebb61520496f0ccae2b5f831180f23ef00f764601fdea4bd7585e65f5df0a94f46c11639935de125fdea0bd2bd5f8545ffcc6ec38376dad556478f77a0c83a7867ef2394f83f509a472f4d2f2fbbc8ea60e82136d123c78299da20f066420e697afe5b78af8511f4795009f147cd29fb7a18cb85ab6cb857f44663cbefe5d310bc63ac9139060fe88ce32731ba2f8bca5e60a188117dbe15ef07f23c15c1cf9388f9a5bbf9745a31e95c7c1c73798671f9abf95ca8731f0ab8fb9aff34ba24b380eab8f97a3879a35b23cc4befe20d88bfbe8491ee63feb0c9db5f5571f148e7060d155d8cd5bc1247a5fbf8735fd2b8904c9fc59eecdc143a5)))))
(br 92
(br 152
(br 118
(pk 8 14 0x39cdeaaef027c7a1cd10cebd1970cef90492c371831b143bb17c1ca7f1a5f7de8e621a53947aa9d65c252db1a8b8d8aea5b3e8d086ecb7b8dc872edbde1f796413c8b8c13d0e5dce9e8bdde47886b743c8fb844eb0de6e21e8f03877344b433ad577db0b7dfea55cbd71b13dcb61a58768d38cd6422e375b1020dd8f750ab8e53c6e71fad425e7b157a1ef0ceb762087473c33f596bf702a5a1e080afa24a1b9e2edb7e372125eb54ef55bb182c50cf17c966f36360b5a5a35ae75b77f)
(pk 9 17 0x135de3cfb32124d778c8670f8595fe9a673464e67ef5bd286e09252fe0b3a3bef58a2cafe17fc12498848472e77b16ec237f7b7173bc9d47cb8c1cf11bf868477660ade4792cc8ac844be87cedb3782f4905762ea0e34ae6212923437993a94379d57d1ee3971cca4848d0c95e6e5bf27374e835a3f06b3ea4371ac8bc286be163d1908a61dd83cdb747660de3ef2c8951e1df2e4aaaf3e3172ec2efbc5e3d2fa5d18ef6dc8fdbc78fd6a4bb3ce6421ea8f6271a5f59751bea83ad4c689d138528a91d128e784fea79e65f51a1d2d71f85d4eb2f2709485ac2144d4467b59251ae4e2e450b70913216289cf305f54bf760de5fcfa78dbadc6dc6f522dca46f5105ef07f2cd345e7986b2486a500daba1e4946f44248681a8f2fa7e78da1a18b124b76a7f1dfdc8158e3431e0ae770907fef05f9ea785643c77f1c617ddc1ffbc07f7b90addfe74148beaa3c173bb8fbc1fc47db07cb68a8faa5b71f7817c789c6885b841f7c723c1c8ad4215bf31cae93a3e878c4f1dfcde3b))
(br 160
(br 118
(pk 9 15 0x12f0c06cf7184bef5fd2e77b8d7f5a8957433ddc367d1b7e8c12dfa58ab2e7377c33a9df1b30a8090cfbd54ea278821ba6df8951fde964b9cc9ecfa34ea4b9cc3c7bc2619d4410950ceb2e176e9fcbe1efbc3ef5b81be19d65c434bbf095ac03aec97590282786cfa37bd18492512f99913f84cc0aa2657c1458f7dd86767d9f677a7ac42772a44d77a5fdc12ce6ef47f473c8df72f576f704ea401a6bbfdce8bbcefbb04ef75220a88327abb3cefbb0318ad5e7acf09c5bcca972292514f79eebd5aadcf72829eb1f1f8bbef5fc0c559701e92dd97d9ec9d30a9759fabf7a93a2bb2ec654b1def7e8f5cef1913d9abfc79ea1591ca804aea9069bdea5da5ef86cf91e4b96a6f2788ff34d554bba8520c84aead7cc2bef0bbe6b5268379a5ad77f0512b6287dec632755c5f2b30e9f0e4f572ae2b19feebbbf2f8ab993ad78dfdad2a5db)
(br 110
(pk 9 13 0x4e06ea41384f788efe04e974f42db584f791e0f6fee21e2bb65b376b09bfce99e14cecfb214c8cf959688796e085256c3d0cc8b642996d46b31f8acca88cf6277afdad0c2b33e6126e1b8536c51bfb3e688aab99ec7bc274b06ecf4f6fcb65a43db7a39e9e851798ddad1a5efe024b44122918556f1f38546c7758c97d44a6fc4d1f719736b03e39b3a7ab78ce13c39a009cf3acbea233b4d75a9274a22b29b607a5f5219c64df3dcdafbd28baab6cbb2eea17d8e9746ef141eff70c52c51ef2b217c265ccf47b1e7a063cd367a0bf0c6151e70ce6820494cde68f23d2d8f7860b1e88c8eaa0a3fdc70b8272755f97520b4c4569773ec1f0963e874618d4fa5bbc4b188498d2def0d4cd1e6411e12294f52e6ad4c118a5dfca098f784e504c58e4a77a561adf6c4a18dda3c6207d2c35bc642478b10faae310fdd88f14cfc51557145e63ec9c8f2d8bfeecf53332960252d1e1b86f3514429e429e8bdf047f6b7e6f)
(pk 8 13 0x38ce617d0df8cfb3ec078ad57da252aedbbcd9390c779592d52fcc870e687a532228cfb3edb56f3bc6f3a9d637bbefc4b22929330de0aa2da657c28b6df87983f3e864a12a1a6a89bd1e18967c971f8c3f84bd494258f9ad7c2f7dd8f34d47cf4e61448a620c2929cc87e68fef09d481ac929e83c031b8373efe378eb565c1bc6ea221e1584b6b43efe758debe33cac6b43c0c37219bd4df81204b58a71f9286b5f678be7584ad7c28271dcdea5446b292763890793b28e797dcc6b2ae865605c24094b63e6025886b29785216b8fef07f)))
(br 156
(pk 8 15 0x183fdfcbf9445f639537ebfc1e78889508e6bf03f9085fa7a6f832fb4206f7e8321e8a7654ac2937bd65f9cdeb721d40f07c3b8258bac197a7a1befce77dadf8e2751e752f7992d6aeb7ac4aa74ea3cf0487a5ad47ba7656fcdc28a914f98c14ae68d0cbdcf715cedfcd0b54e9345825f7e628d009256b1e7d8dcc928c161d378c427f34b43efe11e5f7f7ac11f30a63c52105ef821f619c20dfb0654de3b0bfc14526affae2ff1a468fa516a2f5fcbfc7badf76c3d6a51a4551e7ad37cfb1eba78a60d6f62ea39efcea1f3786f3a852f5bdbadc754e97f5f9bfcfb0b75fcde112dca427c1d7bd)
(pk 9 16 0x4a7508867cd4a0fa19befcf71ee9d915aeb817159831cb6d0837e6f1d87543c5710bd06115a9346f4303e4539cf5f0e2739e6f7e07f2b1590bc456a25a181da903fb9bfabe38379117fbc10f2937ade7dbb049da68fb8ac8950f322b279a6a1e8d9d5a8641599090cb04c2608ffb9bc864d110aa4c8b7a68fba513b127edc4ee689344ccedf88fbf80797d570fdfd0f0455f5640fe3960dd45ee648f0d4d43c5e8511441041c10371343c5e523e8ff3bf01f9a60a3cbd0f268eb5f041f7bf23cc147a3f52b5378ec67c6833fc2dfeb28d1f03717bcd6aa4bfc692e2f565d45f95960eb8c1bf2b28a05752565d4df7d83ad577fa96ec72f815a8c31f2ef2b2ae32945382611495dd06544a61a5df88675a68dcbea2433a89e36e30fe64edba3193a899487455370c9797dcb033ae4b13eea37dc4793c76b571b617d54ef5fdcb5110d7dc78a2fd7d7f174415b60b889aefbf3881fbf2f379d75c0fe2280ff1a2f8df7e0675eea35c6fbbd))))
(br 152
(br 114
(pk 7 11 0x2eda6d37847862d3bb9b2cb9b44252eb2f8bfe66f7736a3ca6614cd6b9e3ef2ca8713bde71a58b41716ea5dc119d43cf3ecc3d4cd6f8cdeb50054b130aa5d94e7cc00face1e2b1acef6d2c3bad73c60b31bcba2ae56ae85d0fbf8279bd59)
(br 106
(br 131
(pk 6 8 0x11cc1aa3b896a54f0a2c50a189336792c17bccf55c296dc67b93a8b12a81fc6e0fa751e5cb231237194934e329ef26677895dc8f04e768ab1a0d3c0918f78292babc696b5)
(pk 9 14 0x29ea66b9955651bd365cf33bb8cc45259ef2a8639ee3f34d0b17dfc4d4a025692c301be57aa5650f1f29e425b9765b89412a5b70b621546f47cb98263de0fe1bc6dfbcf353dccb20878fcd154df2f7f25d590547e2953c0fe1287af39a590f92825550f03f65f34786f47aa83fcb8a24fee4e6791c759ce9a87bcd44adaf7f11f2ebfb8c9a771bb9384734468f975fdc656b50b2af887d523ab280e9bcb32e56410f53eabce5d346215f1d99e65f7f050a7f19645649ab32fdfd080fa123bba3c3991c9b1e94b4b2566cfb1c6f6e25d7f131fb28733171a1269663c1f0591f8f2b28ee4e38d9e59db41c3c4714f1352a1e25b103e5adbd1c1cf09777f328207dc9d21d510b9854eb0e4f4137a1e8e5db6b040af0f6dc2db67e47e3bf9de6277a90deb2f98745c9db7078c1fc0de61fc766cfbf9cc07d2a397607d473c5db6edbc77f9a2518bac4d4adb8c5e66f01559ef2ca4a371bc8fef01fc46a7f184ff87bc9cc3c37a1850cfb514772730f2916f30a236ddb682594e33bc743db98b047cde0b2e590d))
(pk 9 13 0x43c74dc43c6e474a027049d379746f6547cb89a8788e593158dfc3792d59037ef5952a3c1f37cb9ccb277de837c10fae85d9a87bcd2d1e6762ea1f352dfc29e6f4fef44b255d885514b2543c254bc1bf9592ec8f25896973c4777adc1bf789582872e8cb2e4e1a0a65eca8eafe5fe7e2fa7a7326dfc5e56424ef09aab82428fcb89a977f37828bd00967bcb50e64a754f4b25651c2c896b5372aedada895897606e7966fe2e1b7bf96a5e96a5e96b82a44d559712e6f2504b5bafcd5a9655d04a3c970f9704b6b2fe1e0fdda766dfd0f09a94526f3ade89d25cd3043792d6e5355deb50968f0124b87cea1e0a664b752c1737a77cefec45577aed6aac81875afbcb5bb096aa2f8ddcccf5ddfe681bd1e3c5365970246e259bc6799cbe566ec75b3c96a47597d6e97bd4460cba7aef4e9de77ab376555ddfdb72cdb)))
(br 80
(br 118
(pk 8 15 0x2e91553e8f33eea288e460bfdf96a567167e5fcac97cb516a5667e0f4373777bcceb5f0f6fcb552db96999190a359153977e0ea36d2cc7292380e47037332e5652419e1529f5fd6555d7cb29655ffc5df2e5643b9bd655fc2f994b675b6e19c842afe492fce6ef3d6eff113d15685b3207bf24a505963af55e2383d0a11c1c904c863f02b399e150b2bd2bd8a5220b2715e595e8aca3a154407238960f0d62f72d938dbaedc8e2fc1cc9c472b3c2aa266dddd7)
(br 122
(pk 5 8 0x5befc57253bb0437812b2dfd7520a68a5bf2b2c1d7)
(br 110
(pk 9 15 0x17fde2dbbdd6595513b7e5796432ba87dfcb28961f097b28e7bcb25651c2eb5a1e4e966fe13c28bf4d4b23bd62bc0d6c6b2904c976ca35932e53b7e07dcae97eb32e84a588f3a87dfe7e22a5f83eb55335de0a2e6594b9594716a33dfa2a14824b233dff7bd6b2af8162db77e454b4b20f5e6ba07e2b340787a0fafbcefd0fbfa50c15aa916c7d0f0a5347efc23c072e5921c25ef4b8969d250fe2ab28e1acb396a582cad4ac8eb1d736fc7c2d5334545ea1f3a5ebbc5916dd77f828abe6f10f01fb6ba87dfc29c11e4090bc929455258f9beda1eb51e445591aca50b412964a3eba49cfe888a7428a525965305aca5070652cd64652b07f271e6db85e43c8a9a20f9db60daa59289544c887cedb0c7e4a654461d0964b8fd44a7a39e173fbf19eafbf9de0cdb16aee7df96efe00ccfbf6b16a5defc7e129605aa8db39cd4b96d5f7f19ea55fde949a2292497bc23e0cb87473d2c96fcde5937)
(pk 8 12 0x5fe78243b9e49bf42268be0c593bce83e2b2842fd0cfcc928f5bbebdf6e47bcdebbfe353b436a6ebf91ef58bf7f72efc5fc7d6a4708fc9a521a257af0943af59bdff18b0031c63eebbf4bd64ee8f1302f574309250d6fdeb296274957c059fbc9fb04160373df85106b854701abcb37f0abaf8be032915cee29471e1d7a849665c9725d24f310bacbe163f7f6502ed65fcbc00f9fdfdac3ad48597c7efd0f07f))))
(br 160
(pk 8 13 0x4f1ad9e5643d2fa58a30c5f450577781ff37797d7e43253cb6cb83fb911d7e5f9c2ab4f3ee2b7a0acdd1591bb9a3afc972b273039f77f9e208e62ec4b9f7e6797c3743b98822740d9e7333d777f41f723c6f2512b3c5179ab2255fef0573bd340ffbf997d2a1b982eda2caa374c1474eb0c5faf82ebf374b2ea431f9a5c940ff996e2997370bb743479767bcc048397e48757e1a73071ce3473c0f938f44a8e9d65cdc7e4e0e1b9496c35f5126bcc1f4eaf85f0f6edc1bd1de153596083fe4e1a22ee797c5704106e0dbfcf7797f012d44f2b3e670abfaf97eef26bbd7c1f2b227f9892278f41d2fbdbd7)
(pk 9 17 0x17c28df82bb943da03fbc83b0fdf639611d479c9287f5d490f7302f2543f5efe3925c87920afb527bf98ec1fc4b5651c1bfba180960c319c5f56514e317c5afb934546fcf35652c1c60a921e0bd0fbf84a7506e9607a971bb6e5f37e0a91283e6f03e6e9687ad4b28be1bcd14b268a52743ac241eb0a5c507c3d374b19c3e6f5a8bfa6c54c2cf3743c25cf2f8959d6fb80492a1ebe3594b4e92dfc5a8948a879bcfcc2378c2cf4a37fb97c612d434b594257f710a87adbe3f4a6ea6fcc5044df7eaceb80c3debf99fde3de209657518645bf12bc35d3a91e4f22ad41c2d2282f9a526799fdeedf892ba5f5aebb880dd36fcb571450b87c2938ad47125bf177bd59d7beed8aa5bafea212c8b7f8a1669b7613f2516c59a28adf7afdf97f09496f217db5a8bb5b9b7e87eb8048956fd7bf01056f5c8b75c6fbbd))))))))))
(br 164
(br 122
(br 104
(br 115
(pk 8 12 0x23a9d24bc0791d4fce1b96c0f2ff0a374717e0c31b74fce01f54e241fa74a057370669e921a550920da38fd3de9557cbdcc24bd4bf82e713fa9f4e0239d7c1bed45a1e1894a5e8e39f685b37da9cfeabf0639e9c53ed9fc9ead868dabd876da4687cdc25b5ccfd43d73a1e2cda8640f99098dcffeabf559636a95b0b666e7f0e8373f3a8a7850bcc1179ef6cc88794a5374711cbe2f9bc18398e799d3c166e06b692fba48948e0b37095ce9feb4e0767b2f99027b52485d0f0ef688789fa1e034f5b29bdab2e6d43120f0dd49e5ada9c0a500de839a95791c1e03fcb0bb5f01626d97804f530724624276949760798756cb6365e3b08e12024415bd92622afa91ca4be2f325ec1417bdf974fef)
(pk 8 14 0xbdff007f72f85f835368a545a75fc457a8f58f0b917bc149ccee07bf4517993b6ab4ce62372f8be0fde94bf77894a4ef3054a2c825a2fbbcbf77a2bd8490bbd6a895ebdeb5ff2d8bdce7a862c4aedb5e8f547ed4bea86ee7833d407b64bf541705cc9bcbbae3f0921717f788e2d5b47b175429ef643ccb6d38f7de418276ea86d41ee755c3de0fd3a2ff9de41aea9c5d3b8097c1fde8a948f29e8e128be4117d6adb060bc2f5aa4b68830b5ab68bd57565906c123b7c537e0b988af2f23f46fe08a0e260f1e27505ac9b44726075307ed4090280f6081657df01c2ff313b0d8b2963de20cdc04bc58bd6a90607a9e01f57c4bc2d41ebd0bbf801f6d6b548e16a0f06cb758d))
(br 96
(br 99
(pk 8 14 0xa701a55bd4927f2394f7beae68d18d922df4f33c8218eaa1e647a98c1d29544931d3ed11c83ccd43a730ca7343d1cdc5051f8502dc7ab78be850f16fa7d5dacbc743bd3894651cb6c9bf91e47dabd54d1ec91d8abb52f5dcb58d474bc17d1e87a9fb50bc8f2485778a1f5417d3c3417df2825384d1e879928f2f0516eaad447c82a7b4772e6f06ffe2d45a85f7b97ffaa196f8768d22d3e3f11d9f0be2f3717d2e17d2ecccc4ed50f46a3c74a78da4c2f5bd0f4696c0f7141be1ecfdb5f16e5f97ff64d510f1311d649884aa9b48bea6e19e3adf0359f374908e834b1b4ecb0dc798bc6e2f890dc43fcc62bf651159f1bd65830941a2f7122c312879892b257efe27f0967f2feebd10f31d7b4f13f6383514db9f835fa7bf)
(pk 9 15 0x17fb54a00bffbe29cde037bd4e95171f8efa6ff095c2fb5ef17a51e27885d2f78957b7f658d1c494fef1b886fc943bffd4ebf23cc2a6f17fde77a9d965f8bfc7fce6f67451cb3bc6ee70ca53978dc7ace2a87ae73b94ecec6da9cc2dc8f7ab653dc6e5f7af85bc5fe372d4e16f490b9554f1ec143c1ffb54709a3d8221f6ea9bc2396f82268765932f1d3200bfe779de65ffed6358fc970c26e31af8bf6bde1dfbdce1920eee7b7970bcc6ce0de5dde0916d7c98bf6a648f1b50ca2f978f3bd5f82840be3c5f55d82efde13b63a0632d5fff9710df85e7f9685cabce5fc3c2d0f17cb8ee97798befe0a3b97f1e6bf7e39d74bf5076a8796cbff993fccccb4ff7b7fc9cba8d2fef077ed5cf2ffe8d17ad47717707c42e25d4eb51858f02432c7c74214a671e2152fe0a997ed378ec0b91e4bdd0bed0b51e6397ff37853a565a298fdec2f2f91c16fda87d5369156e9c71a9c0fe717b980f1785ec4b2add398413aae745e3ef065bd191b5e3d92509ff1cd1539823bdb2f1d2fd7f778b536c74bc6104f7bfc29f7bdebfb292b112a3a03c942de0f01fff5596253109bbe3a5fb58df5))
(br 108
(pk 8 12 0x49aaea3782de9ce639afff928e659496ff68f8ee2aa3d96479be9c596fe8f23e9efc1f5faa96511eeacb0e6971f894df4f8f570b7bc16f2eef5bffc322dc66ea77c68468fd38b7ff9251a4a631994ee74516e640fd3a35345e5d59670a85e873c91f821de0d55ca70469985e8704cf045eff01f055bc9adcc9bd1c05bbcb54ec637fe09bc63f7b18fe9f82651a1dc66325a8475f29c59556b8fc9417b9d6b1a0a74a9d97d1c49310b8b58daacb751b5539fe1747c7eb42fccb5f198bf632d4a5a99e5f53853aaa762f1670abe3347bd86f2fc573b8f2c5e33165a84af2091cc673a72ae318cd92d66fd2bc8fd3)
(br 116
(pk 9 14 0x331f39ca76594f7e8a2f914ebf4f53e447978fc7403d1f55d4478663f65da1b5aefe8f29cc9c7eea19b2864da328fa7093b4ead91c4d3aa8fcbc741240932c7f6b663a36d3bae3d5c268b89e3a754691dc123ab2b06ae1d59636bead609a315da88aa4d5fd4731f8eade0f83e3360836beb1d597691d5fd1eb28f94e17e9d96bfbbffd6f790e667f9bb845f51251e2b8924577a73bc3e3be3f29ddecb368fdfaf7b5ade3bddc35a3bdea45f2dc02fed9f477be9eaf935e14e8d8e819dfd947c33e25eabab2d24d6038855583b579c680b19916fccb1fff29c551f5dc7e3d5b2935596ef2fe5ba9c2de5dcf54f75df7b594e7a83e9355df8fffc538dcc4fbd9412f547a3122f371f6cbbe3a64a729f1f8aa2f5ac68375f96e5bc7dde14eb732613db837dae7fbdac5aa9c1b83bcfbe37ffedb06ee6160b29c2f6a3c37538ceca124bffe02eaa3db4aa647e9ddecb02cbecf1997e64ffc91cffe0f8cd3bae3f0b5ebb4bf7af79cea7124a7bf0df9c58e6da9b5538321f43eff7ebe02665a6fb5c2068b596d5890332d03868e4f7ffb58b5778aa375fc596a1332def198076d5a8057d95ad519bac6d3)
(br 100
(pk 8 13 0x1ce0696f4ebf106ab2e4746fa714ecb558e9d4965d7f62bfe1412cbb9d6e315ac797e5a8640a2d62a8f439556fe619fe6ee1176bf6307f65f2f1decf915dc7675a7124731f0331f7507f3e3d59fef7383ecb451962d6d2979e0fed6f0b70fbb8555f8e96a33f067ed1d17e0f7a90e732f687f852dcfdb3e1df7d3d5ebc2f883ff7aa3f685a1a22fef6b1de5a84116a2ba7603d5e85378325a8ae2f3b8b5c7e0344da4ecf22bd514e0f9b8ae2f8365ba9286e16a4bea318fb1fdd300b7631d4ff2f557f3293f88ef0a90bdea40efdfeb9f07c0e751496ffbc7e25dd4de1cc0f153d7be3b4e03e9fe9d4df9ea1dfd7bd7e2902eea53c765c5bdfc282f3d7bd883e8a77aff3e550c4a7d7be3ae61ebde8a0245ad6c7f71f4fbd)
(pk 8 14 0x1e6b7750dbff4e03f4e946f8d0bfa74ae7478de8a16e5e9e8bf4eeab791a454784683d962d71f803f1fad7fc5a914df56d8f529479d69d548da7de894ea16f6c5bdebbe3a2fef7680d2dd1cbfa9de67bf796e3ccbe674bff914de0bbfe3b6c760dbfdb98fde697756255c3e3cc947a4ec4ec7f5933ecfee17e8ad93be34de67cef4bd573afbbd1ac7e4a459a3fe1546ec71f8c514943ade6b5258d750781f454682fdfb9e9ffc01a9516fd1a6f3ae397eff2fd4f3787ad537a9c94b78d3ff3e05bc6b12f0c56ea7cbbadefd03854ed77655f1cea777afb58970eb5a03de4bbbd6bfe578bf69bc76065b7fe5c0bb9d8831ab7a5a94f332f8fdd45e929783716a70bb163fe77e2a8ddd46f03f54ea79a52f5a9fe268d78daffa3ad7af7c6d395))))))
(br 127
(br 114
(br 96
(br 167
(pk 8 13 0xf725cee197984fd0a9d0f97ff18e9fd38cccb6eb5a2d18f6cac0e878cc7c96be0331f0541a2f056032fcfe9c4b1d6e245e0f1cb12e573f371c49d6e58eb4efcd08b1082b038663e87bc50b8cf7a7389538b4ec087af80e0d4cd4ca729f9c4b5957d0e388f78c82ab83e560f857155335325cc6f10f8ad30aa18ce7fb4385160f0acb57c03c580c4b5f72c0b459dcac1ef312d7d3bef)
(br 171
(pk 8 13 0x1f4f7da3dc07b5f473b6a2b93c020b0d16f1e06b9fbd6d3842be0d27f4e13cea05727f8a3a2a85bbc571790fe4fe0cf702bf993d6c7a8349f1d02b8b4fdb45cdc2de3c0207c5777aff885d6f1883f104cc0abee7141133e78f033008dc3ddad0e8f7a7e7ef5a0dad04cc74ba3327ff91e7df15d1336d17ad81406b72d41f02e8f15f9c2fbbc48c2a0b42f208648305075bf0a819bfce51e9d1b7f30570b8bca7178f82b6adc5baab5a08f18fb5b0c3cc48c2bb5282b6fbe22823761eb4374183933ff474372d29d6883a5b624029a88fc6e0f547c11d07b5ff5393d7d0f)
(pk 8 13 0x2d6c6e13d09c1f5708e0ada2b0ae336d028b1f0ef3d1efb69c1715b0f6d17bfe66d13d7416da3e0b7a753c7c14bc04eda0f0b633278375b859b41e87a9d9c0bf36d53eff38be01d78342e05c2708a8ff880ab602ad9dc7d0f5f14e07cfc0790a7600d3b0f43f5fb7ccda09c2cbefe38c2e05fe256ebfbb8b7065f27a1e2af8c6f388fe30312a7add5eaae2719c68aac11f15f2a01d83557f1f4783e09255820b1b878aab716eab076d0f2f5a817ed6e89eaea345777020bbb8c7778ffa37e982e353a3768a73c634348d53e3f234bd680782abf809ab920efaffe6e3173fcda9602ba41c7eef1d5fef)))
(br 108
(pk 8 12 0x4f0f7779d608820b8efb42dc14b516e51db8e05133208ba3d5c7d7796a0cfd02d38ae4b9e6bf847a0cb8b9f49edbfe032f91efe21e7779de1a23cbf33e9c4a67df78ae212397bb9a83b8bb9383bb93b908227622e7a8fda605ed0872884e05c5717f78ef0791efeee1080fed4247c1970e45c5f17bbb07bd48dac7e3e5327d384fd82a42c7d1e14e0a10078b4eefe01e5f05fcd3befbf2b)
(br 100
(pk 8 13 0x33c84ef2897e9777b6c18da79afdf9e7de8548674b1f35ad5f03c8adb7e2fbbcfcac17ed057ce53cbd6a03b682b814410e5480be657df5e015decf53fe97f05f9d4e0bb6cbbbffc5601be6a7f78f3ef21539591e5eee02a3c5a2293bd056a55c0e0bf477b9cef5aa901a02f3ef771715cd4770bbe8af6795829e20f79173fea884ec0551af02ba762d50a0f072bc2b428bf6d3)
(br 92
(pk 8 17 0x33a356ff6ec1276b5229ee51322a97d445132c77b93b104752288a0f0be35fe450bc9ef30797c9ded436e0f7bb273fce35bcbcd1155b71e7554409f050e304bc056dfb74d10574ec00b7f5114427b687a63696b8e0f8b543171e60d053fd6a2dc1a51322b841b75717f55a628e7949078e567381f5b9169c2f87f8d6a144a54f01d6e65b452078052d4574cfb0c9ffb58907cbea86ddb56e865c2af3ad5b4798f9d4f7ff5fbf817722b4681702a98d65f79adc85ff0342e2b0342e2b6b2fb915cba8d2fef35)
(pk 8 12 0xaf0b5af5b23b9388ea78b0ee2785fb65e878cfbf97fcc27edb9457c2efcac2d6bcaaa24717f4e47160e16a159b4bc59c6c3a8516aef159c679a1e2d5ddc9d4fe3798ef106eca7e78b55394fdf5e2dc97f4387746ed48a2aa9eb5228b85abba343477d3cff7b70ae2b05511cece53afbb8345e3fd7fcefe5a9ee3cca52c238b97ffd44ff0aeb71dc1597c570343d2fbbad7fb9ef05c5b887a39ef4e4f6d00ea6a2195e62d13c2ea3c2a05d8933c8f87a17fc158aeff05be1e4ccf89d74145627a1ee65cc9a820b68b714bcfbcbe00d51522e2893e5d1c13fdc8627bdd6e179fe2893e5c4b5f904738bc1d2882e3d1465cbe0f6c278c82dff0bdb72709ddd85abbd3b0b7fd7f6c1e17dde057afc14ecafb6db8e589da384598555719b6af510738f6d395)))))
(br 108
(pk 9 15 0x17ddd7e97da9ffe68f0a0d3afd2ce8eeea538f7a73bdfc95c0d2c81855e583451fee0dc1970a4ac5219bba4119ef72c86f06fc7c27a5f4a17c071512cf65cb23cb01cb84ae1986a752f7d3832165d62a241037073b95ca08ccc863cae8fa79d4a2f88e2825f358a8de5c257a7ccc2fcb1f2feef0cedc2b2bdfd1854a3be9dce3bfcb4f4c71e198aeefe612958661473c51f72ca7409795d1fb7de9c0ce98ac5b3c7efde4504e71bbc80fcc19879198072ba3cc8bee71e51f4f3b2e4f1e40d9785ef37913c666d2512df85e0bf33e75a81b4a8603cbfbe746df30331b23978131b532f3cad5d43bfb84a1b9e4708e11e57350d2f0cf2c86d4fb42efc06c6aa60f2f5a8fc6804c10a2c147321b904321fa09548e005334f678680d8f92868b0cea22f5fa71281acf3259790651a8b2649e678cf1f4e86f04a0814bffe190fb3cb3b42c85e5f5505369e447059d06c8d165e5b427ef0089e26165e4a739c846df71bd39a8b20b9e62f7747320f2056da7da827d3bff9ca7013920adc57f3778f25eef3a3c8585c6d5e42c2fe63c978ff971d)
(pk 9 18 0x32c10cbc8ae548e8171ac757d315ed0bdf5cf0fe4be8ef1eb9ea227bce34032914b3cac17f56b08d35ade2bc70bd4e2389dfd15b9394ebf162297f5fb5bcd3439de178f4efcf00a56176b3a806d05eb2eef17c05e6597fcb9ddde560fbffcea80c2f0101f79e611de4074f7df2c6d3bf9dfcef290a51ddffe2f97ff301bbcb256d6452fe17f0f01cba1e35960bc855dad050f13db5de08ef2279de9e43ccfe5c74c89455972ffa8cbbcda177962def05c563c8ae43e5eca7546d33539c4a32db2e1e5ddb7bc03d7e27b3fd4791f8d02fbfa5f687dde3cb69b4577e65af2401bbc178142d6aefa0b689400cbd7eabea87ed42f5fb247e34029de8225f04ee1fda4b85c9704f32775fa083ebf07cb65f6a1e05fcc0b0185fcfcb0b5dfbc02b683c0d4702b96d38b43e87bfc5cb8db8e2769f8b169de0ada0fbf2bb28ee970b9ce3d4ce2bcb8f317bbfcb7725dde2f411ea3287ed8e8db9)))
(br 130
(br 115
(br 116
(pk 7 11 0x15d6e0d0b33ce07e9d960cff925ea3dd891f9719fda7907dcf1c1f0daabbc8fd383ee6015d251ab7aafb7bebcf529d7c8aefb6115e4920f83e64ce0cafb6f3a34f70ce2db5960b06cba4d3864af0b25ed398878497a99a7cbd51ea12a71b9c280ae934fa70519edf7e9)
(br 108
(pk 8 13 0x1886892954e7730a44147608b7252cf122dd9ec65c1960967bc5c09a3ce93c2df3a27f4a5f53c329d5b82dca38a74a971b55b91defde05d6e64b3411965385dff2e0fb9ca765e39ee5f67bbcb3b439dde05b40d33905b458eea7040597db5974e06e95b69d54be4797199948291fbd3b0472f11f9fcb01a5f31a789817328f028ec2614f3af9ce2d9e5c521048e482da01160c89f128fe5f7a8e9)
(pk 9 15 0x16e6d97087edbd1b45fe14946fde29436d972c8a205dd4411e619ca381e989ef4fce39c6e8e1bd397831294a453707a551bfa978c4beb60ca89cbcb5b470dca56e0d4fcee6094bf4f52034334f528e0340d1717fd5494f29e15fe0a32248343e951c2fa983e2429da5f0bc056ca6f6a8862f834573229bd00d1ed3ca7d50342fdd269c62b61f189e4bc1f076a433af85717a832082d0f321489e19f55f024582b86a510f290bda6f2e39c345e094678d6cdc194b738bd6dd6be3b86e1f4b8352832191f9f94b9d7c27808c83472a45e2d1c0bc8f998caf96c59ee4fe5f43c2c97b6a85f0b6253d5e165f5db8f82c1a6736a09338f864da9da5cdd245f3cb2fede704c7c26c6369d962f8795bd8273a78dbeeaf61d1442bc355544a45714f0eeafa8a21d99c96bfc28beccc3b178315115c515f17d3e9c3c4e6217c6fb525b3a88011ba8b3da22fb60dceb67010960dc57256751905b40f69e5fe5f7e9)))
(br 155
(pk 9 16 0x57315bcb7c7da2dc1f2b7782f6dab99cbe1fafc911c3e0fff82e4923babbf7c554b16fd497de0bf7e1ba4d3847b7de944c2af27164cef10427067792f6a4a0562e4477a815060158b92b5229cbe941e97c61621ead97fd4a702ad91d852f79782fa38673746bed3a52794e074ce4b1cf79c63392cca14abfbc14a71f83dba4c90c90ce95f4b373a8be1cebffe6e754714e3401464ac13b6b5d2966fbebad50164fff08e65d51b4e6946bfc2b174b759530156c9e90ac525a2bd39297de3b00b1fd3fe29f696a03f552d4fa6350f053c7d2d388da7258cf834975ea7df92015b3faca53746d392c4befdffd8165fb631fa901b87a3ebe333d43716b5b7fe019bcdbff02d6d274a35d42f9ba357e33e6e8d5b5f99f077ce27e3f7ebe3334ed13fc7e5b9902de5f4319243f3f3207e376ba84fccf3afe3e9c19ba2efabfcff2dfaa4e7dfb1ea12c98d37d6cdb9215f4d6d3b7ecff5fa9ee3295f374bef7b)
(br 167
(br 111
(pk 6 10 0x1497f5382c07650ed934c16f60ed2ca9ef81fb605dfc0defa6f67b94b7c3e5106b0bcc3cd8d3d282adf79ee16f5bf9ee52250d0dc58157a02986df7a5e9)
(pk 9 14 0x6786945a777ff81eb3d147614b0adbcbd22f859a69ffc7bce83709056a2312f17c6ea52e9053a56fea74c91bc33e86e53a4bd78947258faf7e7c0e619944ad7f3e1601256cfaf85adbd816f6a67367fbc78dded7a4a8a6d51e36a6e7347bd92a1e2faf415af725be0a3efe58cebfa52e7e9c39bd85dfc791481679a932e4ac0b734c160b15ad0c128d3fb858566096548c492a2a375fdbbe3cd08340da70a797679b94bcc4edbe09db1f33d669d7f5f198f30be372ba79f993ccbe5397c845fabe385f0b3753d3daf7651f14c1c31cee877c05c92b17f41990580c145a55dc8372b5b67efd261168562c66da4517c2c2762cad6c192b0b5b37427bad8372b177f16d893cc1b8452294ecbe3cc594ef95f7bd80ac7cdd083f7f43cf306884150761095ceaf82cc93db4af8f88a0d17db7cda4cf0ad92cf0adb4a357695f0f33ade5b5ecf3d22c7c1f38d3d0bd294dc25d206853e60d758060ac61431d2be02a6d71fbc7d7bf3e2aee41f1682c7dc9584e9920ef8da79a19f8ab8fbbed80cccebe326e13b1685de56a6f7654b))
(pk 9 14 0x63ad86fa41e8af7b6f83731e729c6f5fa45801fec3e1b86d795fa768f206ed00cf5ab9207a13a6f6fe4a3d7f6cfbf62faf5eb3efd8154ebfcc33e3cfefd6bd47245bbdc8ea6250151c5ea6b77c266313d5e279a7978a22f144625f4f25828c45e4bb679877097a8f477a44b7fa9ad8ee0a220b6d7b4ad97fabdf7c69e60f69c3706e969dcc31fa863146e48df3c8f3866256e59be5f3a3cb12aedb12cce57a52b510c5e5adfaa9ec56de2ba94bc289312cf34ac54e9ef0d3f59236ba634178af49a637d7bc17ca749b9a5c754f3f2cc92985a524f6a2d0cea3e5a999d3de96751d8df7506e95cc3d6bd7a7ac697ac7245a2822b5a977fbff607e9dea3d5f4d2966e798dc625d4bef513b37c22be317d55a87a9bffb98d25bfe0ad5e1f6214dccf6ff0a86737e247f9bb7d7d2cfa534b36b741ddcadfd8afc97fb4c6faf7bde3f047df757783d3d5ce5f16e5fa729adf78be5a9bff819a731bd5895b69757b3bc7b75fd83d90f5f6d6249469649bba8be3bfec8794c56d23ba71b4dca5ea7ad30ac5bceef94c15a98f8cdeeca4f97))))
(br 131
(br 116
(br 175
(pk 9 14 0x5aee1b55bfb3ee7c2aff73e57eaba453d42d69f5fd9163c35ad05b82776b3496df848b4026aeee670cf774e7c8f0294cce797ce9fd80f7b9840acf510bc6e37d724f767aec0f1332edd4c07af99c03cac3333b59b8ce2bbb733a980795a9b59b90cb636a6be2b94e5bbcc521f629e33e33b909a877876c36be39dbe6bc2866e640703381ee613afbbe907b8ce190e341c7b73b8337d6ff38dad01eb61b30aab0a1828c99c3eec2a15c33c310dac665d1b118509c866719839b805abaea1abc876c338679236d2e7ebfe19cee2179145ee0799c1c6c19e1db16c13ff8d9917db50677909c0fa7e90bc3cbe749b58d1b2ae53ca5cb33c3f58e8b407948cc530daf8078cfd42b5a84799586c907484e108525792b45bbcca40f01ef5c904cc5aa84e1f7615155ea1f657ad3ccbfc96904ebe8614293cca57c2b5a877cf35f8bf69079455e56067ea15b3c66e803933ba6345235c6ff6938cad6e13fd1a6706d1a3322e7c57d5c5a671eb7cbf7fafc3374b)
(br 181
(pk 8 12 0x9732ce63e1be7c324f0272b009ce7ea3d09e45e703e8b7f1e39d142487c7a138cf86c4f02af852cf6584feb9239c271e6be33347fa924c99982cb8373b925ce64cf370baa8f2986e9e13867c6b9c570596fbe2ab891b03bccdc66cb3081b038cd7c5f1df7c6e1bb9a2dfff85f198be0d55479901f7b71bfa878af82722d5e719e139163596ea4792edf39ffb24f32dcbeaa360f4ccc49374687d83d24a378937cbe1e81eade5eaf87470a5fffcf0bc3282737468139ebe58f69f1d)
(pk 9 16 0x78b199144573089d7e5c6b3079c305b744e67d3dccf339de76d6a138beb60ff9999bcdbfce009fcc7c7a497ab981e9850cded837f55f33c329332ff3b2c7a9913f29f573ad47a98d0cdd7e5ea82d01e4fca40f198b0be561b4506630ed4368bbf7e84024bf3f04ec9f300f7a87edb3dce9e97c0969df65d50bffed22affe7b8c3396859859f1cb0dfc86de61f4ec07a3f5b5f423318568be29e14368516fcff03c17d3b3affde6330438387ffd15c679cf56a6e96019d62edb3d4f122f3ff81a31b547588d75adc25e903ff2f58d373fdc65b7b707aa98f635a6d949cfc6c49cef51e7c66f8437199fae915e872ee3999fac697d55a9ea3219852b50dd7eacbba833a29b86432f38e7ff5f067a49b997ab98bf2f5416731785532372e843acbf6c53f8902df8f4fff6937733cce7d3e584f1d)))
(br 114
(br 109
(pk 6 8 0x19a73bd3882aa53712ee8a71990705dddeabe3ba296c27fa19027191b1dc5a1fa7df904a7155ea375f199eabed99045db97cdc57193c2af577332e418dcfa1b04cdafafd8daab5)
(br 115
(pk 8 11 0x364577188412a77707ad38ae4f38d1bb20854fdfb577f9f967353c821380e213548265dc6c8d0c60e3577c902e2bb044275bbd4e779de363bd08b8aeefbe53a5c5e36ace173ba3fbc8a0d9dd1e1de5e120ae2f8f904291714cc5129478f3bd5c0b1b479e5a585b17db5471b907bc984e11d9d1e77a5d488e834792c9e5388eab2eef193de390da3f966a259ea8f19d1e4c5c25931b904ce9)
(pk 9 15 0x22864d6da9b56945e70cf0fe4a2df81f1b2ab0428b334709f48c8323d8f01ea3abc3613958b70cbc71babc272b13dee5a8d1b9d00e5a1b07d7e0abe07d963709c6727d477237e8c94d1acfe900f0f76aaa3667cb4fde90d9586e2e0573ba1130475bb57ae90dc78fa0b8ae2d77469a91a3609c685f4848772d5d0ba35b74834135807bcdee377e122d1b5538d35f59d0d6b45a35b4b3e8d2f090ac032fbb87728d5cabd78d42f1a8af4e7c2b2a82456cfe9fd94da4371beb93de0ce9649e60cc198c9365a3839c07be638373f79af95dfa7a84e37985256192dad413e934c6b2ea8b617a5c6038b4ac215be1436072d083c92bcf8cc2c3250b3cad6d16fc064af4db06f8d3d5a9b9be468331b23583920e0db0477df90464a914bbb8cc90cebe377e563d4ac4822b09056cf82158251e5b5709c2d0dd9c7adf19c67c95f321585c5aa617267a97c27dae9ef4b)))
(br 117
(pk 8 13 0x130a85bdf5e7ad43f86eaaefcf04a4fa715bbe541b989e51bea2b12fea0ebbc0eff52d6debe8246bcd3ca08ac25f52db3eca20a259628d79cfc912e3d0138f52fea3720cf2c91ee208ccc8e20a0e77d467c29cfa99827d4625f07a37f59d672edcc404a39ce9c8f827909e74a4b5e14a273c9f529c2f299a833a1e4bdeb931f4fef05c0d3cc17e67ea8f0bd55a823c2f556beb2eea07ae606e474784ee697f0ebbc1cc27370bec4828f0abe3773ef6702ffc989e65ef4374518a77bc178a48e6ee61794947bc27a7c774877319d0933a11e82904f227d87a1dc59078775fa7b55bde94ef3c81bb9a517814be0bfb50503fbe763a1e58c0aef262771775df)
(br 115
(br 104
(pk 8 14 0xbd1a17d7b4eabce11c2722929b8af03dcd3d4b9b90a86af52e0788eaf09cbd251a0ae9044f01397e416586eaa5f2f2f46f2fea1962ff546933f0e82f8ca53ce2fcba38398e6928e5e17d1f9f890bc4705fe584fceeb0a79c1783d5f4a14a4a282f294709dcd2e6e06241e94f511cdcbea3208d45b5f03c6e5e0dcbe2f6209d4f7b38526e08e36453707826158e923d2f01e523397d1cdc27002753a3a48f4bfcb27a539a93d0dcbf4f20b2ca70f7490b868e6be6452ab7b2e03662e6829d0b217cec820a1da764f981e5fe58f215ecea32097c317c8d9442f8d98bc9797aa427efa781bc825f293209c2f8ded8a2144a59ceeff5f09fbc473cc273d7bfcb4b)
(pk 8 12 0x133258ef621e58b673c1dc1237ef624cc211bbca59a84cc97a7989ea2c731dc998645e27d3e823617ca7d406e8279f519a79410669e0cadea2f39f9222bbc07a9e0dafbbd08eec71656edb85be391f168202915de0169d7de415c6753a51e47962bbbf78f28a0aec24a2f05904e154e94ef23948279877f353f96359864265794725c5e4b9e7e5a39e5a1154599e0ae92370da702b8bc14a7f97de6a18bb89d6dce6820ef5163c2ac1904f723bc964c8533d1e6a87732d38322e779775df))
(pk 7 12 0x970ce482c99fbfe0d73ce6199717d523cf2252b056945b9299fa47824f2fd447fab3c270acce4d38cf8ac0495f4e37252b951e479288af3c2bfb922a9440659469c2ddb097d08dc97e95725c935f504eeaeaf3c91cae747f92d1c0ae4bf45114b6e56593e9dc057fa622bc25f4a552f9dffcfa0f59e5f7195a59a99ef)))))
(br 125
(br 116
(pk 8 14 0x5478be177f05801ea7d319afdfc730b2fd3ff803d3bf9094dea2b2dda8a7799d7b5160aebf93f8597e9c15d4e52876d941550cdedafc3bb9e9c4bd398456876eaa4ffb2c0173f337ee7bf82cbe196d43e71b53773a1db028370dd84586ebf4e00f4c5a7ef75f19b6dfefffdad1a06e65b6fe3587c5a163322b682c645fd6479b69b84dfc5ae245b37f30291bf0a5601e6e75b12be3e86fc2fdb1a5ea1f2f864e142fe50cdedd565a594e3714fb4da32b7e706fee5f14fb48f09cbdcc1b707e7e64660db944cadcbf0cda8f06ca7da5f19aa2584fa596249b6a956d8142fcfdb4362fd527e0a366adb3206ebe8f0ba7d32f1d)
(br 114
(pk 8 13 0x3f7e005d23f7e0d8df6ae7469b51fd2bf65fa8161fd24705df82c65f5aefe5f806d7c7efcd665fa8f55ab6839af8fdf9aeff3a6916c6c6d57cb5d26d45f0b23996dc3cdc14c66e60c493a701df5a4df6abe69177e058b80ada4b837355f19e5f37ab99ccf3832be16a71bdfb581e8fb9c30ed74bdc5b695fe75fd38a72388fa56d7fd76a41a779c1b7ab484edfdab87989da8a6c1165add1f0d5f5acdd97fe0360d94c071b0ddcd7c6607aed57c2c6d0ed1fbfb28dbce0b83d0ddfed92a8bcbadcd416e65b79cda06f6d7f9dcca704755176c9b6b2c555394117ed9bed42aafdb084126682c61338916da2f2e3673809fd4227b6daa7e7730276d06269fd42f3057cdc0b2633551e0644ffd7db79f6acb0583e55e75f97d31d)
(br 104
(pk 8 13 0x4b65807abc8e06d410780f7ec3f5e47f5364c4092d57413fa8da13e33a04f6a0f0dd886eaf0c41e1231bbd14b7f01fda98a743098979a77b52571f4b4e1ce2c3d70db5a93d0f91c27aa96cb0eb9e80c4a1f16bd05ee4da87122d887c1d4b4e179ee943725928bbfdfc686ea794f0913b4e47e700f4a1f11c2729ca791c2711d4e5f1e83e0793a139bfa8a74aaa07b4f7a538a28e13a49065ea3a9f9dcc148bc1e4c2fa7052e629a7491ee471b374a1b94e12e7161242f56f49d060db1b0f9bed57e5c73d384193f529cf2cbc24e725c0793aa20f6a37016ab9e9f6cfe0da3c4a07f851b83c6f6a1ba5a3b9c6d01fb505e0ff52df38dd51611c134e0cbb59e847da9784e2ede87407bb5a1d19987a3f57d46211f6a37ce7a987848152d7d971d)
(pk 8 12 0x17c8e0defe5040bfe13be5ade3bce552ac754ecb0b217c7c36e511b995f0dc5dfb595ca865fa8c92e2c2502b594ecb72703f7e65813801b1f52fc7c5b5958844b8e73d7809dad7e258d727a08cb4b8da85c691464d77fb6980b37da85c0caf8962c7efc2d6820bc24945fd54bccbf517f2f538fed8d1ce2e73bd47961f2f4ba50b8e732fd4676d063a360da98fad3b2c7a8a54e967fbf1acd5d4e5f8bd28a7bfda14ea4375fbf12cd4c85e65fab5fd))))
(br 123
(br 116
(br 175
(pk 9 15 0x3bf99e7fc25b3eec724ba78378cff147cc0f01858966407807b3f2496beb6fc03d9e3301ecfc98d0383c668f4affe0323dc8f2bfc90a7e799e72bef37917c2efc0699f612cb63c11fff8ccdac79330344781a577cfaa4e1007df92d7c1a03ca7fa81b120ccbe33f9e0783b03bb8efeb9f520ec078ceff242971fa83bfdcfa3c76e44333afc660b2906f1a58cffa83301e5f67e7c2701ec2aaf305ff2b4ec64bb8cf7421ffbb83f60b4f0d931f5723c67ba56199d3828968d03a60122b05ff024852ca7c95a16f0dd2f8d92ff0aa852dfe15e667717b929e182b2661443266c91891891baee12caff64d3e666d00fc96250ddfdc257db6516f55c56e47746e4837b29b50cd571583fff3e6d2eb938d2c27da953e4a340fd6bc86ba1eb9f3ce499233e6ee67aa858e146eaa33f71dc731dcf3b5f5cf884b414af3d464b433e147ae7cdc73c9a79f13885eeee0dc846667cffc211bc746244384da79cfff81bb85cf2f993099faa5f01a3fd5c81a97c612c07b501b939f1a6a5396afc72e3a04e421bfc4e0d17c6f7e8d4b0ca997616d3511bbc895c0f4d0cf31b96a9ed443f9f4a7073c847457c20b2a3d73e2b29e1bbffdb)
(pk 9 13 0x1ff8e33ea509b41a6dcfa7009fdc0f027f3ff034be2cbb6be9c15ea2f3da0f0582b80f6e7c6dfc2ffb413817ffcb003f5c729ea7bf8018376dff24a72a9c6a77929c35ce3a5e19fcf12edff8bcabadc742f80d6c038d4b33c0f0c779cf0dc3db6e75fffaa4780dd7db73e03f5c90aa3edb9f01f15f1c34551fb71d058c8c730ed5b63d4cf4937468bfcf9fffa76584fd7c2de4797b96dceb70dd7ea95705ad9b9ce069bd523c29798b2b436516e3ca114f4927fee1f17bd7697de40b54551b8f85b99876e3a0dcbe7ba3f9ffde77f066c90595864e59201ed1fe640d01ed624037b806b786068b63d934c666be030666923e8765648695cfe9e5c148f8cc0b018cd2c057a7b43e16e10647cb57cac2afe633608322eca02cb708cc2d4ec656c2cad2cdd083e3dd843d1b8b1e22b8dca74f5fff1efc29b71c05cfcdc06c7a60dd845b1cd657cac7fb08b19e67c7db1f65a70ac1ba7e0fa601e5953b2b0c9730185a774d7c5f798f15f79965f7b67b85806f35f9f99193153252c1980c4bf105c7d3db7fbf))
(br 106
(br 100
(pk 8 14 0x730d66af9f517702b51091702f293173cf85c8d3179234c42c948b8526a317d15964fdd7e7d47d403515e7cf3dea22f19f3c9785c56041af158a78417d3515e7cf3dee7ea943bbffbdea7395733b3fbc5c14f7a9ebc52f52cd0433afe33bcca3df5ecf7909c00b9cbfde2f53b382ee703f3c793bc5efe2def3eca45953ef17a9ccf9705fbfb3c5771394d9de2719d2e8500fef0411cc070617f032cbffbc5c2b7f8b39fabfaed2feef3c8ff33ed3cdf99)
(pk 9 13 0x792f13c13bbfa9c27255f9584eefe33cae9cbf8bf2ba7770578d1eb4f83b40efde15f6a051736afe4a4b1f04b25e346bc88dda06778475780fbcb202b692f18bfa9ea359b2941ff37aa9725a3afe4be77f92e9e51ef0efe6a21642c425efe34fb11d42779883f826e4a5ef25fc97b233d7fe896e39c5f879657792c678f0343b4c9a82c93c0b27bbc96984f14f4732f25394ebfa5079a1d03ebc8fde252fe2c6d4c73e4b0b92f7fa8a7bf94e0a2fe37794a3e14e37517451cbf81ad938de65c165978ca6fe7e64ae5436965578f016496aeccfb07958176a7f1bfcee124fe27652dba135ef1d9ce971785e32d7e9c37538bd2957da38521014a496d10e59b70782e1ea895b69640bd336ada33fb5d64dce14e14413fcc76a1223d6e9fc032fdda102ea529af7fa81a13c97d44a92219283548a4a256dbde17d4e37525a2c3f8adb73efc77afe122f96e529425e37f8b22b38d4f2dd89b8be4c2adc035284d4cfd))
(pk 8 14 0x15458271b50d05df827da02ffe7f84908b1fe7751ef1df7607ed14a183721176d8e92c9045bcc2a672145c61d2dfbc5c4fe15371684987a1ff326a0387f83adef01c14a883a38b79f86e4b5388ebfe5d6e241f32def3657ed999536afe46f78640aa62df7d5c7b753085ef092135fffa59f6f71ddfea60e03857573259f6f71689d9ab04560e03997d00eb43b8a45cb41ebc513cddccf8d350f50bafd47614ac41ef077a7f50b817dfddf5f4109c2152cf03c19fe70b8aeff5fa0eaf3f01715e3a03fa8eec130509594e77a0ddccfff8eef5c1abd78f54742eee779ee85ff33e34d44b504ff468b84ef3c0829d83efe9edc9)))
(br 167
(pk 9 14 0x3bc64760af7de4049743684ac292b32f60ad6872561b322d3d97c7b2f9beb2144a476df6d2602b51df0dbcb69ec5f0078b6d2b426d06dfc77e7151ceef7580cbe6f932986c3b3cdec3219efcfc1598ed0df622bf33285dc2d4ebca50091b5a035e6198d8b042becf0ba60dd7c1b83de6609ba2af54fe575f4225fdc713afd38ded298563617d9e52562f85bc990a432bef32b12bafa9c2e9837798b2f8ded7229c398cd2b3c3716560ac34165f324ab42ae1ba7f70c866be1b9b50cd1f4c973855f0dfccac8f0f3713bcb90466362de404ecdceb95d0af81bbf9e637422c42375206fefe592e5dbcb33d24365706c5960976a63e9f6ef8322c1625c6e9ca48769e603c53e6845f1bd389f8b0e3d64ee9067ebe5264ac5bc67cca2c1627672d3f975b5f037ee13ff96cff7da4ba7f291b8b0348ab593b824ceeb5fa717c2c5f12c59b8bf4f7f19bd8f8f30bed7788a8b29cdbe7b5058f8d82e07f6988db9059da33f6837cf538cc7c253044c35cf2baddf8d)
(br 171
(pk 8 13 0xb73502bd38dd411b1eb57238ee6a1b171b5e47a9dde4d403e2f6ada2e36e41de49a7ccc591de2b92bbfb80f9bed5ce0cd9e921a3b9de942ca488e42be312492834ef24bb9929c925f1f79df2ae53c3368d9dc125ea2bed0571b5b036199037ee29fdcf779495b16e16b60b678a762733790c92434dc7dec2b311ff41158d836a7b453c0cf21332827931da9b8cecfe71e524c8ce5a2b2f943a522b9b7fcc4079d64acc96cfc2dcf2651f9ca71b9480c6246e5073347434a0fbd380f6a312ee53f3a4ef81bf73c87ad3bc837ce36a36a62ded4adfe6e2ce37994837249a849033c90c37ef3fa732f64f)
(pk 8 13 0x141f10f595ddde3b505c2fe1b2b85dddc8d84aa2128ded1e40cde41989e7d2847bfb3e62ef3a6784c26470da50d315bbe145dcdf633857c4e2b9b4f651370e158e0d15f7e9c0ec6c2dff8c9b837eaf631c1a6e5fdf73077171d8f5095048d3bbd45cbe0b8ee090bd05b5c8d8609a8b34130459050b228a394e373ba543473113dbb72f964c920815e3c15d18577a0cebc8a24719cee3623a9c23bdcd5b4153fcc4dc72c8e796d5f9dcfef873ff8d8f786e27dc0f738926e670ee674ed7c6c572194e4237df6790ed8b6be366471857dab653ad8d85fa787eaf7df1d)))))))))
(br 169
(br 127
(br 152
(br 114
(pk 8 15 0x51cfa78df67847245fcddc7267dd0ba1e67987cbf19f4f75b2dbc7eff92c2586acc06d0f5bc3d4f975a3dd67e664cb96cfb3ac91b390d10f71826cc7c960878fd999219c3c07a1975a0a211dd0e211f10b3c422b193ad9f6d68cd7c72170e41965c2f6e9843cb4660ca1707828bc6d08510d4d3fe5c5f9e7f9df7c393b8bd6887dd38cee2e1b02e4797ff322c32df03f663ff0f2772e2f225d9351383e177fd525db04bc3cc87c4ed6d77f78d6a0bc144b82ff96dc6110dcef6ffc014ee1a2fcf8dfa16dc7f51381a2fbb056721ab62fcf5a6791cf73dc891ca2b7e679a5c643329e37799ac57ff0e4362bf18bf78ab9ee329dfe19e2e65f78c842d0a718ded)
(br 110
(pk 9 16 0x53802ef86a51bf4fef08d79df11a2be480d17828f32f4a8722779e6bb5fc52edf479d33cc5e4a0f43db0a78de1e0348a1cbbfac9bd00dc3d7a1622cf9735864828f3c1b0acb8ceda9836c62f2d616453ef443d7d3fcb82d7a9fe68bc99ec867add311d6f07cc06a3b3cb22e5b19f4f22be6c40d4d43c28869e65f00ebf87db0a2e886e79652c21eef5f19e590369cbb23b3d0f9a110c3a4436cf0d01b153bcdedf9a5321836ea992c13709ff6a78b0528ae33c472414344b052216b6320b51115328e0288eb7540d64da25b091bb3058ce310547e17f170f2346f6cc14eb24940a3195c3668bb5bfa4708e0d57829e56c6cbc2397f0f23eed8793ba20a3a294570df300f23a1c0299d2c67c1322ada2c125e4838f842a5e1ac5f92cfef1776d4f7387c0651c456c370f975f14f4e86c8e1a67b265c42a5b75b24bc1e01b87910e5ba2a781e1b9e306ec32c1cf161799fdf6cdc224543e06815c48e02adfd2f45e66ec5bfac944e29cc8bca7bd4396c53ccafb693f6496f06f70fb35a196786457057539f464374f625954f2388f34b2ff75)
(pk 9 16 0x3cb6b24648189fd1cc68200f3c87e99e1661fc7b44711ca3e63bb065731cf1ddfe8f4f0348a84ccdd8f1bc990b867b04347760ed1f00a1656da2d171b02b8b1b55a6788ecf97ba3b8e3b36791d68f8682cbcd87868f21659ea28e2fa11367f4fd9e2cacef0eed62c1af8cee92288f251470b718f86cae66ca0bba80fad4940a878b53a43f453ca216c46c796d77e4c68c1f73dc2cc9d44b3a30528592b0b2ba6791a3ee9467bdd2f98cc0d2fce92e77753cc6b264ac0ca3b3c342c46571f7907b779bc941db2b81a1e7de5acaef2db3a13b2bad42fdaeb1bbe0b23bb042560fb9676a5d8ee458243e6f2628baf2177f919d0e3a0ddb244b8b17a10dab070f791822fbb162a8b426410bcf1ceb90e5f5823d03c22047eed423bfde1f4b4348936dad57b3b1a2fa9e0a21b03e9f154e869ea9d01b4ef8afbc8a20cbbceaaeccd00cff71ad42f8685d6c2cad90c820bff990b3fef65c0ba7aa97bac7f096820bf6a623621e60be9c6cfa0d3c8fb238d6aef1672e4a0a13311d9e5f7738d9e474a1ae43b92fd4b71)))
(br 120
(pk 8 13 0x583541bb304d733878a7158bdf1f5928dbec163045946ec0311d825f87ebde8095894679df3216ac4ea7ba864337605d1ef847035df7622b8289cc9d7dc03c3f5cb20761cb7de40edcb7caefc5e2c37e752859d7150861e327bb5ee091c0e83528bd87af4a6c3c5fad513fd9d17c5abdf056965e636a94b44bb287b047a1665c8de6099e0887a52fd6afe1e097657c167642e3dbb33ae6d477fd21079de7d5a8da9dd6abd3d494ee5bf47a3bcb5fa0f9d8d05c7def06d6b1a21e3eb5a5d683703deeab55975aff8ec4d5a8ee2f799e6ff2d4b57c71ad4512d2c8be5cc90badb)
(br 156
(pk 9 13 0x164b287d289657d180eb9dee0c92a881ef70dcf11cc3c2705153a5470d15e1ac3ef4bc47da6a3178591786fdd6bae6f8257f990fef958846c37d1c10f51474186a510f07aa1e3e62371b7a5e2bd1ad6fb06dc7c9610f1f2584e5a8f128af856b50b838ecb35797c8e789ac0f252b2a9e75e4703cbc5dd52d0ecf33ceec8e640f43c2f4d5a8472f8bd68b51d8f3aa1397e79a1e6265475c2aef42543de77dc681a0f56a1596a5178bcc0f95a1ebe3b0357d6679d51e6139e63baf6dc8e128bc7be69d23aa8b5178f47c43d3a21f65555ff71e6aa3d2387c475f0bd9d44068fbccbf11c479d0d4a4ead41fae3617ac42f79bab06fb0b41a13807a329985a81d478216b774e7446ce94ccff3ad3275ee0b8878f84f83540d59a6864ea9d0693a288f84fe697ae19269fe2f5575ad42af9acd36eca2138efedb)
(pk 8 15 0xea1456a03d71e694be013d323bc89ded11c13876562c16118bbf08e7e1b5fbef7c594ea33bec91b77c230db3c1a64b5345db3cc90d6f7b8fd00eaf8340ad2b68f80e92c2583a0d5f79995107cbb32ef463bdac6d6b43fa1b1b497eb24363e0510773cfa8d7dde67dc43312239352db256bdcf1ac1afb76a217d2fee096d7939e47c3cc9f592ea062fcbbc909052c2e643fbe8c6092e681a7d07f7fbad75ca087c516710c00c35475cce1e4216a7984e798ca271296a319895f43251596aa666419f309d2c320780f2cc3436b7bf5c057255b1a865d8566246e4a9e990beeb77acd6a5b8fdb659))))
(br 123
(br 84
(br 116
(br 152
(pk 7 10 0x5d258e343c9f8cffc27fffe71e63dd925d24c11241fe37221e674b1dfef43a5b0bf89c99ff9beb247ae96bfce7599267e3fc9243f3cffb67f9c87f8cdd6f037f759ffa3c3dd87dbc13bdceb3fff32cdfe4b06eaba5afa1e373797ff25837ff6caf8f372d964e4bb9c6eb3671ee33478ff18493f91eaa37598b1cc59aed3fa5f9afa1)
(pk 9 17 0x16b304e1cbbb13f46b3167fb64bb72c96115c3fcce33f5fbf00c1ba8df871ede2d8a1457c511678bcd1e06dd145cd5c0b3779830e947cd2c7f87fceca715f2bbf9f8e7778df8c5e73018d7ba78a2a37ff1fe8af9a3c7c3ac24d7714bbf9bcf017663eef26ddf2e0f86eb3ff00e513759a58cf3cd9ef7710dc5bcca2f7cf0f7594b33c7995a5a18e3d64d663c7eca1a0dd1831296868c7acfef19cef47bc7fd0c09339879e6e32b3dde69a678f78b8a59e604a9e3c7e6c1f22a377796577eb3fed901d4fc798dcebc3c1a22be6719f95846f70718dacbc5c5894b5fbf043ccf352dde1c5fe4bb308cbe3def5a3cecdde10be64d43d2e2a388b61877bccadc5c659a1e9671bbffc7f95a5721e3e6e13db01cb0dcf23bf9f97e359bf4b7fdb0f373ff3850f43e53c7bc4517b81f3772f3c0263de3ee1b9e3c2a3b77f3687))
(br 112
(br 122
(pk 7 10 0x2567b898cb611d3e316309141cf4b7e2fd8c6795a53bcc667a0efd6e4872c8e5747a5bf23e9cbd2cc1bb968fbf7adb623e0438fb3efc27f662da5f3bf0d17a958c4a0bbf6a068e08b7de4af7e956ff828a7f6c8e545b763dc8cdd0e161546cfbfc91df6ce610a90487467d15e7dfa517)
(pk 9 16 0x33c28e78a36cdd9233d180e32aa2c3efd7c4381271c3ecc194a7ccef2dc52c1c69f33bcb4bda85cdedad05da15ef6c16cf5121cdd9216582129645dd9f1db21d69a85f8bd1e780dce2e592b19451964092570b9ba9c174a8705c9626a88bd9cb4623195c47b8a585d8cff0ae9d12dc52db0875b049b887390ba535fa04a4b9fdbb4cd921c6d8596c2c5b2c99287b36372c2310e6eb6c6478f8bf43af45fe790e6d4c3fcc6371b66ec94a5e5fb9cef12896e2bf26936fd8ed91e4a56165ce11a5bf8aa3f08dc57e43cfe049eebf5ba7c12c68add0854db64825b637274a53e2e1657e67936d85afee97e12966e0c696063199e577e17c9510079e22b616e7f152ed9e6ec45123b2428ad9bb242f9e5935059266170b37e067bf0773c59462f59e727c3c6b8200ea367dfa1c31d38c3cdd6604e4a17fde57bcb21b8c1ef4b710bece6097c4b67076fedadd7))
(br 110
(pk 9 15 0x187b3d458217e8c0837e739ea23bd18e2a3ee2ed87ce9c422725bbd1a5b6679ee4659b0f67a88182fe1fee7b8beef069581b87e7dfe49645bf3ec239d392c8cfbf0e5b3fdc8cb2bdc90594716976ce4fc6e5a3d67dba68704a1f6cafdfa8b1470adf8b9f85f77a9d45ee77978bf8a168e3dc0f7df3efc59b9633c3dbf5107a8e10f388f59fee1a0514b3732bdc589d43cb4e2432d0f896d97d38b3a888aafb4a4b2df75fb653ca7515b0bbd17c1afa2fb399e2ed47bfdc25a68becf5ee48dd440c72c2fad07a25afa1fee4d7987a1bcb8374b12db2877ebe3cc6e5f4aa62f87a97dea36cb32a19db522761e8ebb30fb6bd0b94e2f8b0be2e7e2205db23d3bd3a778f5197eddf82fd2afdb1ee5fb6b4241674bdd6c85c1ea5cbeb544b31fcb62205fa2e24171b81e78374b0dc37516288f984a0dcf61e22bda7b10596cbe163133eae120de6eb2961740d794b9a950f1289a035286f370f51b606ad8fa1aa39e5935)
(pk 8 15 0x2cc5ef22fd0f17a11e428c7f0515f144dd673f2bbf956d0e79fddc2b5117f644fe571ceb39fd0f7903703f30350f04b0dfad90bd350f316486bcd3cef268879bb2435473c1ba1e121d60bc9de9e5989fbcd3c793ba1f762c21ebe47ed12c9ff683743c58193f194f339d0f9fde509f5b4ef59bc9deb31040d59fc8ff25ef24815d984a5a3f02d2ca79677635926a50dc3de47953c5d86b6ff40d19eb795ed37e3357205f634b2c85b2a02589250a2ef599598acd35e646db9450f12fd954bb6c902d07514717ed8b61e2afb710961adada99c0bfeeb433ad6ca884bbcffd47edb0b6db26fb9511c168421e25f6ab7fedc7f324c9a785f4b39e321e10a2e1df9ea243fb966efb7fe6a3b))))
(br 94
(pk 8 13 0x1648e57af536472f16604a1e2fbd6d031368c59bf042e482e53dfa1cb2020a1ebc5fad2ae4290fb4b20be545fcaa58fe2fd0e10ea0ed1cd69648f37ae13b2311ae585e450f3617e944ec87dbae4788d288521f684647a1efd6cd967efb9f45a1c2dda34a5e813d34385e4ed5e2fc1eaf3edfea55ecaeb817dd8bbbf0b8562ffa957bae7d3ef79f6f6363f89f84928964112abd685f928bc828702ef5905fe4a4789042494adcb09635684b1a5ff421ed33096fc092553a541e7d46bbbf15cc568159ba8209c4694b2e585a37a7312fd79bb6057e6475da5041255f7bc2fe552ebc7fc5)
(br 154
(pk 8 13 0x2cd2edeb80bf87fbb3cb22fd7c913b18b8c5c3706acc77e784b0bbfecd0eb6d8c3c61f350ecf2c99e5e235c6e40b837bd3b17b4b305acd6c5e6334b6f70b59b9cb643b24f373e79798785ad8870df3cbe68ae10feec3c43978583d3ac232cb06cddf6d6ebcd81bcd13bb3162cd3bc3c5e1784ec354113f3bd3b2ed3f47eda62b79166b9ce2fdbef9e0f2f7b34ecf79b17a1c3ceca3ea6d929bd4c3a3af8de7fe299e7cc87a591e6080d372b15f9bc487d32e99c0ef28f4b2e92c3e8d9b9a23487eb368f2f08d4d76e217d76e28d8616b8a352cb313b79fc4e3aca2bb0f58741ebbfff7db7b)
(br 114
(pk 9 13 0x4ba2770b9e0bada1099cb0415b9431fcf73d8f7c93fcffc9437b3505fa5a34bec5050dfffd37b16330a619dfade787ffd3ddb8fe7d35df4bc3fe99c6d83fc1f4eddfad1fe456dee54170b62fb5a62dad144331c882b62f9e0a28537cf515ddbff02f9ee405f3dc883f44319bd9ee1702fee89c7bd041045f3f24d7bc17d7819d3b51a77e5fabd0851a667aac28d3039fbdc6dd8799206f7234bebd0e7f877fb85ffd1b923dbff8c2c1717858cf8d03426bb45fe7809bf10e715b6cff21c0938d0592282122b4820269ffb24282cf09a71a2e6a05f7f9e0fb3d0e0c612f52b1446ef5173851ba9cb7fed89d873fe3185e373cff2cdc6d8bbb673c66bf46348202568bfcf2b0afe8b870ad35bfe288a39e67a1f26fb0c3efc5fee0ad57482a20ce9ddf889d5687f72fc5e7843e7859aed9b)
(br 89
(br 112
(br 167
(pk 9 15 0x33976fbc1bb1774e77fb88541ef7a304bfe4b0de2a77bc589bb2275f11f1fd2ece303cac7bebf78be2edc7fd15f101f1ef61c5922f6215771badafa6d7d64c57dc561197f5cd72af7da89ae31b63881267d70747dbbeb06ddf776141bedaf92f930f30f7117b27bd2bbc51e97efb8ab2b067f5923c496e2c97b72d938208ac2b074da075ec0fbd9b62a35dc6efb9aef89c46f7076dade2adec7b4ed061883af75580ac1de15d6bf6f8f3c5f3e8ad183ec3f8a3b4c917c8f075fdcfaf75d860af91beddbdc1d61fed9641585bdd44f702bcf0bd7511043960f833dc2b167ca3ce3c6f63efb9c4189c5cb55d6f3edfdc1e2de257788bd1ff4ebf7cf09fb0f38bddd68ff931e3b72a35d0d1aac23d7146fb16c8fbed1b96ab64e08feb075db50d577633f68ac0bdcb477d8374607c2e560f55db5bc0d178e7f1f0e9e21b8bb99d66d6b9e3f76a07b57739aeb6f1380dcf3ac5ee581efb1fee87)
(pk 8 15 0x369d0ee61b8961af71e31a6799f8dec0d0bbdd44f74699d0e6a35cf1fbee01ef7955d8e3f6d91a716490d65f7bb03edb6bfec9f107db7b5ff30419b88f61296c975982c9173529c1f01f1a6abec0b9951a04aacb2a7b68738c8e11f04f62ce303d76471fefbf27d63b536a60aae96e36fcbb30dc3717128e36659bdcdfcb05c22bd23d99827b28fb8f73713ff2ecc2f6cd437056a09effdc61271a5538b970f65dacc5ce71c593664738ce338bd946ac3447f33acf0467b8bd947dcd43fcd5ee47a79c4cf0950d3bf728965cc953d886b79291e345d9aefa2b4337092ec8e0d21fba52c92a2f87af6af1440f55e781ab3bb3e44bf50fdc8ee36fbc095b55b242d9b96d448fe5a3e9c86c92e98adaf48fe5b8825daed8d2f))
(pk 8 14 0x1922cffcc4878d12cb78078defc96ef4a10bde6092b7eef5f235bc2556f2cfba5fa25459375390e093e8b2167bed858bc078599efe54874b4c5ee082b4a43df9de46539878be973c8c4601be275883efdf7e59c9d70d41aee35f2b0be576efc2dfd3dcbfaf7e5925cd5284b43b61457def7eaf0f767dfeb90c4b4321a5fb6cb26088620b3c25fbdbfac935ef2d884b7f4d5937ae25eafcb69425957dd71de4a0f095b33ac1bde3bc2c5f4df41e3142e9be8f76b1b1fc71007cfbfc946a187bb1287669714c579e437e15609cf21bf07c2b4b79160c9f767a1a777e7f9c479c94335ef198bf1bacc5f765ff19fe4b7784b47bbe9dfe48428aa5ffc3521c86cab7ed7b))
(br 112
(pk 9 14 0x5cdf85796068c92c8cfb6c47a3735037e3170f459e6f2cb679ad96d41339a9bc7d92b82b6d8f4b0d9a027cc8ff5012befcde58397f57d84ed463ea6e5e7f9ee5b37559640ac26d9f5fe63b5758a6f6318f7094bfabefcc7b9b76bea18decc6ca3d97bf4b616c4247b5f7ffe58ce0afc282467b28bd99f4563e7e983b7dcc1051094b0afcc632ecde570bfd0bed343ac1d4ed6f13be32b23d375deed82b7585e7d059585f1e854673108958bd1eeb0dc5c1e00f5bc9daaf6fcc0cc56f7c72a2fbbb3cd2bb042e8ff70f9f7b60cc95c172579958571f7da372cf755a6a3c2e1ec2f56b31e91efa1b8ba367129d6fa17157b5931e3dd3193699a41bedcb5b53a6aac241bedcb120b976d56b79583d0e0aefb3d82bd718c193b965696fb174c609f347bd89055731608ad28a2b7eddbc64f98d73db6c7cd1b8c97b6d4b328c9d92289b8bef7758128a82ba50adf2f6c1f30bfdcfbf)
(pk 7 11 0x31c92fc7195a51761a171e529410b8afc67760ed649ab92f41e82cdcb77e5f91c4995e2a9432717e595b1766e6abd5bd2fd05919e072bbf4b93ae3defc0399fe7ee6a0ad5fc6071cc5fe78381a4fefd5fc74c59821dd6f19a3d7e55c92bf7238cd57e5fe790d310f47a5ed7b)))))))
(br 151
(br 130
(pk 7 12 0x874ddb6900a3eef6d1969f30964bd8b456796d37c3977e6d43adbdd585a1a0b1705b6b7cb616325fed7b1f37b282da71e6572a9b47fb626f68b07deff606d1fd376c2eed91fbc2d7ba457ca90ebdda2ed5e2c06b9601d7a6f3c17cd80d0e02557de53cddb7b8d)
(br 122
(pk 8 15 0xb4377c1d9ae87188366d588873ced9badf362e0affcb423abd6de7fe3b7702c8e234380b23bf2b43be0b21d5e10af9905aadc6afdaf6bd0a7776c5ddb059e6b35ddb9fadf363e4a884f610ebe426443b5dc3b87cd2634f9518a6da6f4592e15f7b2ab4f61af3770e2a779a896a509b7bd0fe3f6c25f357e28872d868c43f3653cc4581f42b7a5eea2547f368f75ba74a8729a3f85f92324bc3fa6f7f63bd7a0db7ce2750d79bb9b62a628636dbedba429b486df6d86ad4a1bfae0590fbfa5280a4a5a2d63361dd28fb36330b6d10e42c57aea5e532bc5fb56c17849dd5458461679db238cd2b85e6caa162fbd1f8d)
(pk 9 15 0x1dfe9ed36250fb3a5e7b07b271458a7d6b88674bf6a3148e433bbe11d2af417f4a3af544f6418bcf76deec5751458a05f87ebaddefec1307efd68138e34aade6084e2f36254ca0d07eff7c12f4d68bf1f2b066fcae7e47df0dcaaf5e41f3baf85bbd69c51fc1d8daae9767eb783e13cd82cd6f38c271f38cdad2b3cdb05e284780d3b01b8bafc7c718bcbe7cd84ff8dc8651fbf2a2c0b3a8ea27613e789dbcd7e879bf7da6f85d1ac502e196d49bf46809c5c97e715241065c4ad8a2340d8be62db10278d16ef5c437c416717b80c2f2fae032db7f150d4b8e23c42738afc345b13db61393fa13275065096c278a84f6d84fe3e6965b2d8596c2e6cb6f309ffc1b8b02fbce1f6cb31ba109f8c5f799e73679c785f0bab19df8f87b8fb7c2f8faacea2c667b99e7ba1c340577f3f5bcf045ee79db9fa1cbf42be641be49abbfa6f712edabfbc01806c523f3c879fade752fd2ba1da0032bcf9f86cf3427987ed84eeef765)))
(br 111
(br 167
(pk 9 14 0x2e2c870f771ed0b9536a1c6c426d1f1ae1a0d8b77addf0973c3e07f8c4ef3c4a5916f2543fbcd8f505e9cd8c9cee5b06d6d28684aeb2d86fbcbd692a12a11b14e54367bb653bcdf7dcfac4f97acae17cf1187bfcfdcf4385ac45b2b8122f6e6c7c39646871dfeb6c05dae8c327c1b68702c8707bdcd777db954ba6fb1e41b6785a9ed02f097adbd201e4eeac27655f0a02b6a6d469e7b49c60788ca80ec1ee71684c3d560d09602593e9a6788bcee0b8a8d83d9e069d678bcca25a1b9b1fb6f6c4e035ae944a03e74f11d8164a1a4b1f1b17db964ec164b6e984b6c16d28692c7c6d0e2adb52c235b4b03c1a941f6d403dc69d9a0e41e2cbc2405ed49934252c06a6db7bb8c0a34c360fd77a8b4b2ba41f04bd4215b1f10eb7a52dec4d4627aa706a6e91180f33fdc375d28ab5100d9fefb4b2879eed709d8a8693aef6c8311348b9521129e6eee73dd87826ba7761ff4f76c8311348b9514ce5fe4a2d083d939ee026074af5fa0fd23483c1ee081e869360d3d4c3d29783fedb1a7dde6798f40bf120c25262f4afb07ca82d0ed4f73d94cf2c169163bde4b714d21452ad2c8b50efc7f)
(br 179
(pk 9 15 0x1761235da56b2a420f4bd62012da8389a1cc57bd10fa3e5ee9956780e470d80f0f9ef2ac1d2037eef32576a1bf50fae9402f4abd6b2a43b91684ab5b2252d5d5dcef0b18979ad536122d6c877d91a5284e088306bbed8ea26c3c96f7e8bd0bd2d795da81317a4169dd7177a51c694a9bef553aa6c5183fa7bb6421121108b16fecd9a83c0bc3c16d28e421121136124aef5a7d133cbab49aef93672214a04ab5bb61f82f36c4bae648b77a12426b8eef294d67421793dba828e489de864ce946f42fd48323bae9fdc7f14fdd7a87c5a1f0955803092da70368ffbe36a0504ade188246d0edf4d8f8fa9507b7c36b072ab643b136a5eb120c6b2c1da824c50fd143c476d411e556e988707ba2548ec143c955ef784ebe94a315eb88871f7e447a65b365b19ff4b66dec2d6d96e5461fdcb5ba6df20c875e85e933d6ccf7afd2d9b621076cdaca91c7a0b137f6dabc8e420f2548fbf1fdd6fb0768fe0da751fc8fe2d92f2678590af768bd4d83f836d92df051bb19f6ef0360f23b6bd9523e91de9bcf29834531f06d6cda1c0d8b0491ee95d0ddb298376d0eb57b627)
(pk 8 14 0x2513b6d821c56e79ae7892fec068ef3e99a86c2c8c14a26772d35df3e8fffac9353d8039dc57fa5911176e7ffdbbb6b50f7799557825c1bbb78a1dde42e094ee2bed7eb2423be6b3a025446a012b5511ae485afb9c6b66d6f4d67423579644d2cfb859f6d80f6ef6adf354ba4fd98bbe0b629576ddd666f823dddb15f82fadf350b4a1ab63f828e92c8f6064a91c585a47f4dad45ae0ddb3c55bb835eedb1392a7b3b9be7706ad5e89a12f52d8636d5eb54ba6fb)))
(br 167
(br 103
(pk 9 14 0xd1b75f2895bded806fdb6593206434bf6c0cdb1e8941e5f2ce904a37d28c7987d7c1b6c2b3c43e4ba47985696741f3178aee926bccbe0d128f46e66dca88ccf0d01581d6a51f5f2ceb892268b39cbeda870bfe29b6f481e93f06afdb21136de79900fb6cf2ebd40ddb21c66cf036f3b606ada1cc9b843ad4b65b9f99d643cc0f4fc14b57c1b4d16847dec0345f512b096dad03e361c2ad64c95cfdc96c7625058b212af83d7986db33af2a05ed806db3225a7ae87056420f92806eb24a5664845bc8239fa1c3892fb9675f7c1677bced99e4d79db3200fb633ab2ac799901479e7992b9f856ef3ccf31f8d10f4c8dd561b6f5901a2f9e6770db665c42f837b47c27e363ce7ebe64ad0bdd942d2986f2a42136a2872bb616f0f95d23b10ad9e5b6ca0da6c8c55a891e0964cde78442e5472c0f1241b2d158cc158fcd9b81af30f83b0f9beb217c6e3e0f877e6136c0760f1601e0a322763614760f16360760f003c663e0e0d8ed7eda17b627)
(pk 9 16 0xc1194786d9e17d359e4695fff40c8ae2b3a05ada7eb7a9ffd9e16b6220706ec2a1116d0afb2bed434b6f31ee59036de7b99a457752ca85aff88c2895e7974735f1250c36da543eb8455ea0a115ab6ca80a5ab6a1c766790eb629d561a2de8aed8f03621d9fb465cfd42af7432e71e05d3035767f15720b1c66e420ded8ccb64210d3198b73ff7b087da162f8794a841b056a79e1a10e433f0dafdf60d9e4321b1cc369508b087609598a4796f42438d8e69aa72ceddf3686e0b4c95cfe55c807772d8cf07ab7303ac1e4ec89d3f5586db2ad3fcf1609a2de60af590dcf9f86c9f9ccbe8410a87abb47915f3d643461e51734fc1abf6cc81642878e3bb0b08ab89c921b9e67a1c73434c0b9fa9c47bcdcd090e37b5ec5106e9f86aad373ce32deda8b3ab1bbcc5c96d8b7b8c0d4dcf06ca2c129cb267a9d1e87f7da12dd8567328356a72574798a5cf19ea23ceced934bf072a5d80db63966eb78bbb6234d5b2b4a5ba743df62ebacc6f533d6cb7a9cba0d9fc7853c7bcdcc66f73765))
(pk 0 0 0x0))))))
(br 154
(br 127
(pk 9 15 0x6d15b9c739583ec570adb47fcc6505b87cbe34f3ed49be2b0ecfb6d08f321fae13b63eb8563b35c3b01fe6a78d8361cbf32765673bcdffafbe2fcb2345b43c60a741f29ab6fe8ec4d160ca2ca67a4fdf44d4ee991305fe8f468a4a6607fdc9a5db97baf07e88de70a2c4aa87978ce450578d9b4edebad50e012d466db5aeb98ef7033f7a7bc2a4d4396f6c07ae361dea6344d5214a7b1e1f6294b9b6c1b79a17520a47c531e190fa5cdb6b55e97be582e72093cce52c2ed59f72823cc5d897d4852acb3cc4bf6c5717d6f7eb8432513fcc4b46cdb6f2c26a90d0531f36db8d6a3dc0c314b17d18bbc497c5162e5490c631a5f17c3cc1d44b58a5dbef71fa1580c1375c57eff71b5af3d01b356a17d19c84aa2860ba1a3d76d234bb7997cfa17513cdc48ac1a8f5c57ef53be59)
(br 131
(br 116
(pk 8 17 0x3cd1e47ed7d07c375b84b1b8b135e69637796d9fd5cc1120a5bfe7e56042beb6679863aa0ccce4931d3d14dffc4d772cc0dd3cdffc6703d46f28fd31d73045799bff9fe292b53227781cd7c6d572838289c492f8a7e624bd4dc7c1ba481f4365fa9eb1a3daa33bcd845a19e1faa347bdffe019bd69c6d57519c455f064c72b09f334a36986c3dda9acd5c375f03ec854be3e348f8ca5f1964537679a234a41f374517dcecb2aec1158dc8d1b8f464eba10f3f60958f97fcea9e6bb0dde69d8f3371ef7a5db5a82c4bf30c92f0b8e92f4f960dc0cdeb562a8f79ff91d2582fbfcb17a1)
(br 160
(pk 8 15 0x1bbf67a96b5c03dc47ad3cb43767fde90fb767c687a8c7a969de35571901ec5cfd52697d06e1bbd4b52c1bcf9fe67fac6fd3e94e971b600f426786bf5abbf6faa76814fae4f79df1e7b96c8ea20de698e2cc6ef2a28e872af244fe07c8251268e8f00f62f51b8c7cfbd4c7748a747e491e4a1b9249a3f93fb7f862a430b3d24df241451d0e371dd703767e4eb9decf391ea4a6e7af7e7ce24f58f27fd05df501e92a51cf58f2ebf7dfa5c5ccc90a3dee208e37ae11ecc33d9cd327bf4c747acd03f2c64bbf5c187d727bcaaeba41ba9097348c46d50c6ae313297e76cd3c614bf7a45b9229230a207b10da580f298dfbdee2b5)
(pk 8 13 0x1cc8d16e8d2f39a883e0fb9bbd4eb8a259ede554d730a5442951b7de5b1de77b9a8e4934a2312ff1217d8b3a8806df780f63ed91d4f1de2f62a2e6a63a2914d3aa99334790be02018eb3a9ea7bff7a6f4475544dc952ff737962da369ad49a193345bc5bde5f28f4ed3c9046e3cc82a0ce8a2164c9e7b93f8dd44bc2686a51dcc46f705bde44d451c23946cd35cef916092ebd854fec94e83d79879c703d891267f472ff2e3ba40f40b7a9a785153c6d1f4c75cc0be3a4b12c58963fa7cb07adbc183af4c0b9be9b69608da7f6dbaad47687)))
(br 125
(pk 7 14 0x4b06e3cbdd6eaff892795b8e82c87cb7b047529d8e96d1a31f6a7a83a6396f02d25eeb33d434ce4a8f49e241f251440f493747738eaaa1c3d492d27ac7bcbc75b8ea35ecbc00fbda9b8f51ea4ff81f19f33d463f98f83ce1e6ebf542f9918fe65f1f7acd4bb6cb)
(pk 9 14 0x6ba92cefa6c31fcfcb29215ead87a8da1c6ba1e6cb64252cf2f81deaf6bd730da3b97d4ef9656c315b059b776057639faf3609d8b42b6f7df1d3fc329e78e3604fc7da2fbd81807ddfcdeed81b8f85b5db66c5f11551bbd80f9df33019585bffded4836874f730c3d8fae065893d1d33c3e576e6ca6f7d618fb453b90edfe2fcb3fc8f0bb3c29ddf1c9d8b72b6539352ebb980b82e03f3fde595ea91cc73155cc67c15d44411b78b83707bc4799f066a9bd3dc2b97c253383e7c1a5a173dc0ae9217b314f7b99675f2463b0f724ecff167fea7f2d0e59bbd7a3fcdd554e9a87b60e715c3ee458bc1d7fea716539fe2dcd0e07a47442ff987b3c8687f5b333fbfdcb2bdda5b07af72cedd394fe59878e2a763b993432a7ef17dbbd06576b44b2d3383d2d33dda885b376319cc4640b9967d96cc5b3216fbe7f7b99675e6c07d7dcf8e2f27e722349a9d9e6614e777a3fa607f68ccd8b13f2b524d9362deb69b8ea98f8cf9b63f38de9c5bb32d9b8928f5b531d15c9a5b73d3bb8a7a6e3aa73d5e354799b96d8f4fcffee60aa8ea7767fe63add3a111e598ba714ee71637ff1e69b8ec3c77ec287cef73ad1687cb7b6b))))
(br 174
(br 104
(br 120
(br 115
(pk 8 12 0x374d83b6228bc26b2d14d57a1673b39b85c0e1fc4747af5b793c1bcd6de6a670f0149a3777a52f7f65b41ab21abf62f0bc2d595e835ef179ded916bd67c11debdda95933760be8d187f3bbc5ff3b78b953bcab1b80e6241baad2437bca7b695f2c7ca345827e2f6a6d4c893decb06c931a6bb7bd87f92af833879951dde7acb30bff65fc1bd12eef0701abe2f73bbd1833eaff24bd8492502f78957c55e15348e2dc80def22bd57a251cf760275b3877c280752925c7076f0c8e75f9f8949223ecc8cb4ba55f779bc1a9)
(br 151
(pk 7 12 0x12e4f6c89d8e6dbc529b7eac84f974a20c09c19955df44f6f5295d433a90e153f83234a72ffdbd481353076cc93d7c4d0dd592fa90ad341a6e70bea02a4d37564bea47b0be89d4dbbf2ed2a4d15865b3e086e75305e2775ffa3b8955932a60d143892fb91c4a72ab3f6e25533956bf565fbbb2f8fdb8bad4f78b64f290a528a44a97bbba96ca49ebe609d53bfbbd)
(pk 9 14 0x3598f3a8113a9a0edea74a128dc1139ba923d076f162d94ff8ff370522ca2737a0edeb50b45b537dbfd41b8f537c3cb283061e6a6b26753b53706ea48fcfb7af89a94308d7d4966f78b50bc024bc948f760d0509a7495ea2f9bde1b853376f3dc6d4981d4887db4b7eac87acef7fee34c1306ed3a3d895ff77de3d52cd1d5fe307fdea60a501d73b3dd88d2492a998f2e15ff7a9289999f88b83879ce57a697c34393abdb045a27dbca706e649b77076c3adb0b05b1eec17e5cdcea0be8b822485cc4b9ccedf87a38be7d09e660c19251bc1ba80986c1a59a0b125d49f84f2527d924dd9c9a1b8948bc2dfa767f99ce4c237f53fce4374fe0f9c276c237f509f95e7efd2af8322e49092f53e99f6aba6e4f97dbc23e7dfb19f490b8498d72ff0581ce52f0a67dfb71ef52cb)))
(br 131
(pk 9 13 0x26df8b3a7f2c0acbf3f60a58966e7a8c9ebfe79a5d55a91d77e7d1daaef628543efd8ab6d87e088f098d9762fa274fe0efb3239381ca7a6bbc53f6f4d5544f7dfd09dede2fbb6c1475fbab2a91dde6de4b475defde0b8a9bd14f23996d778531d06dc6f47abbc77d5a5bd8b4ef4a5ddeb89de29c5b069d34c435963dcf63be58263938599721570d2fa506c937ae20370f2353bc11931bb1242d7aef531d1d48ea3fbc3cbe67e644b778924b46bd63a5fdaf7b781737778652c8f779546eefff3d5ce37753bdce96f677fec06f54e8f7a97939560e77b6f5547b07ddc56a6a7d77864ef670cbbe5dc45b62c10778dd8dd9aad998e860b69e5ee63df77fb2c81af74bbbc39bbd4c18f35239778b0beef524b91aea4a2e3a1254b888d3d4be2f6a469241b24c74ef8fdaf7b786e29dbdde4d3c51effda450fff74efbdecbd71bf95)
(br 130
(pk 8 15 0x18205f065addc8220eed882ad4d073e3115e5e17b68bc119077b3b9d6782b7c28276ceb3c15bab531dbd25cb2234ef53b7a5cef468a43e8b7e0a42fbe3459f7bcc371f1e6a42d6d29b89df7a5df8ab5517db04a1f529d8ab8b72291782cdeddf85eda0343e9da90c456abb917b7faf3e750564374b8dbf43c2c8be18b06376f1b8b3cbb613bc119390ca3531d95047eee27fac46b965e23a8def0f8370f83a2b6a90c9db43f76c3cef4bb962de13d1b20cfc582f491dd14056d06d147d1a308b2ad35de0a04ed4bbf0da3f7e77fbf9622896b50b2acf58ff9b229b81f8f9b7e1571f22d591da7f2c259ba35556b20837028528dab1fef51f3745bf7960cb4b3a914dd1aaab507b6af7b)
(pk 8 13 0x4a8d4743d695938ce3b5d1598dbb196f59d42f8e99176c9df22ed93be54f1bf44fe6aacef01783aa6695481f4a75fb1a1138ab8fb6471d60d485eb60f94987906a57d14c8b6beb307553344ea4319b3a97fdf583e2ecbdb4c9b7956da0c8ea63b7a4748ea36acff4751388a9aa78f29deb469e5c766d55ec3d5968da725cbf00578f0a1b56656fe366a514e7b65afffcab0dd6ca535b5ec8e1b9357c171a07c633636f4056d03e5fab0ccdb6f77e962df96bd1354f7a5679cb64741b2c2aa3c94375f2c94993dcbc750f))))
(br 109
(br 120
(pk 9 18 0xb705e29556aac835dbc0d018175b5b9e21a03496241f66c0c2cfbfa9ea2f99841e66035f20c790bede64b53ecdf3889d3f52f70b1a924340d2d45e3298dea49b61796a0d791e5ef998b50b5bac7e65b1b7a0d4adfd1a8b9bcb883e7064d4a4be2506c19ccf64597cbf6f02fb78662dbd85eb77d9b78b1b37db14f6b6be5b0d322d83987a5485e57da5978e8a46ceb26d6dafa98f13b89e64a5f79c352916c6a2f8370f2c9916cc8be23f4172afd3952b50b9704fb630fd52c51076ca56a3edb291a85cd0a4f2b50685cbab26f0642f4bdb5b8bb0bd6ff444ef3ecb64c268697d2e89cb719a916cb7f4bc264bbdba9bee0c7dc53d812cb97f59130ab79bf4e44523a4932f6a76f1e40713bbfd2fbec0bfe81d6e536d7ef7d604fde46facede9b8793439f1d7dee9a89fe8a7a7a68377acba699f5fdbdec62adc32fb3616ff69d342dd7617e7ef26417a6adc9b77f60ed8c3c1a5b61ef230f5b5f4bdf6c5328e1908f6c23db1d83845f900d6ccbd85f20ceb1b99761426195376f06facada6b13adc5a86ef939c6e64374a6dfeb5f20d5916e25f58be1724bd4de5d13fd52cb)
(pk 9 14 0x4da686df2beec71bda4d8625f3753a6b2fe92e3686e34490d8cc776f16acb7b298b20d9a87afbb9c2fb66c1b8f86a36f600c76722ee799e2e6c490f8f31f0dcaef7ebb28b6e2738b66edbcb6b51d9a82dad56a1057ac51a6a25cc56a59711b799037f52fd5115a91477f46d0b12bb78b2e63a0b2bd73ad57a972f909afd7106ebe2aad58e5ffa423b1b05f4b4796f34e72d9bcb8ab3712c6f54f53e5ea3712dea644b46bd7ed5b6b53e86d74638b0331f5f0cb681f3519fa9b819abf9a681b17c7cd4669667c6edef78fc3df6858dbe8197d2d4d4b2e4b61485e4b97f1f87fed5351d9bc3e9f587adfd65e7d02e643773a9d37eb2c3ea54bad07c3d47d8fd2ff5db0b7dbc63addd287417c1a5f33f5738c5b5071a18c0b68dc5d979e32c1147cdd1d73a3537b788a4b915964d87afdc7f556b6c85eefb))
(br 114
(br 152
(pk 8 14 0x23c74a7b3e9c2f83405ac1b8bb686e3bde037fdeff763a7e473bd08cb17936d925cd0bfbd9c53fd01bdbe637424d538ddec7cc3c9fa105bbcc3ffcefb2bdcbf960dffcfa32a66f0450ffd07eec22fd25b687c4b0b99526faa1fe9dc68eb05e5c1a2f37bf64b12c2f29674bbf6293da778ffbd6a0a50a8681a37e77a86e522e00dfecfed4dc294fd7f9cd645c9ecb036076584ddd948597ab31a390dc7467ed468361797b280dfeb0e8a65cbe853ea7619ebb277f46794fd09139850a60a9ba081265b7098b7225cc96f0a73f168d3fd4fbc2412c674df40b2fff92ccb69bbdb58083773a14aefbd9e6d57dc8a733d8750a7264fa367d0f96a3c0906c6696f78ff6f)
(br 148
(pk 7 12 0x16e2777e6f16e4ed7ef2e6fdc0ab72c6c8d0fcddfbcbb2842a299d5bbd353b4fefc6d5e6f0bf9fd5d4ed02275264de2f358b722f960758f92d6b657ca68b7e0be8a6f14b0f17cd0b709e648a6f35c18229bd6fe5fdb6778ab4df7291f25d94b6a68a2ad3f4501b19a9d947c1b5954d2cd6be01a371bf7efbf09d94df8bf1f3be354c4f62747f0074df5af6f7b)
(br 120
(pk 8 13 0xde365b991b792fe5e1e2bc1bec396b25c8d3fcb28b77b5dfbd81ff87cb8bf2c5e05ffdfdf6846c8845dc8dbc9e2ddc46b36f5b842f6e2707fe3fc8a27ad5845e7939edecfb6098227b93c19bfe841cd451edc0cb2ef3378ef056b267984ff9e0d7e6df2ed667fc26365edc191b9cddffe4e0e3b7d89f8732e6fb78ff067fecb7e3905f5fcfccffb65f76f6b46bda911d470b75de08a53f5d991349be717dd982a40be617d6b7fa2b8306eb38e9572fe589fa911537562adefd6358ac9ee366df88d37157fe450b88aaa0e2dd545e97fa6f5adb)
(pk 9 14 0x7ac96b4645393c1bffa9dace3f48e91d11d67fb75ba98acf58045f1d3fdacc8d6f58253431eb2f5824dd4e7ad4ef6ff6fb05c374fc4dbfb6d60f9ee4f0a76df20fbb5fd0038dbf2fe0c36ff7a70f13e096e41e3aded7b436e0bea76368adf53bbf2dc0b7d5b8af6f06e09632d178ac2b5ba72351d53ed83bef3c09feb3702c8a3e3139fe5315b0f4b067655fab0be56a6c7e22b13836f3058fd966df94fe5813d7e8d37ab14d7f5623c57578fd2d6a7ad4e63a6bbdc92d561655dbc14d7783e56c24be1411c75b370e5dbaba62add60ad4c2d2db6694ce7d62d066da3e16fda16d60b6d4bb2cfefcab0b3048a160ba69d89659497b40cc5d3114ae7e5951e4b16f2b06e5bd49571596f16e437a75fb7e78b34d4b8b778759341d164d02d2d657596537522f9eb06d4cdc15a3f61eeb173f2ae2b558378fc16905ad4d2dd629ef184773587db57e7e15a9b2b96114a61b5f31f9ac5836ab19a9af9142cdd2deb1ac0a47edb2e3dfa17b))))
(br 89
(br 120
(pk 9 15 0x7cfa85dce7d419f46c3996506f2cced405bcbdf337974e7ab9ce77a85c97850336cb2c489bf2cdeca2fb9c26922666b23334a9bf524d041b928b1c92993597b7906e02a7ca8d4b762948bede2505330d4bde1b8c3c6e52f125dbcbcc5297d47e0dfbafd285b8d9786a1bdeac87217effdc68a1d20cfb2fce4f09bb679278b74d85c68790f27bdadb278b70b8dff234b74b4e390f2954d15fe036ec0d44e3ffe9ca923c6f7838ed53b2f83711f9d7c25da84f5911dc65cff02cca389a9bc92e522e4f2fe376f658fa399964adfaf97db6a1826f87a57e65ffc36b66e74b865af8665cdffd1e0cb98665c733d65c5dcf652787f85f0f787b7dffbf8d6cb596c3625c456abffa21167de210f2bf87cb9deb5357212e117e5202d6290def0f160814331b4ebe868360b290d2ddfa55645f1a00aa175a99576cbf7b9494d59ef308a6fd4e3ac95bf53af8e5e2a6790d57dd59f54d6d2ab21a8a107ce2f671f589d06be5b11e89d6a8397106164196eb5e70040e8ca1f6a7975649e6f)
(br 116
(pk 9 15 0x374bacaef07937ff259dfe5b595616bfe6e47d3847fedc91497de7f8963347edf8fc3fd1ef5bbd372ecb1364fd4cdd2c9bb281d7ef36a69614c347cdad765ab16f1baad14961a1b8bc7c1cbad243f65f5982a6469b5ae6fbefc13ccce5ddf6517e6e532f05f36a64f62717ffe724b77896be25a3ce56f8ff6fcf1dfe58363dc597deac6d3b0f71b15d5816aba581b160dafd94de7e2f8ddac8acf9058cdae6efc2fc7cefeb07e342f2785f4bfac9701aeb1fbfb295717ebcff38bbd1e378ff6f9501fbf02b1994d15377e966e0fa35366b0d7f25f996359bf2d4de9a592e0339b1f25dfd96ac594313a292eaeffd601fb31bb5f974f6c35f7875d9987bc59826272ac6ba61ac5914ac13b4fd7c2cac0b6ba66e96f586b4b25c0beeb9f959923f68fd943ad4f7dfa1)
(pk 9 16 0x12e1b63f3984bb316f2f6fe9ee255e96e590824abd279140cdfbd6965e9293c8a56255e810494caf49ed917e6e97f6d83616f6d571eb5b93c8a0e3bd2c3627914ac1bdeb5b8d7dff716540d08abdbbb62348a846c1b25db792ec8856c949e084678297f4d400d5f0ae5cda4fcaefecafd8b950310d01ef3ead4de298378578fc95c9feb05b7717ec108d8490d3c8be6f332f653572236cdde2cae4b2db17e5057fef1a52fded957d6275f6196f5ed01f13f6f77e7a54cf1b9577e2fc7c4ff5db0cf598b87fd60b31f09259503e124b9f7fb46b6511d4e608b325f964fd577f2a558b2a7cfb679653aff3c590c4835f997fe6e3d7cb479e2f9317fa3deecb25a7b7f43cb39d9d949732c1731f2cdc2360ff85fbcd463e78d4304d42fbce63bcd42e5c77a5f3efd2ed6b06c61efa3683f596e0bd884a5ebf1f8d3582fdbcc103ebf077f9e5f8796bf37ff6b2ec0d0f8bd6e2275d8befd2e0f8bc960fd76efb9b)))
(br 94
(pk 9 14 0x39b5d99f442fadb822a11915bea1e04f971bccd95e477a5eca3bcbf6532fbb4d4322dc5bde87c928829d96e03e5fb7afe57dc36e5fcfd5f2a552dd76056c9ffc954edb837ff252ed1f4f2086eabeff6db5cd81cddf8fcb3f43cb1663ab283db627128e6ef256b05f9f0ba945aa5cdfb3825ff8a52d45e4ab55ec69145ae1e1594532f20951704ac7f92bd79f14e942572fd62d4c78337a28b53dc95154e9b1796b76538def58bd6eacc6fdb62500a4a0f1d3e9349beb4a0cbcc74a7176f25db0fc14765a2805feb5bdbfa16e5e3bde63a33b5cae7c952ddf47ad662f5b9828e11d67df2aac85eb0f79c1fdc6e29b783dfd5e40d3edc0eacfdbb2ed0f78946e3bd7af2d9bb19d7664176f3662fef3bef50c749adbc6e2b277feeec8e8acdd991efde9a137de9aacddfd6582d5e5c8c3e680ba5efd85451598d379ac7f)
(br 116
(br 172
(pk 7 12 0x4de14f312dfea75947583b662c14a5bac4b148a63c87d94639b8a4373517850dca42975b96072b2999852cb57527c8af0f9f8c4e450a6cc87d5c6246c729d856c7e43d1f9ba5bd6b2e3af836aa53b758dd762aea4370771cbb2cac3d9f379f8bbf)
(br 152
(pk 7 10 0x16b566e9aa74b83c835ac9bedf651784459497b412c34dc4b47896c3cc895eca8f4efe66f96012d666a5815c3425fe0d25b2ccf9e7cc160d7969af395cdf6f6b36f4794e0666e008cd7f6f0f5aa558ceab042574dd6bfe03433dbc375aa5e3f)
(br 148
(pk 8 13 0x2fa6eac2fcfcce36a69b4ecf3165f7591487db374b0368a12eac6ebe27e36533717eb09d8e5b67eab8f0ce3675834be6e22836aed833482ce366d04d5c573f4b23e6e685bd64dc3ae7e2ad3b1c4e371b5f19872c6c1996f4820ceaf3fda3698c6655cae6ecb7e187acb577e4fd3734ab5391415df8bf4edae6fe47bdfa7e3defca62b6b9b3dd14dfcb17c9a2d2e2ac6c8daf2f0dc2fa68bf5d944b0562c2f9b376b12c0a25a3f69570d8bc7e2ac8a360da76037b28b6d47d5c165f16f451b9f8198adae6eff6f)
(pk 9 14 0x656feb1794e29cc92d6e5f0beabf5cbb2c451ac9606cdfdc47565b3bee6c0366cc4eb2d98de9fcb18fc879b8372b3cd578fd2d6a114ac398b2fd9416732f91589c10fe16ca5a9142f8dc1a96189d17d67fd946c7324135a58f92b3dc1a33b2cdd580eafb114e141a9f94c7b1388a18de27e1538547856d663291c29d6ce453755eb2056eb6b094b075b3991d62c1a27e5737659b7e5388f9aa726c2d1d53bd72ecb0313cd98e9f869ba587c95cdd940ad4c2b9b75a59b42b9bb2d58eb2f89fd3ceb3e8cb697c8a6e6dab627f586b59704174c14b152d650b2b0562eaf3f024cbeaaea61b80d790ce7e56ab4b036cb6c5f73f5d82b9fb851611ff2d609595b70f9b9b7e313b1f85f8e2f96525a3bb45f1b8092e8f2cbeb16667e2fd8e533f17dacb3f16452b31c0a33e7fe8f1fe6e8f6b474af3cc5e37c76270f39fdf8f3bf4df5d956f11423f370597efdac27fe77f6505b6df74c37468a71a5e3ce7e9aab33e6f7e31ccf8b7b8bcdc6b3f20b7bbcc661d7e6ab4d8fbf6b016577f651962f2288f79cfd577e8dbee6f6fcf))))
(br 122
(pk 7 11 0x2ffac5ebf72deb1bc196abf16b764cc7965a9bafc2b17fad9c178acdcbba7b30cb4bafffc3753facf2ccb2d52ebf7ad1a97e91d53afc25c58bd6ebfdbc0dd7d34034ecb01d2d8acdd1e5e13fe157efe0f3c08f1b4a5eb75f9eb4d2fd28bcf2ce74ff459b585feb5f99bd)
(pk 9 13 0x975dfb6fb29584fcaca7b6ca4fdac05cacbf53edb285e5795b5ede2e544ba1e1b7d65eca796dbcf2c2cb6fcf21da3c843cde8295ac8eaca796846c7abca824b0f21adaf2cde0acc3ca434215f06bccbd94b318786cb8bb16372686f962592b9bede1e4dc6d3c9bedecb6b326a678e654370dbd5a0d36fc1bc186e9b7febb6059f79719dea4a8f33cab07dd8f7fb4da67b693cd41cb076fcf03acdd1edf2a5992d7e4a94e7966e4f258122ec6d842b0459198279b94eaa9a796965612d0a6dc4f93ff92e41636fe83fe826facb3ec106f2e6586fe5837c119187e0b3c6f2fb78b8dbc24f2cf2ffc2f6793b31d768f6f3725fa6a26f9626ddede5d964b70c3dcecc5e60dfde82ccb0b7a9e8225539cc2ecf8217ef13afcddf34115d82e4538bd96bf83cfdad7360c3d3f4bb97ed9f16560bd7e3623acfede086346ce6fc587256a76be82dc089e0edafa590bfc73df07699e7aedfd9b627))))))))
(br 114
(br 189
(br 161
(pk 8 13 0x1b553ffb6bf30421c7a16c870fbda9bd55fa1e5b41907ce2aed94cb87bb6738de3fba80de5d065ba98ffb793c349495db0b7e756049b87bb61736fd2c10fea3e19c8af5373592b798d36c441b8b5b16d8edbb9eaefd0e114f4d52c08b9d6d0e2935770faa644d5c5d71f82dc8827947ec18eef136b55563ee1fe32ffe3fd89c9e2ffea9937c4fa4f45b71fc258fa5289c43de1d3ad6f56d992df4e8adf403fd2584b3b839c7244b12c9e656e61e759fe9d0f916a82b32976c89a81dde2c4eeb5f62d3c5346e758da9eb88a3721e288879c46eb7f0eb1c3bb12ebfb6c115e3f6d9fe1f08af1faffb77dc1ca82b5314f7739c6ffe13c3e879a910eb5213ceb558dd0fb612c8b345a12c8b6caeaefd0e6f)
(br 166
(pk 9 15 0x1ac5e0ee0f92e9dfd958fd0e14ecb7e3fefcde2f9510e25ca84750f25a1cbf7ac972b8fa417f3fc99515837946fce606fbf32d3b2b1fe737f2a325ac513a9157f92eeac4e2784f22a3f37c7ffa5f91d23b8fd0e3fcc8e777b07fc73c98ec7fd2a4304de423a9fe04d17fc9feb065dffed63bdac4f3a91513de28a6ffa7f88beb04f5d991dec1ff531dd31fc3bffdac28a29f93b33ec4547e6f2fcd68e81345fa6f073ff4ca839393c2f0ae5bc7f3fdafe8ae6ed8ff1bc5628877bf52295fcfc28b2ce62b29afc918f7eff7ac7363c746f1b03ea41fff0bca63ba50e18e33b298e29e3b9b494da6d8bc01ba914a63e45b6d3f9398917bbfac2894f785b295bde97ff6b006bf1780fbdba2bc6dfd03ea55f926f0522fc977349fed36ccc765425d8c5eea210a4a2ef923bf6a295b63ff16c84c8dc745fbbc375fa1e36a6e971cc73a7d8253deb7fc515f90877318cd4e4b58425bbb94968878c4b08575235a5efffcc93ebfccba8f1fa7dff2d4537c7f0b72b8acdaa2df856cb17865fe31bfd9e3a5f9b7fdae6efb)
(br 167
(br 172
(pk 9 14 0x23f85dbce986ca607caeca43d0f8fb42d0fd9407d6d946fdf072b4df1fc12eca53c7e87da2c9f80eda3635c7f096b2d37d1694d14ff2986d2c66f270ac36b2c820660dc66d696b2edc716515cfc2bc707c75a9c2587d6d95e4e8ff3f9de4b59415a5acb8e7fc7f07a90c4ffe2d0f85a56a6d63386cb54f1f8a69f86f1f9acdc47e30f23f8aa77352deb02bccc878a4e7e69ada3e3ccb4ee1f2b4b0eea633fe3591f2b6d6bb28b7b3d66b0f83bdee986eef8fed613ba63ffe47f31c9dd30a7fc8b822981e53fe15a2f79bcff1bc15bd90e1b036a72b8af68fd96fb2987584b19bda762caf6e58388a01e986ffd65bec1b94a762d61d06f1b2284b5aff258cd651fe339046c2587ecb4dede4e1bd65537d01f258db13bd88ad98fe0e1df4df437feb2df60f06f258da9819ff8cdf619fa3bb1f85a43e98758cc878dbe8fa1c7f9bdb26b8fedb8452b1e61fb28d8ff37c7f0372b63f4b14e36c4e0eb7995a593f398fd95ec5db)
(br 176
(pk 9 14 0x1f0f6d2d707944d6963ade61f229bc6275940ff9914dfeb04d89c7d47f4fc2cfb37fed61ac87ff8f19545179bd8fc1d633b2856faf76274e833e6e15d89ffc3ac67657b066087a8fdcf33e3d8cdd72a594d7363f4e7fb49153635a3fa913b70a358de4bd851ed36179b761dbb31faca4b1e8359dc9690e943a3597b0ea151eecaebf7031ff9169a6eec35ffaca4b3cda4974dec4b12cde453fdae541e7f9f46be146e0f39bdd3096d7360d7c280f377bd85075b853dffb5b3e4b22ca94d36cf33e4b950a686d7feb292dec25a99cdecad87547bc1be9a740350e4dacb2aa2014deb2a1e595ec7c1fd93597b94d361b29bd801da69fe3f5950e4fd4decad452e69fe07c979f36594f1779bc229bcd74c2d452590fd20de1bd690f043d3b198fd303e8ba6fb950ee1f2292c1ab41bcbc67511b0b52c038cc7c8a19e7ec11b096b66cada50e11577457a843cda9159f6271f3bdaffc06804f98389ac4824e7c283637cf8cc7c1f436bb280f30f530340f376270adac1b015de560da98ac67654b7bab)
(pk 9 14 0xff538de7d2fb1ce3d5c215441053b02bbfcde4b0a26f35e3eb8511fbee98fffa393696d94960ef65da26a5991dd92e67f571b7b598fcd69fe48f34ff25566b4b1d6a76b23599fadb2958a228b912c8a5969deb35c5645dbe614ab4b050f8f92d5625c5768c4ec7e8a3e457f92c9a3eff22edf3f558b4ecef4fc359ba7fb7965ab72c4b228a7cfcc4f4e25faf1e9bd86db29ea06824e765bec7c53fd3fefb1fea23dd3bc1dad7379e08a8fd958ff1c4b21fa41b056a33f2764ffdc1f258961fb2b1fe3bd826ce59589ae60d198f81b1998e56976529d0f18f4da71f82d4ec8a22ebd31cb258d9bc58ff39fa36f1bc96a2ab0c9517b5f73f1b6cb8e5636f456d55837acb35b7aac58c7e1f7f90f595ee7e4c292d354ea7e3d30db655f63f379e348f84fd8e5621fa47e9c9631fcfda76f5287)))
(pk 8 12 0xc7a779db015a581f9d945b0b770fbfc6dd6c2e9efb2a8a7887fdb4313a4a7d6fb0368e87f381f4748ed954deceefb4f13ffc3fc7d928a23c774fac64b6bb9b593a71fb985f6756b91dc1c3cf50cbaaabbd1d531fc35e1e711c2fe4e8e370cfad570f778f5aaef531fcf584fda9acdd55dffe7f9ddd5eed8e2a70dd551fcb661eb6199b96c8fded7fe1b837e71b4dfd71fba9ab2c523fdadb2755943e59e3f350d627ff93f5a027b5ffd21bb5aca3ae3f3516349c58387851ffbeda4c87da5b26b13dafff1fdbea46960e1e522c3643f66598a733f577e3f594d51f6f))))
(br 179
(br 161
(pk 8 12 0xd271c7e1f07efc1ac78613883c3db6350ef5e1dda63fafb5654f4cda74f76c8fed75f72a0f098def23f9c4537b30f0f422291ab5c1e131fc43df71a01e1ec686e2c5a35969c91f13d0f8ff6f0fa1bb69b06ec6e78fe4f09be8fa442c7d0391f714df625779fd534ddb8fe3db13c68f3372a8b41b531f4393adbcd63423c89ab8e3f7507d771f56e0f8d13c0989eb760fd3ee4a98fe2347dc02adf5c09e66187c0fa344d1fbfd71b01e879493c9a20507caf1a5f90f291ffb6c7dc70d80fa1e52c7fa1bb7072a3ba34aa9d77db3e87c2de9eee71275df1a44d47d772d8f91e4f5f811fa77da91ece23c35547d0f1f57dba824b4c953304331eabc7e350e6f)
(br 112
(pk 7 10 0x14e8d5fdb0b30577a44ba0d4febea07c1c6a3b6c2c7961c56f2e4f469ac7f0a7f52999fe2127d03c33015aef539d7c60e3410f4e564ce367962b2d3566da78f1596964998edf67d07c1ffa1fbecb56c245b9f9feefb350f925f6b65b571f7e1f57d9bc1c68cf2dd6feb885b9ea8fb7f44a91c2b7d438fdf657eda76b)
(pk 9 16 0x11d9f1d7ac7ad1e5c0dd4e911d9f7dadc18456fcb1b7a6b3dac6fbf01b53bf4211df5f2c23a36a78e3542521ad1d3ae3c1a1c0eb7d88fc737c1ca8d4f58afc91baae3a870dda2cdcfb79b7c19eae729db7b59bf1d0b63577358f88ff7d8d56ee9bfcb3cb211f487e3b24a60f688fecf31f8d7ae3adf68f2e23fa9835b29c53cbb596f1f8351e86ab72e5f635676fc7433eb9dd7db6ae88e355b279bfcb32b703ae1fb780dc35a76f27a3a37a98fe31fb64d7b78365bc747ae3f751bcd484cf03d8d8fc7a16923f8a7028fbd60866a9e3dadeda5c8e51fc07f891b439befc53b59a460e921da11efb29c8e42878dc75cc69f5598de21e6955a9e3a23a983d6f87c6cde8723a53e3f359b432da0577379af962c058da3fad96c8ff4ecf01ecf01f1f841094ad83e3fdd6b0ebb642c7e6b67e7c3964976c1b71fcbb07a454343d1bd386f275a425d60fb72a3d7083616b3eeb00efadbd3c7f07a167c6df996238d56c06f4afb471a8bbd36e3a1c5926b9f1c4b60f6bf2c07b0cfb1b6ca4468a2a7e96cbb2dca726fb8fe3251d47a90bec1f1a5b298ecae983ef)))
(br 199
(br 161
(pk 9 14 0x1ffb79d444750893d968d107f4224f77843ffc2f2e6f1ce6f778c7f70654cde4bd712c4f7b232a05dffdbc9e8d8fe0565fe2fdf2e6f0a65cd28defc7e26c9e0c64f0bcba1e8d25992fa7d61d1ef92338af7df53b12ddeb7379f4ba2792dc4539d25bbe371f913506270bff92c881f258bbf0975607e34881b177e73c7e0b4f42b5304fff4690f35226f4392e63f090131e87ded6aae83e8acb1f4f71fc61efbec3f1a6d49d41f393606c4d4d89eae5c9ffe2938bcc41c7f7d53aaba1fff38b2d1a1f436873dc69c71fba804dff989e3da6c0af6a15b3aaef7a5960ce91a57ece53691f438b5745b572e96bd47cd2bf677bc7efd9c52cef53291593555dff41de2f2ea413e750f32189d6e44ea62759e6822aa62587aaffcea27cbc7f1560f114961f9a258cfce4f0322ea4e32f2a10f1166ed49ac7ece12b21fc241a79696aa3e8737db)
(br 165
(pk 8 13 0x12a2eba27cbdb0cedf37813d9e3f91d28f387ace6f35843ce27dff8fe7b97b61bcd64b13a8794e6f670dbe1e4875f93b9fdd1c1a21e6b595e76e5cd56e2ad0e3513f7b15653cff7e8ee394e6a87696db423a1947678fedf10f6fa1d96156b7fe3e5b4bbf043ce4f05bf393ed87c4222258fdf9bd14732d88d94cb0a75bf50741eb7f9cb65b627972792cda3498d9efb8e96c7d953e8aed82b47350788e7fdb0b715a39acb86a3edfa9ed8fb5cd83daeed90f992e6f01b0b936f532a2036db469b6426b1d2d85aa62d15cd9eed83c6a5b976bef)
(br 166
(pk 8 13 0x6b1599621e7ffd31f94ecb26836fe9a1c4dbf952fc43a38c7e87c7d226b1f95795c90456395a1c4689e4d37a28cc7ffa1171fa55de13c8def1968ebbd163fe9521925946da7682b0fe491dd28a871ac1f475cc639141b36fc8ea5c8aef1923ba54ca8975239c98528cba95b8e58c9cfb48ad4f78b4562e9be69968ea2c7f23a6b234d60626a8b1c870a61a72c7c2e7fb5e7df8da7fb058c579ecb9bbec0d08d176b4757df7830dfbbcdff419ec37e6ffa8edf68a0d7fe3d5ae34468d8dab196ffdf62bef1825a4c564d32cff1327fd458fe0063ac7e4bef3fd1748ff5fa9c13ffd7e53afdac77fab06363f873b2ddffebf627fa146ef48069e93b5dfacd6ef0273afddeb4562fd3d72c041f5bf9397ed235ad0786bbf3e968cff9f54e341fd2a37dcddb)
(br 167
(br 172
(pk 7 11 0x1cb61e5267bcf1c43887c7066c97b9fcc770a5b3138de7fdf63e056f6b6978fd145b5214bde3f2d8ffb77d8adb479a95b7b6bef03f651bd7d86b2986ca4df7d8ae3fb68df0f8d98f4d0e778d68fe43c8bfe7a85a3ffec4e1cc799590fda8fd940df98c8b5acc34ca40f4fc6c283c6f1f8cc5a3d4ce365a331962722a5bd8b)
(br 180
(pk 8 13 0x369b7aad142cacc70ba6639de450688aedc712e5586ed1cbefbee9ca9b4da0c968b9fd5c2ca733f1625a29aeb2f7959560366155606bbd8fc1c4b677aa2a7606cfd44313bfd171c229de0f9856397635f6f15bd730b3f558ba6f605d300cd3f1fb292c58a69635fff7860d3627457b01a1bc963e8a7985c176bef95b61eddb78f9ac82c5c60b1c7c0ceec6edb282e36f09594b458ff2def0cec1dbcb4513056fffbfd0ab672df763ed6b2576b2170563e8a3185cf545583b5f6347dff05c3e0a3742e56126dffdbdaefb9b)
(pk 8 16 0x779147269ff0c8b91a0ca88bade35965ba35a5ce6f3ffc14fc58468df82596ec59f5143cc8a0fa6c129b06ecff53de12cffa6f51f16b0eb22ba696c4e4d5310f799e6563e537fb5d9407b1d3f1f3fd2e99fe03de76503ece96363312c4b7ad94c8b14c64a696bbe67a9fed630a5897fe3307f7807d8fc1deb4df58589d15ec0f83c5b1a7fb584b6095bee1e289f5856ddcddb0a68a33ae537b165970fab4d23e0f4515670a17511cb22aadc2adbee6c2585fcc5dc2d7df6e5470a0d52034bb2af855113fb315b97376c358dbdac1d1ad350add863d34dd38b2db29ab1e82b378978ff7c26a6c72ad8e561a515b58f4cdabee6eec38943e9d563d1f1687)))
(pk 8 12 0xe7160b8191ab6177d9b463a1160d11d7f8b1fe84174fb40f89e5b4e13b17ff9b6b09b27a3b4eb2b487fb26bc7c516d8edf7eb02fa71fb9869d2d73a865bef0f320b77a98fe4fc757f85bbdeb4cf71eaea8edf7379e557784ecf7de9b22475de9b470f6a7fc9c562cd47533e6c0d4f7febbde750c3feafbff608ada66eadb6585dd213ff279fe176b1ea6d577fc9e16e7bff6b0522fff651d71f9a86b321ac5c69164f8fe9b010aa4b717ff6b1a4cbbf1f9aa380b9f89e31f8ba6f60e548ae711df9277864f62ffce2d67b85eca6a0176dff350b6b182ff0b6bbee6f3f6f)))))
(br 184
(br 165
(pk 8 13 0x3592f5c4bbccde1be3fdb14eb373e3f39cd797379a843d4e4bd703de779a5ce735bcc37cbc7fb679b9c37a6b1fb38a7f50b9fec3cde5385cd75d37b1253c37ddb887cffcf2e6a645b9eab38fe31fd34398fc56175f7be31f9afcc79ede4bd3e66538721b433fb3299fe4b07a5de6366a4d799ff2f1fc1fa753ecd3435f3df37829661e92da69c652cf1f9961954e658f59de629ea779e3f29de66fdf027e9f505c7ab32ebfc6adf37cb99165f65f6f3538adbed22c474b45ad71fc289bcf38e969ae56d8d60bbd2a7516271f8de6bde15ad8d52a2dca8f421fa46a63f0fb196ef5a04f37996354a8f4cace0d69b48f8c4ebec7f8b29c0f8298ffcd4dfbe8a2dd39c4504e22b6b35690c6ef0baad4f1d05daefb9b)
(pk 8 13 0x5a28d7695f653c280d320ae9e6dac385d2531dc7e34a9e4769efbf5b9816a54eaa32c74ea43cd664146d85b5c474370f320b77a98fe0d85cebbe1ab49208aefb9b6585661f1fc23b7db49917d82e1a645bdf1fdbea435f7869264f476cc59ae7705834bad9397fa92ddac3a853bbfa85d6e6453fa80ed98b0eed31d5d2defc7e6bb791fc8fe4b0cb0487454de925c526921c34c9ce3d66593198fe2b45348c165c682b65a5e9e6efb83))
(br 156
(pk 8 14 0x155349b927a89b64e7f3d38d23dc7e3494cd36d98e169c2f9e3a2fb04b27fda463ada2a6c8edf74feb157b42c0fd943dd3d562c6cff055e08b4bc7e43f485969d562ca755a2db135ac8a8e6a71f33cc3eadaf6b48074fb4f9e9a4db77dcddf8ab4d2cf1f8076cc96cb156378bbf0d49bb65b86f17ce6d23a27cd8de475651bc6da537562d347ace6d690d296c1c7e609bc588ef869a7ab14eab9bb65f97e65ade59d597f4e378b1ff2c757d12efc9a46dfdf643c39aff249ac9067b63605b9cb7042ec9d35696dbc299a39e341eb9ddd5e442dff436336dd71f82caf9e864ade9d6f831335547ae7fa6a440d82bfd9b6cdeb5)
(br 176
(pk 9 13 0x9fa6ea8d357bd560c82a5ad7de1ad0aa594e9a55a68d9fe4bef1cd1589c12cc87c0cc7c96362c6b2defb28329d9f81aab22853e63de1efc18fe6c92c5392c105826f0d4d4512c2e698d5f6539d679e13782bfdff0b92d3a613fdd6b5afbe54ef3bfe846cd02bc69ae9fea8835d3df61adc413f56cddf9ce73835e623bc292ef337c7f066caf69b22065b379afdd647f37d58e78e9960d915f47d6b4766c1e4aa6d651659bbf06cde3f4e6c287a970d4967b25c15266358df2abb3d83cce6979cb8ae31b48d4f7ea1377e9603d2ed6b7bfcb1965f9578fd2c0f89bfa2b265d496cb02ec7eeb2f5425dc49e55a74e38fc63f4df38f69b8d751eda40c4a942a8d7bc7e973426d96189f8538fa9e6131afd92c4e92c244bab38e3fef3bd1e174e9de7391b3555de2b841fa73bbca4aa3d3bcef5bcb99045de27bf66a5d138ea368f7f990ba740af343d4bfd5b88aff4be0c7f09e9a0fafdde77a6936fc1c6c2787d358455e74d30f78aff654deb5)
(pk 8 14 0x25d6e1ded6f5bf7b16a2d725823214df9e227ad63f843d140820835737ad4bf9bfa04eddd1a1c4eefea5bdf931fefcb57b951138dbd57bd3b3bdec4fc17c96b3bf1fadc1d49f1fc468fd19020e4a75f53b04fe705c0ae0ff53a0399975b9bc38adc2d4ec4109715dceb70655b883f5be3be35ef1fad4d42225bfc32df37f7889c1937adcf6a714eea190dd94d7b7cb889cff00ed3a3446c1bd8fd9cfc9e5ccadc4b53acaf7e58b06bef29d1d157fe7153b5cd8c9bec9dbe9b4b5f7054e713bce216eefc938b5aca6bb7cb8595ef68c11f3bdb7b588a968fa34104dbceb77e0b5ed0d7de0fb2557b791a7f87dae9efb9bbfcf)))))))
(br 109
(br 184
(br 171
(pk 8 15 0x6fdf613e3fede0beb29aefafb0b7b616531fc660e2231fed8510de0652590b22f6df1ff5c32f7ce37d8da8066fd73514f8fed3eb1a9891bc0c2cb4db39f175d7db7da51fc5f6d2c7fb0a0e9be330a3a406bee9ea57c0be3fb2c3b81dbed651a9a4279bc7fdbc580bd957dca9651bcd4b66cdf71fc03b6c6b9bd8fcd5a437af86f313a3fec96434c8956fe97ec0b87ca57656fb06eca691a75f0f0c93039577232261bb7a0f4832d3b7df6a437162dc66d861eb652d7f35654e5fc516cd753f6e2b2199c4d75f74f69322afa58a69bef7d971fd280638e2859651bcffbee985117c58bf5c594e3af8a365209ae8ca91785989c0329bef48d769031c7142c53f5da54c7fbd3d4d22e47f5f6d3eb0d47cda8331fd9faed24f9b)
(pk 8 16 0x830794b1a5e1af6cc9e6dfc5419bc4dc184adfc5698fe01e9907adfc52f8ff1d14e9a0be4b33ae2fd3f3c51c57ddee3fdbcdf0ffbd1921f5dbe6f4db480654d59792f4d299fd2877034d45c517c5b42ac8b6031799d30604ca3a549cea77eca716f63f8e5b1c534aab914f33226a522c7fc50d2648732832be0d5306127f64d8f872c1aa7d34d8538be55442f04a9e9a19535dd0fa4594c331ff140ae1755c15c2eb788a4fe0e931905f514aa67a54dedf7eb032d37dcd9483fccb7db494998fe37c64d47984a3d5f0b9937c29fb71e77d29338ff8acb))
(br 189
(br 127
(pk 8 15 0xa78bda7df609fcffe7703561f6d7a35fac96f9ddd65e41f3a9097aebd2c9e203188a7ff8651fd4f8ad4325f6fbbd3163fc18c4ea7c7ffada1b6f833aefa7d8ff6c063dcc4b180c245a25b1f61e5afe24cc1d0fa1f6a56c1483f9a3a3e5a030d4b5b41964a9d3d4fafe21a59971891417db327f8ee01917ea98fe29be94817cad394dbd705f4f0ee1f539253cfac9531fefbbd18f7dad8a729b629ff5937ddea0d0feb31c336c10bcbedb08bf54c7f06d8e356fa3f8637d81fdbbeb68ffe78a0d4365b06c7ff106a0df145083b71fdbf356a0a44fd7b65b1abde696559)
(br 131
(pk 8 13 0x7124b5b7b29c1eaab9dc4d469bee0cf51b89677293fca48b142a9bfab9c976dec7fb185ee6665d5f529ee279efb0f65525db351298be896f30737b62f73ca8fbce4b3e8ccdbd715a86306bd053f3951c4d71506bd05f06bdf51e98a1ec67157ae29637dbc0f6cb0745b61e43f13d514fa429ca76f074c4ca908d733f51554f354a908077a2aa9eb6cb7b2ddf614fd3071de797)
(br 151
(pk 8 13 0x215b4196cf2537a29f3f396b67d5955e3d8eff6da1053ca589785e4a1783ed94f292da281ca8d3ce0f9497a1c310fadfd64894669a183072ca74f332a289c4a1f4a6c01b2ee783c9087a7a0f4a912e0dabb61f45729eee3ed20b729c953ce274c19cbe24c4a9c438e712c7a796f2a9b625f7b7d80d7b9376d963c97653e5593a4faa70669fa6fb0cbeb24b75235ca265a413e6fe94dbbd213254c322917e4bb842ee14559b616d28bec07d105772ddd939f20aeee2ddf694ca9fa3b959176acdb7904f5d9ddf6d85f2a7d229e2ff1df654f7d3239134aa74c1c7f)
(pk 8 13 0xb6f61a9ee37da937cf651f7dc83771a4a60c55e9dbc1d0a73330f16b6f6a359fad29548d6529a85929b61a6e2f46b4f0ef927bb127bfa906bd212dfee6620f8903e78fe34bdc2c9bcb8177a4205decbadf39ea066d94c1f398a1fe2ef79f6f17a17a58af71a549a6d9b82c798334b16f56f9e5e3f91fda464a3ff3e291fc8fed30614b4def3ede05f3873e4de8a748b7296d63fc1cbdf71d259064d9ea4b7bb66de831594b9b8f607e0d0feae7bec4eaae289aab6e0c08ad559554b9b827e91f5762b277323db6295b5514e672e0b7fa450a7894d6de947b8bea25c8819d2cfc1a96290629c6c1d0dd354e0f6f765b94996983fb6c83628330697b71de78fecb))))
(br 194
(br 161
(pk 9 14 0x874b9e56c5d0ddb4bbd96c03dd3541f46cddb65df610a80f75910360f7eadd376c39d89d363d033f66cdc0b910ee1722a789972a832a7ae75b8faaca35e48823c5aa31393d5b91521c4a4dc1eb9cfa531b341e89d15c2b253f5edc5c4d96ff636adb65c7f12e55b7a42c9dcb77c0eb5bfd3511eabf4b22ab1cabebf423fd49703c8fd351541b8ffa0d8cebca88ff525e9b6e21f40b9bfadb62ca934fa55c6555374db43df6036e581e6eab4d1ce73d7adeeeff0cc15fe9fef27ddf35175c5cf57222afacb8f34bc507a8d0ddcb3d495558dfa7983e27cd2e9143e6e976def1f8afc90d823f6d863f0f8beddf606f9c5faf2a350fad997d72c82c4487291a8b3be11234bc42b2e2a917f8b25b2f72c8d5b25cb3e1d09d910bcc76ccd25c5e46d89bc4b642f5b22a418997d92cfd8fe6f)
(pk 8 15 0xccc4e7132b7fa0b2ab6835cecbcf0677dfb1ea2db59e22f671136174e1f46466fa33c4aa83a756e79231fc9b0dd946f350624e58beac7f0cad2719bb64a88ea3ff38e78fecb6de31d9e35a7739969bb785192958feaf23f8c9592cbb79acfe2fb63f0dca92e2f3525c197b64fac4a0f599cb92e0ca94f4ca4f52e2f0f6dfae3f8deac853db4d26f123e99ab1fd96b7c50a668075655229a70a7c75651bd4adddbb3c53b2187819fab649f1ffe84fed91993c2e7e4f87a74d49d6deb2803479bd65bb70dfb3aeb723a1b80a9e3f867e674e03654a475fb5976832dacfb287acd01a9c1bb55d8ff372e59))
(br 127
(pk 7 12 0x36f22c47f3306c50b6c75c53648f91e2dca799955314e4b1beef406a9e5b80c6bd38ae187d3ca75c53e494df6c6f65c2487c34fac9bec23fed413f43ec98f05ad821d7b8ffea90d57b4f06dd4bad572aa76c195364d3ef6fb62364356ddc4ab246a8ffac9be3bc7f95d6c1a9109d07c7f530ddb2697d9dd887ef5d71ab5)
(br 131
(pk 7 12 0x5b8f43d8b8d16f060db4b3c55f53d9c4d419d30629fea1886e3a71ab7b2e648b77c55f56d7485bf5d21b86f56a7a6835759106df453aa33b71af60e795b65553ca5cf7ac426f92aa1fe9f5eedabcab7b1a0c4c7bc7d45ea0ca56fd4f1e7d646d4bd5bf510fe2c576374df61d669196b86589b836ba328f7bb62ebd8e78fb66a1d12dfeb4cd333ab7ae2b5)
(br 130
(pk 6 8 0x1d4e95b8fe16a4859eb6f634cba0d6d7b1d2d8a60c41e921c698fe24bddb5ab2cd2b65b16525bd31fc03912e86edbdad4840ddb6d69bd8d)
(br 120
(pk 8 13 0x106a46a738dc999367af12060cbbd3de90bcc6ef21c48b2d506a4f5bdd2b6292dc06726fb7714e98312ab20b1a9a54819567d4938a83dbe3a110792387cb8a74b8a34a51b7e9168308349d2b5524b83d2acba0d6e73aa955256b6d962dc18fb8a3ba141adc15979421a54c1868b6acb6f14c1add28b6bee5e6cc914e929ca4b6bed6f2f7beb021795f6b697147916f7db4a6e0c9d69bd16d596f8eb7ed54acb7c552dc6eacb7fc3a4cc1162422b60f6f8c9fd96da41edfaadbc7b3c94b49077dad9bb963c8d9074edb1982153ac0d1ec1a95e8b74d8a60c07926adbfab58d)
(pk 9 18 0x974da0c942aa4ad41f9bb679937068731c857a419edbe01f546d66e0d0e42bd72c2dad5ed7a0e003018565facdc182d0af4155cb07c1948a50e0ebfa799d7a65426aaddfa8266ed9349b26e975dead589b46253835ecd98a5abd93614d53ad2aaf00faa875aaf74f8c68d23cd6f8bb78338b6c870c487fac9009251a4a1a0f85bb9d8bc6366e0ca6b6af1b45abd6d0e83424b94ea78f8c63410c29947c105885b8b7834db10efc4e942bac8c9fd8fab4fadae94ab2461553d2c92ddc4ebb17706165153cc94bb9f592d2529220f4a6d2b11069553fea9a6d923eeb06655921941b2429ec40cae902bb129c7e6fc429fa524648cd3948f85d9954f5b80e8358ea7cd349f49a9631f7beb0565cb5b8c4e37a0877739d542983f5b1bdc92ae2bf152fb4656dec25d4aed8f06b653c29c9834d55bdd31d))))))))
(br 179
(br 104
(br 125
(pk 8 12 0x5f843adaf6fc1b5169d5b5edfc6fad387961b6c2e557bae29278875b6580f92a122d6cda90687036da8983e5436fd7b1a12baf7e0c22e56fc8300f090b03574136e556a0f976fef6366a50463e5bf2c2e544a5f738944a8eaa07d1c0787c34da88e0f0f9820fcaa48b37304c14a0f434f51b81ea4e662e9dccc10dcc76251c25582921f37538688e2fcb438a74903d03df552b3a729f5cc79ae603dbba773f977b1d)
(br 131
(pk 8 13 0x2dbcb418fdb8de895da8db8b24b57441af56c697a8325435f2d063897726f73e2f6fcbd8301e62fdad637d7bc2f7f671730ab64bdaf47efc1613dfb495fd383123db629bd14c1f7c78e209957739f163514a1c9725747b903ef28f64859a81f5a97d0ef7b78bf77de8496f87c36fdf6d7b7f2a06fde5adb08fe59a91ef2cbe9aef23deb886d58aedfb6f17e7341ca8f2ceb2fdf85bd937ef5dbd0e23d4f53dfde8fbbefb4a182a6a97652b7de238924a6e0783d598946ea66a1c06b69aede0942fb152cfde0683d73afa1c23aeca7ad89b0e8334fc9aa9a130a3d666a5774e0a69f3467b7df7b0608f338df7db009a7322318959b9dde8f3fa7ac93503ad25894a24869c4b6f4d16870e28e59cd7783da764def971d)
(br 130
(pk 8 13 0x29dbcb564a3cf564de96d2e2fb7fd69403a53bc2696556c0d77c1804a9dbd6c9a03bbd354ada55a8954f7b1a29d1ea49bb60e27a78e5207bdf6cef291ea3db6b58d7b062f36fbbd4e0a07c687e5425f581283dd71ac3df6efceff2c3bc96d84d4b263fc197e1b7b7de0b63b24832dcab24b6a7a9624ab247fd77b9f018d3c6e2d4adcb837ef06fde319bb60dfbe57cb06582a44aef3066edc188e1eb077048ea40bf5a0c8e46ad93f0e8bb41e3b0e9060be1fc1f5a9eb3534f7b1d)
(br 120
(pk 9 12 0x14e14a583cf8ee5b31d6ca60d28a66da814924b7a07aa95bc17101726f7f7eb14bd429833cb975e90605a95ecbfa864475ea4c7d38f51b9280e6fea4ae548b007a5168f2e1c92a983dbc835b12e5f5b834a2548e529453937beb278133da8a60fbc1dc4cfbc256a1eb6efc7aff77a5b6deb59d028ad54c18f5ef7aef72426c136f2ed8f4e9b2a182566eca7bed86dfacaded4290d14adf783e0c266525b41fd2d92ab6e596fef780f14a55f76adfdbd6a09827bd36f52c6859d5edea46e1480f9fd29b78dc5a38d56e5cb6189399bfee5ddf68e1b88f776fbcab1cc0eacd1c5f960be134058967efb77628855c3d9a5f4b8f2a24b24971276f4a0e5b9176feb3999c90eb13f5a55f04c1e3994724078985107a6b94bdea60d348f82952cdcf927ad069a01efbb3bc07bd06529f6238a7bcb32975a4a151b2649453f96292eca34fefda9347153b27cb298353acc7164f96e6ce3d187e0860b889a4a900aef28d3ca727f62eca7bc4ee38c4abc054fbb305938789451c953eb5f029714e9e7d74f14f5247831ebb2744a2a7a4d50a7c193f9b7c1534f2f7b1d)
(pk 9 14 0x5e841a9bdc9f5a487c957c9f2ab07cacd3ad2f7e8f902db14f072a39616bd0deda1d89deb63bd6e556a01c7ddf7a16ed44adf8fa878329ef47fc464e3ce54834398794de8497a41ca90f758a58d1360daa4826edfbcab53bbe6fcb012660ed82ca78056d53922fb160d3c4946f129a17c059fbd284a1f0d19fbcde0c0f9b94f497784a6e2486867627bed8676251fcb9529d34aaa792a12caa3aaf87411cbe1e99bb29a751176c94aa8b0e82607471b1ebc72388ea79284d4e4b7664a794f7791b352ca86dd4ccf54691e9d4941144e6ef62249571903a56c85f3afd653dcd9d4e4c1de852c7da31d887a1f03d281b313eaf5af8463e67311883e6c132928a3aa85d8b4707ccf374f7a12a382fe4a9e24f0ed507eccec99fcbec4facd27f08ece075e62cdc7ecc71ff587a3331bb381e1eacd24338f40787d2817d69dcc192f42d892eb22cd349872c24ce6fb504ac485a38cf0612af59d660da749f2d0f1d)))))
(br 94
(br 120
(pk 9 18 0x5f25fb75baff3e2697feb4a4237ec8b56080f422d57e779fbbd0deb5bb217919fef0b4b5daa516a6f14e1d6c2dbf7df8f53d69d5584572def252ddb78301cef37ad41e252dd54854eacfd8db60567652fac2b2857a215b2b3b31d05fabbea52fd0825bf2dc4aacfad1d1b0ee0a232dcce943b8292bc8f5defdc9cf879a9d351c218e8debe23afc87bde77c9a564209351c266b6fab72d8950b24b4b64ab25cb0876b66f207b6fef7879fdbedec6e28c51df836d9f21e943157b82942f6fe9c5b23bf5ea5cffac17645cb578136c8fdebd1824aadabfbc0f6db6f7d5be282dfbedad460fedf6f52c68ef092346e47dbc2f81e97e9c1bddf7db0be07d3a68de56fc8d2351f6f4ad616d28b695bf1ab5168a1e79ecf96116380f0dc75837beec9a7597f0fb61131ef656fcdfae3bd29de2bcb7ef0b7ef774b9f0fab5215ea52d846f27d2deda514ec9f533eb695e78a2dd08a7bb2dcb6d7fddef78441f52e7fbf176f8d0ef92427967aad88f79082345df269e8dbd7914fef2136f56410484f72f5e724c521dfa7cfc7446de96a6f35)
(pk 9 15 0x10e02de9ccf966a6490fae36a1c2533f79a90efc74425f8735b5ed3a34b6bdbf438ef6de77e0b27ccdbcef598fab7635db1c415349f2e9d1a0fb4e5f4a3edfe88ffbefdf6c23f1e9ef6fe575ca75f8bf2fce687fbee79663b0f30edfaf48c8e5fa1f5c797ae1e28ffa941bfdefbf46807abe4136e47fd3cb1f528b63eff5e9edcdb58870a77b8fb43cb5fe7db77b8875e8ddb62716ce5920d56abf6d62efc682dfcb3505bdbf2d06bd628db25bf1d006c3ef48d36a07d6e2dd8f98c72381eddbdb5b96ef69fcb07cc71d76d7b1ab518b8e2f81bf763ad43386c1fdf6c26889d76f1ef6fe545b801ade5e9c62038d29cf316c07b5a75bbbfcb0b70fdb53c2ddf6dc6ad4d463d38b71eeb75ba73116c16f7cb00fb67b8f72375db8d5a8a73acb52fdb5edfa1f5cde3929c370b6b55f8dc680f6d97d7b7f4e94f2e3a5b639ceb714ebe1163dedf98e0f83f1e250f8d9ce4fb601d0f4dbdbbd5a9bf5d0f))
(br 127
(pk 9 14 0x715d7ec10a56e1ba0eb8aa290715c5515f5efb16fcb2fe345aaf45bd6c8e6219d318b263b7d89e5382b5bc038b1b19ef3324d5fb62ed8f4e5b9b7b7e07a21ec15bcc8da826d8d860d3d9a6832fbb0a19bed6f7be58639495913cb01d1943c9b54eb4d1b198f16eaf07a75fbe0db2349ac103554371e8780d9b7f7ab5d7950f2cb57972c97d0aab5b62df7a798950f1b06d92189048db27cb8edf629538eb01aeb2fcd10f7d478cefad65e97f6b4f7e1f548fa6f7e12648b74791e450f0d1827287d55a84aa3c43d1c6c95457eed464928ae5bc16b0891c9b7e13e5eba1c36adc2c796d8ef965a816fd1c1520da3e9c8f3e88f05a786845e56d6ac511c055ba7f2f5cd467a886d5bc59e71c360175d7df9614e345ad41eeb780d2fa5e8e3856e5df8a75feb88f7df968708f7d86dc7165fbf294229fcb16bae8d35df)
(br 125
(pk 7 14 0xbff57206c8faefd8b6fa1b1a969c23a9fcb0598e1632f7da29d275dce3a3902b31cdc37af7e03ed6b1a01b6c2cac36bdbf39eb81b0d5ec6d3a51e5db5e8f7dab6723cb37d71b8eca853dfc7836b7feaafa77216e5d961081a1276e3ade3217d08db9a1c950dadf971d7b)
(br 130
(pk 7 13 0x5ded087db36c919f3664beb68c92b9bf58c92b7d3ecd9365243a0de5edfea3e884ac8fbe2dbefacb65bfb7f36973e254646c3c8d99e43be3df3c879bda02bf99591b078e96ca46f36ab00fcf165f19e52eb0b951b83b9e53e7b7a698eb74e8fbf15e534ee629d0eb7e594e8ea17b)
(br 131
(pk 7 9 0x8fb7afc1bbcbdbcd5aca74786acf21c10568fc7bf7b1acdf97e5efad385794ad5ec46bd9aedf921a92a7d2f724af5c8f6de47b6af23adb15f95ca97ea7bd29c4295bfdfbeca7fda5)
(br 123
(pk 9 16 0xa78cf35ccf7bc95b55cddf8722ed7ab6679b377e5e8738f11af42dee4715ecd6c5b91d6cdfcb3cb4b91d97363cb9f5a70d55e2386ec9357968306f8f7ee4970c4d48e31f2d066e5d8a2a7166b264cd1cb1cbd64df3c28bce41609363c4dfacf0ddcbd650f7f37b789b62392546be6833cfcb370eb558dd0a861d758dc1d4798e15be8ebbee6d0e521f75d4d0ce71c10af9e7aac466e56fc9b1a88f73520c72b5b9564eb803b9eb6565ead96c875eb38a39fae1473ccfb4635b1e58afb51d6f2d47ecddfcd0533d7fa3ee7c5efd2d97c2d5ebd2395ebca8d7bdc907a4190e47375b1ae2bc77d0ebfb6c8f43af6fe6e9d2837f2db78bdbec42f621649ef05497a0ae59ebb6cd833acdcd6d0e42f74e0dd6ebd0dc1642e4d40ae09bdc916ccbd705af4199040a94f2cf2edaf58efb9b631d)
(pk 9 14 0x3d58c1cd841a1e9d28bb5ecd8adac98e3ad8c75b955ea892ac90710ebd1b4a06d923592b313e98adf2a9462559b57582b72c0781d4be79e0973dd6a743cdedf7e2116eaf02de8df2b7d5b5e836215fefc82c90572ac528d641e359637a3173058eb19cc6ede6875b5edfcdfac10e1cb29637bebc9fd8837991f6f2fd7beb0361210f7e7ac137b4fe27ac53a1d6d7acf09026e81588832d5485a3f7c4c46c2d57aa6b7cab7c055ead81a5a20a2fe9db7ad1684f8cda58d06ec4266da5b318cb6c822f4e5ba2b7b120c12b311d56f6346c29314380ebb097d6a4051765bfaed100bebcf8a4a098e9e12c6f72421315e58b5bc21796b7ed1cc7362adf5e3221159336c165babc875b1b7b06f6c835b439662eef56fd62b8093cb5eed75c5da1d9fb439813b5b3327d64a0a5b33e09f2c678cd3d4f067ad5412a7bd63624bab20d988054b7b1b371d))))))))
(br 104
(br 184
(br 122
(pk 8 13 0x36be2890f29e1427f31caca4dffc4a370dd4c771f837e6887cce940b2bff4527f03ea6d113fa928c831df5817d82a63fc7421f87b2d372e14ecb63f45026c1438970f93321a7a8642429ff1968726bf1d03453eb32c0be8beb7332d0e94bb32c39a8a1e6e0c4a6d5ce8a1df6e5566439de044a87c7443e3ff2c2cd2eefff25c7e21cb34b8b128c94f0670ae743a98e94f1c2aa72a44e2543a8827f43d3c74e1503d53cfe8741a9e954829c1cca994f2aa24d06acd841a9a61734efc3aa78b3a1d0112a3b9991d0569d0e1b17ebbd)
(br 131
(pk 9 15 0x96eb7fbc37452ca0c537a1ea8f025412dbdce7eb3a59ef22af7f616429376deab95070b67b7cb8df1eacfcb04e82f514af8374eabefda85216f2c525912f34075dee7f2cd434be4b19c96a21683b64c0bb65062b9e58dce62cdbce6835fd641af96ef093214b389d27b1ca4dc0a2c79fcddcc35295bef2c8e6495b831ccc49bfdfe5a520c17f85b3738cec13743bbccb0e14cbce55898ca9ecddfe5a281343833e1d55a276ba882765fdbecd3d4b8b0ef79392a6f0a3c9e9d56510ca19c3f90610fc2d9f64bbbd45e4e164c778924b4e4fe5f03aa792f85c1d7537b1d015e3aba5f9739bcb1cde5a506afdaecb84a6be58b35a12eaefb7ba16db1b0732925a8a523df1eb20948b6e7fe5b4b3259ef13f9692a5f1de96066545820ac6530aa884925b5fa2a7e0a9bd71)
(pk 9 18 0x5b0981d496429de44ed4defaccb077db95f2d0637d456c17d450664670a2669e9548f5516f870aa32b6c078329a4c329a0ea272a7bcb20d87c4f4b873d3c1a9bd8e8a40ba70f9133cff8bdbf6a11fb7b9058a42def4e5b0b37ff32796833d66a9c5645f144e5069a6ea76f4a0c94c1bcb11394de8797be796dbe41515b0646c2cbe5ddb0205f0503d35443960f28db05c03d9d4f4d4ae4b2035e60a07a6edea7bc5e85a8ad8074abd3d5660be4c976a38fab399278260719334cf04334f79381e1ea94ca8aadc872d2945eeabb6590ff255f711329eab0bc13d4bee76f034bf06a65e3a16cb65159a92cf7c68333518ea9ebe2d93c04255fbb034ff09a55f5306ef29c4a01eac69994506a6f7d62eed80cd0e90ab3af834e5a90321b2e56cc85e1e7a97f6f25531d36f36f538eee75f326de2fa9fd5293e5c53e8ebd4dfdaf0a0e154af2333f17e5b2e3f97a1ba6a53fcc85f5eb9bcb2daf401a366ab65f4abd01a595b0dd7d7a642f0f0a24a5f2c8a75129e0ef54cbc74c773a3f8a6d837553fc0d8e99c3c0bff0a0990d8e92a99710e53a292c4b07b1d17e5b2d0f)))
(br 131
(pk 9 16 0x77878f7855bbf78dd17fc192b4bbf1eb5401c7cad2d6a2589fd98df6f13fa8949c9be1b3ffc48af618e0770aa8a5beefc3da59fe03be52c451376b4e733b9dfb5454af5bec0a257de19251bff6cb88f3373fe9c25259b836e9db17fa9efcfdfdb3bc29ef31c19375214a5b6e71d0146df794e53bb85103fbf6b7e951429ef324ef4ae71dbee0e5406e4bffb6f6fd8f53bd6ffdedfb97350dca696bed3d7ec0a4a36d563aff370189671eb6fa8c4f3c766b981b4a4dfd4afe78eb9c18ab64a5b6f16c45739a03bb7df77e870c970aa7bc294ac977df8a4c929b377ede7f8976f4d16fffbcdbdde5b29ffd644a959de28cadb60fa89477c61477bd5456e55f6e33fe7ca58db885d94db04abeed4efdea745bf4a0a7bc3449506fbdb7dfff8effff5bec64f7fec5202143aa2c1ef13f53d992c5ede9e966418dab39dfbd554adcb864f38b69593df06e71dbd)
(br 125
(pk 7 11 0x961edae97342af6a6e0872bd73da5d54f44a43896db9c97064d38b6b8214ed60ed982834381395a7b4460db5d81f6b4fae94b6831645295304c4ed69ffc7c4a5b1f388367a87eadecf15e87ce20cdb7b9a0999b9296c7c04cd5596c7dec1592db5eb8bad2efc5b164dd7aaa36a6e4f14ad8b253a6dfa59703743b981bf573b2caa53ef40c94ed4dcb32f1d)
(br 130
(pk 8 12 0x5216c9a94a1492c18524bb796cdbc6ea7fe5c19c8aa60cc9bdf593c0fdf8ab1bb7c3f7e9627a5c12d6acb03feb7a89a56ab8ffab04bbc1cac6d2efedbd8f312bac3ba9ef04c94136c164f7fe6e5eede1bea52d38fdf8bf77a503ef62983b6cbcf83bdeed853ca67f2bb7cb80cb07fc60934aa63fc196c1c2a56752295b37f5028c34c2f0a375366146d8e58e5889472c41e144e7855392c1422a531b6a7bcb227a4ec5806d9deb63a29df0a13cf5a76b35ba7537b1d)
(br 103
(pk 0 0 0x0)
(br 120
(pk 9 14 0x57b7bbd48a60c0aca6dc18837794f6d4dfa28ef325ff7a64c18bd77a0d497ab6569517d63d4c97ff383726ffb70605efa92bea9f4ea60c06f67eb688e4374a3e9b9ea2d7b3f166cc46bd03d89ffda8522c3d59cf39229ffbde7dbe5c0a5456dc44d937a3fedb245042b99324954112bb931cfca983f593c2abbed8a7cfc94ff2553b7cb826792783c99279de06ec09e7302bb13eb77c91dff26493609937d9dfd67313ccff8a0b04989739fa8dbe5fd664898cf7b94aa425c732451971cbef39a995830dbc954b3bdc5b670e6a22553ea6e1914b6fda8dbccfad9822764fbabd445d81b6144ceee33b044d6ceffe38898cea7828e5db4aa7bcb20da74f2648988355bbc2d138cab606d107ad672f9a6782325cc7c89e4fae0c64991332401dc513b24ccba8a903226a43679dbcc91ce9726a60c9f7b1d)
(pk 8 12 0x5be5416b60983ccf4f6885a8ae6ed5294ffe31e9c4b062aa9d07fe15a577db6597a2f657c91068701789ff1eb3637cacf66fc8295db5ff1f17eb456056a3344562b07336efca41ac7b633b9c1ca8a1d068b639598929b616a7abca4ddcc6783438b39ad856a2525b77b967733dea5f5a28c72886ec973839697339712f7a9832a8cbbc1286fde0654ef73a983b60cea79d3d0eec48a2c71890671f45526eaa3d9487e9feb734394f10e51dbdde12a999ebc9830c89b2556cfeb19fbc16f64fadb56232a70fe00f2b2e6de07dcc636fd60418a5ef25c70aa7a43a44f43beb089d8f3a9b44250fb9d35cddeb33d69aef29022997db7b1d)))))))
(br 112
(pk 7 11 0x7aed8fff5d94092412c85054fb5ff1649e6ad709be59cd0e1e59cecd350ec1b6796a73992e38537639aa759b99675c064dc5e5c3d54c566e5b2ffe7962debcd11d176b8608bb5cdc24965cb26ad67ac834badb2cf58ae0adac18eaafbcb18e5d9605944acb50ee69702b438c8bbdf5ff96e36fb)
(pk 9 15 0xa48e92ad965ac87812db972caf40dd6e87947cb37eb887df62903759cb9cc5b918af2c2ccbb5bd643c0d5b7acb6c556479e2f966fd73cb0def590f4a1bce65e8e687f5ffdf656167e5959793cb01af20696f411e76b2e7343c146ccb2393b05fe43cef2e420caa7bcc596fe5b5817e5b6f02c9dc87afe1e12b9bcb2770d97b284a37dbce6f2c8e91d259b96d29642dedac74965a2ba32d2d2a1e187987adc42a3d821a4b2e59096daa1e19c34707cb37eb9a86b3cb3cb794386bf2c53e6b98843b96b939997357200ba7bd5bf5c6df74c0365c2f6547421cdbde599165629f6a3052e29b55048f332e0acca90ebda70565678b2a06851324a28afdb2ccb982a082a5ff195e8b2122f641128dd0f0af6885b5b85f9a6ed7cb37843f978ff5c4741c563c8b627077166f09fef56e9c4769dcfd63fc3753c77cb65df636796398e6c5f5bcb32d2e2cd2e5fc51cc14a2b9fad0ef2ccbffbed1d052562cbecf38a42065186cd58a5a120d39dc5932f2bee5eca0b3f7c51669c4a5b81c9f05e664956e5f0f2a0b0494340d5f352ccb9e69a4535d6e3c8adae0affcf377bec58f7f31b87753bc983ae2c53d9a29af966fdf)))))))))))

theorem close_H1 {c : ℕ → Bool} (e128 : c 128 = false) (hin : Inward c 1 false) (hc : Central c 4) (he : c 278 = false) (ha : Avoid c) : False := by
  obtain ⟨hl, hr, hn⟩ := hin
  obtain ⟨hs, hcEarlier, hRed, hThree, hFour⟩ := hc
  norm_num at hl hr hs hRed
  have hj0 := hn 0 (by decide)
  norm_num at hj0
  have ej0 := opposite hj0
  have hc0 := hcEarlier 0 (by decide)
  norm_num at hc0
  have er0 := opposite hc0
  have hc1 := hcEarlier 1 (by decide)
  norm_num at hc1
  have er1 := opposite hc1
  have hc2 := hcEarlier 2 (by decide)
  norm_num at hc2
  have er2 := opposite hc2
  have hc3 := hcEarlier 3 (by decide)
  norm_num at hc3
  have er3 := opposite hc3
  have hLast : c 134 = false := hRed
  have hOther : c 143 = false := hs.symm.trans hLast
  obtain ⟨hLeft, hRight, hCentral⟩ := hFour hLast rfl
  have e137 := hLeft.symm
  have e135 := hRight.symm
  have e136 := opposite hCentral
  cases e138 : c 138 with
  | false =>
    apply close_prescribed (l := case_4_0_1_0_0) ?_ (not_goal ha) ?_
    · simp only [prescribed, case_4_0_1_0_0, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e128, ej0, er0, er1, er2, er3, e137, e135, e136, e138, Bool.not_true, Bool.not_false, and_self]
    · exact case_4_0_1_0_0_closed
  | true =>
    apply close_prescribed (l := case_4_0_1_0_1) ?_ (not_goal ha) ?_
    · simp only [prescribed, case_4_0_1_0_1, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e128, ej0, er0, er1, er2, er3, e137, e135, e136, e138, Bool.not_true, Bool.not_false, and_self]
    · exact case_4_0_1_0_1_closed

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro c e128 hIn hCentral he ha
  exact close_H1 e128 hIn hCentral he ha
