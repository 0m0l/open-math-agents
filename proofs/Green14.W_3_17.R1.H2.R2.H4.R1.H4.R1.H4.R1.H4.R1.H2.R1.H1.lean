import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1


-- Credit: @bigdegenenergy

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

private def cellTable : Nat := 0x1000b18005b20881e000ab000e380077a0480e001ca80a0180068a007fd02bfd000b03fafe2067ee0015d000cf80011c003c4fbbed000e23eafa400358f9be47e1f13f2f8400196000be7b9ed3def61fa7ae0009d0007d3d2f440011a0006b000e68007840041600017000063c2f0400038efbbc789dd3c6ee1e476cf2bb4799d93ceec40027e00198759d5800549d474cebba50006380051400278e7b9c741cd80039400170e5b94731c93a2e41ea71e000ad000a08003d4003b200120709c1386e01c46fe000886f9bd38ade4002f2000d06e9b9376dc4001b6000b66d9b58006f400210d9b65000d9800211b06bcd8b5d000b535ad61b46acdbb55000ad80065400106000650001f80006c0043e00218689a1800014004360022a6799d33ece1a066cd1b34691998007e19865cd2b2c6999534eca1a864e00151000a3322c8400294c7b1c6498d80062c00308c5b150004f8003dc001e4c3b0d000a430ac218860cc4b0463181352c01c65fe000c9000572fabe4000fe001c9000ed80084c003e4bbaed00011800429745ccbaae45e1712f2b8400100b7adc5e96d8003796c5acbdad50006a8003996859e0014d000582cab216658cb4ac5000698002e96057e0014f000e980018c00080adab4571598006e40006a001ec559558007595454cabaa4561512baa8400180a7a9c5794d800254001b0a5a950005a292a44000de0005b000f58007a14450ca2a8451941800509404fe000b24f93d28e9e14c4ecb0a75000ba800591384de001a10003980012c0005a002044c9318000640041c97a5c4c12d266961344ae0012e4a92926a9440014c93a4c4d9258003c4001fc91a450009980021c002188fa3c4811d2428e40012e00170469192368c12445e001b5000188000f11444e000664491122a8840039e00201001038000810c42c86a15000fe212844003c883a0c4390521e8240030081a0500062202804001ae001af0009c1fa7e0fe3ee001c30001d8000a8f83de001f43d8f5800150f43cc7c9e5000c11e278400148779dc3e8ed1fe761163ac9c9d45f8e98003a400134739cd000be800288e438c729c5000af8002a4000f200057000301ba6e0de36e0007a368d91be6c0e035c709ad000d28004c0d434e00134348d18005d8d033e00173000db8000bc003dc65995000fb192644000ec6398c330c5800248c430c669850005e8001c4000b05f97d000928008a400022000062e8b91765c4004445b96d0010a16a5a400420599650001c8007f8b02bc5895d00028800024000260000a2a8a980000c000005394c2a0a51565240006c519442b0a115a500bc27c5e93c3009d1824e0ce26c6a935000668006589825e0016f0005012a4a09624e0018f000c412248400362001be2388d8002408c22c479142488980017c000d04390d0003e10a4240011c419050007010240400336001921f87d8003387c1ec3f8f4220791323c40031a001a70002e800110741ce001e7000f88008740042c378dd000120da36400418358d41c0690e23407219c3a8cc1d8658004ec001dc318c5000c30c23006417e00155000458002605c16c2e8b5000bd0b22c05e15e001690007680013c00098298a5000240a2284002442789d000dd09a2605412c2a89500071800674003202388c120450922205610e00159000bf08220400066002090010107a1e40004e0001e0e8390761c03e0de000f80d835800750340ce001aa0c8318003f4003a2001fb000ee05a164000a4158540b82905e1403009e000c20982507e124002ce001c10006e042104003500f83c0881d8003ac000da000750008f8000a40044e002240581580088400028098240501102e084000840781c0600d0320601a02c0d8150009b8005580801c0480c070050460204200c3b8043a001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

def case_4_0_3_1_1 : List (Nat × Bool) := [(128, false), (129, false), (130, true), (131, false), (134, false), (135, false), (136, false), (137, true), (138, true), (139, false), (140, false), (141, true), (142, true), (143, false), (147, false), (148, false), (149, true), (150, true), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_4_0_3_1_1_closed :
    ClosedState 279 (0x60660400000000000000000000000000000000, 0x400000000000000000000000000000001899cb00000000000000000000000000000000) :=
(br 155
(br 112
(pk 6 39 0x15e926e444e62550fae95c8eb51cb7dfe7d4ab1643c02156cd82890ac2ebbfa7e0e79ffa8f1dc5974f561658d530bee5ded50d0de23abcacefb639d5b69d23)
(br 164
(br 116
(pk 7 40 0xcf176b8f6419a9ae0dfa2e7182885f075566945b60414ab5e53e4558250e3f5b05a3cd6cd1e8d465e1bec360ad0b04cbe2c44cf27eab30753e88aac2104afc159aaedfa2652653a82d2092ade36adfe0415e4648691a7436fb3ee3c0ad6c1008f18b21fadb1ee89cd1)
(pk 9 40 0x5d3fad586dfb3c2a0e8504ace3063c6331dc2ec349b0989dfe8d5e4d51925ab8cc5d8c1b7d161a1fc26037a0341d020bd51eb517e2e7c6d525f0559fdee3f0a5ea6b47aceebf3add9230d6eae7d23db008bb241ba348c5d755c02cd394ca435bf4f9742884d10589cfacb17483379d638b202506df00d6e0adbce8938d364acc95db7d7963a25cb6fc6629a8f21a2ed08844e1cbeedb482de34f91c37f5448541d10898532c26757b92c8d01a90495490ab155f14d5bc8ab239535aada144b1cca9bcaad5020dd02e659edead520caeb39b84d208845359e4356f7bce9aa871767b7b95caa1f43ca6f329188e8a6ade59029fad8ae9265994726b678e5b78a6b4263344423f66a3c17ae94c4bbde1966b47ace3725c9679753a65b5d6a46472a8561915627109a2c7165bf3d807ec1b9a99412e5b0d6f61a3bbec6c2d8cc06d99a20ad725956dd677b854123f6f8e7041a8de4b7ce5639944bbdc590aade472a8fc16f7a74fa1b0f))
(pk 8 52 0x83493aae96db6c17e801adcdad506f1c8d4160f59dfef696a4c7a6b6bb0cfe09371091c177746756795ce3b70d89cc645125f75f9d15ea34e6cf05354b41239198b2c16285c6aff5f2f3fd7948420b59a0de65f5c6f8cafd2ee471762c80776330a58685d338f19d14680caa135a96b06eb098d9a41914d6578597b9a24192a5ad5824ca89099ac3e1b18360a7d86b662b2acd8844e2bdfc20d6c4efad73f7db7e04257b5dfc125507f4dab65bd4965723)))
(br 115
(pk 9 54 0xc9fcc5fe096f8556f31b9d1a65f4caa0c4dcfc86a86455a4c2eb7bde1523b96bd468acab75ed4ab17ed986e3f5e99602c17ab3c14e64b2b8594a4613b0f1692dc32448c9fc379db3aacc079056639742269056f00d55cb47b4918771ba3da455be4bec70c9d66dc48a23f5bbea750de60f20372c4536a19c8a2c0341598ee4185540d05482744954691a4b155f19c64558a6aded2476ab8954ca0416390721ad088395342fb78c40d57cc69375bddcb685aa27131fb06e8b7ba70348320e95674520b149647712abad6f236911d1390d7ba7cca3f2ca5310915ef0481c3f6cdd60dd9bdd3e8bf6fb09f8e494aaabb4bbb975e54161adb32cea469d277b41f91236d828ad7af37c8eec350d3ed7399a241b0d176ff7bdbe876fdce2161e2b390e7d3ab7c8e0acc535feabb50d8ee702090d7e88e4ca5208cb187bbb6e5dd24504fe83f9bb8f4c553f697ead0dc1353)
(br 192
(pk 0 0 0x0)
(br 193
(pk 0 0 0x0)
(br 204
(pk 0 0 0x0)
(br 179
(pk 3 6 0x32dfac154c4eba2f)
(br 167
(br 120
(pk 0 0 0x0)
(br 57
(pk 0 0 0x0)
(br 68
(pk 0 0 0x0)
(br 56
(pk 0 0 0x0)
(br 95
(pk 3 6 0xbd7592b54290749)
(pk 9 56 0x92bcb6c56269950edf79a748c6ec6e038b21fb7d5fe71154cd83760c0829265eb43aaecafc29fd684d17062700a5151d564722f3486c127f457665f22ac292794ab05666bf12e6572dce945a157d0ee0c4e62396faf4b4e62179a35f27ca3c068d7c6795aecb5cee5bdd7a09e23f15a6c968398a19ba4a2113a35bf7c91d6a2f54c60cc48a2b39af4b47e1971fc5e601d070fd7a46f6adda01ad08287901e5576a3a8aec16d3c495da5dc296bb7b95f9145f78a20ee68433a403490ce781adf452105e6e2d316837801a17cca871ba3c8bd0de65f139f5bf59c3eb960f4f9a22118a43c4c97d101e4cac75aece6475b9c57a8f63a6572fa7c568433a1e41d5a93c9f95f8568d474838bc6e238dee86e9d1e8ad75f6948ff689d682a09bc85eba077f9744753a65be48ed501c0794f8849497c6a277b5cb83a2b1baddd7f429fa658215b8dc56f68d7f48e7eb4804fa0f159fa677c68d482f50838b8bc0ea992d3f9e9b0882c922bd873be648badccb4806a0def6a514ab109cda17060acc9e590cea980d15d8a689a6505b6deee59fc83cade6889dbe9f5e57a1f665a69a2454a69044b83a9f394caa1a35676d89dd67f2381da5535bc53416142979805bf564722c8ac2307b2c595657a016fa7dd63f7bb6dcbe27d7aa1cb53a1b57))))))
(pk 7 47 0x1ce8f5a8cc96df6fcf67f861f67bd5a400feb5dacc96132bb04cbc363955677a8e46657376b5136fa4c961b67a55b5d1edb12e94d36651dc3e838528ce9f03a4bac5dbfd338844d058553ac522824fa2c98aa62f))))))))

def case_4_0_3_2_0 : List (Nat × Bool) := [(128, false), (129, true), (130, false), (131, false), (134, false), (135, true), (136, true), (137, false), (138, false), (139, true), (140, true), (141, false), (142, false), (143, false), (147, false), (148, true), (149, false), (150, true), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_4_0_3_2_0_closed :
    ClosedState 279 (0x50198200000000000000000000000000000000, 0x4000000000000000000000000000000028e64d00000000000000000000000000000000) :=
(br 102
(br 169
(pk 8 19 0xd2fb85af00daf2381739b98fa70b34ae130cce5192240a313456e716b7dce73bde9e2b231c452f6bec565a7181d78f846c0b7d4f394b59be85db7871e0f4d8097d1f4a7b8b1f9df2af23dd78cb7e73959fd6c2356bad860eb35be896ce6ce7408f5b37589ec330c3a80dd79fff47b7fdcecd07ac77d358c99f790b8331b92e3d6191b968a328f66c0f6acfafce2a7beb1f9c0c1e253df89a3d0d8c9ad864a68161bfc2fa46f86d88e502cd9b0ffb68f7983c36a7b0f38741bc6fb79c36933512d3c494ae481e1b1acc41e330ae63fdd78626f4fe77fa6cb47f0786df60d83cb5f79a26bfd366f8d57379569e133fb766b4d89ec70c12bee9e306c5cedf57c72cd0db8f2336576cd15a5153e535e5ed3127c9c1)
(br 163
(pk 9 20 0x699f40828d3af00dce832a98c1229a6b406d0c561755edf03899f395848c15280774b170a86b76bc56e704d856e2b4669083b766f10ba9e473f1e6d8c2b713c8db6cd457385812335856b0de1544f15bade4601d9fcd6169cd8b70bb35373effd7fe8fd2be9513c2fc391aaa0cb9ae7d2b77e9a9aaf895f63b4e80fff6c01b55b5cb6b305be347a9ee734b5426697f1378a1331906550bedbcd13c3ff5f9a9a05adcfffe17f9f66df2ab6126cc6e72536954261ce16034acc9b8f217ff462beff876aade19749149f1eb66654dc4b9c4a67a6569c209b3d181819a281b9cd27fe6bf5cfb30e9a5fe4ae2c22795d1d0d2642ed982d9a397f53c564486748e5fae5cfeb705059af8d4c9f190bb483c8a9b08b3e7d0b92bfcff9a3fa6f082bc27955b9ffaff9eec9)
(br 159
(pk 9 22 0xcdfe2fc4d050480eb7e2a334f98e1705e22ab6ffdf646c435596a7f0f7c1237cd37e68b0d0e418cdaf026db5c158e37237ff386ae72580d754f6691b7c1f637fbdeef6969bf9a092314f6ffbf9da46878871bdd9a6d23819f054a9b058183e720c2e62662b87f7618ab5bb035cbf337e1718d88977387ccceb40682dcb73eef7ce24f231893eff75e6a066ff4360f03af9af5c582506133e8bf9f0ccea1b419b4d6c30b84d1edb17ed23a82f8e8fba9b9f7ddb8833185cb4711b4ab59cb77da53663955b3798bf16ffb6f0d886393cda1731cf82bcc603f3079982b493783f0c6385c292503198b2106af319f7cc1f3fbe093768f2a3a6915d8bfe62d342e660b379a4a6b74fb55fa0f15e036ca3c69f41b5d0e956a9889a7db4b5c362fa510d76f09a36d74a3f182cde0e3317983c5f829e6171b9f54741e136bd9dff9a058178e0f0b21fb06ff3873cac662ffeff3b7f821af1c7aa9ae9fa7e9e98b040741e094de2682ac36c478c7abafa87e75b)
(pk 9 23 0x311e6176b955fe483cb68fba35cdc22623349259281986df8cc3e5a221417846cfe366871b7cb77ebdc8c14fd5b5ad74e892122ceb692cd27180c96576b91f2d1adfff0b3f2c86938d1ae069cb12eba5a745e64e346fc7c41ee339a83c8d360ac70580f0e82b1c1602f96d08af436536a9fcb60f760c66a18f5a1059ba3f07e30f93ed7050164afb3ecd16ba1ad0abc0f4ff2c31c6cb54341aaccfed71eb426f8272caf1bad87c9f238f86f0163c369b0252dc265374da1c3acf20ab60bf746d3c266d87dbe315b6c2877f920af753c1979a1dc54f0e8ad6cd73cc17741462393e86dcb1bb8b5f3408eabda1db6b8296c360cad9bfc606cfe634182b5d0e5bdfc127f393780c9f12819bf2b20dfe3e80c944d1586d856b5cd612e4ad71343ec372c4a20bcd61923e3439295f76d74f8ac671e6bd21a7e30189e870db0874fe16f25f144365b9a0dcdfcfc5ee2cef35a46c36fcdfa350f240605f255c64888eda7365581))))
(br 104
(br 163
(pk 8 16 0x1243c1f70a04ef25223b49d2f6bf40182c8844e73153e3335b9c1749ebf52bf89e1ed790327e3c760cefc079ee067cd68a0bd2a3d670d88f9f257b7ff39ce2227ebf88223ad1df483c202a3f3b9d12d957dc4f45e75b14f69305c222944f0d82c20f49acfe9f0be1741c2210726d6f7be5af2305778ef39dfe12e2174f98ae71b67a27cfb886daadaa448ef0ba3b5759818d913cfe8efa234af57c7380f6d9e837c829eb891a5934f)
(br 159
(pk 8 18 0xf5cbace0f5d3048cefd70f98641eecbc360b19a7c3ed73bcb662b387a2a6be3358f8d1bd671e289f5af67197ff043fcfa44576064735a5172e1b107677cadd7a4f16d7a9f0b9061f01dc50d9821f22a0cb60aff16f45e121482f6da86940cb29d0c1677a58f5ae0af7b6f04b7e7ce59cc52dde8522f4ebe5aa17f748a4fa789f619869f055a3ac0c816994def1e9788a513c3e346f5035cb13cf2e552ff56e2b01586c4b3f3bda071f98242ef913c265a96b7c14e96ce713e172db13f79dd61181336383eb1c36085fce6fd26e781ddc7f1)
(br 155
(pk 7 13 0x5f0dad77e079ee7c110dbea7d1a2b5ad7358839bb19c7b5cd68dd2195fd7b0ff6f691ab0969cd2f3f115e0693dd90633628cb9c00df70d1e4632e792fd08a5a062b49a0e3de618192fcc6b4690de23458a1ff0f3b42467a73fea52f)
(br 153
(pk 8 18 0x9329e3a511a1ec9314a1f0784a7ac70f8cf0dfc562d08f1745344297bd1a4b2dc2f8cafdcb8094a0f22be3e7e200786c74a5b0584ff9dd17b1e487c79abe17925a0a8f0f92b171376f78ec1d6b9141466a182381d7c1623939263ad869399148fbb21a2fd240c163f0927241416572d0f87a83a340dae5b0e6b64b2b9ac3ed77b093ebf63c94de2ed7af71cb2a6b55a81a3362b56a9ef8e4683be86a2d7b96cf69f3d1270ca60a629cc8f5d2f3d3d6ecd)
(br 162
(br 173
(br 218
(pk 7 13 0x12d5eb5a28f2d23355dc99fd1a72c665b478d5251a1d7d11d8e5a1f79b5cef7b0f3e27104914f5af261a9896a53083d99d5a16bb57645aef50c3a9420e5bc5e665a1a8db5c1b0a967f69c1)
(br 229
(pk 7 15 0x161b6b9efd66ddb1c1696194a76828c0db5d1b975b4938c7a35f42e7789dbd23b88b677e54961e1ff2633926c9ca460b1e96a0e066c9ec14ef1a8c5344eff304906b53559deb4f43bd8f8a9339eba5)
(pk 9 17 0x7fa0cd4d7159f2a0f0b9ec2bdb30bebdf371308bf59c13955a344afba7dbfd246896c12d2b3bfdf4ef04f4b7d86f04941ec46b048fa4b0b9ee74e67d47b44833bcc0d5aa75ae16b45fe94367b23a25610d988c5f5fe9dd217bef1eb5c364b57bfcfe083b5df4ef25bd25f3f91d6c8364beba6b31d2079f70b4e6126247995344e61b17b5d6f09b2b53bc9e17ace17711576d7ca85c457f7125fd52b8d517ed70ba3b8dd50c2f5a4f9a20a20e4f0b86620e925b7d3fdf7828de59431ab042e5a4636c64cd218b996a868d6a8c45ec22fde6b3e909738cc0d685823d6b8ecb646b7f9a351eb3b971fde68f2d72ee6d2af2ed5340970f200d578e6cab648e87a57b096cc77b47e9078c43e90762c510be93d8bf079a5a16b89e21d93f8122fc271ad2c18274d7ff9c984bf33fa7ce602b04667781a3c24f3799a2e64bed0b1568f5a84b290b82520e3df3049065fa3d5ee5c04b16c9fde7a41e5d8c2b5aa09691fcb7045a65f254e6d0ff8688a4e64be17d956c93e1b050bfe2c335830484aea2fc833bcf7cee3286d27f018283c676a0a4e60f72ecab646ab1178bf3ab08ec7a17c2fa6aee6f86f)))
(pk 7 14 0x457795c8385c3675906333cc26beba628f6791e499e451245cef67ca6f71ea50b71dbf6941c0cd604a5b7bc361f7d68e111d9e0f5d3598907244acf3587cb5de41e4c628f0d6fb62f8d1f24df92cf66b13dde3dc1))
(pk 7 20 0x3f483311ef2be620782f707a75fd6a0192c7f7bcc707886ca580c725b7b06718d9c507078e5ae2bc4761bc5e395d23a4d9a59f88d9fc0cd95d4fa2b1ea5349a0e0666a4cc47f79e3edaf7048deeb5e7))))))
(br 116
(pk 9 18 0x6c8d9eb05855cb6781b05f2d806cfa587289ac2e5b652e3cc268eda3d29bdf4eb76287f7d4f858cc8a717fbed12f3179fc36d6e9c9616d7816c821490e350d02625f362791a628e2c885e6469954779ff89e2398e385dae9fdf2544697b55aef927b18afc687189ed0b7f8a5bda1fed8631f53e33e2cd4831ad76dc7ebf0cc31192d414946b6f9c1d678fed9235b64fb6e4d41e723538db3db5d3e53f3c0af46ecef20d2cb63bbdeeb4f9537bdbedb7b8ca447153778eb6ffc2ba31a8bf317b9f2a5bac138e07a8e2ab796c60c5db4275b1cae46931f3bb7dd052db6c67e0dfdde19ded74be3af4a055670586357edaf5c79dbf1db5c06caee2fb9f1cf3b5e6d1e03de77d05557b79bee2365b3ed70570417551d062eb556e2a08d8555733c34b6fc9405fe6abe5563251a86cfd20bdfb7af69f041d90720d9e2ea591b4ed93fb66879f0b1924a7c9f6fd2ac238ace479a2fcd8b731af4b45d6329c439a0bad7ebf4bbba82084f9bf1e7dee0ea337f824fdc4cd27a5e1ebcc43e097c5155912c47a71765783a935af70bf7bd0ef714e92f7999b1ec6bbcd414be227a6f5f02d3)
(br 126
(br 115
(pk 6 15 0x18e237d075ae3227ae8cf081e0f79e7ec282368ce156bb96fa41a332ae25e8286c8e1211fec173c87d3f9cc48a7b7c78e048d6c4bc162fc7a333f83cc2b517b5eb72da983a75c3)
(pk 9 20 0x8308c3fe527f49a3383a0b11b4e1f6746f18851dc72a1f43788c147a9d631958d7c60d8285cbbd3d3c3f9d8608b0f4ec7739bf29cc24f8bf04812b58bce1eb5cec513501af9541075bf110581be729d6a8df42fa29f173e91e1d3ea669dc49f7da86d991c8af95411f83ac513f0c2d4180f0be2d989e53b4a4da69b811361215f113df188dc575eec35f62b06c1d9f69a9e0af7fa34f62683afb7d3be9fce38b9f4e46613a86a651dbdd8a94ce67291f388d3ea6389ad8e9bc37d8933fd9ad9b495e9daf13c39999b2ab4e075c660ccc5ce2682b4e8d158ee2ddee7f885ad791c7da56aff5d0831691ea63eff5d69c27db6dee9f2b83e9f07d6bfdb657057b1640514a63b6b8fbdcc79f7de7a79fe6294c7a177c61c56e9c6631c442e33c25762b89153ed76cc169f530fba47ee2d707dafa78103e093f5d1ea9e4fb5c2ec71fec488718166fe3afc38f1a67b29e698d9e52a83a041e9c6d3694dee1f6389ed317b8a9fd60b0e7a7be828657f382e9efa6985d1b89d80201a1d33538bf883e31fed3e3b23e7a7a063d07))
(br 114
(br 107
(pk 8 16 0x12a295ac162331e83b849886695607841759d6e0b9a23ea7aebfc0be3982c70fb8e174fb5512d1053ab1e20b9fe46bb9aa189bafaf0165a68ac19daf9a4500c11eb398551a4a7f19df1f89c49f0af5f343fa7057c71ed647163a73158f48da72bb4525f47e5f02114afc7a68b4e0a0d837d048febd756852c54fb5c2dcd04b1c8a3f5b9ae1719ebc0195d6a8d7d0a48a923311a772bb5f3ed781e23dc8f8698be85c2919e122b153ed76bc169f53)
(pk 9 24 0xd38bc8a241d591de04dad929c6ba823b98be87b333158ed718f3bee120e9e2b0419782b09fb640b4f39d03ae6294eb1cbc21596972cef8ed7816c89a9307d811fadc145f295f1dae26ebc6645ce0a03eadc73bb6df6a185c142923e1003c75ad293188cdbf3982414becef84bdaed7a4c290ba1bd6731907f62ed0e652bbdc76d76d829f6f76d81f3d3c563ec10119eb2b1b1f5e538d2832d234982915ae0963b5e2d3e9ed8e1f4ee331f6bf3d3c7396abe891faeebd8e0b8240ac584c4ecde7d3d90d608fd6a1789044f6576e73ec9cee2cca29db2e74f27b089eedc224a3f5b9d8c7224a2b794938d6e8d34b9de52b727184cf6cb02770576ecd69d4f0659aa7d90bc67c697db5c2f7d9cd0fce4f828c5ce0a2a4f82a34e53e9b674c7613950ff606c1a7c9))
(br 76
(pk 0 0 0x0)
(br 106
(pk 9 20 0x9d1e9d537858419fc2dee1f4fe76b33105febde527f328f4d70dadcb6a60ee18a769d0ed715b64da055d63bfc5e316386f9d143e8735b64c44f9ae4d8effe705829849d79b66c7afd4c22b9c4f6ca0dd6870504750d05d5f692fd4136b1a9c0e9eb701b13dad591f9943e2b2f05059aeb3a6f72ed20d87c565e35b5c774fa9bff0e492c441d5ce227ea78af5ed969d84fe083e590617439182a9cc55f9d498d425c3ec0de0a6d7c87d3c362b61c92d7786a737fa04d6a0aeb9c01b5c96c81de348a4cf63da4dcef782856c377a4e3b848d3e3194121ad097ace53a35b229d25bc663a0f2296994b644bbdf1a29db5fca985ce62f3bc17693bf0b65af15ef716a531d9ef8b3648c76f74379e9e7a940db12d0b8d8f2caf778f41b063cb4a63d2718bf419fcaf03cae9d1685abced70d6224b15ca6f7841d7d2586df92cd62b0dbbcc41e13fe67304d3cfe6309883098bd748ad731cd03197f9a9331e586aaf25fc7ce4f3688300a507ce3fcd0b53cafc60d5f112dda41b3f59d4f1673191d2ee6a9e13e79f178cd753589edd8093d6bbccd679e39facea792989e5effc302426b3a9eff12a0aa7b9fcc359793ddfafc1)
(br 109
(pk 7 15 0x18625c96462d4ea49259df8a1d3fdcf9d82234f668fdbe73a9e6b3bc3f73a9ecdf707ebae281c30fc3cfbbb79a9e3963be5134314d4fc4bbdf9dde969f01778af2b5dbfd26229f3f53c568f5ed9)
(br 81
(pk 8 19 0x634768be85c4b8fcf6225ad96296cbc221fd1db325ee7b05235396b151a2eca7697bf39de7b2db0c443eb458ad245738c34762b4c92d978b4146614b48d13aad4b79ea74f05052d8da5ee7e2d6bded34a346181bfbdcb605825eb380625dee7b9b5fc8c96a7186517f2fc5e652323a537b4293bcead78b582c348a7b4a7cf4f0903f6f9570d775ea7b65ce1025ed98973b0975be2becd7f696f97b670ce7779cc0c6f1a39b5b24354134d1f9896220340b3dee0bb9d18fe1aa248db39a730b58273a794fce3f40cf85663368e68133cbc0c538bdce8e4861b260373a5353b04b456ef419bec30500e83ccbeba7b3e9dedde84b4bb30ef819b2d7c6f1)
(pk 8 18 0x475d112e152d2ecd7ef83ccf057c6e71afdf46705c36c8d445aa17d780d9ac2d9499682b9ca777a583ce37b1df1fa0412905b2a08b38bc6cfd0a7def5bcb4bb0657ce37b13fef819b27f8d08ed0b1cadef06aa0878bc060cdbe060b869661b55ef1da05ce931b871d7b80eb5b3cca2b66b65c5817c37b58ad74b5b2cfc33d95cd7bbc19ebc6febd7456a7b670dce9661b9c1e8ef32d6904b1c77a0ce6b5738b67b1149a9d3d0232026c6f5c97ba4cf63b73a9f0807c9ad1dec36febdb2c17382b61a3c6353e9958241caecf2d2ecd7ef8180acc96d2c2a7b670c65ce3da06811aa1d9f24e76bddf1bc65323))))))))))

def case_4_0_3_2_1 : List (Nat × Bool) := [(128, false), (129, true), (130, false), (131, false), (134, false), (135, false), (136, false), (137, true), (138, true), (139, false), (140, false), (141, true), (142, true), (143, false), (147, false), (148, true), (149, false), (150, true), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_4_0_3_2_1_closed :
    ClosedState 279 (0x50660200000000000000000000000000000000, 0x400000000000000000000000000000002899cd00000000000000000000000000000000) :=
(br 104
(br 151
(pk 9 18 0xcf1c98d7747928c9744b195751cb0d4b3c1925e2b97342463bcceb65b6e678f4b3a5bac1494640ab38f5856dfc368fdf638264ac20d5ee8df123b0b875259cbcf09f9190c121ef671a8ecb6fb892d2bb8ec17f72d2270d1690c2456df2d42e5a5cb7c2f20f831ae571ed777b972df1598e895b323725fb0906f68bd673085fdcb457111d9585a3bdc85c879efe2cb2a1797a2fcc7caa74556a7f37d8ae0d745e7a0be782cea2eff5a9065ad76163af4b65cae80ad76388a6775d4822669f63d7730ae4b762cc9fe9c3216f15258f748316b545edfcd67820f3c8a3d6696732191e95c2bf552a8f13783095d6f86df2e64cf5cdb832689147ac779ab8675daa8f0d1576abcc6a5cb55906b57da5aef845717b342d6a97e22afb2a120ce556a1aaebb56696ceb4ecab3cbf35aaee242e59ac2651bd24b5dfb73f9b)
(br 119
(br 175
(pk 8 15 0x126147e2ec134f5ea3f057bb091ad9ea30ed8fd5df97c06f700ab1ee797d7c80c1ee5231aab9d646d8b1e65719b76f8b4faf69d68df9cab4f4112faf28d6a81fbe6df55bef33e96ad87e4753a3f6548da76ff2ef343cab9ecdaf401f5f571e3498b5379fcd7f2b53d08ef33ffcad4729d185a68c59bf0520f2b54a7f4108f72d1a9bc17e56a30359557def4ebd493e75a9c9f8f9b73fa6f6d92f82ad6a07154586dadc16a43b7a8c9c94d03f152bcca477f2053326d507cdb79a6cfad76d39ab7e0bc9e9963a6edc0772836edc57e5aecaf16b4d1cf9a2d5c5babbdc572d4deebc711a65a7e720d6f77)
(pk 9 21 0x399d678f42191b0d548f5363eb777e8855c996e5066c475de1556aed5cf07fab6aa95eb7731054727acea1bda75b8656adf79ade6ccf2348d5da01a4320cc56ad8660e735578969c8c3f239b334f935c4bafd33a6f3dcae1979b9c6df885aedde8d3fddd69fcd52b92fb34574daf24becd2bd6ad381c8e7f79a34499dedf934f37c8e5aa1e91f2e09b4ef94d855abb6c86a9c25e1f37908f8ab387e332bc0759d36d391d793fab9f27160ab23be714391acf6b54695e673bf5403b4e2f9370b2a325e358cfe0caee720ab50d86b4d5ea2bb75379c76b71fc99fcb381567f069350d67e5c3950da761a999c3d19f848ad605fd3bcc7ed51c91c3f69e756fce7f77abad5d612695f3615a8596556ba75b9856a8d9b03969c8a159a6d6ed635a4dbb46b4e1cb4e671e56a7fbf06b0a777109e0698bde7f4db4eb52f5b8a94695f97c9b69de645e2c7b8f4bf2ba6c5eb5df96f263de756ef7b0c128d779f855a8b))
(pk 9 26 0x2698aac9ef5cd14deb519a3d9e6edaacd123198fb4592a34f646573fabe5773f95c8d69ddf0de7980e132369c5f2681d7e64c4d4af701b8319ac5eb97886f04addfc4309abefbdc80b9351d0f8a683aeb050070de1ed5c7395050ae0380cf6eb07b73951144fa7f57723d36aef952523bf341026cceae1f07414aee8f1b6477973ea349b6ee97e5a715d1a0a932572fe577657712a3456aef261f8067d5e9fdb9aee0ae5f1f5b96ee032392eb574bba76106f67d312a57a7d618e7679d427aad3eedbf02743b8a3aaea62f64e3b128938ecffb9191aaf6bce6c3af54267e62bd2301c8901c7fa72720cfe7b8520adb7f54af459238f497d84977d12f357df26227dcda8355a4a3e113309894b92d7ad5449c8136a95f1d2892c172a7e46df1f21355f6a992d73906c7b7224d519b73f69de6df9b0c73213471ee2613a27a14ab2dc77c641bccfc96a18089fce99437b156bc8e52eedb275ea3ca4fa66a4a1050f27af320dfe0b6fbb9fc2a77d7b6e4be45798aefe62d3ee4320cfd8acca45918b1f9cac70fd2f84eaf8fe9716f12e761134647e575f44271f850fcdf4befb75c781eead9ac6acd)))
(br 118
(br 122
(pk 7 16 0x4985f9af8625957b57a654af7dec896621ff58e44d198bab52234e1f3e13c1d249d6e5c8ec2baaedd5aacd13f69d7931f589f0f758b276392e5166b03569d5c7bb20887bacec3bc1c593584f72e7)
(pk 9 24 0x2a4e1931617fb8b4ed3691663d526df9eeeb9dd6f8d5915c148ed667b6fdd68b7135b4e2cd72d71eb753e026b50af569c2dbe39614f8cc9c2f0f6579d7add5e80a6b611de7433ea8b7cb7d722b0c9ea163ab095ceb5ca7c568b7169ce593b4ce5a749456df2ccd4051097292176bb4eee6fe104bfc1e7f6765c8aeea2dce1e6c346aceeddddddbf6ee2d393e211d8153a923d11e590378c58ec22b97258edef0af5d0b0d158b7b7eb7628af24b42b0d1ea6715a3dd7f870759283a172e274e2cb893ec2d3815572395496c35f28f25114fad70727739850e57504146842b0ac5a339deb51ddbf7ca3c76b9258f45d2d0ab162df74ec4e1555e7d1e99da68b3f0f2bc3f7d884066cda5ed109a862c1213f87b06d668717e332d27d26fb3d0f0b40ba7684b6fb1ce0eafa977b56aeb028473ead5558898b15c67cb6eb69938cb9c5e3b0615f5ab53f9d018355bd6aefa8b7ac76b9313e8ee4b15bed3ed70477d9f67dd607ae56b4d163096616679e0e3d0f2d85b2b7db4e1572c6a0aee85c5f8cd84b393b9d9))
(br 122
(pk 9 24 0x4b691162f25e788eb8b18e36093184da7d72de1c9782db94a2c81140e36721d524fda41f3ea532550e0f88eec1ed236ae116bd0bb2ad3a31f8ffd696e8575d3b1987d2483758b2b97d8721f5b8162f394433113b724402c5e171b23b640edcadee9fc89896b0a7cec6acf2e44b69d8688eb8b199acbbf69f920595c09db9c262963d2e52991dbf43b4f9e7f1d9b91264b078d6e8bc5f9f914b838131f87dd6cac7822b7dda82eb3b06b6e1720d3a1fc7b09ca1569c7736230a96bd64ecf4fb5c1feb8af8cf5965b302cdbb3f76f783fc3ae6889ab3a5989a15a8eed57c98ae896d3ade17d1e038d9da2da62cefe0d097647557584bec0bf24d4af09eca3c94eb08e4985b2ca8fc1eacebbac262e2d7acc5f63d33d2a7c88f78b4123f1b6c87c1f9e4f277a7669e622129721f393aa7cfc8c024ce123798b2f8c423e5f1b421e7e7f309a6225c9af115911758fd8e09078b8edc1b2ab3e9d6e430b4cc3e19cf066364a2cbaece5a910bf2c5ae8b385b2761792deb679a95e2eb1b66d75a96b0fd8eede6cb3)
(br 114
(pk 8 17 0x72df17dbc8b3e98396b09d5ce3917b0c8b1b5b80b1716621b8b9c8b1788b193926c2cb5d5945b8dbce82ed1649e13b7389a5c888fc0d8d1516456b747710d82e624ea173bcbdce05497070733a7d75b4c9cd724cacae8b287b769a2dbe7e1e05b1dee4f2e173ef84ee72180cf896669862dce271b2511090773621824f2b729d6cedd1834c9cb917916138d345fc844765cb9c2e2f60f5f0bcd37396ccda807eb9d85c8cb9196196c5ba2c65f61b710b9066309b4f082b1f3a8fcb90786c2e0b9f2c6df07c446c9d13c1c0a5e519ce50781ec1df67244e584c8c1f6e079d460e7e750b668b98a756577da615a3391586972fb4906c3c1f30df90184e82461782a1c4d0196c27bb3bba07)
(br 74
(pk 0 0 0x0)
(br 106
(pk 8 16 0xec22d725b77888c6223b6541213b77777f8ed95716f8795f6e13088ed8395e1aae9292daec345b7c942a221b7bb5c47465249604259a53438380cd77d3a45ee5fcdf045bbcbcedae92e70319a83dde3b2f2dae40ed725e1cbe5ce0931906b6fb110b8357b8ec2efb0d83cbcfb83b5ed4fb439184c4e9e8291ad8d43a95cd45eca83c3a81a972beee3b5c86c09ceb1560a92064734bdbb7c3c360b95c44b70d8e5c18bd8dbe116f92fa255f4ee841e4b015626b70bc659a450bb1864263d66d2edfddcd707ba07)
(pk 8 17 0x37d3aff4bb92d745e5ca25ce45936752d5657414722f0642c67b0d0b2720cb45f8385ee2ad2d9f860bf6fc4bb7f775645eb93f37c176768ce269720ac3b78c1c762cdbbb9c6aaf9183ebb7282519d2cc55a75f2ac9aecd3b7722c24433072bad585748b6eec31dfca75cb1a1342e6577c76acb73bc63b9bb85e7776fb05c45d6fb73b776fe78f42aae2b3ca8245749b78cfc4740670b36be547b86a74612e4599dace22e76ee43a099a92eb1163b776fdce2684990e821de957def19678b311fbb781de1113eb98f96788e0e4e139ca095ddcb9cb90c20e1fb2ba2cc37d8763f191ea74b9bad7dde351d121e1f45a8b5eb73859a27738e444d3ae8bc2fcb6551cabda1738c731cea4b495550346bb9df7f3085996c1447692c34bf877d1262277fb35ce2197245a3a3)))))))

def case_4_0_3_3_1 : List (Nat × Bool) := [(128, false), (129, true), (130, true), (131, false), (134, false), (135, false), (136, false), (137, true), (138, true), (139, false), (140, false), (141, true), (142, true), (143, false), (147, false), (148, false), (149, false), (150, true), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_4_0_3_3_1_closed :
    ClosedState 279 (0x40660600000000000000000000000000000000, 0x400000000000000000000000000000003899c900000000000000000000000000000000) :=
(br 112
(pk 9 72 0x725a7edf65442221fab6433b2b350c36c510558ce362906dca6c9e4af437a55be551d4bb92af6acebc8c1855f19d5bf4670bed9a757a636ee13cb7cd269a2c8f49a46df1c9f54b8bf4673a9687eac1568aec29629ac832bdb331a39553efb6d9beaebae5dfe4563b4e45b356a04d6fb4a38bd21a32f1b4e9d2c192b359c61b4db6c4b93cbac53756570ac36b805bcac7459d2218bcec1390d36d3ad8d63d07bfcb4e88e4448b23b562cbe315cfd3af68bd677db773ba3d41716f56790218d55e9697649a0a5dc139e94442306ff63a8f601a17d5b4e2cb1d36ba576b3669fa8690824abdac35b96daf2e5d0def54670beacad4774ebed866a130aa6bd2db14d39be37b5a6960d299c0d43caceeb4bbb8b00de9054147b5c2e72b3c89779a2456e7139169f21a9d098fdfc19f3bab6ed414983d867292daecae5bddc1213166b5613f98c571d9ab0b35791d2adce2f13a6f5a96cb292945fe8922d9af905618aec37fbe4429561e61a5a82153f6cdaefb37)
(br 156
(pk 8 38 0xbd267e396d80b759f86fad3a2b5eb882c8a2ac9cccac76840b39ab2d501d169b099544ed3668e58d8acecc71e7b2b8e5a3cc56e4192ad2470bb7e392a8c9ca274e83da784d60223932f91dc3fab3e95da7639f966116076792d1a2cfddb9798548c6e75611eacc6d3966131fc903f69da68b01c4e7b35914c6137169116691e187da2da767be42a3969eb809a071b439d828f1b3c89717e17cd6730184de64563954647a156fc441e575b89c6a9d61bbdce1fb9d36e2876e57ab38b29d5b)
(br 178
(pk 0 0 0x0)
(br 160
(pk 7 56 0x7d096750339afdbe4a8e43e9d038ec83019682b0d69db946bcdf2d56856c3d87d5f6a8650d1fbacea419f3675b7f96828c1b1c46dc1e6e356ad2088e81044ba535bd957bc8ab43b4b89559a65ba2b0a48b17a7c16d705d3b61f2c4d05139f5b62fd9ad71798c642a3d0be130487dee9d1a95b4cd6df86cef)
(pk 9 61 0xec0f6106d71b8a1d6ef6955b317e459d89da69d3588b351dda7678270a1ab3ae91ddef5c603ba76d9c973b0c3197eb81d1a4b2d005f2a577fb1db72cd6a3be9c57c960323565475c191dd7ecd3ab42622cdb93b21a3dba14b6615190789c0503b42434e54f8ee9b04b6c8bab46864073f09d0ac3537ab4ab638c19ac8a09759f5b38f73b0cb457c156e765777b5c15c5edd676cc26745aad7904a75ee956210cdab59b427d7065bdd469de4bec30a9f4654747743782b345660a2a19d15db00d69c26d6654d2288ce33cac35cb0ab155f4e9420bad6a030bb1d1efd16105bc60a0b84d6a4e4a91dd22ac082cf0481cba573902e137b91a55885c1b665996f74e89dec305592f85476ff625a5ba7465fee0c26ba150c81d1e472d5ee1080d3f6fa751eb7baf68252adb37f84cb44e77b6d87361496e23ba272d55db42ff2ee10a51acf3faf4c79dae11b7edd36ba096fd6a306c20806f353506f35fa42089c8a2d34e882ad86d759db3468548ab25f7bee56cdc166b54d8ec5edc916cd1a9d165575ab61855c4aa698274e569056f32bcdaaf9)))))

def case_4_0_3_4_0 : List (Nat × Bool) := [(128, true), (129, false), (130, false), (131, false), (134, false), (135, true), (136, true), (137, false), (138, false), (139, true), (140, true), (141, false), (142, false), (143, false), (147, false), (148, true), (149, true), (150, false), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_4_0_3_4_0_closed :
    ClosedState 279 (0x30198100000000000000000000000000000000, 0x4000000000000000000000000000000048e64e00000000000000000000000000000000) :=
(br 167
(pk 8 17 0x3fdf1bda73df2d4e639ef806a26bb7e034f844f64acf35a7d426d8a1691e9691a881cac245a6a13bd3e5caa27b27dcfee9f3ea6f19b097326ff35d431fbe738e769651ca8a46bc8cb3f1ea90445f92969078e935c80e0d270f734942a1ebad4071e3dd4496e63217ae5f4ad4362f20db32d09e3811c750f4aa75cd38360409645aed33d9ca6b2550a34fe02af6940aee56996d9e45426b4eb5f7db3001c724c073eb541612db5cbd07be0c54c76e1f01958469f22cf01a863db47dbd6ce50bde2775d5250bd6f56e73142cf4f8d56e8d3bcb9d211b0bdab6a97a85618910d9cffdbfaf519b)
(br 127
(pk 8 21 0x2709c07232b01773a864a0672bc3767f50b48a7c9d1247df02b3b6f9680567a7d6eb77d280c1d906096680ecf2d0a456453ea1276d02d17c2637f369beabd023e7eaf691d12764af78347b456003f2d29bec653fbed36701faa84d615234ebcc4416905414e995aad4b915fe0f5bc876cd3ee75d0bf06fa9b4a1239cc227a8be2ecda47467637d9e4643e6d72e34a11dbede659dae035d7b45a5601aeadffe72dbe5a729fd6e15b0893e761e5a55be4fe2ff9fac99b)
(br 112
(pk 9 25 0x3ac66f8caae67d59df2a167ae91c06b7a35ce3b2354c5ea903d6689c2a58bdef1dc10ef7b967d9bf1c022f3952d420e6143ee74fbdbfc76cf1868edf6e2cd0a96c760d1fcf781deaf31b371d852dcb0aff2849db77da5b610de5781f1df1a25845e396897103bda6317be57b52468111ae5bdaff0e2f61483df2717bac72d99fe0d6dfa9d60287a1f1104ad7f8e5d6b5daa44e38ca7dffa7dc287efa43b716a854ffcbda631ec3d91476b91343ae398debae9fd2ff00233227b9ef5c8acf4f8ecee4b05bad3ea55c5b5cf6a06b42a192d84153de3fbbd42ef8f70a1558cb45aff1f9dd8e4b017fdd6bd42b156ba2fdf16ec73ea974fa24442b9f8c1a4eb391d7a0f48311e2ff1dcb9654af1917bac35dfe0ae9271fbac5e25fdc76bd7b4c6e702118546b976cdfe0318e460e6aff76fad6a857bdb37f80c9d676d8f)
(br 172
(br 102
(pk 9 22 0x1fe2b5d01817f96df05fb701cffe7364198c5e33cb50fa56e01a24561b72e37f32e8aded9b63c1a258078d5411b25e6def5bd7a630eb5db7317fef8e75e5abe6b519158dc1241bfda126da77c9c2605fe705158c775f8beff1b8c1be357c4457e69b062ce069064aa82e5c13a6060d3b3d8760aeb2b889edae0b715e7e5cb58e8915f988a2b7938d1ad56eb6bb9d41050a8adcbe92242fb5c66f737ed294d6f1358e8d1e7cbaf21454df9b86e2f2b2718eb719b7e7b8518fa4333eb5c2bde2a2f273161df01af63c2d1f1a245f2d178dfcc632d7f82d9a2fa3c5e5a8794ab7c6891bf9bde038349dd6b3af4fe05a452591d7bcd5ce381ac73fe3be60702889137d0d12474266ab7258dfd05cb12e905f180c37ee5328cf978f258a8b3f39692dd6d76c71685c77cc1f0279be5679ba9)
(pk 8 21 0x115729b0575b7c2a5b284960be142f7eb735bd53016ddae05158dc06df9f43e5ca7dcc02104f42b5d3e8aff8349e3c054960a0131a1bd5372e2f7c752b39ef7c561e6f88eb3b0a052d1203168afb48071dcba4c4decd0b6e4e62c231a86418ec1de391ffd6ef37b815c4b976f1956e9f7ffb802df82b5dfe3b25b952c668901b5dee2b7f8bc6ecf4fa849d85ce3c6a0f3f8f7c6810f1b8e9f04ae7498dbec742a4b051d88d5bdefa191ab7a1e5e6b5ee0dc1312df79bdf4c79391d670653715a4ae5260f7f8ec96469ef931d92c2f83e80d1b8cd37bcc9def1f030691))
(pk 9 27 0x20d36bcdb67980db75105bcfb55e605df1b80c9c5f1e03812c8d14d5261f3e8bff363a8f0798535482f784df2bd12e3763ab517aa20700a8c166a8d63a9d9b6df5907520c7bc8f47c350b73f9adef946a76a57426076a98c656ef6b6da506856f6bacdf7c80ed209f39b920031482e4d494200b6bb0cec1a03d221a5a7d7bfcca19b7cad459806df07585ad6382b9763acda92cf37e60720dffd4df799fc06816d9de6f9a5e6df5b8fc8e3c2a23f49b5be1cbe39d5ccdad9a842a7639b7dde032d27096927ff30102ae3efa85e64609dcd6f3fb663d4680ea207106acfa48e7336bec50ef8248de6396f3231391a462757fdbae2845646b64673cd1a8e83a7603a8cd89bf90989b3b6b82775e6f964b17d484edaa9efb6cfe0af885f2c744e091b119b009d80147ac972315e172f36017b5b62cd6cefa8879be5a0da85a45622db4784606a8de591cd9064553408b3a8b6cd31fae114444b07068835ddf6cd520160f1abdb3adf8348de7368154c05e71568fcc2ecbf362322d98e56a9457426a93fade073b0fed9805cfe61b7b44459b6d1ed2bd41a1c1efd9da5b3018bd7412aef2e8f2c073ff98d0fc9fdbf06cdc9f5ff)))))

def case_4_0_3_5_1 : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (134, false), (135, false), (136, false), (137, true), (138, true), (139, false), (140, false), (141, true), (142, true), (143, false), (147, false), (148, false), (149, true), (150, false), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_4_0_3_5_1_closed :
    ClosedState 279 (0x20660500000000000000000000000000000000, 0x400000000000000000000000000000005899ca00000000000000000000000000000000) :=
(br 103
(br 167
(pk 9 19 0x2e9ff8974fe0715c0715d74d4fe37d09c5a43df2d0e8d13a075686409ed9e097eb25f2d3e2b8cd868fcb4659e6f6e1af08b4bb66d7e789a7f7cbfdeb363f734fa532c05acbd736e69f08eb769c344e25c35798c9cab7e2119e5dc97a7b2d7a1ab6e357101d1b74fe1fccb6f00eb732af4b412d23f574b25234e6038f6d35869296dbf5c9237a215cb5ee3f58b4b4a62badea19ee35ea0cc8a7d3ab540e5bb650a7435199f4199afdaa1d51a26656a828b77868bf2adb038669ecb41c00eeafad54957e97ba94c83ad44e9a56e27757b574135e56e4abdb4bb9926b503f58bc645acb0b44d20ee618b3d80e2fcf3acb737db394dd44d32c256232f7cf01809baadde6b59d6f8fcf3babd232581221fbcdc4d5712f1bcca6b96b714e075e88af3619c97c122cdbebd72c469f3aa75cb01d6aa738b1348c2a3f018f605ec642f34a9e039f4687480ea7135c5cf3c09b00d679019953ef39d0796b2dca1d74b0ce0917ae7bef315853bd969427d67af44d5bc7a2b4f8c9fbec7b231963f275d06ae874af575bfd6469f32d6aa7e20957a56aa7135c5f665a384d6aa9f6e3178990391dfd)
(br 151
(pk 6 16 0x41d7a24cd85f4f5adb94e14e7e5bbfedc7e65c115825b641e9e92ba556bd2cfd53c94883dcdb5ea7c96694e2f2537)
(pk 9 22 0x650fbd432ad20c4f2483918494b19632a5a748c17740ed72d5a89f67285fa4a9b2e892f64acf4e8ae6ca105a9e6e3893803a583ee9ec2d6ab731a98d280539f8a5a35716e55d6682ff4570fe092be7b35ca4b15a0fbe53da48d7a0971ab94f64a75231aa071f92af4128d6bece96f3196463d259289d4f376dbf48f2750b56781cc7951afe6d1b8b1cd3e0274a753ee0dca37258d528adb65d17ab5eb3a858074791f84181de63f1498dcbfbbe032854eb71103f03a9e65c15ebcdaf2d5a89e92db033827bba3d67b5cfb60b66036b8fc27360f067169ef36ddb89c3d1038fdfe0c7338207129f82d7b67230d589655ccbacb7a2b505b969d23175aa46656affc16781df2bd2d6d928fedd2c3544d13cea489d334f285364a7d5eb989b01c5fa34c89cfa7e462d465ea6b0d80db67d32c0ebd79dd2232c2deebda3486b3e4a748ca133d29b81e7317a576b9a2d62729d9e2a810ad1389a22434f2e7aecdaf4a7734a2b033dcd2ce8ccf663109afc37361a98a4b29d181d4fc100e5ad712baf1953c252322b7e03b18fd4e04d7301f148866a37ebcaabab4f6bd1953c3db180e9d53f162bfddf81)))
(br 151
(pk 9 20 0x3d434c9fd91bd4fb237a85f5e5122fba006f5726f2fa3f61f819b1c8f5573d8cb67bf5f7022f439061fa782ba853efd3e8bc3e7e0750131e86eb3c7a956190bec25abcb59c0fd8aa8757c8a010e6ae017c64567c0a59b7e9967dbdaca8bdfe3f7ed3edcb2278022f693da7c357e6dd7acf04b4bec7a4d29ceaae1fa7b9caa128c9d4aab5d28d27a58fe04d636ec8ab14d0782adab5bce7759e0cc7ad5fdb6c263d8897b151ddf6ff359949bab90ed50ab963d608739aa7edd8c5fbd46e2bffb5e966c0635a99d7b430f8d55dc19ff9c3d9bcd8e49e438b265b1c2eff0c6597b92c777d9426e05daabd6925f656784269b7a26ac960f11263e2ca1371a4e2e7c1ee5f08960e84cf699df7ab7a2ea3fa7c91fc691a12ec26d5b711db60cd955af0a15bda582db7f142fa4f4e8009673984d96d7e78adaacd9d6d942b7d3d07)
(br 155
(pk 9 24 0x4d89dbef79accb4a4425bd40e01cc4d41649b1a0325aa6f36adbe3522d787df265bd5b625c1b80e897abf49a734a61f32f0d285eee969bb03af60f837b1c8fc64cbd59ac5bef8d5b9b54535b6379b2a89e65ad7f831fb69ef32a803b2d856725284441ef7a6cb701c038d51bed1f955ef54131f84b1b996cf03bcedf56df170f84db5e039bb6c5b98e6ea625ca17b191be891981daf2d7c8fd6f614b1bb352aa6f65dd5707e9dede896ab11d062e6fb7a2e9b7edca77a80ef635ffa03c475ed9f36794cb46bfc072d285544f07732d4b9544f1fb7dedaf01dfe1f0d11b8cc04e2c4b81c7ce14480eb735eeb4f2d1fbd15726cae8c5732ca71b9e57bc4b85dbe09dd7b98a687c8f7c2e278899601cf4bae7d08ccb07d91dbe856f7a802752ab96890559ede65b531fcd99619b5992f9544b06737faa48b257b77677fb7c0eaf747227a9ecf0f78a0fb3cb4ae66d526c02ff5e6a7ae0fd1ea56befbeccb01f4ad7df7abed4f46996b5a9b1a74df678fc0ea7c1)
(br 159
(pk 9 23 0x1dc4b4cae500ec522bcc12c74d94e5ae2a9eb8a68e6011b9acfa4694a11346adb032f5a4f8a6cdf39127a1449a1eb638e7dab5c19ed4318c6a4b39a24c2c75a6580e0ce28813c72d39b2f9ec6b0a801a397ad267b07d2fc58074db7c65b0a25bf5325ca1bb2435639352d5d44acea79422783c39632d099420f79ace8953c4fd5614f25bc5bc0ee29d4b613184d4f284353291b8b096a9fabc3596072070989ee21768d613aead972416f7a6dbe3975d070955c32d8cf68901d4e50aacc0e49a1caf2ae50dd9246df81ca1a6605b7c94ddc4e650a49940ffd3234f2a72b8e46650a4d4f5c04c0723db35285129305994ae04d01db4b7aa0e3e01bdf4a2fb43b9996a754cf61550e460913ae603f5efeb8c8e6a995413a4b825cc03be53beccb13f5c6a95591b92c0e4aa1363b0a255c4eb4f60390626c9124cb01d29ab82dfa1beebfa2c9544d2b80d6707a34565a1d7f43e7f15eba6dea4b9d6d800a6cb5cbed95dafbe005792de3ab7a92d1a0e33cf)
(pk 9 22 0x4ddb9942e65ad09575373852c522f11f803a1a4be2b0496b8bcc5ff4668d16ed11ce6ccb097cb412ae4a26a862f245e00e5a0f53caecb12faddbe2717969cc57fa9b6d819173289c722f039ce2cbf472b70f9362f1c81f6c455b2a4aaf257158bd96f546838374ae9942a98874ae9d2e3a665942b164b0bc519aacc8c75a75bfd32310d331f8f69d68494dca1d71a88cae10d4ec495daed4f336ec3325ab201d4f354576d22b8b28c833943847d6231aa5075afbe0afdf7d9654f32c6591f4ad40953c65bef1f8d4f0439bd8d2f7eac7bc5939407d5c382c7e89174af4d581c6ad157bbeea27c07d589fdfbd39aa62c84232b8b07cf99603fe8e87ac6fe931b7e377a6a6570f936570fc974489c31df399ca2123b6c367f05efabe27e91bf4a7fa893f0fcf997d6354a03275a4c720cc54f4b07e596906b2991b4b8b1f564ae72e23423ec25a3f0342dc50e14814a57582e9746a3cb5c4b00bf9d589ef1ef2bda58d2a34070a44665769458c0779d2e75a1ef8313db5f4257439d4ffbe9b01601624b53dee50bdafb2ba6f4a34eb639ff8d4f073d4e55)))))

def case_4_0_3_6_0 : List (Nat × Bool) := [(128, true), (129, true), (130, false), (131, false), (134, false), (135, true), (136, true), (137, false), (138, false), (139, true), (140, true), (141, false), (142, false), (143, false), (147, false), (148, true), (149, false), (150, false), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_4_0_3_6_0_closed :
    ClosedState 279 (0x10198300000000000000000000000000000000, 0x4000000000000000000000000000000068e64c00000000000000000000000000000000) :=
(br 177
(br 102
(pk 8 21 0x1e646a798941138dbeb6f9c2b46a770c69f38119111ae799556edf18bbee2d2095bbcc3a57158dbe9b31e6b42655230aa6ca76cc9c0203a26826f16124daa253f2e3653ca7db25f3859795504a75cbbda419e7c60d01c8ca76daf605867602d5bcedf4afcf4f4a031983f81d75ae72be506cdade556d82fd560173863b4cde5a5ee7106a70900d2d3e488d39c3a7b6ff5e53a4a0358461d25ad791bdc9c6455af5be3e9ed279df34f408ac2d2772e05644aee746b5d41e302010ccf6376848d4f1f4f69dc315ebc660d8f)
(pk 9 20 0x3ed475c8113c794e35058d91fb8bdfe51a7f0ec97be39c168e5b3bc022f5e9fc4f510f009cec2c3d1ed7c23eb6c2a0f0ae166bcda329dbe7f46fb5bc1d7105d44578f7d3b151230b378ded1e731aee5855180236d70aa36f83dc6a2fab64be76795167a0d7db6dde03006fef95eb7ca736bad8e8551f269e0ff29b886cb5be9b2dd3d1a46b6c3f1642aa7bec8d3b5114f461e37107b145fb341da8ad80c9638be85d1a2751b516db7f5d37c7ebc760d78f0192f8b5ef9834da03863abb0c7b6df6c52757acf1abed1adbd7a8c0e180b77fcc4faf236b91c06dad230e5313b3dcb2f51b7c3177b6a4d3c154aed7b158eb97aedb1d92ca7e74080c019ed1ad723d7a057b871e940d38efb86c572cef0dd3c72611980b5c8f0af3ab7cec970b5c4991b4ad03c7a6f2b8f5c660305a6dde4e0dfe18f36baccc16db3bc369b53806db5a585aee3f27611baec7e2f779be4da18f7979e90a4b4764e53c7c091))
(br 112
(br 114
(pk 8 19 0x12fe58e7b72c0646691ec280444b979f73a537cb0ad19b97ee4eb398c234cd8e3b712d02d9be2734cac71f98e14931e9d4ca7be79f2730bad67057ba9d860511af79691c7a333ddba6f7b8ae873dbdc8f8f3e08e1d3ea5b5f0f5fbebd089d20a3b43cf8dc9622cd05c723611e67b1dcf9182b0ad275e98b0d67d90f64e94c0662a9b640245408f31febcc50201235e80d8c1bf9a753d40aeebc160edc873ea3450e264c079af39f273100ad6d09c8ed76fae9bed9715d621af63c5ae3d54d41c35e804628bdea94c3e7ddea152993bde1499b5f09aef71ea53b1dbe767b06ef6b6fa3b80c14f79ef0a8eec35be477b01bdc7b2d05473fcf4f)
(pk 8 20 0x2b25a033db5e2772c547380d956bdcbf339ef5efef12e007315a06df139958a6383af68065ac413af1129c03c2a08c40d29e3a3d199940253bedbc63c6eb05619207476f780ca71ecfac76f185f2791b9acaedf7b8f657358767c15279fd401e16973886fa0ade03d1caf5bc505ef0e3a22fef73172c1b8d48defce456bcc5cb1aecddcb06b1137f3cabac1adfc8fcd5e5777fbc16f20d0d59c12f979a244ef76957cfa482faedd3c41adfdd208ee3f3159ca73fb667c66c304faf6c8eee5cca451f988ccffef63af31bed900ad63b0ccd3ccfd03af4b2380c6bbf9cc4e4b015fe607531739ae8040f4f6d))
(br 162
(br 115
(pk 7 15 0xbdd79399ec2c15262f4daeb5f0835a293ac47baf54ceb8663b2468bed2adee4694daf0251dcb7bd0ef741a462a27ab412fb68365585b8b0dbda3c35c3d0d84d45effb1ba3d0e1413dd446d6f7ba33b5def0aa37de7)
(br 113
(pk 8 17 0x1e759fb06586f57e6f17805e967901c6c15ae1159c6f1b39ca70b39c2e53856b9e3578c76103036120b9afe34fb5f0ce0a3531cbdbc60a9b1e32d008485f4fcdee7f308b3631c2f37a6c9bdf014f9a41416a7ebf5368de3ac9fc27b48dc0c28673d36818f31eb0818507662f8048a7448e630f7f0db963f8868afabdcb6b036193f1d0bc2fc7415d601738f181b7589e7f57a9fd76c0a6fdaedf9f7c8058608f37b0ce01030573af526df1f8f)
(br 111
(pk 8 23 0x36488d4590db6d683dd6ac84e017586cae2791c2c2f8e9b498f8df9175ab2014dbd4c72d16b14a74d80911579791bf994e4bf5079385e11ef5d0b9195e8f17eb526d21dc2e57bde93235ab100e9107ad6916aa22d79ab2ba730b13c171d269b2708a3def53cf9be1fea2b52d7d8ddb6476ff2e632587dfbe0d1650e26b5c5666ca74606cae937bd198e7f23fba898e46a0bde4b6f96a1e3df42d0be362bc071b9e35bc7af783d1e1f46def6ba3c155fbec3e04eb5a9a169f0a4fad280d3f8f5aeaf7d83c3e8f2b92f7c47eab23258253ea7f5e707df30bc3)
(pk 8 21 0x8a37d84a67a1e23b639d6afa22eb3557aba17503519dd6419fd87f60e9af73a4dcb1113ed807425e6db06a1d9fe7759158603b3e94c2ec36debc17d6a2018030bb7e5ed29300829bf694de0a5a016db5f5ec4f61379ddaf2b9971c6931fded08bf272382af5bebbb2a98dfd7ae968288b149cf87dc70b8ea6be385edb63af5aaa78609c880e8893805f291c8a15ef0a405351472d1eedbd4f64aec97da4660a2154a6c732939061eab2d70513285c8f5305c047c176905d5f7a97b55bebad705c3c27bdeef53dcf63e398faf57b8fab8b221e5b657b091907aa0fca7ae6c919cabd7a85e78f))))
(br 172
(pk 8 21 0xac0449e5696df4d825c9636e731b4ade17c4414b41b87de687925f009384c41bdaabb25f75b0a6c5a23a42b0306fa9d80dbe4f2d3985d8575ce25c6ef979b640729d363ccf38173cdade2f0dff9c085d760df554e496c798d80b8e86d2d6f126e743a59689c3ce601d837c06bad6a04ba38d88c684bfaebbde059af5abdaa9b0c021eb603a88572b505aedf82a1f0bcac6e4e27f5e0ac75bd06b347cb6e0a923359ca71561df7caf473bdedf4396828cc9c9f0fade876f96c6e728cf5e6bbac7d5a335bd0f02f60b45ad2b7ecb7d2ee090160d5be3cf95f8cc43a4da6ad565e6336be68fc9d84c261df5ed4cc433499e6d24e1592c06336bb9aa702445b91c9f18fc18e58b5cb7bfaf496166af5069cc4499a9bea2f8d06e38597ab5faf02d9c38f)
(pk 8 21 0x1b60fa8a0d31a740615691ba34ef6b86ce0d098dd6e0a738b7f3889e785f6750fc1bbe4e05ff35e8556f12e070460be7ce41a217c6f6abe893534124e237980f033626fcd1a8dec5739e6f903b1d3e137b575b6a9c96bcc20a014909c3ed7c0bcd67028278d7b88a7d43086c6d4d758454f7be035ec786d93f9c0b4d9ce22306cf29046efb54fcc1403e02f35793f6c0572fce32a098a7d37069d8bc061879dd60394e09701c68280a6c9ea9c97ff50765b5d03801c7be86db60ea6c072d9783f5d41a6d7c91a4b20c597996f7e3c37af3bc47a55b3c7e5b5aaa6df2d0b9de5e1ffca34b56f228f43e41bcc261e95d3ed70662bebbe07dafbebaf36d8f13cdf77ebc76c6d91b68d239de154e98d536fb4979b5ae3b7fc3)))))

theorem close403 {c : ℕ → Bool} (hin : Inward c 3 false) (hc : Central c 4) (he : c 278 = false) (ha : Avoid c) : False := by
  obtain ⟨hl, hr, hn⟩ := hin
  obtain ⟨hs, hcEarlier, hRed, hThree, hFour⟩ := hc
  norm_num at hl hr hs hRed
  have hj0 := hn 0 (by decide)
  norm_num at hj0
  have ej0 := opposite hj0
  have hj1 := hn 1 (by decide)
  norm_num at hj1
  have ej1 := opposite hj1
  have hj2 := hn 2 (by decide)
  norm_num at hj2
  have ej2 := opposite hj2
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
  cases e128 : c 128 with
  | false =>
    cases e129 : c 129 with
    | false =>
      cases e130 : c 130 with
      | false =>
        cases e138 : c 138 with
        | false =>
          have eA : c 148 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false]
          have eM : c 149 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false]
          have eZ : c 150 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false]
          apply ha true 148 1 (by decide) (by decide)
          intro t ht
          simp at ht
          interval_cases t <;> assumption
        | true =>
          have eA : c 148 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false]
          have eM : c 149 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false]
          have eZ : c 150 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false]
          apply ha true 148 1 (by decide) (by decide)
          intro t ht
          simp at ht
          interval_cases t <;> assumption
      | true =>
        cases e138 : c 138 with
        | false =>
          have eA : c 130 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false]
          have eM : c 135 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false]
          have eZ : c 140 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false]
          apply ha true 130 5 (by decide) (by decide)
          intro t ht
          simp at ht
          interval_cases t <;> assumption
        | true =>
          apply close_prescribed (l := case_4_0_3_1_1) ?_ (not_goal ha) ?_
          · simp only [prescribed, case_4_0_3_1_1, List.mem_cons, List.not_mem_nil, or_false,
              forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false, and_self]
          · exact case_4_0_3_1_1_closed
    | true =>
      cases e130 : c 130 with
      | false =>
        cases e138 : c 138 with
        | false =>
          apply close_prescribed (l := case_4_0_3_2_0) ?_ (not_goal ha) ?_
          · simp only [prescribed, case_4_0_3_2_0, List.mem_cons, List.not_mem_nil, or_false,
              forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false, and_self]
          · exact case_4_0_3_2_0_closed
        | true =>
          apply close_prescribed (l := case_4_0_3_2_1) ?_ (not_goal ha) ?_
          · simp only [prescribed, case_4_0_3_2_1, List.mem_cons, List.not_mem_nil, or_false,
              forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false, and_self]
          · exact case_4_0_3_2_1_closed
      | true =>
        cases e138 : c 138 with
        | false =>
          have eA : c 130 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false]
          have eM : c 135 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false]
          have eZ : c 140 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false]
          apply ha true 130 5 (by decide) (by decide)
          intro t ht
          simp at ht
          interval_cases t <;> assumption
        | true =>
          apply close_prescribed (l := case_4_0_3_3_1) ?_ (not_goal ha) ?_
          · simp only [prescribed, case_4_0_3_3_1, List.mem_cons, List.not_mem_nil, or_false,
              forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false, and_self]
          · exact case_4_0_3_3_1_closed
  | true =>
    cases e129 : c 129 with
    | false =>
      cases e130 : c 130 with
      | false =>
        cases e138 : c 138 with
        | false =>
          apply close_prescribed (l := case_4_0_3_4_0) ?_ (not_goal ha) ?_
          · simp only [prescribed, case_4_0_3_4_0, List.mem_cons, List.not_mem_nil, or_false,
              forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false, and_self]
          · exact case_4_0_3_4_0_closed
        | true =>
          have eA : c 128 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false]
          have eM : c 138 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false]
          have eZ : c 148 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false]
          apply ha true 128 10 (by decide) (by decide)
          intro t ht
          simp at ht
          interval_cases t <;> assumption
      | true =>
        cases e138 : c 138 with
        | false =>
          have eA : c 130 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false]
          have eM : c 135 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false]
          have eZ : c 140 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false]
          apply ha true 130 5 (by decide) (by decide)
          intro t ht
          simp at ht
          interval_cases t <;> assumption
        | true =>
          apply close_prescribed (l := case_4_0_3_5_1) ?_ (not_goal ha) ?_
          · simp only [prescribed, case_4_0_3_5_1, List.mem_cons, List.not_mem_nil, or_false,
              forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false, and_self]
          · exact case_4_0_3_5_1_closed
    | true =>
      cases e130 : c 130 with
      | false =>
        cases e138 : c 138 with
        | false =>
          apply close_prescribed (l := case_4_0_3_6_0) ?_ (not_goal ha) ?_
          · simp only [prescribed, case_4_0_3_6_0, List.mem_cons, List.not_mem_nil, or_false,
              forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false, and_self]
          · exact case_4_0_3_6_0_closed
        | true =>
          have eA : c 128 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false]
          have eM : c 138 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false]
          have eZ : c 148 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false]
          apply ha true 128 10 (by decide) (by decide)
          intro t ht
          simp at ht
          interval_cases t <;> assumption
      | true =>
        cases e138 : c 138 with
        | false =>
          have eA : c 128 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false]
          have eM : c 129 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false]
          have eZ : c 130 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false]
          apply ha true 128 1 (by decide) (by decide)
          intro t ht
          simp at ht
          interval_cases t <;> assumption
        | true =>
          have eA : c 128 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false]
          have eM : c 129 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false]
          have eZ : c 130 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, er3, e137, e135, e128, e129, e130, e138, Bool.not_true, Bool.not_false]
          apply ha true 128 1 (by decide) (by decide)
          intro t ht
          simp at ht
          interval_cases t <;> assumption

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro c hIn hCenter he ha
  exact close403 hIn hCenter he ha
