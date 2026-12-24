import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/- The branch certificates adapt Michael Siebert's Green14.W_3_15 checker.
   The checker drops a packed lane once red and blue propagation force the same cell. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2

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
lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (560 * j + (x + k)) := by
    simpa [AtBit, Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 560 * j + x - k = 560 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (560 + x - k) (by omega) (by omega) (by omega) hb)

def force3Fast (d r : Nat) : Nat :=
  let r1 := Nat.shiftRight r d
  let r2 := Nat.shiftRight r (Nat.mul 2 d)
  Nat.lor (Nat.lor (Nat.land r1 r2) (Nat.shiftLeft (Nat.land r r2) d))
    (Nat.shiftLeft (Nat.land r r1) (Nat.mul 2 d))

lemma force3Fast_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hm : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3Fast d r) := by
  intro x hx hh
  change Bit (Nat.lor (Nat.lor (Nat.land (Nat.shiftRight r d) (Nat.shiftRight r (2 * d)))
    (Nat.shiftLeft (Nat.land r (Nat.shiftRight r (2 * d))) d))
    (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) (2 * d))) (560 * j + x) at hh
  have no3 (a : Nat) (hb : a + 2 * d < N) (h0 : c a = true) (h1 : c (a + d) = true) (h2 : c (a + 2 * d) = true) : False := by
    apply hn
    refine ⟨true, a, d, hd, hb, ?_⟩
    intro t ht
    change t.val ≤ 2 at ht
    rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with h | h | h
    · simpa [h] using h0
    · simpa [h] using h1
    · simpa [h] using h2
  rcases bit_or.mp hh with h | h
  · rcases bit_or.mp h with h | h
    · obtain ⟨h1, h2⟩ := bit_and.mp h
      obtain ⟨hx1, br1⟩ := rawR_at hN hj hx (by omega) hm h1
      obtain ⟨hx2, br2⟩ := rawR_at hN hj hx (by omega) hm h2
      have c1 := fr _ hx1 br1
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true => exact False.elim (no3 x hx2 hc c1 c2)
    · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx (by omega) (masked_and_left hm) h
      obtain ⟨b0, b2⟩ := bit_and.mp h'
      obtain ⟨hx2, br2⟩ := rawR_at hN hj (by omega) (by omega) hm b2
      have c0 := fr _ (by omega) b0
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true =>
        have hc' : c (x - d + d) = true := by rwa [show x - d + d = x by omega]
        exact False.elim (no3 (x - d) hx2 c0 hc' c2)
  · obtain ⟨hdx2, h2⟩ := rawL_at hN hj hx (by omega) (masked_and_left hm) h
    obtain ⟨b0, b1⟩ := bit_and.mp h2
    obtain ⟨hx1, br1⟩ := rawR_at hN hj (by omega) (by omega) hm b1
    have c0 := fr _ (by omega) b0
    have c1 := fr _ hx1 br1
    cases hc : c x with
    | false => rfl
    | true =>
      have hc' : c (x - 2 * d + 2 * d) = true := by rwa [show x - 2 * d + 2 * d = x by omega]
      exact False.elim (no3 (x - 2 * d) (by omega) c0 c1 hc')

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
  let b := Nat.land (gatherAcc (fun d => force3Fast d s.1) 139 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s =>
    let next := step M s
    if Nat.beq next.1 s.1 then next else advance M n next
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
  let b := Nat.land (gatherAcc (fun d => force3Fast d s.1) 139 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3Fast_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => by
    rw [advance]
    split
    · exact step_sound hN hj hn hs
    · exact advance_sound hN hj hn k _ (step_sound hN hj hn hs)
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
def laneSlice (s j : Nat) : Nat :=
  Nat.land (Nat.shiftRight s (560 * j)) (low 560)

def compactLanes (s : Nat × Nat) (keep : Nat) : Nat → Nat × (Nat × Nat)
  | 0 => (0, (0, 0))
  | n + 1 =>
    let prev := compactLanes s keep n
    if keep.testBit (560 * n) then
      (prev.1 + 1, (joinBits (560 * prev.1) prev.2.1 (laneSlice s.1 n),
                    joinBits (560 * prev.1) prev.2.2 (laneSlice s.2 n)))
    else prev

lemma laneSlice_bit {s j x : Nat} (hx : x < 560) :
    Bit (laneSlice s j) x ↔ AtBit j s x := by
  unfold laneSlice AtBit
  rw [bit_and, bit_down, bit_low]
  simp [hx, Nat.add_comm]

def RealLane (N : Nat) (c : Nat → Bool) (j : Nat) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2

lemma compactLanes_cover {N : Nat} (hN : N ≤ 279) {c : Nat → Bool}
    {s : Nat × Nat} {keep j : Nat} (hi : Bit keep (560 * j))
    (hs : RealLane N c j s) :
    ∀ n, j < n →
      ∃ k < (compactLanes s keep n).1, RealLane N c k (compactLanes s keep n).2 := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro hn
    let z := compactLanes s keep n
    by_cases hkeep : keep.testBit (560 * n) = true
    · simp only [compactLanes, hkeep, if_true]
      by_cases hj : j < n
      · obtain ⟨k, hk, hr, hb⟩ := ih hj
        change k < z.1 at hk
        refine ⟨k, by change k < z.1 + 1; omega, ?_, ?_⟩
        · intro x hx h
          exact hr x hx ((join_lo (show 560 * k + x < 560 * z.1 by omega)).mp h)
        · intro x hx h
          exact hb x hx ((join_lo (show 560 * k + x < 560 * z.1 by omega)).mp h)
      · have heq : j = n := by omega
        subst j
        refine ⟨z.1, Nat.lt_succ_self _, ?_, ?_⟩
        · intro x hx h
          have hv := (join_hi (show 560 * z.1 ≤ 560 * z.1 + x by omega)).mp h
          rw [show 560 * z.1 + x - 560 * z.1 = x by omega] at hv
          exact hs.1 x hx ((laneSlice_bit (by omega)).mp hv)
        · intro x hx h
          have hv := (join_hi (show 560 * z.1 ≤ 560 * z.1 + x by omega)).mp h
          rw [show 560 * z.1 + x - 560 * z.1 = x by omega] at hv
          exact hs.2 x hx ((laneSlice_bit (by omega)).mp hv)
    · rw [compactLanes, Bool.eq_false_iff.mpr hkeep]
      apply ih
      by_contra! hh
      have he : j = n := by omega
      exact hkeep (he ▸ hi)

def initPacked (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  (Nat.land s.1 M, Nat.land s.2 M)

lemma initPacked_sound {N g j : Nat} (hN : N ≤ 279) {c : Nat → Bool}
    (s : Nat × Nat) (hs : RealLane N c j s) :
    StateOk N g j c (initPacked (tiles g (low N)) s) := by
  have hm := tiles_bound g (low_lt_512 hN)
  exact ⟨fact_and_left hs.1, fact_and_left hs.2, masked_and_M hN, masked_and_M hN,
    land_lt_of_lt hm, land_lt_of_lt hm⟩

def keepOpen (M live : Nat) (s : Nat × Nat) : Nat :=
  Nat.land live (Nat.xor live (diffuse 9 (Nat.land (Nat.land s.1 s.2) M)))

lemma keepOpen_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g)
    {c : Nat → Bool} {s : Nat × Nat} {live : Nat}
    (hl : Bit live (560 * j)) (hs : RealLane N c j s) :
    Bit (keepOpen (tiles g (low N)) live s) (560 * j) := by
  have hd : ¬ Bit (diffuse 9 (Nat.land (Nat.land s.1 s.2) (tiles g (low N)))) (560 * j) := by
    intro h
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 9 _ _).mp h
    have hx' : x < 560 := by
      have : 2 ^ (9 : Nat) = 512 := by decide
      omega
    obtain ⟨hab, hm⟩ := bit_and.mp hb
    have hlt := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hx').mp hm)
    exact Bool.noConfusion ((hs.1 x hlt (bit_and.mp hab).1).symm.trans
      (hs.2 x hlt (bit_and.mp hab).2))
  apply bit_and.mpr
  refine ⟨hl, ?_⟩
  have hl' : live.testBit (560 * j) = true := hl
  have hd' : (diffuse 9 (Nat.land (Nat.land s.1 s.2) (tiles g (low N)))).testBit (560 * j) = false :=
    Bool.eq_false_iff.mpr hd
  change (Nat.xor live (diffuse 9 (Nat.land (Nat.land s.1 s.2) (tiles g (low N))))).testBit (560 * j) = true
  rw [testBit_xor', hl', hd']
  decide

def livePrefix (g n : Nat) : Nat :=
  Nat.land (tiles g 1) (low (560 * n))

lemma livePrefix_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (livePrefix g n) (560 * j) := by
  apply bit_and.mpr
  refine ⟨?_, bit_low.mpr (by omega)⟩
  have h := (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr
    (by simp [Bit] : Bit 1 0)
  simpa [AtBit] using h

def screen (N : Nat) : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | r :: rs, g, live, s =>
    let M := tiles g (low N)
    let s' := advance M r (initPacked M s)
    let keep := keepOpen M live s'
    if keep == 0 then true
    else
      match rs with
      | [] => false
      | _ :: _ =>
        let z := compactLanes s' keep (Nat.shiftLeft 1 g)
        let k := Nat.log2 (2 * z.1 - 1)
        if Nat.ble z.1 (Nat.shiftLeft 1 k) then
          let live0 := livePrefix k z.1
          let next := initPacked (tiles k (low N)) z.2
          screen N rs (k + 1) (Nat.lor live0 (Nat.shiftLeft live0 (Nat.shiftLeft 560 k)))
            (splitLanes k (tiles k (low N)) next)
        else false

lemma screen_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} (hn : ¬ Goal N c) :
    ∀ rs g live s j, j < 2 ^ g → Bit live (560 * j) → RealLane N c j s →
      screen N rs g live s = true → False := by
  intro rs
  induction rs with
  | nil => intro g live s j hj hl hs h; simp [screen] at h
  | cons r rs ih =>
    intro g live s j hj hl hs h
    let M := tiles g (low N)
    let s' := advance M r (initPacked M s)
    let keep := keepOpen M live s'
    have hstate : StateOk N g j c s' :=
      advance_sound hN hj hn r _ (initPacked_sound hN s hs)
    have hs' : RealLane N c j s' := ⟨hstate.1, hstate.2.1⟩
    have hkeep := keepOpen_sound hN hj hl hs'
    have hkne : keep ≠ 0 := by
      intro hz
      change Bit keep (560 * j) at hkeep
      simp [hz, Bit] at hkeep
    rw [screen.eq_def] at h
    dsimp only at h
    have hkeepFalse : (keep == 0) = false := by simp [hkne]
    change (if keep == 0 then true else _) = true at h
    rw [hkeepFalse] at h
    cases rs with
    | nil => simp at h
    | cons r₂ rs =>
      let z := compactLanes s' keep (Nat.shiftLeft 1 g)
      let k := Nat.log2 (2 * z.1 - 1)
      let live0 := livePrefix k z.1
      change (if Nat.ble z.1 (Nat.shiftLeft 1 k) then
        screen N (r₂ :: rs) (k + 1)
          (Nat.lor live0 (Nat.shiftLeft live0 (Nat.shiftLeft 560 k)))
          (splitLanes k (tiles k (low N)) (initPacked (tiles k (low N)) z.2))
        else false) = true at h
      split at h
      next hsz =>
        have hz : z.1 ≤ 2 ^ k := by
          have h' := Nat.ble_eq.mp hsz
          simpa [Nat.shiftLeft_eq] using h'
        obtain ⟨i, hi, hstatei⟩ := compactLanes_cover hN hkeep hs'
          (Nat.shiftLeft 1 g) (by simpa [Nat.shiftLeft_eq] using hj)
        have hig : i < 2 ^ k := lt_of_lt_of_le hi hz
        have hp : StateOk N k i c (initPacked (tiles k (low N)) z.2) :=
          initPacked_sound hN z.2 hstatei
        obtain ⟨n, heq, hng, hr, hb, -, -, -, -⟩ :=
          splitLanes_sound hN hig hp hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2
        refine ih _ _ _ n hng ?_ ⟨hr, hb⟩ h
        rw [tiles_shift_eq]
        exact active_step heq (livePrefix_bit hig hi)
      next => simp at h

def roundsFromCode (rounds : Nat) : List Nat :=
  [rounds &&& 15, (rounds >>> 4) &&& 15, (rounds >>> 8) &&& 15, (rounds >>> 12) &&& 15]

def rejectCompact (N g height code rounds : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (height + 1) code s
  if Nat.ble z.size (Nat.shiftLeft 1 g) then
    screen N (roundsFromCode rounds) g (livePrefix g z.size) (z.red, z.blue)
  else false

lemma rejectCompact_sound {N : Nat} (hN : N ≤ 279) {g height code rounds : Nat}
    {s : Nat × Nat} (h : rejectCompact N g height code rounds s = true) : ClosedState N s := by
  intro c hn hr hb
  let z := collect (height + 1) code s
  change (if Nat.ble z.size (Nat.shiftLeft 1 g) then
    screen N (roundsFromCode rounds) g (livePrefix g z.size) (z.red, z.blue)
    else false) = true at h
  split at h
  next hsz =>
    have hz : z.size ≤ 2 ^ g := by
      have h' := Nat.ble_eq.mp hsz
      simpa [Nat.shiftLeft_eq] using h'
    obtain ⟨-, j, hj, hred, hblue⟩ := collect_cover hN (height + 1) code s hr hb
    have hjg := lt_of_lt_of_le hj hz
    exact screen_sound hN hn _ _ _ _ j hjg (livePrefix_bit hjg hj) ⟨hred, hblue⟩ h
  next => simp at h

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


lemma k (g h c rounds : Nat) {s : Nat × Nat}
    (hk : rejectCompact 279 g h c rounds s = true := by decide +kernel) : ClosedState 279 s :=
  rejectCompact_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 279 s :=
  branch p h1 h2


lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega


set_option maxHeartbeats 0 in
private theorem replay : ClosedState 279 (0x22008300200000000000000000000000000000, 0x40000008880080080800000000000000000000)
    ∧ ClosedState 279 (0x22008300200000080000000000000000000000, 0x40000008880080000000000000000000000000)
    ∧ ClosedState 279 (0x2200030c000000000000000000000000000000, 0x400000000000c0000000000000000000000000) := by
  have closedCube1 : ClosedState 279 (0x22008300200000000000000000000000000000, 0x40000008880080080800000000000000000000) :=
    (br 171 (br 95 (br 143 (br 118 (k 4 6 0x1829487283044e9babaa6a19534539 0x4223 : ClosedState 279 (0x8000022808300600000800000000000000000000000, 0x40000008880080080800000000000000000000)) (br 94 (k 5 7 0x10e26a5bc9d17214a1a710ea6a7e3450d14d1914d529 0x4323 : ClosedState 279 (0x8000022808300200000c00000000000000000000000, 0x40000008c80080080800000000000000000000)) (br 124 (br 138 (k 5 6 0x2da2b85d4c8a6ab789a9395f42e4a797904e93e18a2749965561 0x5323 : ClosedState 279 (0x8000022848310200000800000000000000000000000, 0x40000008c80080480800000000000000000000)) (k 5 7 0xc321cca9292fa13215a274c302b8635d44f8872d535 0x4323 : ClosedState 279 (0x8000022808310200000800000000000000000000000, 0x40040008c80080480800000000000000000000))) (br 97 (k 5 9 0xdd5449903465dd3525c570cd88e45996018ad3a52a6ae65bcbb9462fa5841924394d11cad 0x4222 : ClosedState 279 (0x8000022808300200002800000000000000000000000, 0x40000018c80080480800000000000000000000)) (k 3 5 0x26a4e8265152e4b0929 0x5222 : ClosedState 279 (0x8000022808300200000800000000000000000000000, 0x40000018c80082480800000000000000000000)))))) (br 183 (br 154 (br 67 (k 4 6 0x6e4ad2da5cc0c34c4ad1826e82b49d1824c4c9 0x4323 : ClosedState 279 (0x8008000422008300200000800000080000000000000000, 0x40800008880080080800000000000000000000)) (br 43 (k 5 6 0x1860852745d4c532432476a5e08f2d426423986324cb 0x4443 : ClosedState 279 (0x8008000422008300200000800000000000080000000000, 0x40800008880080080800080000000000000000)) (k 5 8 0x32413264af60ae932648ed18c24abb8ed25e30c1dab88bd25212927447b422e666d7527c47 0x3223 : ClosedState 279 (0x8008000422008300200000800000000000000000000000, 0x40800008880080080800080000080000000000)))) (br 168 (k 5 9 0x9f0c369c3744db7e63c374b08d121a3b492b365cc3442b4768bd6046e4345955b5a3 0x4332 : ClosedState 279 (0x8009000022008300200000800000000000000000000000, 0x440800008880080080800000000000000000000)) (k 5 7 0x1891792620bdab2d3a4a17d2cabd9894a54b1591523153b 0x3223 : ClosedState 279 (0x8008000022008300200000800000000000000000000000, 0x1000440800008880080080800000000000000000000)))) (br 93 (br 118 (br 102 (k 3 5 0x494949495b4234c5 0x4334 : ClosedState 279 (0x8000022008300600040a00000000000000000000000, 0x8000000040800008880080080800000000000000000000)) (k 5 9 0x6095286826446a721652649daa22ca1824e4a4ada2caa890e13a4bcb38c6688545251724a4c9 0x5323 : ClosedState 279 (0x8000022008300600000a00000000000000000000000, 0x80000000408000088800c0080800000000000000000000))) (br 124 (k 4 6 0x5d4cb2d45442a24c8d15f413a2e49958515 0x5332 : ClosedState 279 (0x8000022008310200000a00000000000000000000000, 0x8000000040800008c80080080800000000000000000000)) (k 5 8 0x26a2b89a8b68cd495610a698a1755b4a697b1754d5254a4c9 0x5333 : ClosedState 279 (0x8000022008300200000a00000000000000000000000, 0x8000000040800018c80080080800000000000000000000)))) (br 43 (br 148 (k 4 6 0xe958c2da3149299a4e82c5790c3644e5 0x5332 : ClosedState 279 (0x8000032008300200000800000000000080000000000, 0x8000000040800008880080280800000000000000000000)) (k 5 8 0xc92a2d38994949a80e524ae0af64784d9252a24d49d5f45350d 0x5223 : ClosedState 279 (0x8000022008300200000800000000000080000000000, 0x8000000050800008880080280800000000000000000000))) (k 5 7 0x4a4c95ec324630534cd3b42da09927d7b2344a53530c67 0x5223 : ClosedState 279 (0x8000022008300200000800000000000000000000000, 0x8000000040800008880080280800000000080000000000)))))) (br 97 (br 71 (br 112 (br 154 (k 4 5 0x8e6442d4979911e42b465 0x4222 : ClosedState 279 (0x8000422008300210002000000800000000000000000, 0x40000008880080880800000000000000000000)) (k 5 8 0x2625256d139062a72b69da0c51ca94a9a0bdab25756f29a15f564a69395f434ea596358515 0x4222 : ClosedState 279 (0x8000022008300210002000000800000000000000000, 0x440000008880080880800000000000000000000))) (br 102 (k 5 7 0x5843c5592522b24a57b0b0a52af91a25257c97894828c650f2a692515cc5 0x4223 : ClosedState 279 (0x8000022008300200042000000800000000000000000, 0x40000008890080880800000000000000000000)) (br 104 (k 5 6 0xf524a25e3947a85652f16d52d2523412ea589c9494bcc5 0x5323 : ClosedState 279 (0x8000022008300200102000000800000000000000000, 0x400000088900c0880800000000000000000000)) (br 101 (br 43 (k 5 8 0x28c28c3895f2d45c866ca317258a6a0b529a588a30a352cc5 0x5444 : ClosedState 279 (0x8000022008300200022000000800000080000000000, 0x400000088901c0880800000000000000000000)) (k 4 7 0x2c4af858a5ecb83c8a3058cb1146628e511d1f 0x4443 : ClosedState 279 (0x8000022008300200022000000800000000000000000, 0x400000088901c0880800000000080000000000))) (br 98 (k 4 6 0x5349495f52c2b433651a9aba865c49afa5bd2f 0x4333 : ClosedState 279 (0x8000022008300200006000000800000000000000000, 0x400000088901e0880800000000000000000000)) (k 5 8 0x9716a5c8ad057cc4ade5688e13256457cd48a5132b79292345f471 0x5323 : ClosedState 279 (0x8000022008300200002000000800000000000000000, 0x400000088901e4880800000000000000000000))))))) (br 67 (br 143 (k 4 6 0x9a85d4bb1a24e89c8cd26ab0929 0x5222 : ClosedState 279 (0x8000022808300200002000000080000000000000000, 0x40000008880080880800800000000000000000)) (br 47 (k 5 9 0x9a95a3c494b0ed983325d5df6ccd7ae65d8d785b49a95acd89aae657d6f 0x5333 : ClosedState 279 (0x8000022008300200002000000080000800000000000, 0x40800008880080880800800000000000000000)) (k 5 10 0x152152a88688a104a4a9176d39a35b4176b99a354415a468e54d44705d9a32b55f 0x4334 : ClosedState 279 (0x8000022008300200002000000080000000000000000, 0x40800008880080880800800000800000000000)))) (br 75 (k 5 7 0xb90a315d970688a11c4bb094ada2742e494a9618a9a9960d14e4534454274949ca3c8a332d1f 0x5223 : ClosedState 279 (0x8000022008300200002000008000000000000000000, 0x40000008880080880800880000000000000000)) (br 101 (k 4 5 0x13abc8ae29615d6f0518cd15d1f 0x4323 : ClosedState 279 (0x8000022008300200022000000000000000000000000, 0x40000008880080880808880000000000000000)) (k 5 8 0x3396f23e29e15dcf2be5ec5ec2debdb5e0cd1ba608ad68c470518ba95ab78668ce1392226e8b915c5f 0x4333 : ClosedState 279 (0x8000022008300200002000000000000000000000000, 0x400000088800a0880808880000000000000000)))))) (br 93 (br 75 (br 168 (k 5 7 0x3449a878897b4e5e8b392516524a979da0b8a4a29e9a9e231eb088a92569cc9 0x4333 : ClosedState 279 (0x9000022008300200000200008000000000000000000, 0x40000008880082880800000000000000000000)) (br 78 (k 4 7 0x4bcd106b12529a1974d57513518aae91515cc9 0x4332 : ClosedState 279 (0x8000022008300200000200048000000000000000000, 0x1000040000008880082880800000000000000000000)) (k 5 9 0x3d44d5250929654e4a493518a7690d03d97a27c3324a4b50ed24a4d4f114d26ad39920769e2648d91e575 0x4323 : ClosedState 279 (0x8000022008300200000200008000000000000000000, 0x1000040000008880082880840000000000000000000)))) (br 67 (br 104 (k 5 8 0xbb96517a92a7e22aa487a9251772e668cc7a7e0f12f4644b39da60a721a35949287c8c945551 0x4334 : ClosedState 279 (0x8000022008300200100200000080000000000000000, 0x40000008880082880808000000000000000000)) (br 110 (k 5 7 0x1991f5112722b42725e93509d384b5078939674b38304a9434ed 0x4443 : ClosedState 279 (0x8000022008300204000200000080000000000000000, 0x40000008880182880808000000000000000000)) (k 5 10 0x1824bd3522a2ea564978ba9515e5250ac9367a8929d26484fc5949791f262648ed26c3b55f0ed384cd 0x4223 : ClosedState 279 (0x8000022008300200000200000080000000000000000, 0x40000008884182880808000000000000000000)))) (br 71 (br 112 (k 5 10 0x6f05ed2f3144987b1dc21411a5f4991a28a8ed16a14d2148a99a2ce14d624e916d29a4c52f31457 0x4323 : ClosedState 279 (0x8000022008300210000200000800000000000000000, 0x40000008880082880808080000000000000000)) (k 5 8 0x345150b38d9892932978ae252669da0992d411a4c8b54542c44c9ea16a3b49499a0b29da45457344f9 0x5332 : ClosedState 279 (0x8000022008300200000200000800000000000000000, 0x40000008890082880808080000000000000000))) (br 43 (k 5 7 0x37432c669f221a768254a31252523e87a85c9dabc8b78992522d53114d22a494275513a4c9 0x5323 : ClosedState 279 (0x8000022008300200000200000000000080000000000, 0x40000008880082880808880000000000000000)) (k 5 7 0x632745e85d5a33269482d42d535135494c91da10d53c7692512519628d3511d6f 0x4323 : ClosedState 279 (0x8000022008300200000200000000000000000000000, 0x40000008880082880808880000080000000000)))))) (br 75 (k 5 7 0x13926a4cafa26a9482d4f109a9724a56d3244a44549a9320de5e89f1153251f 0x5323 : ClosedState 279 (0x8000022008300200000000008000000000000000000, 0x40000008880082a80800000000000000000000)) (br 79 (br 143 (k 4 7 0x264b945427e22c4eaba19cbd08b0a515cc9 0x4226 : ClosedState 279 (0x8000022808300200000000080000000000000000000, 0x40000008880082a80808000000000000000000)) (k 5 9 0x17926a17511664a4a21a17a92bbe53c4783357d2522526490d15c5445753529e29e22a494c915d6f 0x5333 : ClosedState 279 (0x8000022008300200000000080000000000000000000, 0x40800008880082a80808000000000000000000))) (br 112 (br 183 (k 4 6 0xe9a965744348a9352bad1993 0x4226 : ClosedState 279 (0x8008000022008300210000000000000000000000000000, 0x40000008880082a80888000000000000000000)) (br 174 (k 0 0 0x0 0x5222 : ClosedState 279 (0x48000022008300210000000000000000000000000000, 0x8000000040000008880082a80888000000000000000000)) (br 143 (k 5 7 0x22a5895f0e518a2946f03c88a9d229e6695221a4d4b9066a9a4d4625152c457 0x4333 : ClosedState 279 (0x8000022808300210000000000000000000000000000, 0x8040000040000008880082a80888000000000000000000)) (k 4 6 0x25e0a913a9a8bea2a43457 0x4233 : ClosedState 279 (0x8000022008300210000000000000000000000000000, 0x8040000040800008880082a80888000000000000000000))))) (br 76 (k 4 7 0x394a88b16348d08113511a3d5895f457 0x4335 : ClosedState 279 (0x8000022008300200000000010000000000000000000, 0x40000008890082a80888000000000000000000)) (k 5 8 0x654a789a8cd20434e174af9295b44d48a91ac482d535171454b1 0x4335 : ClosedState 279 (0x8000022008300200000000000000000000000000000, 0x40000008890082a80898000000000000000000))))))))) (br 179 (br 95 (br 97 (br 143 (k 4 8 0x5c9ca4345eaa2ba815ca305495115ccb53453539 0x3223 : ClosedState 279 (0x800000022808300200002800000000000000000000000, 0x8000040000008880080080800000000000000000000)) (br 183 (k 5 7 0xca88f03faea44418a47a4ad389285b463cf79c75458b4bc87 0x5444 : ClosedState 279 (0x8800000022008300200002800000000000000000000000, 0x8000040800008880080080800000000000000000000)) (k 5 7 0x29a62869d3d28253ca6ada13d4bc222c58992e41baa6a1a18b4bc4c94d58551 0x4332 : ClosedState 279 (0x800000022008300200002800000000000000000000000, 0x8008000040800008880080080800000000000000000000)))) (br 43 (br 118 (br 81 (k 4 6 0x52cae9390dd32a2645daa224a5354f 0x5332 : ClosedState 279 (0x800000022008300600000800200000000080000000000, 0x8000040000008880082080800000000000000000000)) (br 151 (k 5 7 0x1522a2504a693a23c544a697616369c132ca9b90a914a275895456f 0x5444 : ClosedState 279 (0x8000000a2008300600000800000000000080000000000, 0x8000040000008880082080a00000000000000000000)) (k 5 6 0x929392144c819a318fe3384e4a885da4a6882e5253348f 0x4223 : ClosedState 279 (0x800000022008300600000800000000000080000000000, 0x80000c0000008880082080a00000000000000000000)))) (br 124 (k 4 6 0x34453c5aa964e5150335412953d 0x5444 : ClosedState 279 (0x800000022008310200000800000000000080000000000, 0x8000040000008c80082080800000000000000000000)) (k 5 8 0x3442de68af61115742643452f45431466a9a11a14129642ade29a15d2a2a693a33561494c9 0x4323 : ClosedState 279 (0x800000022008300200000800000000000080000000000, 0x8000040000018c80082080800000000000000000000)))) (br 67 (br 168 (k 5 8 0x9d4bced04e91e13209d4bc9cb167689797a6886e876925584c9 0x4233 : ClosedState 279 (0x801000022008300200000800000080000000000000000, 0x8000040000008880082080800000000080000000000)) (k 5 9 0x29a9790d0a09da4786882a48515a5e8c99bb16f21a23da1111272c5866aea7685352f3256d 0x4323 : ClosedState 279 (0x800000022008300200000800000080000000000000000, 0x9000040000008880082080800000000080000000000))) (br 51 (k 5 6 0x69c3b58f05e8f93356d08f05ec189c8a69395b4141434bd5451f 0x5323 : ClosedState 279 (0x800000022008300200000800000000008000000000000, 0x8000040000008880082080800080000080000000000)) (k 5 8 0x5449d29acaa5e7689296f3242f423c272768b12ec8f9a209297628d6132497 0x5333 : ClosedState 279 (0x800000022008300200000800000000000000000000000, 0x8000040000008880082080800080008080000000000)))))) (br 87 (br 193 (br 167 (k 3 6 0x14d58c4955173cbb95f 0x4332 : ClosedState 279 (0x2000800800022008300200000008000000000000000000000, 0x8000040000008880080880800000000000000000000)) (br 69 (br 112 (k 4 9 0x23cc51968a9412bab088a9720bd5350d 0x5222 : ClosedState 279 (0x2000800000022008300210000008000200000000000000000, 0x8800040000008880080880800000000000000000000)) (k 5 11 0x5cabe15d4942ba469720f55340cb58d4d0cb4fc15a294c5a5e28d51494ae9e2648bd 0x4222 : ClosedState 279 (0x2000800000022008300200000008000200000000000000000, 0x8800040000008890080880800000000000000000000))) (br 195 (br 166 (k 5 10 0xa315c99162659c2304628bd1951250438d6568cb3c4c9 0x4323 : ClosedState 279 (0xa000800400022008300200000008000000000000000000000, 0x8800040000008880080880800200000000000000000)) (k 5 8 0x595894bc86aa24c40d1444b117a9e84bd510a8a4a648e51c20e52a25745732d41 0x5222 : ClosedState 279 (0xa000800000022008300200000008000000000000000000000, 0x8c00040000008880080880800200000000000000000))) (k 4 6 0x2b9c26585ea724443c52f 0x3223 : ClosedState 279 (0x2000800000022008300200000008000000000000000000000, 0x8000008800040000008880080880800200000000000000000))))) (br 143 (k 5 7 0xae57ccb0872be0d9abe61815ccb3850d53417d345151ba53539 0x4332 : ClosedState 279 (0x800000022808300200000008000000000000000000000, 0x2000008000040000008880080880800000000000000000000)) (br 93 (br 43 (k 5 7 0xe123c4546ea5e0b918a64a4a18a2825443d4929e2584c90b4939534ae811a5887926515384cb 0x4323 : ClosedState 279 (0x800000022008300200000208000000000080000000000, 0x2000008000040800008880080880800000000000000000000)) (k 5 8 0xd632c1ec8f08f0534e1585930419a2374c986b4bc8704399238477 0x5323 : ClosedState 279 (0x800000022008300200000208000000000000000000000, 0x2000008000040800008880080880800000000080000000000))) (br 233 (br 63 (br 112 (k 4 5 0x458bb8cb574a787294d14d434c3 0x4444 : ClosedState 279 (0x20000000000000800000022008300210000008000008000000000000000, 0x2000008000040800008880080a80800000000000000000000)) (k 5 10 0xa88a79862e415a928dd324628072b1697aa24f4c3192ca83946e98624a24262832d2518a78992a68bd 0x5222 : ClosedState 279 (0x20000000000000800000022008300200000008000008000000000000000, 0x2000008000040800008890080a80800000000000000000000))) (k 4 5 0xc90c9946628ae1863848f 0x4222 : ClosedState 279 (0x20000000000000800000022008300200000008000000000000000000000, 0x2000008000040800008880080a80800008000000000000000))) (k 3 4 0x31429a62b261863848f 0x4233 : ClosedState 279 (0x800000022008300200000008000000000000000000000, 0x20000000002000008000040800008880080a80800000000000000000000)))))) (br 97 (br 67 (br 151 (k 5 6 0x7897574d6f017cf12edb31ef1c30a895a1add31fd8b 0x4443 : ClosedState 279 (0x8000000a2008300200002000000080000000000000000, 0x8000040000008880080888800000000000000000000)) (br 221 (k 5 8 0x14d06e86b1fc5d88f5b41caa693938421aba82b44a8fec58146ba9ba2846888f3c551 0x4334 : ClosedState 279 (0x20000000000800000022008300200002000000080000000000000000, 0x80000c0000008880080888800000000000000000000)) (br 211 (br 53 (k 5 9 0x1510c4a7a5056f29ae988897570c16d2a25344d2b45d8fe38662d5f 0x4443 : ClosedState 279 (0x80000000800000022008300200002000000080020000000000000, 0x200000000000080000c0000008880080888800000000000000000000)) (k 5 7 0x792b450a9a4e428c5a8a10a89615bc4e51f23414b3956f0c49caa69393848f 0x4334 : ClosedState 279 (0x80000000800000022008300200002000000080000000000000000, 0x200000000000080000c0000008880080888800000020000000000000))) (k 3 4 0x68aa23848f 0x4444 : ClosedState 279 (0x800000022008300200002000000080000000000000000, 0x200800000000080000c0000008880080888800000000000000000000))))) (br 75 (br 143 (k 4 6 0x72b1e14d2822a2534a3434cb14d17a3b539 0x4334 : ClosedState 279 (0x800000022808300200002000008000000000000000000, 0x8000040000008880080888800080000000000000000)) (br 101 (k 5 7 0x548bd15d21a0f2a68bb97a2987295128c21aa593d13927a53c1ea494b90bd4354b1fd97 0x5223 : ClosedState 279 (0x800000022008300200022000008000000000000000000, 0x8000040800008880080888800080000000000000000)) (k 5 7 0x584394689462ec3445093216225e495970234992be314bb3448f 0x4323 : ClosedState 279 (0x800000022008300200002000008000000000000000000, 0x80000408000088800a0888800080000000000000000)))) (br 43 (br 175 (k 3 4 0x3b47a8b509c94d6cccb 0x4444 : ClosedState 279 (0x880000022008300200002000000000000080000000000, 0x8000040000008880080888808080000000000000000)) (k 5 11 0x32c9c98a3841252224e4792e4534cd03c9a23955116a26258492832a9a4e4c5062a9a162328b5385a7 0x4223 : ClosedState 279 (0x800000022008300200002000000000000080000000000, 0x88000040000008880080888808080000000000000000))) (k 5 7 0x7080e169c7f74d2f2be2ea1512647089cabed38635514bd97 0x4334 : ClosedState 279 (0x800000022008300200002000000000000000000000000, 0x8000040000008880080888808080000080000000000))))) (br 93 (br 67 (br 195 (k 5 9 0xd9b7629ac986554d1951ba4c5512da57cc98a6834464aa257cf16cd2f 0x4222 : ClosedState 279 (0x8000800000022008300200000200000080000000000000000, 0x8000040000008880082888800000000000000000000)) (k 5 7 0x11e3c5b30624f15359301c241b4e4789cae631214d5b4f164ddb 0x4335 : ClosedState 279 (0x800000022008300200000200000080000000000000000, 0x8000008000040000008880082888800000000000000000000))) (br 75 (br 168 (k 5 6 0x3d8cb434bd18d18132ab09da1da24a504f123e584c9 0x4222 : ClosedState 279 (0x801000022008300200000200008000000000000000000, 0x8000040000008880082888800080000000000000000)) (k 5 6 0x688c91da53c324af88698a18aa7aea065aba4683254d3149d 0x4332 : ClosedState 279 (0x800000022008300200000200008000000000000000000, 0x9000040000008880082888800080000000000000000))) (br 43 (k 5 9 0x8a9390b508d264cb09e94f57ccd0b915f0d9abe594bea7215126525344ed0ed21a046932a6939454e1 0x5323 : ClosedState 279 (0x800000022008300200000200000000000080000000000, 0x8000040000008880082888808080000000000000000)) (k 1 1 0xe1 0x3223 : ClosedState 279 (0x800000022008300200000200000000000000000000000, 0x8000040000008880082888808080000080000000000))))) (br 75 (br 43 (k 5 7 0x2825c8be9392825445c93209d16a9287a8534a916a929e20a5ada575252e4c9 0x4335 : ClosedState 279 (0x800000022008300200000000008000000080000000000, 0x8000040000008880082a88800000000000000000000)) (k 5 6 0x5c85c9921252e4868505752be2e97a1514543a4bd14a3251f 0x4333 : ClosedState 279 (0x800000022008300200000000008000000000000000000, 0x8000040000008880082a88800000000080000000000))) (br 124 (k 4 6 0x2d46307e57c2daa08a78b54544e4f50a94f457 0x4223 : ClosedState 279 (0x800000022008310200000000000000000000000000000, 0x8000040000008880082a88808000000000000000000)) (k 5 9 0x8a94d2be2b83b87b05c9ca189504b08394a95350d1ad31229a97a2a2ba4e42945a4b1534c515ce1 0x4334 : ClosedState 279 (0x800000022008300200000000000000000000000000000, 0x8000040000018880082a88808000000000000000000)))))))) (br 187 (br 67 (br 95 (br 151 (k 5 8 0xb685d56d0e562cbca9613f5b49aac22b25242b2a0860d11186a59495b4292564e54d49d 0x4222 : ClosedState 279 (0x800000000a2008300200000800000080000000000000000, 0x808000040000008880080080800000000000000000000)) (k 5 8 0x4456f26c04d9da608d3a222960fe5e8c34956d0dd4d467 0x4332 : ClosedState 279 (0x80000000022008300200000800000080000000000000000, 0x8080000c0000008880080080800000000000000000000))) (br 93 (k 5 8 0x8fa82b78748d78e94ec6acb99252529f9461da2de304371bb30c7b1490ee6bd2f 0x4443 : ClosedState 279 (0x80000000022008300200000200000080000000000000000, 0x808000040000008880080880800000000000000000000)) (br 97 (k 4 7 0x25e28252c584a4a5e238a094925e52daf0c147c6b 0x4332 : ClosedState 279 (0x80000000022008300200002000000080000000000000000, 0x808000040000008880080a80800000000000000000000)) (k 5 7 0x1593751f2f415c25e35b1664808e57d8b35e3583853947cd1 0x4323 : ClosedState 279 (0x80000000022008300200000000000080000000000000000, 0x808000040000008880082a80800000000000000000000))))) (br 75 (br 101 (br 211 (k 4 7 0x2ba1251864a5971fd4b0b197e53d41 0x4443 : ClosedState 279 (0x80000080000000022008300200020000008000000000000000000, 0x808000040000008880080080800080000000000000000)) (br 43 (k 5 8 0xc54a54b65c28c9ca3e057d35282be97226a949f229e5042ba9aac224a574f11254a4c9 0x4223 : ClosedState 279 (0x80000000022008300200020000008000000080000000000, 0x80000000808000040000008880080080800080000000000000000)) (k 4 7 0x1423a47f23e2965e85e8bb1bc57cc3 0x5323 : ClosedState 279 (0x80000000022008300200020000008000000000000000000, 0x80000000808000040000008880080080800080000080000000000)))) (br 100 (k 5 8 0x172a585ea829791104d45e8992e45a4cba52a5874894a962c26756350525 0x4444 : ClosedState 279 (0x80000000022008300200010000008000000000000000000, 0x8080000400000088800a0080800080000000000000000)) (br 108 (k 3 5 0x30c62c8697a5f8bb 0x4332 : ClosedState 279 (0x80000000022008300201000000008000000000000000000, 0x8080000400000088800b0080800080000000000000000)) (k 5 8 0x296978a308f946618b69412ca4542da594ae9da9c82ecbd1869282bab093a4a426d79444d1 0x4222 : ClosedState 279 (0x80000000022008300200000000008000000000000000000, 0x8080000400000088810b0080800080000000000000000))))) (br 59 (br 95 (br 118 (k 4 4 0x9925226a4e4dd0649464bc57 0x4323 : ClosedState 279 (0x80000000022008300600000800000000800000000000000, 0x808000040000008880080080808080000000000000000)) (k 5 9 0x2c232d351ca1ba4546285753522a4c82daa094b2bab785689f98ab08282b6ad257529494c9 0x4223 : ClosedState 279 (0x80000000022008300200000800000000800000000000000, 0x808000040000008c80080080808080000000000000000))) (br 87 (k 5 8 0xd628c978314cb0c514625e659c22ea1ba88852d7918a306274a349460d2f32457 0x5323 : ClosedState 279 (0x80000000022008300200000008000000800000000000000, 0x808000040000008880080880808080000000000000000)) (br 101 (k 5 7 0x1155bc14f274f12c24a429ea595d094ada575415bcc9 0x4443 : ClosedState 279 (0x80000000022008300200020000000000800000000000000, 0x808000040000008880080888808080000000000000000)) (k 5 8 0x28c978e90a325e4a4748ae182504888e90b51da5192f5bcc9 0x4443 : ClosedState 279 (0x80000000022008300200000000000000800000000000000, 0x8080000400000088800a0888808080000000000000000))))) (br 95 (br 154 (k 4 6 0x12f394c318225e5849c9ba09930cd9 0x4334 : ClosedState 279 (0x80000000422008300200000800000000000000000000000, 0x808000040000008880080080808080800000000000000)) (br 182 (br 77 (k 3 4 0x75252768bd 0x4443 : ClosedState 279 (0x84000000022008300200000800020000000000000000000, 0x808000440000008880080080808080800000000000000)) (k 5 11 0x5e8ed60c24a66861939374728d62c28f87684344e97a318524a593b17a4e8b90b92948692930c7f 0x4335 : ClosedState 279 (0x84000000022008300200000800000000000000000000000, 0x808000440000008880080080828080800000000000000))) (k 4 6 0x1da494868ae18c2c29d94b15d22a5958b1bf26d7b 0x4334 : ClosedState 279 (0x80000000022008300200000800000000000000000000000, 0x4808000440000008880080080808080800000000000000)))) (br 87 (k 5 7 0x64d1121a09c962658a347c2be68847cd12f4149274dd1a26184bc9c9153444bcc33858b 0x4323 : ClosedState 279 (0x80000000022008300200000008000000000000000000000, 0x808000040000008880080880808080800000000000000)) (k 4 6 0x4e90d11cdd029e669727c84359730ccb 0x5444 : ClosedState 279 (0x80000000022008300200000000000000000000000000000, 0x808000040000008880080888808080800000000000000))))))) (br 195 (br 67 (br 93 (br 151 (k 4 6 0x9889888f60d511350e971d5f0b495f3c53f 0x4335 : ClosedState 279 (0x80000000000a2008300200000200000080000000000000000, 0x80808000040000008880080080800000000000000000000)) (br 81 (k 4 5 0xd39614fc2da4955d0929d211e4d5a75456f 0x4443 : ClosedState 279 (0x8000000000022008300200000200200080000000000000000, 0x808080000c0000008880080080800000000000000000000)) (k 5 7 0x29a1c2d3888868aa25842dab0b26b789e89e94d3344d4e157c8f 0x4443 : ClosedState 279 (0x8000000000022008300200000200000080000000000000000, 0x808080000c0000008880080080a00000000000000000000)))) (br 97 (br 151 (k 5 8 0x62c6b11ed5abe16d1ab346a891e0ad0ad45472b8e23c23d3d57d6f 0x4333 : ClosedState 279 (0x80000000000a2008300200002000000080000000000000000, 0x80808000040000008880080280800000000000000000000)) (k 5 9 0x23d5108f57c15a8f823c8fabe58c23e6055f2c656b4e28d4d0a8ac616d504a893d5bd11 0x5444 : ClosedState 279 (0x8000000000022008300200002000000080000000000000000, 0x808080000c0000008880080280800000000000000000000))) (k 4 7 0x47cbd12f32427aaf86ec1c247a5e35b0647cd1 0x5223 : ClosedState 279 (0x8000000000022008300200000000000080000000000000000, 0x80808000040000008880082280800000000000000000000)))) (br 87 (k 5 8 0x5c88a93d18ab099609a9464f92f14f1832e6518585634bc573240658c9534b0b0651858d614bce1 0x4323 : ClosedState 279 (0x8000000000022008300200000008000000000000000000000, 0x80808000040000008880080080800080000000000000000)) (br 93 (k 5 10 0x1d22c29795d314e10584a69464bced05442545ca6a1586328c24a454e932c5352f3249f 0x5323 : ClosedState 279 (0x8000000000022008300200000200000000000000000000000, 0x80808000040000008880080088800080000000000000000)) (br 79 (k 5 8 0x23c53c571151ea5049eade06549893aa895d5bc13a4c4a915cc9 0x4444 : ClosedState 279 (0x8000000000022008300200000000080000000000000000000, 0x80808000040000008880080288800080000000000000000)) (k 5 7 0x74a9e5244d4152a894f15c9906f10d22a74813aa8a6a534265154bce1 0x4226 : ClosedState 279 (0x8000000000022008300200000000000000000000000000000, 0x80808000040000008880080288880080000000000000000)))))) (br 75 (br 203 (br 101 (br 97 (br 165 (k 5 7 0x43457cc55d42a45c8c786290d69c531463f869c7517d21a4c8af8c54a457 0x4222 : ClosedState 279 (0x800000000200022008300200022000008000000000000000000, 0x8080808000040000008880080080800000000000000000000)) (k 5 7 0x13d13d4e418a9a88f4bd5f0baa921754d53d58c4854f 0x4223 : ClosedState 279 (0x800000000000022008300200022000008000000000000000000, 0x8080808200040000008880080080800000000000000000000))) (br 94 (k 4 6 0xa5857d3d15f2c6a882c6928fea589293553c7b 0x4323 : ClosedState 279 (0x800000000000022008300200020400008000000000000000000, 0x8080808000040000008880082080800000000000000000000)) (k 5 9 0x296a79321352649e97227a948a58a794b2c657d351355b44d4929e24a4c9 0x4334 : ClosedState 279 (0x800000000000022008300200020000008000000000000000000, 0x8080808000040000008880082480800000000000000000000)))) (br 97 (k 5 9 0x15f5fc9782e494a964e49794614b2e494a222f89a89a89952c2e52f22206295157d392964442c52f3448f 0x4333 : ClosedState 279 (0x800000000000022008300200002000008000000000000000000, 0x80808080000400000088800a0080800000000000000000000)) (k 5 8 0x10d2c4d1097ada3b4929923c89d12513925e6885192f32551 0x5333 : ClosedState 279 (0x800000000000022008300200000000008000000000000000000, 0x80808080000400000088800a2080800000000000000000000)))) (br 93 (br 167 (k 5 7 0x32cafaba0f121aa68172bc992365355d40c62c25b5cf60d51 0x5223 : ClosedState 279 (0x800022008300200000200008000000000000000000, 0x808080808000040000008880080080800000000000000000000)) (k 5 9 0x2daacafe05ed3d2ba22aa89a24785e45e5396ac1da30d4d27a6ad755fd5f0358cb5fd73 0x4335 : ClosedState 279 (0x22008300200000200008000000000000000000, 0x808080808800040000008880080080800000000000000000000))) (br 73 (k 0 0 0x0 0x5223 : ClosedState 279 (0x2200830020000000000a000000000000000000, 0x808080808000040000008880080280800000000000000000000)) (br 193 (br 53 (k 5 7 0x15d08a9a229e318873e40a791e688c676810ea5a5e4a4c9 0x5333 : ClosedState 279 (0x2000000000022008300200000000008000020000000000000, 0x808080808000040000008880080280802000000000000000000)) (k 5 7 0xa78a50b6a9e6483a453c6319628cf914d22a5744bd25324bf 0x5444 : ClosedState 279 (0x2000000000022008300200000000008000000000000000000, 0x808080808000040000008880080280802000020000000000000))) (br 63 (br 233 (k 5 8 0x30c15c318c32fd6309293618c658c363c06328c6197ea7973 0x5223 : ClosedState 279 (0x20000000000000000000022008300200000000008008000000000000000, 0x80a080808000040000008880080280802000000000000000000)) (br 101 (k 5 9 0x17f29e2fc27a2e45f98617e5e94f3941e257cbd0ad3245b4af986ba853d6331e5cd51 0x3223 : ClosedState 279 (0x22008300200020000008008000000000000000, 0x2000000080a080808000040000008880080280802000000000000000000)) (k 4 5 0x5ca5eb195f0978c612f16323c4b30cbf 0x4443 : ClosedState 279 (0x22008300200000000008008000000000000000, 0x2000000080a0808080000400000088800a0280802000000000000000000)))) (k 3 4 0x6891e4bc63 0x4335 : ClosedState 279 (0x22008300200000000008000000000000000000, 0x80a080808000040000008880080280802008000000000000000))))))) (k 0 0 0x0 0x5222 : ClosedState 279 (0x22008300200000000000000000000000000000, 0x8080808000040000008880080080808000000000000000000)))))))
  have closedCube4 : ClosedState 279 (0x22008300200000080000000000000000000000, 0x40000008880080000000000000000000000000) :=
    (br 83 (br 112 (br 134 (k 5 8 0x51aa2564335415bc9f8bd85885a4c560d3f534132ac8b119a31557 0x4333 : ClosedState 279 (0x2200c300210000080800000000000000000000, 0x40000008880080000000000000000000000000)) (k 5 8 0xb1858a7e1494c4628628f2668282b794d272c185eab29a855d35161534584cd09d17a19a478a156515 0x4333 : ClosedState 279 (0x22008300210000080800000000000000000000, 0x40004008880080000000000000000000000000))) (br 108 (br 134 (k 4 6 0x4d462ade5353b09fa9a5bc1124fcbf55cbd 0x4333 : ClosedState 279 (0x2200c300201000080800000000000000000000, 0x40000008890080000000000000000000000000)) (br 176 (k 4 5 0x2c62c62fcac93214d3153b 0x4444 : ClosedState 279 (0x100000022008300201000080800000000000000000000, 0x40004008890080000000000000000000000000)) (br 92 (k 4 8 0x27ab89350c54ec262ba85056327e544acb16314bd 0x4444 : ClosedState 279 (0x22008300201000180800000000000000000000, 0x100000040004008890080000000000000000000000000)) (k 5 7 0x2c618358d2513502f5250f2c5a7a2a22a255cac94a27a494792756f 0x5323 : ClosedState 279 (0x22008300201000080800000000000000000000, 0x100000040004008890080100000000000000000000000))))) (br 102 (br 171 (k 5 8 0xa69751295244a4534a492923d9d14d2923e4c50c8a9a9890d 0x4334 : ClosedState 279 (0x8000022008300200040080800000000000000000000, 0x40000008891080000000000000000000000000)) (br 159 (k 4 7 0x2e694b3a2c2494b6b1643462858caca2249597 0x4233 : ClosedState 279 (0x8022008300200040080800000000000000000000, 0x8000040000008891080000000000000000000000000)) (br 183 (k 5 9 0x24a2ea2525c4ac93aaea7a05956d1292ba595a562d6108f1755b5110c349541 0x4222 : ClosedState 279 (0x8000000022008300200040080800000000000000000000, 0x8008040000008891080000000000000000000000000)) (br 177 (k 5 8 0x1493160baa52a693b2b2d385953d18b2c2a08c50505955854913118aa6b0e1314449d862d2952597 0x4223 : ClosedState 279 (0x200000022008300200040080800000000000000000000, 0x8008008040000008891080000000000000000000000000)) (k 2 2 0x5357f 0x4332 : ClosedState 279 (0x22008300200040080800000000000000000000, 0x8208008040000008891080000000000000000000000000)))))) (k 5 9 0x9496a7c829253563484c5086aea094881262238b793121aba9165f8a696f484bd 0x4333 : ClosedState 279 (0x22008300200000080800000000000000000000, 0x400000088910c0000000000000000000000000))))) (br 95 (br 183 (br 160 (br 102 (k 5 8 0x11ec28c90585991ca574732745d4618435612b292b4a17524a58cb091e4356d 0x4444 : ClosedState 279 (0x8000010022008300200040880000000000000000000000, 0x40000008880080000800000000000000000000)) (br 108 (k 5 6 0x15d27a0398632753d1e469c5e80e64d97a7484949b285ad 0x4443 : ClosedState 279 (0x8000010022008300201000880000000000000000000000, 0x400000088800c0000800000000000000000000)) (br 100 (k 3 3 0x1312b45d525 0x4323 : ClosedState 279 (0x8000010022008300200010880000000000000000000000, 0x400000088810c0000800000000000000000000)) (br 101 (k 5 9 0x4e9d22d413aba869c8b18c18c7f2f4116d0823c0f24d93a21408e4e9161fda75d4e5 0x4323 : ClosedState 279 (0x8000010022008300200020880000000000000000000000, 0x400000088810d0000800000000000000000000)) (k 3 4 0x438c5a5e23c4a525 0x5223 : ClosedState 279 (0x8000010022008300200000880000000000000000000000, 0x400000088810f0000800000000000000000000)))))) (br 168 (br 171 (k 4 4 0x11521a26a618ca9611954d525 0x4334 : ClosedState 279 (0x8009000022008300200000880000000000000000000000, 0x10040000008880080000800000000000000000000)) (k 5 7 0x88818a239161354bcb08e661818cc54945843244d4f95d45d4629861952c29a9322ea0c532535495a7 0x5333 : ClosedState 279 (0x8001000022008300200000880000000000000000000000, 0x8010040000008880080000800000000000000000000))) (br 158 (k 4 7 0x1b72d492833529030d2926a2c57569d5d 0x4335 : ClosedState 279 (0x8000004022008300200000880000000000000000000000, 0x1010040000008880080000800000000000000000000)) (br 157 (k 5 6 0x1861cabc93506188b654bcaae1923343951108b55d5d 0x4233 : ClosedState 279 (0x8000002022008300200000880000000000000000000000, 0x1014040000008880080000800000000000000000000)) (k 5 6 0x5e843581364574628ac9755b410e23cc3644e5131252604c9 0x5332 : ClosedState 279 (0x8000000022008300200000880000000000000000000000, 0x1016040000008880080000800000000000000000000)))))) (br 171 (k 0 0 0x0 0x5222 : ClosedState 279 (0x8000022008300200000880000000000000000000000, 0x8000000040000008880080000800000000000000000000)) (br 63 (k 5 9 0x27e12527a4584954d1862f29d892a7ebfb4e1ca04e98a9a90d2643982c274c630e69fa4a30d77 0x4335 : ClosedState 279 (0x22008300200000880000008000000000000000, 0x8008000040000008880080000800000000000000000000)) (k 5 8 0x5dd6327e0cd1253253f1cc5180c55348b5fcbb9b70bd83 0x3223 : ClosedState 279 (0x22008300200000880000000000000000000000, 0x8008000040000008880080000800008000000000000000))))) (br 101 (br 183 (br 158 (br 186 (k 5 10 0x654c4b2e1952c6cb986af85e8c308b32a4843c89d262c38a098369d5119508f69d5d 0x5323 : ClosedState 279 (0x48000004022008300200020080000000000000000000000, 0x40000008880080800800000000000000000000)) (k 5 9 0x306d3997026ce9495b70caa22564c496111e19d11e979865755f 0x4334 : ClosedState 279 (0x8000004022008300200020080000000000000000000000, 0x40000000040000008880080800800000000000000000000))) (br 160 (br 186 (k 5 7 0x3a45096d15d16d5458715d2a22c2ac9632da19a6249a9516bda7 0x5323 : ClosedState 279 (0x48000010022008300200020080000000000000000000000, 0x4040000008880080800800000000000000000000)) (k 5 8 0x585a70929d230a668c19296242f53512f08f3356d68458cac8564e52a2c895d15d58499 0x5323 : ClosedState 279 (0x8000010022008300200020080000000000000000000000, 0x40000004040000008880080800800000000000000000000))) (br 168 (br 151 (br 146 (k 4 8 0x5e8c92e2cb864b0eba8ca96d31467499 0x4222 : ClosedState 279 (0x80010000a6008300200020080000000000000000000000, 0x14040000008880080800800000000000000000000)) (k 5 7 0x65cd185e932bc822c37b46584c3454047b3ac393219513a5659730d35 0x5222 : ClosedState 279 (0x80010000a2008300200020080000000000000000000000, 0x14044000008880080800800000000000000000000))) (k 2 2 0x4345e535 0x4333 : ClosedState 279 (0x8001000022008300200020080000000000000000000000, 0x140c0000008880080800800000000000000000000))) (k 3 6 0x2c42c25b4c093168d2f 0x5323 : ClosedState 279 (0x8000000022008300200020080000000000000000000000, 0x1014040000008880080800800000000000000000000))))) (br 93 (br 134 (k 4 6 0x26a1d22c4baa9a0e9494ae8ca9322d53f 0x4444 : ClosedState 279 (0x2200c300200020280000000000000000000000, 0x8000000040000008880080800800000000000000000000)) (br 148 (k 4 5 0x5743349a92555c2ba6693d1774953f 0x4334 : ClosedState 279 (0x32008300200020280000000000000000000000, 0x8000000040004008880080800800000000000000000000)) (br 176 (k 5 8 0x9792131474861d5f1152ba33492aae4785a89aaee5042d45349a932494a0b2a5649d 0x4335 : ClosedState 279 (0x100000022008300200020280000000000000000000000, 0x8000000050004008880080800800000000000000000000)) (k 5 7 0xaeabe25e5d43baae16a3d46695d0992725749a92555c8f 0x4323 : ClosedState 279 (0x22008300200020280000000000000000000000, 0x8100000050004008880080800800000000000000000000))))) (br 43 (br 203 (k 5 8 0x2a224a0b5654bca9294ac613554461c4e92952486816323d7530c86a7aaf8b689a9255f44d466a5243557 0x5332 : ClosedState 279 (0x800000000000022008300200020080000000000080000000000, 0x8000000040000008880080a00800000000000000000000)) (k 5 11 0x11129a585df23d87032a9e8c4a9ac3bbeaf9732eec1957 0x5123 : ClosedState 279 (0x22008300200020080000000000080000000000, 0x800008000000040000008880080a00800000000000000000000))) (br 63 (br 203 (k 5 7 0x18a94a922be58d5114927e4e42faafa5e4585245257558c4bc86abe61826ab190d54525 0x4444 : ClosedState 279 (0x800000000000022008300200020080000008000000000000000, 0x8000000040000008880080a00800000000080000000000)) (k 5 8 0x15f2e61413a4bf9af5dc0a6afedf85d4928f615d5349e8a6ddac657da7 0x4323 : ClosedState 279 (0x22008300200020080000008000000000000000, 0x800008000000040000008880080a00800000000080000000000))) (k 5 8 0x1511b753429ac3aba15d4f4b557c50422d87050a7acb85894135e6eccb91eb1977 0x4223 : ClosedState 279 (0x22008300200020080000000000000000000000, 0x8000000040000008880080a00800008000080000000000)))))) (br 59 (br 100 (br 148 (k 4 6 0x55c2aeba98a242a685b57509f98a5645649d57525 0x4332 : ClosedState 279 (0x32008300200010080000000800000000000000, 0x400000088800a0800800000000000000000000)) (br 176 (k 5 7 0x9d1814bc7d2b415d28d7525e62a6a0ae93a32a5dcc195abc85449faea2e260d2f31525 0x4443 : ClosedState 279 (0x100000022008300200010080000000800000000000000, 0x500000088800a0800800000000000000000000)) (br 183 (br 154 (k 5 8 0x9d18aca959544099675514bc24a978654bbb3a574b6aea56557 0x4334 : ClosedState 279 (0x8000000422008300200010080000000800000000000000, 0x1000000500000088800a0800800000000000000000000)) (k 4 6 0xa08bc93b45409d5c49b0ad0bab2ab6a8257525 0x4332 : ClosedState 279 (0x8000000022008300200010080000000800000000000000, 0x1000004500000088800a0800800000000000000000000))) (k 3 4 0xaea4a4e915 0x4233 : ClosedState 279 (0x22008300200010080000000800000000000000, 0x81000000500000088800a0800800000000000000000000))))) (br 108 (br 134 (k 0 0 0x0 0x4333 : ClosedState 279 (0x2200c300201000080000000800000000000000, 0x400000088800b0800800000000000000000000)) (br 176 (k 5 7 0x14d454928b90ad29a56490af213524a5352f3144f4e9 0x4444 : ClosedState 279 (0x100000022008300201000080000000800000000000000, 0x400040088800b0800800000000000000000000)) (k 5 8 0x4bc2f29a925544564494e9504ae8294b9142142319714f56f 0x5333 : ClosedState 279 (0x22008300201000080000000800000000000000, 0x1000000400040088800b0800800000000000000000000)))) (k 5 8 0x2924fc2de4c92955c5749c94d09fa9a5186254d16a7484d4535155852f384c5 0x5323 : ClosedState 279 (0x22008300200000080000000800000000000000, 0x400000088810b0800800000000000000000000)))) (br 71 (br 112 (br 102 (k 4 8 0xb1a92c384a54d2b229a3c94130cae8b5 0x5332 : ClosedState 279 (0x22008300210040080000800000000000000000, 0x400000088800a0800800000800000000000000)) (br 98 (k 5 7 0x14d1f229a58855ca8a6a2de3125b551454a6a5e09d544454bca9a2d4e9 0x5223 : ClosedState 279 (0x22008300210004080000800000000000000000, 0x400000088800e0800800000800000000000000)) (k 5 6 0x2821ca5a48aa9a12a2d472ab20ad4d4544aba2a5352f 0x4333 : ClosedState 279 (0x22008300210000080000800000000000000000, 0x400000088800e4800800000800000000000000)))) (br 102 (br 97 (br 60 (k 3 3 0xb494913b125584c5 0x3223 : ClosedState 279 (0x22008300200042080000801000000000000000, 0x400000088900a0800800000800000000000000)) (br 90 (k 4 6 0x159252161574ab894959282b18a093d5d455 0x4444 : ClosedState 279 (0x220083002000420c0000800000000000000000, 0x400000088900a0800800001800000000000000)) (k 5 7 0x504acade32e9d81629ea5e346a6abe1615249494d55c504a69591293148d 0x4444 : ClosedState 279 (0x22008300200042080000800000000000000000, 0x400000088900a0840800001800000000000000)))) (br 146 (k 4 6 0xb1ab216161d412ae18319460c8d32e9f94d 0x5333 : ClosedState 279 (0x26008300200040080000800000000000000000, 0x400000088900a2800800000800000000000000)) (br 174 (k 4 6 0x1492d2252468b9187172a08b5 0x4223 : ClosedState 279 (0x40000022008300200040080000800000000000000000, 0x440000088900a2800800000800000000000000)) (k 5 8 0x584b1ade5341755b56f2c6c3827ab79575d421c790298571953325d4554f5630b18d2ac29e90d4fcb5 0x4333 : ClosedState 279 (0x22008300200040080000800000000000000000, 0x400000440000088900a2800800000800000000000000))))) (br 97 (br 171 (k 4 7 0x16f0cbaea2f6979592522e493 0x4444 : ClosedState 279 (0x8000022008300200002080000800000000000000000, 0x400000088900e0800800000800000000000000)) (k 5 8 0x564c49295340f2a692f61ccb84f4ac92969c26aa893d0d1afac3a5eaf82652f10e5644bd4112f4f56f 0x5323 : ClosedState 279 (0x22008300200002080000800000000000000000, 0x80000400000088900e0800800000800000000000000))) (k 4 7 0x4caa20bea924d595262ab93f 0x4233 : ClosedState 279 (0x22008300200000080000800000000000000000, 0x400000088900e2800800000800000000000000))))) (br 183 (br 158 (br 102 (k 4 5 0x8883c96a316565250b8b162c2316bdb5e5b541 0x5444 : ClosedState 279 (0x8000004022008300200040080000000000000000000000, 0x400000088800a0800800800800000000000000)) (k 5 9 0x494a5204868b513a57c505710ac95f2827482a2e399762cba95f4bcbd 0x4335 : ClosedState 279 (0x8000004022008300200000080000000000000000000000, 0x400000088800e0800800800800000000000000))) (br 160 (br 227 (k 5 8 0x2a20caa4a3d58b1d2574d916316d1255845855d62ccd 0x4444 : ClosedState 279 (0x800000000008000010022008300200000080000000000000000000000, 0x40400000088800a0800800800800000000000000)) (k 5 8 0xaeaea66819a9293521a395596dc064aea9aac23a5af 0x4333 : ClosedState 279 (0x8000010022008300200000080000000000000000000000, 0x8000000000000000040400000088800a0800800800800000000000000))) (br 168 (k 5 8 0x274c90519953246caea02f44699292b2eaca6a064a2acb8be93217a1652f409d62d975c4c94952f 0x5333 : ClosedState 279 (0x8001000022008300200000080000000000000000000000, 0x140400000088800a0800800800800000000000000)) (k 4 6 0x6c96a70832aba9592d435eba959574c9 0x4323 : ClosedState 279 (0x8000000022008300200000080000000000000000000000, 0x10140400000088800a0800800800800000000000000))))) (br 93 (br 134 (k 3 4 0x15729a504504e1 0x5332 : ClosedState 279 (0x2200c300200000280000000000000000000000, 0x80000000400000088800a0800800800800000000000000)) (k 5 8 0x668a08ae8b5179494c91c224a22a32a5dd5d0c94957f2056105fd2532457ca685fd3f2ee9294133529 0x4323 : ClosedState 279 (0x22008300200000280000000000000000000000, 0x80000000400040088800a0800800800800000000000000))) (br 73 (br 203 (k 4 6 0x21a13527a9490d2d45443242e52f55d25 0x4443 : ClosedState 279 (0x800000000000022008300200000080002000000000000000000, 0x80000000400000088800a0a00800800800000000000000)) (br 191 (k 4 7 0x27e27824a574cd2aed18e61252e5bf 0x4666 : ClosedState 279 (0x800000000022008300200000080002000000000000000000, 0x8000080000000400000088800a0a00800800800000000000000)) (br 35 (br 243 (k 3 5 0xa694933490925 0x4332 : ClosedState 279 (0x8000000000000000000000022008300200000080002000000000800000000, 0x8008080000000400000088800a0a00800800800000000000000)) (k 5 8 0x49461d630cd1b204299ab1a823142c65dcc9495610495a355c042b4e5dccd50469d2558d29 0x5222 : ClosedState 279 (0x22008300200000080002000000000800000000, 0x80000000008008080000000400000088800a0a00800800800000000000000))) (k 3 4 0x1252e486857 0x4233 : ClosedState 279 (0x22008300200000080002000000000000000000, 0x8008080000000400000088800a0a00800800800000800000000))))) (k 5 8 0x12f1944c8a49572725a92513f0b1a525a99a0e958c978b921a6c849497aa24fc334b91354a4c9 0x4226 : ClosedState 279 (0x22008300200000080000000000000000000000, 0x80000000400000088800a0a00802800800000000000000))))))))))
  have closedCube22 : ClosedState 279 (0x2200030c000000000000000000000000000000, 0x400000000000c0000000000000000000000000) :=
    (br 106 (br 105 (br 91 (br 143 (k 5 8 0x9c96f2f632a13a27247aae5eca0814231b2a2aca69b2ae812a2b5574e509 0x4334 : ClosedState 279 (0x2280030c000600080000000000000000000000, 0x400000000000c0000000000000000000000000)) (br 47 (br 159 (k 5 7 0x5b16b2ee13aab8928b6a8248a72386b484949313e1bcd9 0x5444 : ClosedState 279 (0x802200030c000600080000000000800000000000, 0x408000000000c0000000000000000000000000)) (br 183 (k 5 8 0xb5942ae86cac69e85085a4a11cc47a820a10bcad616b24444a4a399b24253b 0x4334 : ClosedState 279 (0x800000002200030c000600080000000000800000000000, 0x80408000000000c0000000000000000000000000)) (k 5 7 0x6c86114d16b5248d55c0c6aaeae89e95929a5256323d7f 0x5444 : ClosedState 279 (0x2200030c000600080000000000800000000000, 0x80000080408000000000c0000000000000000000000000)))) (br 71 (br 157 (k 5 8 0x18218284862cd7abab589115d182425575bc0914e4851696353f 0x5444 : ClosedState 279 (0x202200030c000600080000800000000000000000, 0x408000000000c0000000000000800000000000)) (br 177 (br 159 (k 4 8 0xd7aaeb59412ea574245690c11955758d 0x4444 : ClosedState 279 (0x20000802200030c000600080000800000000000000000, 0x20408000000000c0000000000000800000000000)) (k 5 8 0x48a72484292c6aba31a1824e535494272ab8468ad2d2a4a122b2b7941 0x4444 : ClosedState 279 (0x20000002200030c000600080000800000000000000000, 0xa0408000000000c0000000000000800000000000))) (k 5 9 0x2724242ba4255716c5fc9f92213a29a29aae9493048497b09e94929a5bc9f982b484e54d2458b 0x5323 : ClosedState 279 (0x2200030c000600080000800000000000000000, 0x2000020408000000000c0000000000000800000000000)))) (k 0 0 0x0 0x4323 : ClosedState 279 (0x2200030c000600080000000000000000000000, 0x408000000000c0000000800000800000000000))))) (br 79 (br 93 (br 47 (br 71 (k 5 8 0x13b07d16f2ae9d9292442448497a092aaec396f0fc0f21121e49d4ec2249c9092f55d 0x4323 : ClosedState 279 (0x2200030c000600200080800000800000000000, 0x400000000000c0080000000000000000000000)) (k 4 7 0x4885fcb7979574951f455d1f 0x4444 : ClosedState 279 (0x2200030c000600200080000000800000000000, 0x400000000000c0080000800000000000000000))) (br 77 (br 174 (k 5 7 0x13b2de4789097d06d1165f4bd29abf85e89ca9a2763b8be84587d4ec1e54d5a557 0x4222 : ClosedState 279 (0x4000002200030c0006002000a0000000000000000000, 0x400000000000c0080000000000800000000000)) (k 5 6 0x132338bc92555c2de4784c8bc9875357f0991692524e52555c55 0x4323 : ClosedState 279 (0x2200030c0006002000a0000000000000000000, 0x400000400000000000c0080000000000800000000000))) (br 157 (br 71 (k 5 7 0x61c4fc5a484ade16d2f29c96955c551871652fa6256f16955c55c9f96f1f55d 0x4323 : ClosedState 279 (0x202200030c000600200080800000000000000000, 0x400000000000c0080020000000800000000000)) (k 4 6 0x5ac4e4ac97955c7d02456b1f4c5 0x4443 : ClosedState 279 (0x202200030c000600200080000000000000000000, 0x400000000000c0080020800000800000000000))) (k 0 0 0x0 0x5222 : ClosedState 279 (0x2200030c000600200080000000000000000000, 0x20400000000000c0080020000000800000000000))))) (br 94 (br 71 (br 171 (br 157 (k 4 5 0x48909121212468ac92931a42569 0x4444 : ClosedState 279 (0x800202200030c000600400080800000000000000000, 0x400000000000c0280000000000000000000000)) (br 207 (k 4 6 0x21222c484a69352524d84d4a69324a473 0x4332 : ClosedState 279 (0x800000000800002200030c000600400080800000000000000000, 0x20400000000000c0280000000000000000000000)) (k 5 6 0xaa2fe5a55d02b08624a22c5b0992122ba22d391cc574bc93917db3 0x5444 : ClosedState 279 (0x800002200030c000600400080800000000000000000, 0x80000000000020400000000000c0280000000000000000000000)))) (br 163 (k 4 5 0x1821cc42442490936bf94d 0x4443 : ClosedState 279 (0x8002200030c000600400080800000000000000000, 0x80000400000000000c0280000000000000000000000)) (k 5 7 0x4e58d2f61e230484ad24842d2b584486d5bc264b489e9375649fafeae82d69cafe5ed4d 0x5444 : ClosedState 279 (0x2200030c000600400080800000000000000000, 0x80800400000000000c0280000000000000000000000)))) (br 47 (k 4 6 0x224849391412128f84aaf2122484a1 0x5323 : ClosedState 279 (0x2200030c000600400080000000800000000000, 0x400000000000c0280000800000000000000000)) (br 119 (k 4 6 0xac8504949e230569060ad224539 0x4323 : ClosedState 279 (0x2200030c800600400080000000000000000000, 0x400000000000c0280000800000800000000000)) (br 77 (br 171 (k 4 7 0x1091b4991793044ec2b53965c4e45e5254fc28529 0x4222 : ClosedState 279 (0x800002200030c0006004000a0000000000000000000, 0x400000008000c0280000800000800000000000)) (k 5 7 0x16f1392ba47c6714729a574ac85b5692725653f14729a5642255d19d7f 0x4323 : ClosedState 279 (0x2200030c0006004000a0000000000000000000, 0x80000400000008000c0280000800000800000000000))) (k 1 1 0x91 0x4443 : ClosedState 279 (0x2200030c000600400080000000000000000000, 0x400000008000c0280020800000800000000000)))))) (br 96 (br 76 (br 77 (k 5 7 0x2ae17b2dec98a693b55c7708f4f45f4ae8a104d4957f 0x4222 : ClosedState 279 (0x2200030c0006010000b0000000000000000000, 0x400000000000c0680000000000000000000000)) (br 59 (k 4 5 0x368368c20595f49d1cc5bcb58bcaae56d3b 0x5222 : ClosedState 279 (0x2200030c000601000090000800000000000000, 0x400000000000c0680020000000000000000000)) (k 5 9 0x56431a5d54d5acae88e86d13a3983093d4ec8f13d09515923c50a420a111e9d94d574ef 0x5323 : ClosedState 279 (0x2200030c000601000090000000000000000000, 0x400000000000c0680020000800000000000000)))) (k 5 9 0x62cbea9a2b22d22d25e55d1792d2ab83689d5653b0575592254d4942d62247711e0b491eae97d4ed09 0x4335 : ClosedState 279 (0x2200030c000601000080000000000000000000, 0x400000000000c0680010000000000000000000))) (br 98 (br 85 (k 4 6 0x4847d0775fc0da3e8775ac4d88f 0x4334 : ClosedState 279 (0x2200030c000604002080000000000000000000, 0x400000000000c1680000000000000000000000)) (k 5 9 0x4255d10926a4e4524aea424c84e4b489c989242ae9495ac242424771092d247aae9d84fcb59b21b54d 0x4223 : ClosedState 279 (0x2200030c000604000080000000000000000000, 0x400000000000c1682000000000000000000000))) (k 4 7 0x5a41dd6b1421572926c83ead22ee47c9aaba424ad 0x4323 : ClosedState 279 (0x2200030c000600000080000000000000000000, 0x400000000000c5680000000000000000000000)))))) (br 55 (br 94 (br 77 (br 171 (k 5 7 0x84921234bc89093929a1792ba9c9594fd9510924a29acf96f1254fd69 0x4223 : ClosedState 279 (0x800002200030c000600400020000080000000000000, 0x400000000000c0080080000000000000000000)) (br 131 (k 5 10 0x8485753d63458c27a609de14127a244a598b23c94adeb4921 0x4443 : ClosedState 279 (0x22000b0c000600400020000080000000000000, 0x80000400000000000c0080080000000000000000000)) (k 4 8 0x469220912ea4e53d11a4842b252d6f5a48f 0x5222 : ClosedState 279 (0x2200030c000600400020000080000000000000, 0x80000400008000000c0080080000000000000000000)))) (br 85 (k 5 7 0x2d614d24490b2a15d634ba9212729e8282bba0e2c65bc8f1473bd69 0x5333 : ClosedState 279 (0x2200030c000600402000000080000000000000, 0x400000000000c00800a0000000000000000000)) (br 86 (k 5 8 0x14d4a4ae8116bc92508f5ac914e4252a593928e84921 0x5222 : ClosedState 279 (0x2200030c000600404000000080000000000000, 0x400000000000c00820a0000000000000000000)) (br 78 (k 5 10 0xc51570beaae5d490ab232abc8ab8a5b169c89c941090b3e5bd5917c31a5d5592524844853958c8f 0x4332 : ClosedState 279 (0x2200030c000600400040000080000000000000, 0x400000000000c00860a0000000000000000000)) (k 2 3 0x2ae59c8f 0x4333 : ClosedState 279 (0x2200030c000600400000000080000000000000, 0x400000000000c00860e0000000000000000000)))))) (br 93 (br 77 (k 5 6 0x24a036a4ad3ac64783692113f2de4a47709fa5230e63d4d5a557 0x5444 : ClosedState 279 (0x2200030c000600200020000080000000000000, 0x400000000000c0480080000000000000000000)) (k 5 7 0x2ae0ad13ab58ee2ce24a59c770b39322745923d6316b0b596f2c69491e2de2ba5a44591e0ee22d6b2b45f 0x4233 : ClosedState 279 (0x2200030c000600200000000080000000000000, 0x400000000000c04800a0000000000000000000))) (br 96 (k 5 8 0xb396f24247ac62ce2cea69472dee08b58a391e5bd6916b0acac64788396b5bd3d 0x5323 : ClosedState 279 (0x2200030c000601000000000080000000000000, 0x400000000000c0680080000000000000000000)) (k 5 7 0x4d83c91eae89c93f13f26c2724591e4c8b489c96926cb588f5344849a94d0908f22648f1495acab 0x5444 : ClosedState 279 (0x2200030c000600000000000080000000000000, 0x400000000000c1680080000000000000000000))))) (br 71 (br 43 (br 92 (k 5 7 0x5756910a245390acb164ec4d899484484ab89c94706d5056d0ab0b593b5046d57509 0x4443 : ClosedState 279 (0x2200030c000600100000800000080000000000, 0x400000000000c0080080000080000000000000)) (br 93 (k 5 9 0x2121f4459222761f44593a0614aca6a789211b42ba3693d11a4d8ae88b0f12422346d4ec99 0x4223 : ClosedState 279 (0x2200030c000600200000800000080000000000, 0x400000000000c0180080000080000000000000)) (k 4 4 0x6d1f4484990468f226509 0x4443 : ClosedState 279 (0x2200030c000600000000800000080000000000, 0x400000000000c0380080000080000000000000)))) (br 49 (br 199 (k 5 8 0xb696929a1093045ac4e5412422968497a24a5042da5f5412ae849212e563 0x4334 : ClosedState 279 (0x8000000000002200030c000600000000800002000000000000, 0x400000000000c0080080000080080000000000)) (k 5 8 0x2ac574909092e53b0bd0912ad630992c62de0990fa6089158cab0aba7637e5bcab89095769d632e43f 0x4233 : ClosedState 279 (0x2200030c000600000000800002000000000000, 0x800000000000400000000000c0080080000080080000000000))) (br 85 (br 177 (br 199 (k 4 7 0x16931a92848a1224aa685d436acea0921 0x4223 : ClosedState 279 (0x8000020000002200030c000600002000800000000000000000, 0x400000000000c0080080000082080000000000)) (k 5 11 0xda0dc338fa0675fcb7a120fa4ec05a54d304848da2b25345b122bf96f4943f 0x5444 : ClosedState 279 (0x20000002200030c000600002000800000000000000000, 0x800000000000400000000000c0080080000082080000000000))) (br 157 (k 4 5 0x2ce5bc122b787e63c57547 0x4332 : ClosedState 279 (0x202200030c000600002000800000000000000000, 0x2000000400000000000c0080080000082080000000000)) (k 5 7 0x29a9287d1161f859cbc90952d8f16f1220b2a4a2d284a96c78244990bf9491d50951c9b 0x5223 : ClosedState 279 (0x2200030c000600002000800000000000000000, 0x2000020400000000000c0080080000082080000000000)))) (br 144 (k 4 7 0x2f40a151d752ce63c990baac65acb394716963d09 0x3223 : ClosedState 279 (0x2300030c000600000000800000000000000000, 0x400000000000c0082080000082080000000000)) (br 54 (k 5 8 0x15903f58cf12ea13b0fd5d18f5a4bb04c9e20e64e84d899424bd 0x5222 : ClosedState 279 (0x2200030c000600000000800040000000000000, 0x410000000000c0082080000082080000000000)) (k 5 8 0x2f4304a1029abf91f61c2f46087d29adfac617f26c5fd6951c5b 0x4333 : ClosedState 279 (0x2200030c000600000000800000000000000000, 0x410000000000c00820800000c2080000000000))))))) (br 59 (br 143 (br 160 (k 3 4 0x5d8b686c97b574b9 0x4666 : ClosedState 279 (0x1002280030c000600000000000800000000000000, 0x400000000000c0080080800080000000000000)) (k 5 9 0xab2f24d42ad3917626a157654b1a7215624c9a89b2721269faba4c82e4568ab4e509 0x5332 : ClosedState 279 (0x2280030c000600000000000800000000000000, 0x100400000000000c0080080800080000000000000))) (br 119 (k 5 11 0x26c132509265c83e8a12b434eb193b0c3a960c126d472d68380bc94d124be932bf92558c5bd3b0fcab 0x5223 : ClosedState 279 (0x2200030c800600000000000800000000000000, 0x408000000000c0080080800080000000000000)) (k 4 8 0x9b055c9b1422b834e568b9182b583f24d3f 0x3223 : ClosedState 279 (0x2200030c000600000000000800000000000000, 0x408000008000c0080080800080000000000000)))) (br 75 (br 143 (k 5 8 0x1b42eaa692906caba9a9392644e5090bb9752f65e8339072e541 0x4443 : ClosedState 279 (0x2280030c000600000008000000000000000000, 0x400000000000c0080080800880000000000000)) (k 5 9 0x2eebf8be2f663c58d7f018d5d2c6d38b1b1e83977179052cc52e46314cef 0x4223 : ClosedState 279 (0x2200030c000600000008000000000000000000, 0x408000000000c0080080800880000000000000))) (k 4 5 0x1792ba1325749c8a095d2e493 0x4323 : ClosedState 279 (0x2200030c000600000000000000000000000000, 0x400000000000c0080088800880000000000000)))))))) (br 93 (br 77 (br 55 (br 171 (br 217 (k 5 7 0x5358715929224a9c92123429a5f4a491e63c3144798f4fd69 0x4444 : ClosedState 279 (0x200000000000800002200030c000400200020000080000000000000, 0x400000000002c0000000000000000000000000)) (k 5 11 0x26a4c9392925a462563346e68274e10f12ea5a529664264ca88d19f35e238a4b32b9965 0x5323 : ClosedState 279 (0x800002200030c000400200020000080000000000000, 0x20000000000000000400000000002c0000000000000000000000000))) (br 91 (k 4 6 0x27ab788f0c19462ee58d8d16f5a53f15b2c65bd1f 0x4332 : ClosedState 279 (0x2200030c000400280020000080000000000000, 0x80000400000000002c0000000000000000000000000)) (k 5 8 0x4896f2d263cc389282452569cb492158c8f0a0ade4fc4fd7316f56ca3 0x5222 : ClosedState 279 (0x2200030c000400200020000080000000000000, 0x80000400000000002c0080000000000000000000000)))) (br 91 (br 70 (k 4 6 0x9724444a72484112ac89f93b52509 0x4444 : ClosedState 279 (0x2200030c000400280020400000000000000000, 0x400000000002c0000000000080000000000000)) (k 5 7 0x7d14d2924795b18d146122b4a7e2fe28d1f09109eade5795727e47c83 0x5223 : ClosedState 279 (0x2200030c000400280020000000000000000000, 0x400000000002c0000000400080000000000000))) (br 43 (br 188 (k 5 10 0x48aae4fd4d23c6d0ee0575072ae9daf63e8b790627e23c97 0x4323 : ClosedState 279 (0x10000000002200030c000400200020000000080000000000, 0x400000000002c0080000000080000000000000)) (br 206 (k 5 9 0x14d5a459068aae5652908f264f102c8bd989264f1574276aea4208d2645bd3b2824fd09 0x4323 : ClosedState 279 (0x400000000000002200030c000400200020000000080000000000, 0x1000000000400000000002c0080000000080000000000000)) (br 98 (k 4 7 0x4c96d2faac8bfa928495d 0x5323 : ClosedState 279 (0x2200030c000404200020000000080000000000, 0x40001000000000400000000002c0080000000080000000000000)) (k 5 8 0x3444c8da9c9212122ae0fa22d4907d1a2264bfa9a1622655d3c415929a469a222c97 0x5333 : ClosedState 279 (0x2200030c000400200020000000080000000000, 0x40001000000000400000000002c4080000000080000000000000))))) (br 49 (br 87 (k 4 5 0x18f0a4aeeb18bd9634dc4f56f 0x5444 : ClosedState 279 (0x2200030c000400208020000002000000000000, 0x400000000002c0080000000080080000000000)) (k 5 8 0x1575ec2ae8fb4e17c4b83e91f0795fc2f69b95b41c2ba1e24e5251323c88d55c9f 0x5222 : ClosedState 279 (0x2200030c000400200020000002000000000000, 0x400000000002c0088000000080080000000000))) (br 79 (br 60 (br 76 (k 4 6 0x4895714d27a13d16c36aba4857b 0x4443 : ClosedState 279 (0x2200030c0004002000b0001000000000000000, 0x400000000002c0080000000082080000000000)) (k 5 8 0x2ae20e1ad7915d11647848855c4f5ec7d4ec4f4ab884ada948ae823d392ba4589a95d1f54d 0x5323 : ClosedState 279 (0x2200030c0004002000a0001000000000000000, 0x400000000002c0080010000082080000000000))) (br 70 (k 5 8 0x14114d0a696d4a55749413222c6d10a2453924205510aac819d7f56d09 0x4333 : ClosedState 279 (0x2200030c0004002000a0400000000000000000, 0x400000000002c0080000001082080000000000)) (br 110 (k 2 3 0x2921447d 0x4335 : ClosedState 279 (0x2200030c0044002000a0000000000000000000, 0x400000000002c0080000401082080000000000)) (k 5 7 0x458911742ba1b92108b0fa2646d0e423c17509036afe4c8b62ba27a55c9915b2ba8485e56922c51 0x4323 : ClosedState 279 (0x2200030c0004002000a0000000000000000000, 0x400000000042c0080000401082080000000000))))) (k 3 4 0x9f8af036b1e5748f 0x4332 : ClosedState 279 (0x2200030c000400200020000000000000000000, 0x400000000002c0080080000082080000000000))))))) (br 98 (br 157 (br 159 (k 5 8 0x29253418c614c68ae08b564116acaba534b291e1a35e4b197720d39 0x5332 : ClosedState 279 (0xa02200030c000404200000000000000000000000, 0x400000000002c0000020000000000000000000)) (br 71 (k 5 10 0x2ae2ba524ac9632d60c6a72a695d59c0f12d2c68ae27d5767c0a32ae5a5395358f09096955d6f 0x4323 : ClosedState 279 (0x202200030c000404200000800000000000000000, 0x80400000000002c0000020000000000000000000)) (k 5 7 0x1492749c8469212724c88395722c5a4a489d2421229c8fa13942477 0x5333 : ClosedState 279 (0x202200030c000404200000000000000000000000, 0x80400000000002c0000020800000000000000000)))) (br 177 (br 71 (k 4 7 0x4c98f0ae1bc5357d15927e2725a54d59c344b7 0x4443 : ClosedState 279 (0x20000002200030c000404200000800000000000000000, 0x20400000000002c0000020000000000000000000)) (k 5 8 0x2ba5b93f0de15d4e4a695e418272688b7ad6578d613a5f413a37aba1495649f93942477 0x5444 : ClosedState 279 (0x20000002200030c000404200000000000000000000000, 0x20400000000002c0000020800000000000000000))) (br 87 (br 166 (k 4 7 0xda5a55d0dc8ca2344dc9101b4aeb6ab396b5a539 0x4333 : ClosedState 279 (0x40002200030c000404208000000000000000000000, 0x2000020400000000002c0000020000000000000000000)) (br 164 (k 4 7 0x2d205717d18c4f85b91eb5afe2ca56537 0x4443 : ClosedState 279 (0x10002200030c000404208000000000000000000000, 0x2004020400000000002c0000020000000000000000000)) (k 5 9 0x5fd2116717f5ac2fe59d5d48459cbb9371e22358d1672d6b4859c4188b1ecb58b756d39 0x4444 : ClosedState 279 (0x2200030c000404208000000000000000000000, 0x2005020400000000002c0000020000000000000000000)))) (k 3 6 0xb756c834e4a493f 0x4333 : ClosedState 279 (0x2200030c000404200000000000000000000000, 0x2000020400000000002c0008020000000000000000000))))) (br 154 (br 188 (k 5 8 0x2fab782de9daba60820d6f2928489d8b595b6342d657b3e58c23e70da50af1e4ad05259f2c6bf93b23d39 0x4444 : ClosedState 279 (0x10000000042200030c000400200000000000000000000000, 0x400000000002c4000020000000000000000000)) (br 143 (br 174 (k 5 10 0x99156cf8a35ac0ab67cc397f34eb595b4e41392f45f55c61c6a4d3afe5f54d 0x5222 : ClosedState 279 (0x4000042280030c000400200000000000000000000000, 0x1000000000400000000002c4000020000000000000000000)) (k 5 7 0x3c42fe635594e4be89c8322a6a725f56b26428c67cc396d56d41 0x4222 : ClosedState 279 (0x42280030c000400200000000000000000000000, 0x1000400000400000000002c4000020000000000000000000))) (br 206 (br 174 (br 71 (k 4 7 0x3cb2213b2ae265890a306d67cabab278941 0x4332 : ClosedState 279 (0x400000004000042200030c000400200000800000000000000000, 0x1000000000408000000002c4000020000000000000000000)) (k 5 7 0x2f657b3e13b624acade14167cb797f051ade5dcbf9575647d 0x4443 : ClosedState 279 (0x400000004000042200030c000400200000000000000000000000, 0x1000000000408000000002c4000020800000000000000000))) (k 4 6 0x5b4c495914d2b2505633c45bd09 0x4226 : ClosedState 279 (0x400000000000042200030c000400200000000000000000000000, 0x1000400000408000000002c4000020000000000000000000))) (br 177 (k 5 8 0x17f2de282488a493914d30a24a9c95d67c5758d1b43127884c8b74e557 0x4444 : ClosedState 279 (0x20000042200030c000400200000000000000000000000, 0x40001000000000408000000002c4000020000000000000000000)) (k 5 8 0x2de2bc312b793b67d5d19f4e43c43c4aeb3e1e209f1eb15cc7ad6595394ed57 0x5323 : ClosedState 279 (0x42200030c000400200000000000000000000000, 0x40001002000000408000000002c4000020000000000000000000)))))) (br 112 (br 156 (br 71 (k 5 10 0x4c8f2cf82d25746d122b395e16b2d24684caae59d3b14113d0a0ada5e4c28dacf9572d257563 0x4223 : ClosedState 279 (0x102200030c010400200000800000000000000000, 0x4400000000002c4000020000000000000000000)) (k 5 8 0xae97f0579721f4568835e43429f8990568458852e46b0b915a3b95eb38488264d15351f 0x4323 : ClosedState 279 (0x102200030c010400200000000000000000000000, 0x4400000000002c4000020800000000000000000))) (k 4 6 0x23ca493f0dd4f42bcb788f5055d 0x4443 : ClosedState 279 (0x2200030c010400200000000000000000000000, 0x14400000000002c4000020000000000000000000))) (br 91 (br 71 (br 157 (k 4 6 0x3044895608b55c835bc11a2d8568972453f 0x3223 : ClosedState 279 (0x202200030c000400280000800000000000000000, 0x4400000000102c4000020000000000000000000)) (br 177 (k 5 9 0x4257f0c1212c69392d22d86089d55c2925a4c11694e4849220aea924f57f2ae5bd21 0x5444 : ClosedState 279 (0x20000002200030c000400280000800000000000000000, 0x24400000000102c4000020000000000000000000)) (k 4 5 0x27e9c92255c2b22d2a6ace5bcaf 0x4334 : ClosedState 279 (0x2200030c000400280000800000000000000000, 0x2000024400000000102c4000020000000000000000000)))) (br 47 (k 5 8 0xbf8505092728f84889c94d16f272534911f42551f20c254c9 0x5333 : ClosedState 279 (0x2200030c000400280000000000800000000000, 0x4400000000102c4000020800000000000000000)) (k 5 9 0x14d0a69492545695e27c15b5dc4a4acade534af27e1af2de5793f5e42ba4a94147c83 0x4233 : ClosedState 279 (0x2200030c000400280000000000000000000000, 0x4400000000102c4000020800000800000000000)))) (br 182 (k 5 9 0xa0855ca691e928b193f344f1068d3f31a9d8af0af59c2bd1f4e456c5794127e52509 0x4323 : ClosedState 279 (0x400000002200030c000400200000000000000000000000, 0x4400000000102c4080020000000000000000000)) (br 87 (k 4 6 0x564a490911e2b2908a093d29253569 0x5223 : ClosedState 279 (0x2200030c000400208000000000000000000000, 0x40000004400000000102c4080020000000000000000000)) (k 5 9 0x292358fa9d8484a4b1a29284855cb49e21572ceb5a422142ceac8bea9284a764791f 0x4443 : ClosedState 279 (0x2200030c000400200000000000000000000000, 0x40000004400000000102c4088020000000000000000000))))))))) (br 91 (br 144 (br 157 (k 5 6 0x594aeaae2ba32e4184191615622d6b5bc5745745596f5acef 0x5444 : ClosedState 279 (0x202300030c000400080000000000000000000000, 0x400000000002c0200000000000000000000000)) (br 156 (k 5 8 0x36455850aea4f445ad60bd1676356534455c0a15dcef69d5d 0x4444 : ClosedState 279 (0x102300030c000400080000000000000000000000, 0x20400000000002c0200000000000000000000000)) (br 158 (k 4 5 0x1630bfa92b581b2c8b2a5a55d 0x4223 : ClosedState 279 (0x402300030c000400080000000000000000000000, 0x30400000000002c0200000000000000000000000)) (br 164 (br 188 (k 4 8 0x2745f5832520ac9632ee3e89d30458c5ad69244ab 0x4443 : ClosedState 279 (0x10000010002300030c000400080000000000000000000000, 0x70400000000002c0200000000000000000000000)) (k 5 9 0x3044eaba654b595715d58c654b188d13a2522ac5f4c691a3eb5e31a23ab495d11d08112256b4a234c5 0x5323 : ClosedState 279 (0x10002300030c000400080000000000000000000000, 0x1000000070400000000002c0200000000000000000000000))) (br 174 (k 5 6 0x1f4ab07d2f6624a10c112e2125785f4c495eed91e0af25cd1 0x4444 : ClosedState 279 (0x4000002300030c000400080000000000000000000000, 0x1070400000000002c0200000000000000000000000)) (k 5 7 0xd9a120c8a12386bc97acaaca0468bd5f4d108d1792ce5fd7d42559 0x5323 : ClosedState 279 (0x2300030c000400080000000000000000000000, 0x401070400000000002c0200000000000000000000000))))))) (br 132 (br 160 (k 5 6 0x2fa2d24fd9d05f1752ba4aace2f636423451ab28f812eb19221872ce5796f5a48f 0x4443 : ClosedState 279 (0x1002200130c000400080000000000000000000000, 0x410000000002c0200000000000000000000000)) (br 164 (k 5 9 0x654574c583e956bf8b59575f40488fa22456956bf8bf96b4fd6909f93b5943156d1695f48d 0x4443 : ClosedState 279 (0x10002200130c000400080000000000000000000000, 0x100410000000002c0200000000000000000000000)) (br 163 (k 3 3 0xd11572f56d 0x5223 : ClosedState 279 (0x8002200130c000400080000000000000000000000, 0x1100410000000002c0200000000000000000000000)) (br 171 (k 5 8 0x15d4ec9485bc9aa76be82da94a7eb4811eb6a7e2765652516508f18ab6a7218a23d352344a4c9 0x4323 : ClosedState 279 (0x800002200130c000400080000000000000000000000, 0x1900410000000002c0200000000000000000000000)) (k 5 9 0x22c834956f1692ca4e464a7e13a364136518974fc068b1659c6296d28c8d4e559 0x4323 : ClosedState 279 (0x2200130c000400080000000000000000000000, 0x81900410000000002c0200000000000000000000000)))))) (br 108 (br 160 (br 80 (k 5 7 0x1696149aa3a2ea5a53d16f16f34e8f817d6f0a33bc8fad630a5acba8e14fd5d 0x5444 : ClosedState 279 (0x1002200030c001400080100000000000000000000, 0x410010000002c0200000000000000000000000)) (br 92 (k 4 7 0x11f15609f9062c91f4749e88d 0x4333 : ClosedState 279 (0x1002200030c001400180000000000000000000000, 0x410010000002c0200100000000000000000000)) (k 5 10 0xae975674574a697547cb185a45a4914744e8674a6b224f44e84f48129a5295d1f40636555d47c9b 0x4443 : ClosedState 279 (0x1002200030c001400080000000000000000000000, 0x410010000002c0300100000000000000000000)))) (br 146 (br 80 (k 5 8 0x55d6927a2d24e5590c8a7627209f5bc644ef4edad05f13b3bd6b1a14fd5d 0x5222 : ClosedState 279 (0x2600030c001400080100000000000000000000, 0x100410010000002c0200000000000000000000000)) (k 5 9 0xac94d2d24fcae8fa59c0b24d9560ab94d244528ad5e4574a68c89692ba9f8ad1f483 0x5323 : ClosedState 279 (0x2600030c001400080000000000000000000000, 0x100410010000002c0200100000000000000000000))) (br 174 (br 159 (k 5 7 0x5a46549c93d28469c418d9ad22764e428c429c250825c83126648fa12e1672fed9ad23248b 0x4323 : ClosedState 279 (0x4000802200030c001400080000000000000000000000, 0x100450010000002c0200000000000000000000000)) (br 181 (k 4 6 0x4293e22c9a83bd390de1469a942116284ab 0x5332 : ClosedState 279 (0x204000002200030c001400080000000000000000000000, 0x180450010000002c0200000000000000000000000)) (k 5 8 0x6291f14204dafe629671772ce5bc6f13b0a14f49c8fa19213d2846f0a118a3247d0ddad 0x5323 : ClosedState 279 (0x4000002200030c001400080000000000000000000000, 0x20000180450010000002c0200000000000000000000000)))) (k 5 8 0x48ad255d4905253f62c2d2a6a769c9350a694962c3bd3b03993b27c5093d0a49de285391f56b 0x5223 : ClosedState 279 (0x2200030c001400080000000000000000000000, 0x400100450010000002c0200000000000000000000000))))) (br 96 (br 146 (br 156 (k 4 7 0x3421a15a45b146ae82f4aead2ac957 0x5323 : ClosedState 279 (0x102600030c000401080000000000000000000000, 0x410010000012c0200000000000000000000000)) (br 180 (k 5 7 0x5eb425955d16d2ae59c136bfaf6a68ac8564ab72c6354d4f45749f8b79773bd3b 0x4323 : ClosedState 279 (0x100000002600030c000401080000000000000000000000, 0x10410010000012c0200000000000000000000000)) (k 4 8 0x13b2ae4fc5c85fcbb96f2fabd9575655d 0x4233 : ClosedState 279 (0x2600030c000401080000000000000000000000, 0x10000010410010000012c0200000000000000000000000)))) (br 104 (k 4 6 0x29ab485a54d20c2244883bc47a7627e55d4d20d39 0x4443 : ClosedState 279 (0x2200030c000501080000000000000000000000, 0x450010000012c0200000000000000000000000)) (br 174 (br 62 (br 156 (k 5 7 0x2d21595fc366c3ad255c5b14909fb4a4d58b2b24eca3 0x4444 : ClosedState 279 (0x4000102200030c000401080000004000000000000000, 0x450010000013c0200000000000000000000000)) (k 5 9 0x4fc4eca685fcc5b4a6453f5a427ec597d192a48a685fcc8af628d592ae9a89d8b4ab25253d 0x4323 : ClosedState 279 (0x4000002200030c000401080000004000000000000000, 0x10450010000013c0200000000000000000000000))) (k 4 6 0x4a89f939284a304189b7055713d27253569 0x4332 : ClosedState 279 (0x4000002200030c000401080000000000000000000000, 0x450010000013c0200000004000000000000000))) (k 5 7 0x13529a4f4a493911e2d22d25f54929a2ee4ec7b0af28cef 0x4444 : ClosedState 279 (0x2200030c000401080000000000000000000000, 0x400000450010000013c0200000000000000000000000))))) (br 156 (br 72 (br 160 (k 3 6 0x2c647cb38af5b46254d 0x5222 : ClosedState 279 (0x1102200030c000400080001000000000000000000, 0x410010000012c1200000000000000000000000)) (br 166 (k 4 4 0x10611ab5862497189234d1 0x4323 : ClosedState 279 (0x40102200030c000400080001000000000000000000, 0x100410010000012c1200000000000000000000000)) (k 5 8 0x344ef1772c62bd7f2ce47c4945b46291a0fa23c56906ab8b69572760ad2356b16934549 0x5323 : ClosedState 279 (0x102200030c000400080001000000000000000000, 0x4100410010000012c1200000000000000000000000)))) (br 78 (k 5 8 0x469022ba508468a093b14124aac89f9a73164ed5d284a303e94222d57 0x5222 : ClosedState 279 (0x102200030c000400080040000000000000000000, 0x410010000012c1200001000000000000000000)) (k 5 10 0x284468224468a10beb581f5910448fa4fca157420c29a418ca0b2469a223e56c1f55d2ce5354128c23557 0x4323 : ClosedState 279 (0x102200030c000400080000000000000000000000, 0x410010000012c1200041000000000000000000)))) (k 5 8 0x17d142ac9490348c20ab5ac495ec13f5e4a08ba8b593f50559284a313b3122f29293555c9d 0x4443 : ClosedState 279 (0x2200030c000400080000000000000000000000, 0x10410010000012c1200000000000000000000000))))))) (br 87 (br 144 (br 164 (k 5 7 0x1d44c96b0ab0ea0b1574b591662827462cb5b06ae93d1895f4d1 0x5223 : ClosedState 279 (0x10002300030c000400008000000000000000000000, 0x400000000002c0280000000000000000000000)) (br 163 (k 5 9 0x2d2be8ac96f5e42de5f4acb06172caaba2f20ab30647ababa84c833aac9791e4479955744f4574793457f 0x3223 : ClosedState 279 (0x8002300030c000400008000000000000000000000, 0x1000400000000002c0280000000000000000000000)) (k 4 5 0xc695d5653905cb2a56d3d 0x4323 : ClosedState 279 (0x2300030c000400008000000000000000000000, 0x1800400000000002c0280000000000000000000000)))) (br 156 (br 180 (k 5 6 0x31eb996301ad6b62c94aee29a2d652d8b1590d153470b6a4a57f 0x5223 : ClosedState 279 (0x100000102200030c000400008000000000000000000000, 0x410000000002c0280000000000000000000000)) (br 81 (k 5 8 0x1870ea3c88b1422b6534ae85591f01ac7d2ad7767c33ebf862d595dd8d5ac5cd37 0x5223 : ClosedState 279 (0x102200030c000400008200000000000000000000, 0x10000000410000000002c0280000000000000000000000)) (br 72 (k 5 7 0x27ab596531aa48bf8a0ada2eeb298d52c0d15dc7b2fe4dd5b 0x4443 : ClosedState 279 (0x102200030c000400008001000000000000000000, 0x10000000410000000002c0280200000000000000000000)) (k 5 8 0x37e63d630ab0ab15c57422c3d93ebfad65dcad8b5845925099106688ca2358d 0x4335 : ClosedState 279 (0x102200030c000400008000000000000000000000, 0x10000000410000000002c0280201000000000000000000))))) (br 174 (br 78 (k 4 5 0x13d2922b25244c9463125246d 0x4223 : ClosedState 279 (0x4000002200030c000400008040000000000000000000, 0x10410000000002c0280000000000000000000000)) (br 96 (k 5 7 0x791926245193d0a58bf96b5356918313253450ab292949 0x5444 : ClosedState 279 (0x4000002200030c000401008000000000000000000000, 0x10410000000002c0280040000000000000000000)) (k 5 8 0x2825256b0f2344292132c69350fc4f85ad415dca30164bd1922c47d12a28569 0x4335 : ClosedState 279 (0x4000002200030c000400008000000000000000000000, 0x10410000000002c1280040000000000000000000)))) (br 180 (br 96 (k 4 9 0x3454d05ea964f40b126c4789513ebfa9a92949 0x4223 : ClosedState 279 (0x100000002200030c000401008000000000000000000000, 0x400010410000000002c0280000000000000000000000)) (k 5 7 0x13d5aca485e42fa2c91e5ea824941411f49114a31aa68ac8bf96d4a41254d2f4d1 0x5323 : ClosedState 279 (0x100000002200030c000400008000000000000000000000, 0x400010410000000002c1280000000000000000000000))) (k 5 7 0xab068ada3d89e949282b185256d099292b192228c4943684c92212224a5acab58cc1 0x4334 : ClosedState 279 (0x2200030c000400008000000000000000000000, 0x10400010410000000002c0280000000000000000000000)))))) (br 55 (br 96 (br 146 (k 4 5 0x14d1692c6ac8b196931e4f54b 0x4444 : ClosedState 279 (0x2600030c000401000000000080000000000000, 0x400000000002c0288000000000000000000000)) (k 5 8 0xbea9253411eb18ac96329abc8a494d5ac9903ca0e28c4f56b0a32424f4751392842d6909695f55d 0x4333 : ClosedState 279 (0x2200030c000401000000000080000000000000, 0x440000000002c0288000000000000000000000))) (br 98 (k 5 10 0x565212d252cb1af22da2d2a489c9695356b02d23cb0e51cbba0e23c518a69495ad5d 0x5323 : ClosedState 279 (0x2200030c000404000000000080000000000000, 0x400000000002c1288000000000000000000000)) (k 4 5 0x28c14678a722d25ac505392445749d 0x4444 : ClosedState 279 (0x2200030c000400000000000080000000000000, 0x400000000002c5288000000000000000000000)))) (br 76 (br 71 (k 4 7 0x12e2441251f4268b62445643a93b1b4c1 0x4222 : ClosedState 279 (0x2200030c000400000010800000000000000000, 0x400000000002c0288000000080000000000000)) (br 59 (br 96 (k 5 9 0x2ba14b2ea5bd79079575592d62de5ad3b09eb4e494a68a6a5e5ad63 0x4323 : ClosedState 279 (0x2200030c000401000010000800000000000000, 0x400000000002c0288000800080000000000000)) (k 5 7 0x242b1a5e4b8ae92127414d47c50ac609aa5eb198a6c8a3 0x4323 : ClosedState 279 (0x2200030c000400000010000800000000000000, 0x400000000002c1288000800080000000000000))) (br 79 (k 5 7 0x5345acbbab20f21160dc51ad6ae83154911d13a5f55905c8a10fab587957521 0x5323 : ClosedState 279 (0x2200030c000400000090000000000000000000, 0x400000000002c0288000800880000000000000)) (k 5 8 0x3164ecbba7230e9089c9215645dc31479172ae8bc9410d648563 0x4335 : ClosedState 279 (0x2200030c000400000010000000000000000000, 0x400000000002c0288080800880000000000000))))) (br 146 (br 96 (br 172 (k 5 6 0x5f4bbaf6ae8bc8a13640a127cbb86e08f6fc4b9771f569 0x4333 : ClosedState 279 (0x1000002600030c000401000000000000000000000000, 0x400000000002c0288010000080000000000000)) (k 5 6 0x2f5690be8c5a9ab49795741f458c7706d2ba2d258c7d23d4b 0x4444 : ClosedState 279 (0x2600030c000401000000000000000000000000, 0x100000400000000002c0288010000080000000000000))) (k 2 3 0x2964889d 0x3223 : ClosedState 279 (0x2600030c000400000000000000000000000000, 0x400000000002c1288010000080000000000000))) (br 69 (br 92 (k 4 7 0x9e93924213b484a093d27252d5d 0x4222 : ClosedState 279 (0x2200030c000400100000200000000000000000, 0x440000000002c0288010000080000000000000)) (k 5 7 0xb5ad252c284d91391592ca9089d89c9695244e54d5ac2de52d8b16f1cc5bd3b574c5 0x5123 : ClosedState 279 (0x2200030c000400000000200000000000000000, 0x440000000002c0388010000080000000000000))) (br 160 (k 4 7 0x8f12e5ac519752ba0da5d539 0x4333 : ClosedState 279 (0x1002200030c000400000000000000000000000000, 0x440000000002c0288010200080000000000000)) (br 181 (k 4 6 0x1aca313a163276608a31dc2c6608910ea4ec8f 0x4333 : ClosedState 279 (0x200000002200030c000400000000000000000000000000, 0x100440000000002c0288010200080000000000000)) (k 5 10 0x136274449753045189f12e0ae4ec5186a5071463b89f1e40a369c4ed473048f 0x5323 : ClosedState 279 (0x2200030c000400000000000000000000000000, 0x20000100440000000002c0288010200080000000000000)))))))))))) (br 112 (br 156 (br 155 (k 5 7 0x314344af14d0d16b429c4c8479a2c48cf95d504bb15929a14e2c647b12504d3 0x5323 : ClosedState 279 (0x182200030c010000000000000000000000000000, 0x400000000004c0000000000000000000000000)) (br 148 (br 105 (k 5 9 0x534b68a68ab94d63d890b4ac655cb385b4b391e68847ad646855d6d5dc53541 0x4323 : ClosedState 279 (0x103200030c010200000000000000000000000000, 0x8400000000004c0000000000000000000000000)) (k 5 9 0x58cbb8c4aae16d2fe4796704d9460b3b125a4c6a9a5b48f2cc8d 0x4334 : ClosedState 279 (0x103200030c010000000000000000000000000000, 0x8400000000006c0000000000000000000000000))) (br 197 (br 85 (br 105 (k 4 9 0xb6af2564b495d2ce5ac564aeaee14e5ac8d 0x4444 : ClosedState 279 (0x2000000000102200030c010200002000000000000000000000, 0x8500000000004c0000000000000000000000000)) (br 98 (k 5 9 0x29d4d296169524ac85acef574518af5dc15929645ada53423d5d62452c58c3ca9a18d34a5b56b5652f 0x4222 : ClosedState 279 (0x2000000000102200030c010004002000000000000000000000, 0x8500000000006c0000000000000000000000000)) (k 4 6 0x8f97709eab25352f2dcd9 0x5444 : ClosedState 279 (0x2000000000102200030c010000002000000000000000000000, 0x8500000000006c4000000000000000000000000)))) (br 92 (k 5 8 0x13d5ac15ecf9690a34f4d1069a7e14208f34cb5afec48d48d95dd5d0b4ada4f54b 0x5323 : ClosedState 279 (0x2000000000102200030c010000100000000000000000000000, 0x8500000000004c0002000000000000000000000)) (k 5 8 0x52caeace284b306c9425b8bb80fe3653f574a48d2234d3 0x4323 : ClosedState 279 (0x2000000000102200030c010000000000000000000000000000, 0x8500000000004c0102000000000000000000000)))) (br 204 (br 92 (k 4 7 0xc4a0e0ab91a5398a3456d17719f5055d 0x3223 : ClosedState 279 (0x100000000000102200030c010000100000000000000000000000, 0x200000000008500000000004c0000000000000000000000000)) (k 5 8 0x2b252414eb6867ca331aaeb1208d2745747f03eaba51aee628a59412b2574564b595d634d3 0x5323 : ClosedState 279 (0x100000000000102200030c010000000000000000000000000000, 0x200000000008500000000004c0100000000000000000000000))) (br 158 (k 3 6 0x1e446966284b394b 0x4323 : ClosedState 279 (0x502200030c010000000000000000000000000000, 0x10200000000008500000000004c0000000000000000000000000)) (k 5 8 0x2ae11ac297a2b6146689570a73156d1ad03459f23c77b121cd34a9f8559debb8b393f5055d 0x5444 : ClosedState 279 (0x102200030c010000000000000000000000000000, 0x10200000000048500000000004c0000000000000000000000000))))))) (br 151 (br 91 (k 5 7 0x9f94916309eab25353f62cab84d5570b693d3941a558d3d364325155656f 0x5323 : ClosedState 279 (0xa200030c010000080000000000000000000000, 0x10400000000004c0000000000000000000000000)) (br 89 (k 5 8 0x564a5853563056ada5e54b2ad8b08aab22b29e9720d94d49e827a689ca26a6c9155656f 0x4323 : ClosedState 279 (0xa200030c010000020000000000000000000000, 0x10400000000004c0080000000000000000000000)) (k 4 6 0x2b2c5872829d4d27a6cac629653515 0x3223 : ClosedState 279 (0xa200030c010000000000000000000000000000, 0x10400000000004c00a0000000000000000000000)))) (br 131 (br 105 (br 174 (br 183 (k 5 9 0x11d2823698d11d262ab89e85a4648996241bc2dc4391e6b4b5b62a096a2ee26c2dc4d8ad1bcd9 0x4233 : ClosedState 279 (0x8040000022000b0c010200000000000000000000000000, 0x10c00000000004c0000000000000000000000000)) (k 5 7 0x498264b915c47451cb5a825a85c85a88e8a48ae4e9376b462462d1d6057f 0x5444 : ClosedState 279 (0x40000022000b0c010200000000000000000000000000, 0x80000010c00000000004c0000000000000000000000000))) (br 108 (k 4 6 0x2c65ca825245fc2e459ade9e94d 0x3223 : ClosedState 279 (0x22000b0c011200000000000000000000000000, 0x400010c00000000004c0000000000000000000000000)) (br 180 (br 90 (br 160 (k 4 8 0x51cb3b3e52c8f23e08f1c41bd895bc26d37 0x4323 : ClosedState 279 (0x1000010022000b0c010200040000000000000000000000, 0x400010c00000000014c0000000000000000000000000)) (k 5 7 0x16d51d2929215233a296c491a9e8a58a3a7a5245fca38a396b4f4a49562e51d 0x5323 : ClosedState 279 (0x1000000022000b0c010200040000000000000000000000, 0x400110c00000000014c0000000000000000000000000))) (k 5 8 0x27a4798d2348e86d131252568b5846afa18b2c68fa524dd4d 0x4334 : ClosedState 279 (0x1000000022000b0c010200000000000000000000000000, 0x400010c00000000014c0040000000000000000000000))) (k 3 3 0x13d2ee2965251d 0x4666 : ClosedState 279 (0x22000b0c010200000000000000000000000000, 0x10400010c00000000014c0000000000000000000000000))))) (br 91 (br 180 (k 4 7 0x344e504eca4992558a3a525a8d9 0x4233 : ClosedState 279 (0x1000000022000b0c010000080000000000000000000000, 0x10c00000000006c0000000000000000000000000)) (k 5 9 0x5045053d292534d90a115609d9925594911e5a851d1d26a4e862d7f0625416b56f3655d 0x4323 : ClosedState 279 (0x22000b0c010000080000000000000000000000, 0x10000010c00000000006c0000000000000000000000000))) (br 89 (br 108 (k 3 5 0x4f4a08fe5c96f 0x4334 : ClosedState 279 (0x22000b0c011000020000000000000000000000, 0x10c00000000006c0080000000000000000000000)) (br 104 (k 4 5 0x31a47d4d2a45f4a68624b55a42fa5796f57541 0x5222 : ClosedState 279 (0x22000b0c010100020000000000000000000000, 0x10c00000000016c0080000000000000000000000)) (k 5 7 0xb485589907927452cb55741315749485bd6d2baa09492d4c9 0x4443 : ClosedState 279 (0x22000b0c010000020000000000000000000000, 0x10c00000000017c0080000000000000000000000)))) (br 85 (k 5 9 0x4756913b302524a0931574b51592d204e8a35dd3531228e8e94d574c5 0x4323 : ClosedState 279 (0x22000b0c010000002000000000000000000000, 0x10c00000000006c00a0000000000000000000000)) (k 4 6 0x29a2d2574a6a8216a6482eea58f6534c5 0x4334 : ClosedState 279 (0x22000b0c010000000000000000000000000000, 0x10c00000000006c00a2000000000000000000000)))))) (br 166 (br 91 (k 5 8 0x2d66ca3ab1afe23eb3851cab90622a244a09a61ca2a4a0956be80d1624a95a529 0x4222 : ClosedState 279 (0x40002200030c010000080000000000000000000000, 0x10c00008000004c0000000000000000000000000)) (br 86 (k 4 7 0xd366cc4a52548e508e87b3241fc9b9a62ccd9 0x5323 : ClosedState 279 (0x40002200030c010000004000000000000000000000, 0x10c00008000004c0080000000000000000000000)) (k 5 9 0x18a3453727e1a20e523464a525985fc8f0ae85fd5d11a6891e17326c43a7e9b8234e54a4bb 0x5222 : ClosedState 279 (0x40002200030c010000000000000000000000000000, 0x10c00008000004c0084000000000000000000000)))) (br 91 (br 148 (k 3 4 0xb50569522d569 0x4666 : ClosedState 279 (0x3200030c010000080000000000000000000000, 0x4010c00008000004c0000000000000000000000000)) (br 183 (k 5 9 0x15d0b54555923a4c41725a447a3a05a91eaea629d823a5dd713642fe5646293a364c88c957535 0x5323 : ClosedState 279 (0x800000002200030c010000080000000000000000000000, 0x4010d00008000004c0000000000000000000000000)) (k 4 6 0x34c6488eb329faba069977524575355fd7d 0x4222 : ClosedState 279 (0x2200030c010000080000000000000000000000, 0x80004010d00008000004c0000000000000000000000000)))) (k 5 8 0x16a629290c921c23c23d372522922924e8ae9494dc948de21cbb15d05d88f57498ade4a4d3 0x4323 : ClosedState 279 (0x2200030c010000000000000000000000000000, 0x4010c00008000004c0080000000000000000000000))))))) (br 100 (br 108 (br 155 (k 4 6 0xa6826a5693e2ba5054d14141cd3 0x5333 : ClosedState 279 (0x82200030c001010000000000000000000000000, 0x400000000104c0000000000000000000000000)) (br 120 (br 89 (k 4 6 0x8e94126a1791355757f13e4fd4d 0x4444 : ClosedState 279 (0x2200030d001010020000000000000000000000, 0x8400000000104c0000000000000000000000000)) (k 5 10 0xa694158d2f0574469325382d2bc95d2ae5ad4d15717f2baa6a62157655492b4d3 0x4323 : ClosedState 279 (0x2200030d001010000000000000000000000000, 0x8400000000104c0020000000000000000000000))) (br 85 (k 5 8 0x5241de5946e91d52d2f0bfaba5a45192f05baba2ea0d227d5d5fcb494e14b2d6ba84744fafe28d5d2654d 0x4443 : ClosedState 279 (0x2200030c001010002000000000000000000000, 0x8400000010104c0000000000000000000000000)) (k 5 7 0x4d4a0a3a574b309a94127e4ed5d0a393f2824c93b474b7 0x5444 : ClosedState 279 (0x2200030c001010000000000000000000000000, 0x8400000010104c0002000000000000000000000))))) (br 110 (k 5 7 0x26a4395202a52f5ecc10fe558a494d14620e2324d4c14dcbb 0x4333 : ClosedState 279 (0x2200030c004010000000000000000000000000, 0x400000000114c0000000000000000000000000)) (br 105 (br 166 (br 120 (k 5 8 0x5ec539690a72823f8a585759314b5fcb5957474ad13f13127cc1 0x4333 : ClosedState 279 (0x40002200030d000210000000000000000000000000, 0x400000000154c0000000000000000000000000)) (k 4 6 0x3048a96b16b5a445427cc12d29b847cb289f5a529 0x5332 : ClosedState 279 (0x40002200030c000210000000000000000000000000, 0x400000010154c0000000000000000000000000))) (br 131 (br 63 (br 120 (k 5 8 0x2645057502256916629cbaa82b68989351770b91662659f5055d 0x5223 : ClosedState 279 (0x22000b0d000210000000008000000000000000, 0x4000400000000154c0000000000000000000000000)) (k 4 7 0x1724c49a92926e28251c9894926e4a4b5 0x4334 : ClosedState 279 (0x22000b0c000210000000008000000000000000, 0x4000400000010154c0000000000000000000000000))) (br 143 (k 4 5 0x2ad1d52c33eae94b0b55a541 0x5333 : ClosedState 279 (0x22800b0c000210000000000000000000000000, 0x4000400000000154c0000000008000000000000000)) (br 119 (k 5 7 0x5055d0a59522ba55af6282156ae96a1564a411d1f4ab21c524a094b25c142a094b29d69 0x4323 : ClosedState 279 (0x22000b0c800210000000000000000000000000, 0x4000408000000154c0000000008000000000000000)) (k 3 5 0x21c5dc16a2e90e538b7 0x4323 : ClosedState 279 (0x22000b0c000210000000000000000000000000, 0x4000408000008154c0000000008000000000000000))))) (br 171 (br 96 (k 3 5 0x264b893b27cf1 0x4332 : ClosedState 279 (0x800002200030c000211000000000000000000000000, 0x4000400008000154c0000000000000000000000000)) (k 5 7 0x574a4884a522ba5d4949021492622f93b3c44ec4ec9aa125d42eab288485696ab6a522e4b7 0x4226 : ClosedState 279 (0x800002200030c000210000000000000000000000000, 0x4000400008000154c1000000000000000000000000))) (k 3 4 0xb4a7e52427cab 0x4233 : ClosedState 279 (0x2200030c000210000000000000000000000000, 0x84000400008000154c0000000000000000000000000))))) (k 4 6 0x504574bb14d2ba598a325e14d2a4b7 0x5444 : ClosedState 279 (0x2200030c000010000000000000000000000000, 0x400000000156c0000000000000000000000000))))) (br 94 (br 105 (br 91 (br 183 (br 131 (k 4 5 0x1295dc21c23d634f49a858cae96a5a541 0x4332 : ClosedState 279 (0x8000000022000b0c000200480000000000000000000000, 0x400000000104d0000000000000000000000000)) (br 146 (k 4 6 0x4f4276ab95a4fc5a411e9daae1632764796aae941 0x5444 : ClosedState 279 (0x800000002600030c000200480000000000000000000000, 0x400008000104d0000000000000000000000000)) (k 5 7 0x4fc4f49d8b497b13d2d55d23c2ee9a89495d23a23a47a76ab941 0x5333 : ClosedState 279 (0x800000002200030c000200480000000000000000000000, 0x440008000104d0000000000000000000000000)))) (br 143 (k 5 8 0xae80b55d5292ba9faae2ba5645658b2ae2ae505294e42c6be8b39634a54d 0x4334 : ClosedState 279 (0x2280030c000200480000000000000000000000, 0x80000000400000000104d0000000000000000000000000)) (br 159 (k 5 8 0xbb88e94123c4649c88e9725a44e55929ac58504264912d29c8b288d0be5dca90b29412eeba98b2d529 0x4444 : ClosedState 279 (0x802200030c000200480000000000000000000000, 0x80000000408000000104d0000000000000000000000000)) (k 5 9 0x9daae47afa13b2eeab9474a42d20b513558d594f411ec6a9ac585f1351591692b2b1a7a07f5dd475f57f 0x4223 : ClosedState 279 (0x2200030c000200480000000000000000000000, 0x80000080408000000104d0000000000000000000000000))))) (br 96 (br 79 (br 71 (br 180 (k 5 7 0x5a84ed574244dc4dd4d27e15aab8d184497d2121a5a957525 0x4223 : ClosedState 279 (0x100000002200030c000201400080800000000000000000, 0x400000000104d0080000000000000000000000)) (br 158 (k 5 7 0x30eb8aba51c9902745aadeb585ed5d495590ae94d5ad39 0x4323 : ClosedState 279 (0x402200030c000201400080800000000000000000, 0x10000000400000000104d0080000000000000000000000)) (k 5 8 0x13215d26a5652567c2faab94d17d2de5645f55d4949b09fab215d4954d62d7f 0x4323 : ClosedState 279 (0x2200030c000201400080800000000000000000, 0x10000040400000000104d0080000000000000000000000)))) (k 5 8 0x448a113f2725e44fcad8aca721e21cd572849b1352725351f032eab90e3086d039a4a1d49d1472acb3 0x4332 : ClosedState 279 (0x2200030c000201400080000000000000000000, 0x400000000104d0080000800000000000000000))) (br 142 (br 183 (k 5 9 0x18ca38ae89d94b49421cb55a44c8b482645aad6495594f48f0ac9714f42545749291913b5b48f5a46f 0x4443 : ClosedState 279 (0x800000002240030c000201400000000000000000000000, 0x400000000104d0080080000000000000000000)) (k 5 7 0x17f23e558564b48bfaaeae831a4d47d23c4fc6f5acf1 0x4443 : ClosedState 279 (0x2240030c000201400000000000000000000000, 0x80000000400000000104d0080080000000000000000000))) (br 178 (br 155 (k 5 9 0x9b21c559de1bf132b18494ab62cc78b528e17516ab795721c8f 0x4233 : ClosedState 279 (0x40000082200030c000201400000000000000000000000, 0x404000000104d0080080000000000000000000)) (br 85 (k 5 8 0xa393d14b41c23e4b8b58de21c47cc794d2fe4f48f62c1075a54b2764f56f 0x4333 : ClosedState 279 (0x40000002200030c000201402000000000000000000000, 0x8404000000104d0080080000000000000000000)) (k 4 6 0xabb1e28ebf85a49e8de147276b493d21d6f 0x4323 : ClosedState 279 (0x40000002200030c000201400000000000000000000000, 0x8404000000104d0082080000000000000000000)))) (k 5 10 0x23c730b491e4fc8708f05f48f5a49b1bc09912626d5d4e42cd3512e10e25c9d0439de1395a46f2ad77 0x4443 : ClosedState 279 (0x2200030c000201400000000000000000000000, 0x4000000404000000104d0080080000000000000000000))))) (br 131 (br 55 (br 183 (br 77 (k 5 8 0x14111a4f45056904d509282468a098b5a45645b5694f48f15728e50529 0x4334 : ClosedState 279 (0x8000000022000b0c000200400020000080000000000000, 0x400000000104d1080000000000000000000000)) (k 4 5 0x13d62ca08c596b5dc52cae8ac94158c8f 0x4443 : ClosedState 279 (0x8000000022000b0c000200400000000080000000000000, 0x400000000104d1080020000000000000000000))) (br 143 (k 5 7 0x54a9a2ba9a85dd591632ee2eeaba522ce5645654b62d390ad9365dd41 0x4334 : ClosedState 279 (0x22800b0c000200400000000080000000000000, 0x80000000400000000104d1080000000000000000000000)) (br 119 (br 163 (k 2 2 0x63c4a577 0x4443 : ClosedState 279 (0x80022000b0c800200400000000080000000000000, 0x80000000408000000104d1080000000000000000000000)) (k 5 8 0x3c5635a54d1692faad82d5410949362ad395dc5a45356309b2faad8504c59652445a97d52d87 0x4443 : ClosedState 279 (0x22000b0c800200400000000080000000000000, 0x80000800408000000104d1080000000000000000000000))) (k 5 7 0x5a45a84a4595356ccb1aae2ce1e263454ac61523c55753426d47 0x4323 : ClosedState 279 (0x22000b0c000200400000000080000000000000, 0x80000000408000008104d1080000000000000000000000))))) (br 67 (br 119 (k 5 8 0x31a2d4132564bc9e22f25aaba2969c84b8b50a09e22a45a93616a3162445a8e2558b596f23d69 0x4222 : ClosedState 279 (0x22000b0c800200400000080000000000000000, 0x400000000104d1080000000080000000000000)) (br 63 (k 0 0 0x0 0x5222 : ClosedState 279 (0x22000b0c000200400000088000000000000000, 0x400000008104d1080000000080000000000000)) (br 71 (br 199 (k 4 5 0x1365948eaae16d5a44a4a691d55d47 0x4335 : ClosedState 279 (0x80000000000022000b0c000200400000880000000000000000, 0x400000008104d1080000008080000000000000)) (k 5 8 0xc989e82dad2d183c559296c5826a4244eab2b78d1a8e26a5b4c291d55d9f 0x4323 : ClosedState 279 (0x22000b0c000200400000880000000000000000, 0x800000000000400000008104d1080000008080000000000000))) (k 2 3 0xe214c9b 0x4443 : ClosedState 279 (0x22000b0c000200400000080000000000000000, 0x400000008104d1080000808080000000000000))))) (br 73 (br 63 (k 4 5 0x2c6505a709b51c50450494a8e52d77 0x4222 : ClosedState 279 (0x22000b0c000200400002008000000000000000, 0x400000000104d1080000080080000000000000)) (k 5 9 0xc78c596314123a5acb3b3e0da2d4152b4a9ac794723c5dc62cd397758cef 0x4333 : ClosedState 279 (0x22000b0c000200400002000000000000000000, 0x400000000104d1080000088080000000000000))) (br 85 (k 5 8 0x29659ca392e14b5fc505a709b51c2fa50494a8e16a5fd4b5dc7f16b2ce63ca582828481ac492d54726c8f 0x5323 : ClosedState 279 (0x22000b0c000200402000000000000000000000, 0x400000000104d1080002080080000000000000)) (k 4 7 0x12e22c282c79a70b7b4e63c8f0feb1977 0x4323 : ClosedState 279 (0x22000b0c000200400000000000000000000000, 0x400000000104d1082002080080000000000000)))))) (br 146 (br 71 (br 79 (k 5 8 0x2a4564488b490913aabb3e0bfad25484e8b5564ef0a90449524e5572b45649c83684c96abf85a97d5a55d 0x4323 : ClosedState 279 (0x2600030c000200400080800000000000000000, 0x400008000104d1080000000000000000000000)) (br 142 (k 4 6 0xa589327ec585a852c6b152b484e9695756f 0x4332 : ClosedState 279 (0x2640030c000200400000800000000000000000, 0x400008000104d1080080000000000000000000)) (br 160 (k 4 7 0x4a5632b22dab4aea5a939 0x5332 : ClosedState 279 (0x1002600030c000200400000800000000000000000, 0x404008000104d1080080000000000000000000)) (br 178 (br 67 (k 4 6 0x16f52cae96a14b5bd690d98d657557 0x5323 : ClosedState 279 (0x40000002600030c000200400000880000000000000000, 0x100404008000104d1080080000000000000000000)) (br 55 (k 4 4 0xae96a1c15bd691752fa5bd57 0x5444 : ClosedState 279 (0x40000002600030c000200400000800080000000000000, 0x100404008000104d1080080080000000000000000)) (k 5 7 0xda55dbf58cb78424548915fcb7b160a58b524c9b06d1325d45a95758d8f 0x4443 : ClosedState 279 (0x40000002600030c000200400000800000000000000000, 0x100404008000104d1080080080080000000000000)))) (br 70 (k 5 9 0x2d213a2d44cafa4d40da2d4bea125a49caae1155a54d04c843ad25a93921213d5bc18d7f45559 0x5323 : ClosedState 279 (0x2600030c000200400000c00000000000000000, 0x4000100404008000104d1080080000000000000000000)) (k 4 6 0xc7a762122d25489113a3784885759155c87 0x4223 : ClosedState 279 (0x2600030c000200400000800000000000000000, 0x4000100404008000104d1080080400000000000000000))))))) (br 76 (k 5 8 0x55c5aaca5042721cc9b27c0de27cb50baaae52d0927294826c7f2e42823589f1352cc9d 0x4443 : ClosedState 279 (0x2600030c000200400010000000000000000000, 0x400008000104d1080000800000000000000000)) (k 4 6 0xb285093e122534ab16511a27c27c46aae948b9 0x5444 : ClosedState 279 (0x2600030c000200400000000000000000000000, 0x400008000104d1080010800000000000000000)))) (br 86 (br 156 (k 5 7 0x15d4dd6509126e2d627cf15342cac6969046932a689f1652d22ca5b49f55d29 0x4223 : ClosedState 279 (0x102200030c000200404000000000000000000000, 0x440008000104d1080000000000000000000000)) (br 166 (br 174 (k 4 6 0x1694dc09947438a325a4f1 0x4443 : ClosedState 279 (0x4040002200030c000200404000000000000000000000, 0x10440008000104d1080000000000000000000000)) (k 5 9 0x9f3c44744f878915265790788911522644591e17f3c48a93e25213e789151bd6b 0x4444 : ClosedState 279 (0x40002200030c000200404000000000000000000000, 0x400010440008000104d1080000000000000000000000))) (k 5 8 0x15d26a5bc8f1e22d22ca5b48d4a428462884a5209d93726d2112926a8491e23a464479293c49f 0x5323 : ClosedState 279 (0x2200030c000200404000000000000000000000, 0x4010440008000104d1080000000000000000000000)))) (br 71 (br 160 (k 4 6 0xc78a59632d6489750b196b3c569 0x4443 : ClosedState 279 (0x1002200030c000200400000800000000000000000, 0x440008000104d1084000000000000000000000)) (br 178 (k 5 7 0x55cb396314b2fe4dcb3890abac58ba89e855cb38864689126529 0x4444 : ClosedState 279 (0x40000002200030c000200400000800000000000000000, 0x100440008000104d1084000000000000000000000)) (br 79 (k 4 6 0x5fd6b0992daab84e81c44eaae7885fd574dd5d 0x5223 : ClosedState 279 (0x2200030c000200400080800000000000000000, 0x4000100440008000104d1084000000000000000000000)) (k 5 8 0xab98f1794ecb58ca9692ce3785753f21c5a40f118ab69a22fe84ab20c6932b58d15348d 0x4332 : ClosedState 279 (0x2200030c000200400000800000000000000000, 0x4000100440008000104d1084080000000000000000000))))) (br 171 (k 4 8 0xb30de1fc5e4b2816626d7f2d65e4f15749f 0x4323 : ClosedState 279 (0x800002200030c000200400000000000000000000000, 0x440008000104d1084000800000000000000000)) (br 144 (k 2 2 0xae959 0x4334 : ClosedState 279 (0x2300030c000200400000000000000000000000, 0x80000440008000104d1084000800000000000000000)) (k 5 8 0x56c56ca68a0aba5942749e94d2ca48b620bfad6ac8b3a6e2fe11a27d4d1772d659cbfab2788ac9674a58d 0x4333 : ClosedState 279 (0x2200030c000200400000000000000000000000, 0x80000450008000104d1084000800000000000000000)))))))))) (br 110 (br 89 (k 5 9 0x2325643f8aca6aab89a96d0b3b1a13eaea32a684694109f4645ac614b6a8235eaea6a9c9e2119304ab 0x4332 : ClosedState 279 (0x2200030c004000420000000000000000000000, 0x400000000106d0000000000000000000000000)) (br 155 (k 5 7 0x1652e28c9590575594d507159232a6813ea694146539 0x4444 : ClosedState 279 (0x82200030c004000400000000000000000000000, 0x400000000106d0020000000000000000000000)) (br 120 (k 5 8 0x14115d4d507053a6a60ab242415aab83e88b14e59d4d4642822448d07d2ce8c855d5d2d6504574a34d539 0x5444 : ClosedState 279 (0x2200030d004000400000000000000000000000, 0x8400000000106d0020000000000000000000000)) (k 3 4 0x8389e8aca0eb7939 0x4323 : ClosedState 279 (0x2200030c004000400000000000000000000000, 0x8400000010106d0020000000000000000000000))))) (br 104 (br 119 (br 87 (k 5 8 0xbba723d86750705dca3574b6a72a08244b70a0ac62dc9305dd7d52c9b8f64b8a0959141494b5 0x4323 : ClosedState 279 (0x2200030c800100408000000000000000000000, 0x400000000146d0000000000000000000000000)) (k 4 7 0x1720b196950539244608b5 0x4233 : ClosedState 279 (0x2200030c800100400000000000000000000000, 0x400000000146d0008000000000000000000000))) (k 5 7 0x234a080f6bbaba534c5062aee534a088389f9414e48d5b41ec4e44e48d5b429a478af314b3 0x4223 : ClosedState 279 (0x2200030c000100400000000000000000000000, 0x400000008146d0000000000000000000000000))) (k 5 8 0xab96e2b2116b4a9a0f1574535794d42b24d4b7464132bc85358b5ac1ec2b27898b2d2bb96557539 0x4334 : ClosedState 279 (0x2200030c000000400000000000000000000000, 0x400000000147d0000000000000000000000000))))) (br 108 (br 183 (br 85 (k 4 10 0x508b327a2e54158caea4a51c5ac0b55649b51d2f 0x4323 : ClosedState 279 (0x800000002200030c001000002000000000000000000000, 0x400000000104d0400000000000000000000000)) (br 92 (k 5 6 0x3988128457421446a82b8892892a823a82ba509674953b 0x5223 : ClosedState 279 (0x800000002200030c001000100000000000000000000000, 0x400000000104d0402000000000000000000000)) (br 64 (br 157 (k 4 4 0x356142bc96515d2ce5e557 0x5333 : ClosedState 279 (0x800000202200030c001000000000010000000000000000, 0x400000000104d0502000000000000000000000)) (br 184 (k 3 4 0x17f1594f4a093f 0x4223 : ClosedState 279 (0x1800000002200030c001000000000010000000000000000, 0x20400000000104d0502000000000000000000000)) (k 5 7 0x1352845a8508a097f27eae89a8a11632d458caea824cb4e0bbabaa393527a04e8a158d2550595 0x4323 : ClosedState 279 (0x800000002200030c001000000000010000000000000000, 0x100000020400000000104d0502000000000000000000000)))) (br 157 (k 3 3 0x5755717917950525 0x5333 : ClosedState 279 (0x800000202200030c001000000000000000000000000000, 0x400000000104d0502000010000000000000000)) (k 5 9 0xe613f574a08bb932d38488890d226c5747504d5572babb8730b358c99654574574caaae50571 0x4223 : ClosedState 279 (0x800000002200030c001000000000000000000000000000, 0x20400000000104d0502000010000000000000000)))))) (br 92 (k 5 7 0x4fc62d3d2760ababa9f93d29c32a9f93b494664b39632d249541 0x4443 : ClosedState 279 (0x2200030c001000100000000000000000000000, 0x80000000400000000104d0400000000000000000000000)) (br 197 (k 5 8 0xb327eac84953f0b593f5dcc39674ed5d09e9495fc5ad1f12f1192d2a694958c29abf91f574ab 0x5444 : ClosedState 279 (0x2000000000002200030c001000000000000000000000000000, 0x80000000400000000104d0500000000000000000000000)) (k 3 4 0x2fe59c8f92f 0x4443 : ClosedState 279 (0x2200030c001000000000000000000000000000, 0x200080000000400000000104d0500000000000000000000000))))) (br 96 (br 92 (k 3 5 0xe65984385910a4791f 0x4333 : ClosedState 279 (0x2200030c000001100000000000000000000000, 0x400000000114d0400000000000000000000000)) (br 85 (k 4 5 0x23d3b27ab7829a2d56323d7f 0x4335 : ClosedState 279 (0x2200030c000001002000000000000000000000, 0x400000000114d0500000000000000000000000)) (k 5 8 0xab8b1afe2ba4f4ab9471694ed6f05aaba11e1572c647afebe89f9470a3a322d49913d2aeb893b5bc9d 0x4233 : ClosedState 279 (0x2200030c000001000000000000000000000000, 0x400000000114d0502000000000000000000000)))) (br 92 (k 4 6 0x51ca082e29faba9282ba9dade47c332ae9694fd57 0x4443 : ClosedState 279 (0x2200030c000000100000000000000000000000, 0x400000000114d1400000000000000000000000)) (k 5 7 0x1572fe47c21c4ed571630b4aae9d91eb788c88110e4ec13b10e1a91e4c93a20e47cab 0x4333 : ClosedState 279 (0x2200030c000000000000000000000000000000, 0x400000000114d1500000000000000000000000)))))))))
  exact ⟨closedCube1, closedCube4, closedCube22⟩
private theorem closedCube1 : ClosedState 279 (0x22008300200000000000000000000000000000, 0x40000008880080080800000000000000000000) := replay.1
private theorem closedCube4 : ClosedState 279 (0x22008300200000080000000000000000000000, 0x40000008880080000000000000000000000000) := replay.2.1
private theorem closedCube22 : ClosedState 279 (0x2200030c000000000000000000000000000000, 0x400000000000c0000000000000000000000000) := replay.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro c hl hr h0 hc hne hav
  have h150 : c 150 = false := by
    have h := hne 0 (by decide)
    change c 128 ≠ c 150 at h
    cases e : c 150 <;> simp_all
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · have e145 : c 145 = true := hq (145, true) (by decide)
    have e123 : c 123 = false := hq (123, false) (by decide)
    have e103 : c 103 = false := hq (103, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e119 : c 119 = false := hq (119, false) (by decide)
    have e135 : c 135 = true := hq (135, true) (by decide)
    have e117 : c 117 = true := hq (117, true) (by decide)
    have e91 : c 91 = false := hq (91, false) (by decide)
    have e83 : c 83 = false := hq (83, false) (by decide)
    apply closedCube1 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300200000000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 117] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact h0 | exact hl | exact hr | simp [h0, hl, hr, h150, e145, e123, e103, e115, e119, e135, e117, e91, e83]
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008880080080800000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 91, 83] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h0, hl, hr, h150, e145, e123, e103, e115, e119, e135, e117, e91, e83]
  · have e145 : c 145 = true := hq (145, true) (by decide)
    have e123 : c 123 = false := hq (123, false) (by decide)
    have e103 : c 103 = false := hq (103, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e119 : c 119 = false := hq (119, false) (by decide)
    have e135 : c 135 = true := hq (135, true) (by decide)
    have e117 : c 117 = true := hq (117, true) (by decide)
    have e91 : c 91 = true := hq (91, true) (by decide)
    apply closedCube4 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300200000080000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 117, 91] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact h0 | exact hl | exact hr | simp [h0, hl, hr, h150, e145, e123, e103, e115, e119, e135, e117, e91]
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008880080000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [h0, hl, hr, h150, e145, e123, e103, e115, e119, e135, e117, e91]
  · have e145 : c 145 = true := hq (145, true) (by decide)
    have e123 : c 123 = true := hq (123, true) (by decide)
    have e102 : c 102 = false := hq (102, false) (by decide)
    have e122 : c 122 = true := hq (122, true) (by decide)
    have e103 : c 103 = false := hq (103, false) (by decide)
    apply closedCube22 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x2200030c000000000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 123, 122] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact h0 | exact hl | exact hr | simp [h0, hl, hr, h150, e145, e123, e102, e122, e103]
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x400000000000c0000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 102, 103] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> simp [h0, hl, hr, h150, e145, e123, e102, e122, e103]
