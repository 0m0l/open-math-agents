import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/- The branch certificates adapt Michael Siebert's Green14.W_3_15 checker.
   The checker drops a packed lane once red and blue propagation force the same cell. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3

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
private theorem replay : ClosedState 279 (0x26000308000040000000000000000000000000, 0x40000000000000000000000000000000000000)
    ∧ ClosedState 279 (0x800000020002300080000000400000000000000000000, 0x842400000010000100000000000000000000000)
    ∧ ClosedState 279 (0x2200030c000080000000000000000000000000, 0x40000000000040000000000000000000000000) := by
  have closedCube10 : ClosedState 279 (0x26000308000040000000000000000000000000, 0x40000000000000000000000000000000000000) :=
    (br 121 (br 168 (br 142 (br 179 (k 5 7 0x28457824cbf18e2ac17a665692bcd50b796e1662b45099e2acd9 0x5223 : ClosedState 279 (0x80100002640030a000040000000000000000000000000, 0x40000000000000000000000000000000000000)) (br 159 (k 3 4 0x2dee3ad20b326cd9 0x4443 : ClosedState 279 (0x100802640030a000040000000000000000000000000, 0x800000040000000000000000000000000000000000000)) (br 151 (k 4 5 0x33cb488d62c33c598c589b3656f 0x4443 : ClosedState 279 (0x10000a640030a000040000000000000000000000000, 0x800008040000000000000000000000000000000000000)) (k 5 10 0xaf5ad8f29619d332ac97118133a64462d650678c715634d8b15eaca965056f 0x5323 : ClosedState 279 (0x100002640030a000040000000000000000000000000, 0x8000080c0000000000000000000000000000000000000))))) (br 172 (br 151 (k 5 9 0x2ac578c531c336c5ad231626cd92f6b782943c8ab0d12042acd962d4b 0x4222 : ClosedState 279 (0x110000a600030a000040000000000000000000000000, 0x40400000000000000000000000000000000000)) (br 183 (k 5 8 0x645691b25ec17a4f84f8d69952054109f355c705b93e5942cc9b8cf29431c679aac58af 0x4443 : ClosedState 279 (0x801100002600030a000040000000000000000000000000, 0xc0400000000000000000000000000000000000)) (k 4 6 0x489b32f62bd67050b162bccf 0x3223 : ClosedState 279 (0x1100002600030a000040000000000000000000000000, 0x80000000c0400000000000000000000000000000000000)))) (br 182 (k 5 8 0x3c438e2bd6f5a5410f1294362282b48d6574bd16906d17a448b29412e4d5 0x5222 : ClosedState 279 (0x400100002600030a000040000000000000000000000000, 0x10000040400000000000000000000000000000000000)) (br 178 (k 4 7 0x2bc5a42346ca5ec581a2b48d95bc6394a17a2e4d5 0x4223 : ClosedState 279 (0x40100002600030a000040000000000000000000000000, 0x4010000040400000000000000000000000000000000000)) (k 5 9 0x4697a1362bc8104fcc789f63463a6e0af5bcbda5e26e18b2352f2f571 0x4323 : ClosedState 279 (0x100002600030a000040000000000000000000000000, 0x4410000040400000000000000000000000000000000000)))))) (br 182 (br 106 (br 70 (k 5 9 0xb9276aea520d08b22f4a117e1a152da531e03597a5f8af53569 0x4444 : ClosedState 279 (0x400000002600030a000440000000400000000000000000, 0x1000040000000000000000000000000000000000000)) (br 105 (br 71 (k 5 9 0xa598f0ac9415bc9f94b72c2521a46d2b4534a093f67c27aac93f1594ed5d 0x4444 : ClosedState 279 (0x400000002600030a000640000000800000000000000000, 0x1000040000000000000000000400000000000000000)) (k 4 6 0x2844982ba3e8a126c9f0d094259cbf 0x4233 : ClosedState 279 (0x400000002600030a000640000000000000000000000000, 0x1000040000000000000000000c00000000000000000))) (k 4 7 0x12216928244b3a574508ae8478a15a4af 0x4335 : ClosedState 279 (0x400000002600030a000440000000000000000000000000, 0x1000040000000000200000000400000000000000000)))) (br 105 (br 88 (k 3 3 0x56a9617f4fc9b 0x4323 : ClosedState 279 (0x400000002600030a000240010000000000000000000000, 0x1000040000000000400000000000000000000000000)) (br 148 (k 5 10 0x1721a48f17eaea765056f15d29a594b7a7e0568ab16eb4a9a050b326cc8d57567 0x4323 : ClosedState 279 (0x400000003600030a000240000000000000000000000000, 0x1000040000000000400010000000000000000000000)) (k 5 7 0x11e2856f5a462d4d2ba2825a44f49f94d67c2e4ac969574bd 0x4332 : ClosedState 279 (0x400000002600030a000240000000000000000000000000, 0x1000050000000000400010000000000000000000000)))) (br 104 (br 95 (k 5 8 0x574b494d4fc574b716f252528bd0a0ade274cc84ed5d4a48d 0x5333 : ClosedState 279 (0x400000002600030a000140800000000000000000000000, 0x1000040000000000600000000000000000000000000)) (br 99 (k 3 4 0x5056f0a594d2c52f 0x4443 : ClosedState 279 (0x400000002600030a000148000000000000000000000000, 0x1000040000000000600800000000000000000000000)) (k 5 7 0x2ba20d3f09f91a5c811aa0a7e7881625490617a504b515b27e52cae91a4785649d9415bc106488b54fcb7 0x5222 : ClosedState 279 (0x400000002600030a000140000000000000000000000000, 0x1000040000000000608800000000000000000000000)))) (k 4 6 0x574a692928216f2cea082c459942948315695348d 0x3223 : ClosedState 279 (0x400000002600030a000040000000000000000000000000, 0x1000040000000000700000000000000000000000000))))) (br 105 (br 172 (br 183 (br 189 (k 3 5 0xa084f8b7156575a5 0x4332 : ClosedState 279 (0x20801000002600030a000240000000000000000000000000, 0x4001000040000000000000000000000000000000000000)) (br 210 (k 3 4 0x2ba5a82249f5a427d9f 0x5323 : ClosedState 279 (0x4000000801000002600030a000240000000000000000000000000, 0x204001000040000000000000000000000000000000000000)) (br 203 (k 4 8 0x1954dd690684a118a4f84f88b33c4d88e94121d9f 0x4323 : ClosedState 279 (0x80000801000002600030a000240000000000000000000000000, 0x40000204001000040000000000000000000000000000000000000)) (k 5 9 0x13b29650448ba22742f42d44889d18a2f49f10e2c537 0x4443 : ClosedState 279 (0x801000002600030a000240000000000000000000000000, 0x40800204001000040000000000000000000000000000000000000))))) (k 5 9 0x16209316233d9f59c5a413a33c4fb16a5813e26d155ec17a26cd55a4aea9a4dd7f 0x4333 : ClosedState 279 (0x1000002600030a000240000000000000000000000000, 0xc001000040000000000000000000000000000000000000))) (br 157 (br 77 (k 5 9 0x2d2ad823a4f88d17a2c55b2ca17a16518b4a46d70427d7b5756f 0x4443 : ClosedState 279 (0x202600030a000240000020000000000000000000, 0x4011000040000000000000000000000000000000000000)) (br 71 (br 174 (k 5 9 0x2e2354b28c697b42423a354b2ade4fcb39875a4584c382d56f62c33c5b89d59d29 0x4444 : ClosedState 279 (0x4000202600030a000240000000800000000000000000, 0x4011000040000000000000000020000000000000000000)) (k 5 9 0xb38a08705693025c59f06aad256adead89f82b5675a54d 0x5223 : ClosedState 279 (0x202600030a000240000000800000000000000000, 0x4051000040000000000000000020000000000000000000))) (k 3 4 0xb596f2f612924d67 0x4332 : ClosedState 279 (0x202600030a000240000000000000000000000000, 0x4011000040000000000000000020800000000000000000)))) (k 5 8 0x1670c789f62d650316bfad2a685a57f16f5954b28219932e5bd694fd1d 0x5323 : ClosedState 279 (0x2600030a000240000000000000000000000000, 0x4011002040000000000000000000000000000000000000)))) (br 189 (br 165 (br 87 (k 0 0 0x0 0x4444 : ClosedState 279 (0x20000020002600030a000040008000000000000000000000, 0x4001000040000000000200000000000000000000000000)) (k 5 9 0xfe2ca504ac9691aa5f8b2941252314c75dc2ee5648312611e1fc162b292929a5481fd6529a5748d2cd8b 0x5332 : ClosedState 279 (0x20000020002600030a000040000000000000000000000000, 0x4001000040000000000200008000000000000000000000))) (br 160 (k 4 7 0xe91b22ccbbade4bc5359f 0x5223 : ClosedState 279 (0x20000001002600030a000040000000000000000000000000, 0x4001200040000000000200000000000000000000000000)) (br 158 (k 5 7 0x1aaac8a68b38b74ec166b7859a5e2ca3166cd7f2dd595a45bc166b28d55655d 0x5223 : ClosedState 279 (0x20000000402600030a000040000000000000000000000000, 0x4001210040000000000200000000000000000000000000)) (k 5 7 0x9b1912ce5f8af0bf1652b257aba2b21aa25eac8b3a76b483166cafe5642dd675754d 0x5323 : ClosedState 279 (0x20000000002600030a000040000000000000000000000000, 0x4001214040000000000200000000000000000000000000))))) (br 203 (k 4 9 0x2eea585bd5931467811d2cab4ade4eca0ab24fcb7 0x4332 : ClosedState 279 (0x80000000000002600030a000040000000000000000000000000, 0x204001000040000000000200000000000000000000000000)) (br 210 (k 5 9 0x3165845a497ab2a68a59694742de30e5dd5d4ec159474caade5fd3d0474bb9b2b7a821695745dd614fcb7 0x4223 : ClosedState 279 (0x4000000000000002600030a000040000000000000000000000000, 0x800204001000040000000000200000000000000000000000000)) (k 5 7 0xb0a7e12f62c584bbacaa5815e2fd694ed4d0a6858a6eb49772ea52d59 0x5323 : ClosedState 279 (0x2600030a000040000000000000000000000000, 0x40800204001000040000000000200000000000000000000000000)))))))) (br 94 (br 116 (br 168 (br 172 (k 4 7 0x1760b911e598bb156348b7 0x4323 : ClosedState 279 (0x11000026000308100040400000000000000000000000, 0x40000002000000000000000000000000000000)) (k 5 7 0x4d8b4aca11a62c5f86b2e6b885b8bf18e2e216f644b4a823685984d96e1aa594c762d63 0x5323 : ClosedState 279 (0x1000026000308100040400000000000000000000000, 0x10000040000002000000000000000000000000000000))) (br 119 (k 5 7 0x16f316b195901b4d52524d8b493724cbf04d8a156424c9e84796b504a6ac652cc7 0x4323 : ClosedState 279 (0x26000308900040400000000000000000000000, 0x1000040000002000000000000000000000000000000)) (br 189 (br 91 (k 4 8 0x15916903fb162fc63ac6a68b196f5043653b 0x4334 : ClosedState 279 (0x200000000026000308100040480000000000000000000000, 0x1000040000002800000000000000000000000000000)) (br 70 (k 5 8 0x1694dc948da14d56413ec08ac91ea5b161093021fcb486768414d354949262d24249b1b4bf 0x5323 : ClosedState 279 (0x200000000026000308100040400000400000000000000000, 0x1000040000002800000080000000000000000000000)) (k 5 8 0x2ac2c6ba97e0acafe9496f0b51560ab2048f0ab17223c9f2cc5bc9798e1aa5dc29a6aaae5bc2149f2fc9b 0x5323 : ClosedState 279 (0x200000000026000308100040400000000000000000000000, 0x1000040000002800000080000400000000000000000)))) (k 5 7 0x2b65344fc5a4acaaed085a49fa9ac58a093d2b2ba8b28b1a821634f49f8b493f1635d5412dd97 0x4233 : ClosedState 279 (0x26000308100040400000000000000000000000, 0x200001000040000002800000000000000000000000000000))))) (br 119 (br 105 (br 197 (k 5 9 0x4e8534a591a5945349f94b5a48f0a594227e5499e2c61aa9f8b897b4dc9316f1514dc9f 0x4333 : ClosedState 279 (0x20000000000026000308800240400000000000000000000000, 0x40000002100000000000000000000000000000)) (br 80 (k 4 8 0xb1a824eca591eb78a88b1ab29b85b55d08f52d29 0x4332 : ClosedState 279 (0x26000308800240400100000000000000000000, 0x20000000000040000002100000000000000000000000000000)) (br 206 (k 5 7 0x276296ac91e09b13e08f4ed6f5a4d50a08b15a4aca6e13a5eca5821c9b0baade52c9f23d29 0x4443 : ClosedState 279 (0x4000000000000026000308800240400000000000000000000000, 0x20000000000040000002100000000100000000000000000000)) (k 5 7 0x14b58c9dade1695bca5a5209f5ec26d634dc2c223a8c92923daf 0x4223 : ClosedState 279 (0x26000308800240400000000000000000000000, 0x4020000000000040000002100000000100000000000000000000))))) (br 61 (br 80 (k 0 0 0x0 0x5222 : ClosedState 279 (0x26000308800040400100002000000000000000, 0x40000002100200000000000000000000000000)) (k 5 9 0x5b23d691220b49595ec490a5ade2f69b91e5785bd6915d063d6f2fe329375a4af09e8d3a82b797731cfb 0x5223 : ClosedState 279 (0x26000308800040400000002000000000000000, 0x40000002100200000100000000000000000000))) (br 77 (br 125 (k 5 6 0x15e18c4384089113b0635bc892321aa20463891564b7 0x4323 : ClosedState 279 (0x26000328800040400020000000000000000000, 0x40000002100200000000002000000000000000)) (br 197 (k 4 6 0x5a53b27e52c094af6a696e468a1 0x4222 : ClosedState 279 (0x20000000000026000308800040400020000000000000000000, 0x40000022100200000000002000000000000000)) (br 206 (k 5 8 0xb48910491692962dc8f2bc2dc2bcd526e169564ae94b31cb5087284112838839422dcbf 0x4323 : ClosedState 279 (0x4000000000000026000308800040400020000000000000000000, 0x20000000000040000022100200000000002000000000000000)) (k 4 7 0x41c6382dd7b0da13d564a094b2d45fc21cc7285c1 0x4332 : ClosedState 279 (0x26000308800040400020000000000000000000, 0x4020000000000040000022100200000000002000000000000000))))) (br 73 (br 71 (k 4 6 0x16116a9f8b714d18f2c69b95e2f658cc7 0x4323 : ClosedState 279 (0x26000308800040400002800000000000000000, 0x40000002100200000020002000000000000000)) (br 106 (k 5 8 0x508a894d27ec585f9b21372843e85acbba3a6844ec9bb1644ab20bf1422bd690a157529 0x5222 : ClosedState 279 (0x26000308800440400002000000000000000000, 0x40000002100200000020802000000000000000)) (k 4 8 0x1635445a8b0a8227e5445053746411aaea52428a1 0x5222 : ClosedState 279 (0x26000308800040400002000000000000000000, 0x40000002100600000020802000000000000000)))) (k 0 0 0x0 0x4444 : ClosedState 279 (0x26000308800040400000000000000000000000, 0x40000002100200000022002000000000000000)))))) (br 114 (br 148 (br 95 (k 4 7 0x47a96ac9412ba8c858c8f058d9134255ace2cd7b 0x4332 : ClosedState 279 (0x36000308040040c00000000000000000000000, 0x40000002900000000000000000000000000000)) (br 70 (k 5 7 0xa594129a2f605f2044896e4d852d692ba5045b82bd4b29a50452d5d5ecb3 0x4444 : ClosedState 279 (0x36000308040040400000400000000000000000, 0x40000002900000800000000000000000000000)) (k 4 5 0x5048f2dc1fc5b8bba32504b3 0x4334 : ClosedState 279 (0x36000308040040400000000000000000000000, 0x40000002900000800000400000000000000000)))) (br 172 (br 197 (k 5 7 0xb49362444f49d9720b72345897705bae6979661422cccf 0x4323 : ClosedState 279 (0x20000010000026000308040040400000000000000000000000, 0x50000002900000000000000000000000000000)) (br 183 (k 5 8 0xb68b7026cbb23c2cccf09b1662f65a4479565f8da2aeba8bd88c82fc59ada46ad22dcaf 0x4323 : ClosedState 279 (0x8010000026000308040040400000000000000000000000, 0x20000000000050000002900000000000000000000000000000)) (k 5 8 0xbf9660d2504bf08d0bb95711e5f9360b92eeb48912ae5b9aa25e2bc2bc558bf46537 0x5323 : ClosedState 279 (0x10000026000308040040400000000000000000000000, 0x20008000000050000002900000000000000000000000000000)))) (br 160 (k 5 7 0x8f4dc5b82fc2fcaf2eab795216d2a2b7a3210a031adeb691e15623cb31732dcb9 0x5223 : ClosedState 279 (0x10026000308040040400000000000000000000000, 0x10000050000002900000000000000000000000000000)) (k 5 9 0xbb89f8c5aa2caad20b69360479664bcab62c9bad2a6919 0x4334 : ClosedState 279 (0x26000308040040400000000000000000000000, 0x10010050000002900000000000000000000000000000))))) (br 108 (br 95 (br 179 (k 5 8 0x504126bb9aa5bc2ac498bb8baa82d2ac25b8a695d1412dd1908e8e61aa2dc8e89358d51 0x4323 : ClosedState 279 (0x800000026000308001040c00000000000000000000000, 0x40000002940000000000000000000000000000)) (br 125 (k 4 4 0x338c6136a88338a0aa246485 0x4334 : ClosedState 279 (0x26000328001040c00000000000000000000000, 0x800000040000002940000000000000000000000000000)) (k 5 8 0xbb96f2a2464544655190409361ccbb8bb9635042fea69652ee505612dcb3 0x5332 : ClosedState 279 (0x26000308001040c00000000000000000000000, 0x800000040000022940000000000000000000000000000)))) (br 90 (k 3 4 0xb302c94e26cb7 0x4223 : ClosedState 279 (0x26000308001040440000000000000000000000, 0x40000002940000800000000000000000000000)) (br 85 (br 89 (k 5 7 0x1410f6a889f8a0ad62de3da32058c5962d4d0590e25453f05458b5a4b09414bcb7 0x4323 : ClosedState 279 (0x26000308001040422000000000000000000000, 0x40000002940000840000000000000000000000)) (k 3 4 0x4bc2144d83f96f59cb7 0x4323 : ClosedState 279 (0x26000308001040402000000000000000000000, 0x40000002940000860000000000000000000000))) (k 2 3 0x464638cf 0x4333 : ClosedState 279 (0x26000308001040400000000000000000000000, 0x40000002940000842000000000000000000000))))) (br 106 (br 168 (br 92 (br 171 (k 2 3 0x474468a1 0x4334 : ClosedState 279 (0x9000026000308000440500000000000000000000000, 0x40000002941000000000000000000000000000)) (k 5 8 0x504b2ac65b4ac8ac84f8bf11e2bdb919530a5b5415ec2da3691d063c8f34c4f8af12f2ce4fcb762d69 0x4444 : ClosedState 279 (0x1000026000308000440500000000000000000000000, 0x8000040000002941000000000000000000000000000))) (k 5 8 0xa118b2da16e27c50a3a448af03498b18e5085b9362bd590ac93617e13f2dc9b20509 0x5323 : ClosedState 279 (0x1000026000308000440400000000000000000000000, 0x40000002941000100000000000000000000000))) (br 91 (br 174 (k 5 7 0xb48b4aca1695bcb3ab20c756458569534644ab82b2d2adeb4a762ce156c58d0aae2d53f 0x4222 : ClosedState 279 (0x40000026000308000440480000000000000000000000, 0x1000040000002941000000000000000000000000000)) (br 185 (k 4 7 0x59c5f85bc9b2ee58cfb13f62d69 0x4333 : ClosedState 279 (0x20000000026000308000440480000000000000000000000, 0x41000040000002941000000000000000000000000000)) (k 5 9 0xb397b5a4a6847a7e17708f25e4d88d16a09b22c3997eb48ab93f42481 0x4223 : ClosedState 279 (0x26000308000440480000000000000000000000, 0x20041000040000002941000000000000000000000000000)))) (br 105 (br 174 (br 180 (k 5 7 0x5092623ccf04fc9b1f434213f6858b2248f1372849f 0x4332 : ClosedState 279 (0x1040000026000308000640400000000000000000000000, 0x1000040000002941000080000000000000000000000)) (k 5 8 0x1656450900da5faf64684d96a2852908d0bf0bf2357b14217e23cb50b534a64424d7b55d59 0x4332 : ClosedState 279 (0x40000026000308000640400000000000000000000000, 0x1001000040000002941000080000000000000000000000))) (br 53 (k 5 9 0x252ab92609d0fca0852c4d8a598b2c2b1ad216152d0963c8f052d69284cf 0x5332 : ClosedState 279 (0x26000308000640400000000020000000000000, 0x41000040000002941000080000000000000000000000)) (k 5 12 0x1672fe49ac627cab96f564a096d047b1e0a123ccf18b04491e1f46d1424f83f5a59f 0x4444 : ClosedState 279 (0x26000308000640400000000000000000000000, 0x41000040000002941000080000000020000000000000)))) (br 182 (br 77 (k 5 8 0x5fa7e15e62c0fa3693e15e62d7309f0a6b865dc58ca6a525f8d6b489f97714b27aac89d93f4a55d 0x4223 : ClosedState 279 (0x4000000026000308000440400020000000000000000000, 0x1000040000002941200080000000000000000000000)) (k 4 6 0x2bc508b494b2ba498bb17b2962ee52d692122bcbf 0x4323 : ClosedState 279 (0x4000000026000308000440400000000000000000000000, 0x1000040000002941200080020000000000000000000))) (br 77 (br 95 (k 4 5 0x1c44e84246b6745a4a095928455cfb 0x4334 : ClosedState 279 (0x26000308000440c00020000000000000000000, 0x4001000040000002941200080000000000000000000000)) (k 5 8 0x4f5295748485788f25eb481a12823593e4680b61649f1024691e3ecbb 0x4444 : ClosedState 279 (0x26000308000440400020000000000000000000, 0x4001000040000002941200880000000000000000000000))) (k 4 6 0x11e2bc2ee58c848d62b24a4d08af24cbf 0x4233 : ClosedState 279 (0x26000308000440400000000000000000000000, 0x4001000040000002941200080020000000000000000000))))))) (br 174 (k 5 8 0x2de62c276b781129eadeac94d0b79712f64794d4dc9f16916a2e565 0x4334 : ClosedState 279 (0x40000026000308000040400000000000000000000000, 0x40000002941400000000000000000000000000)) (br 53 (k 5 8 0x7f18121204da52c7ad24783f93f17b13f26ed99630bd8b4a96c78cf62c8f59458cb38b79375a541 0x5333 : ClosedState 279 (0x26000308000040400000000020000000000000, 0x40000040000002941400000000000000000000000000)) (k 5 8 0x1522756317b03891a2a56962c8f08d0fa5984694113e09f564a69410fd9f 0x4333 : ClosedState 279 (0x26000308000040400000000000000000000000, 0x40000040000002941400000000000020000000000000))))))))) (br 106 (br 168 (br 85 (br 177 (k 5 11 0x56b1e31c29a505691b2564cf14d3065643188d16e63cbf0bf4dc26c1caa0b62b78568a10b73652f 0x4323 : ClosedState 279 (0x201000026000308000440002000000000000000000000, 0x40000002000000400000000000000000000000)) (br 172 (k 5 8 0x16b0b699d284a085cd690369226cb4ab7850ace2e613662c6c8c75bd37 0x4335 : ClosedState 279 (0x11000026000308000440002000000000000000000000, 0x200000040000002000000400000000000000000000000)) (br 142 (k 5 7 0x1b2173504b909b2825346d14216b32a569731955349506ca7e5355d 0x4443 : ClosedState 279 (0x1000026400308000440002000000000000000000000, 0x210000040000002000000400000000000000000000000)) (k 5 7 0xa68ad0d209b2ca568a0ae65c95d09519130a2e64a95d59509 0x5444 : ClosedState 279 (0x1000026000308000440002000000000000000000000, 0x210000040400002000000400000000000000000000000))))) (br 166 (br 172 (k 4 7 0x18558c1b32fc9b55c5782fc57ae69b967 0x4444 : ClosedState 279 (0x11400026000308000440000000000000000000000000, 0x40000002000000402000000000000000000000)) (br 182 (k 2 2 0x26ce5 0x3223 : ClosedState 279 (0x4001400026000308000440000000000000000000000000, 0x10000040000002000000402000000000000000000000)) (br 177 (k 5 9 0x16e2bda562c62c18f2b44db1640b8208f62c4d8bb3941262dcad14a6c84bcb71762fce9 0x4323 : ClosedState 279 (0x201400026000308000440000000000000000000000000, 0x4010000040000002000000402000000000000000000000)) (k 4 6 0xb3957654102c6b82b495d 0x4443 : ClosedState 279 (0x1400026000308000440000000000000000000000000, 0x4210000040000002000000402000000000000000000000))))) (br 103 (br 177 (k 5 7 0xab86d0ad2ec8f0a0ace55c930b79575645bcc2a5e63c18eb798d50483 0x5333 : ClosedState 279 (0x2010000260003080004c0000000000000000000000000, 0x400040000002000000402000000000000000000000)) (k 5 8 0x5c95e16f56423469446ade978b2857ab2a582dc370da22c698834fd8b 0x5323 : ClosedState 279 (0x10000260003080004c0000000000000000000000000, 0x200400040000002000000402000000000000000000000))) (br 49 (br 193 (k 5 8 0x9b0b92bcbb05084d91e58d6f2ce4fcbf0acb6e2bcb7 0x4222 : ClosedState 279 (0x2000001000026000308000440000000000002000000000000, 0x400040000002000080402000000000000000000000)) (k 5 7 0x2ec4fc12a4f9b255cbf0398956ec2b64d8956940e697ac65b8af 0x5444 : ClosedState 279 (0x1000026000308000440000000000002000000000000, 0x2000000400040000002000080402000000000000000000000))) (k 4 6 0x20e4d88b2fc12a4fc57a1258cb7 0x4334 : ClosedState 279 (0x1000026000308000440000000000000000000000000, 0x400040000002000080402000000002000000000000)))))) (br 119 (br 172 (br 180 (br 155 (k 4 5 0x13e4bc5bc1364fae660d93 0x5223 : ClosedState 279 (0x1010000826000308800440000000000000000000000000, 0x1000040000002000000400000000000000000000000)) (k 5 9 0x17b316a68678af52d7f14d0458a15ccb194b31667a5e1952bc5b8b113b6956f 0x5444 : ClosedState 279 (0x1010000026000308800440000000000000000000000000, 0x1000840000002000000400000000000000000000000))) (br 174 (k 5 8 0xa68b50b52f6a584e8af16a0af16e4d8c89629dade5dc58c1b2c89295bd37 0x4443 : ClosedState 279 (0x50000026000308800440000000000000000000000000, 0x1001000040000002000000400000000000000000000000)) (k 5 8 0x5ec2dc5a8af14d16e2bc5aa2a16f33c33d3d15e3229db32b186397b067ade5dda50679b231cbd9296654b 0x4332 : ClosedState 279 (0x10000026000308800440000000000000000000000000, 0x1041000040000002000000400000000000000000000000)))) (br 180 (br 166 (br 176 (k 3 4 0x754951875758b 0x4323 : ClosedState 279 (0x1100400026000308800440000000000000000000000000, 0x11000040000002000000400000000000000000000000)) (br 189 (k 5 8 0x1b58f3225fc748b69f618231c27cbf1372fe5789496ece824c4195e16534224d2f2fe5b8568b134d8b 0x4332 : ClosedState 279 (0x201000400026000308800440000000000000000000000000, 0x111000040000002000000400000000000000000000000)) (k 5 7 0x31c568b10b695a728cf97330eae89d9732c64a858c62cb9b4a4a85b8af39595 0x4334 : ClosedState 279 (0x1000400026000308800440000000000000000000000000, 0x200111000040000002000000400000000000000000000000)))) (br 165 (k 3 3 0xc58b199e0c75dd29 0x4323 : ClosedState 279 (0x1000200026000308800440000000000000000000000000, 0x11400040000002000000400000000000000000000000)) (k 5 7 0x4589333d8b12f16e2e6cc96b0b117eb0a8202dd8b60d3f26e2de5942fc2eec5b4a4dd294ed5d 0x5223 : ClosedState 279 (0x1000000026000308800440000000000000000000000000, 0x11600040000002000000400000000000000000000000)))) (br 148 (k 5 9 0x18d2c22da08d1622de5dcf1634674c596117ebd8a14ed5d1652ee5854b 0x5444 : ClosedState 279 (0x36000308800440000000000000000000000000, 0x1011000040000002000000400000000000000000000000)) (k 5 7 0xb7365652dab18b196d52c2d42dc5a9f616ac585b8b503d95a2d4fb36561 0x4444 : ClosedState 279 (0x26000308800440000000000000000000000000, 0x1011000050000002000000400000000000000000000000))))) (br 105 (br 174 (br 166 (k 5 9 0x30aab9672fe17f6345fc58b3a61cb3861c1a4ab16e2b48f0ad1622dd3f62d6917b18758d29 0x4323 : ClosedState 279 (0x40400026000308000640000000000000000000000000, 0x1000040000002800000400000000000000000000000)) (br 157 (br 95 (k 3 6 0x12909b5646d23a47967 0x4332 : ClosedState 279 (0x40002026000308000640800000000000000000000000, 0x1400040000002800000400000000000000000000000)) (k 5 9 0x4dc1a42de369670368b52f6b78d290959d8b56406d0d88dac59722b81a58d18d1a55a41e4b562c8b4a48f 0x4443 : ClosedState 279 (0x40002026000308000640000000000000000000000000, 0x1400040000002800000c00000000000000000000000))) (k 5 8 0x4fcb285a4bd91eac8ac94b27e678b693f2ca05aade16934ab7a6e52d8b56529 0x5223 : ClosedState 279 (0x40000026000308000640000000000000000000000000, 0x1402040000002800000400000000000000000000000)))) (br 74 (k 5 10 0xbf5a49f0c79632ac2c6534ab33c6b05954b05589316e27d695358b011e558b7126a6847a76b490959cad 0x5332 : ClosedState 279 (0x26000308000640000004000000000000000000, 0x41000040000002800000400000000000000000000000)) (br 194 (br 172 (k 5 7 0xb38da9d94d1692ae678a593729abf855d3b16933d9f 0x4332 : ClosedState 279 (0x4000010000026000308000640000000000000000000000000, 0x41000040000002800000400004000000000000000000)) (k 5 9 0x4ed610478b14ec23c748b1316b28abb2ab483596733ea094d 0x4444 : ClosedState 279 (0x4000000000026000308000640000000000000000000000000, 0x51000040000002800000400004000000000000000000))) (br 204 (br 44 (k 5 9 0xacb16b49632ac4e91e1592524784ed5716f2aeac93ecf833d5902c6b29592ac8f52c6b 0x4443 : ClosedState 279 (0x1000000000000026000308000640000000000000100000000000, 0x4000041000040000002800000400004000000000000000000)) (k 5 7 0x2522aeac82acb909f0d62aca104ed572825649f24569 0x4323 : ClosedState 279 (0x1000000000000026000308000640000000000000000000000000, 0x4000041000040000002800000400004000000100000000000))) (br 54 (br 180 (k 5 9 0x558930bf9364f874849ace5f8ac8b3a824fc0d2c6855936a6830e4689127c5c8ab06912627cad4ec8f 0x4223 : ClosedState 279 (0x1000000026000308000640000000000040000000000000, 0x1004000041000040000002800000400004000000000000000000)) (br 176 (k 2 2 0x1ac424ad 0x4334 : ClosedState 279 (0x100000026000308000640000000000040000000000000, 0x1004001041000040000002800000400004000000000000000000)) (br 160 (k 1 1 0x18d 0x4333 : ClosedState 279 (0x10026000308000640000000000040000000000000, 0x1004001141000040000002800000400004000000000000000000)) (k 5 8 0x4f8b115a2f65acb6a9a0ad6356516d2962c65b42c5c1535910bd82ac58b22b7a7653411e27d8b52d59 0x5332 : ClosedState 279 (0x26000308000640000000000040000000000000, 0x1004001141010040000002800000400004000000000000000000))))) (k 0 0 0x0 0x5222 : ClosedState 279 (0x26000308000640000000000000000000000000, 0x1004000041000040000002800000400004000040000000000000))))))) (br 91 (br 160 (br 108 (k 4 5 0x2e44d859c4dad2c285a4e90bf59c81 0x5444 : ClosedState 279 (0x10026000308001440080000000000000000000000, 0x1000040000002800200400000000000000000000000)) (k 5 9 0x2c2bd8b518ecc98d58c2ce5dd990d2aceb096f5a432e5b56316f2da1ea58d975a573 0x5323 : ClosedState 279 (0x10026000308000440080000000000000000000000, 0x1000040000002801200400000000000000000000000))) (br 157 (br 180 (k 5 8 0x3065b432ab684096b32a183575291992ba644b3ab2d2ade17e31a5bcc191e23ab38b394d5b53f 0x5333 : ClosedState 279 (0x1000002026000308000440080000000000000000000000, 0x1010040000002800200400000000000000000000000)) (br 172 (k 5 8 0x17e2f6ab8b68c185a8d962c1b25858b20c57b4a11e2fc418af5ed6f 0x4334 : ClosedState 279 (0x10002026000308000440080000000000000000000000, 0x1001010040000002800200400000000000000000000000)) (k 5 9 0x6caca2de2e4b682deb193f2ae1b2ccb2ad2ac206656520d572da2c65b4585a557529 0x4323 : ClosedState 279 (0x2026000308000440080000000000000000000000, 0x1011010040000002800200400000000000000000000000)))) (br 158 (br 182 (k 4 6 0x5a4c68ad04fd991693958b5cc17f5a45a8c75655d 0x5323 : ClosedState 279 (0x4000004026000308000440080000000000000000000000, 0x1012040000002800200400000000000000000000000)) (k 5 6 0x26cb7867ac6b4ab20ab564b4862cb0ad2a685a55916715d5fd634a57b 0x4334 : ClosedState 279 (0x4026000308000440080000000000000000000000, 0x4001012040000002800200400000000000000000000000))) (br 166 (br 182 (k 2 3 0x9b62d69 0x4323 : ClosedState 279 (0x4000400026000308000440080000000000000000000000, 0x1016040000002800200400000000000000000000000)) (br 189 (k 5 8 0x17f15e26d1d0af1612fe6752f58d690578bf58d2904d97e4bc574685695fd59 0x5223 : ClosedState 279 (0x200000400026000308000440080000000000000000000000, 0x4001016040000002800200400000000000000000000000)) (k 5 8 0x20455d591693160e512ab49576f42522feb48d962c5109b41d63 0x4323 : ClosedState 279 (0x400026000308000440080000000000000000000000, 0x204001016040000002800200400000000000000000000000)))) (k 5 9 0x18d2c6c8aca16b33cbb8b99774a5690bb8c1977156d0ad24a46846855716ab6aba2c65ac4a5770b55b561 0x4333 : ClosedState 279 (0x26000308000440080000000000000000000000, 0x1416040000002800200400000000000000000000000)))))) (br 182 (br 77 (br 99 (k 4 6 0x564a0ae6296ae95615d4f529 0x4443 : ClosedState 279 (0x4000000026000308000448000020000000000000000000, 0x1000040000002800200480000000000000000000000)) (br 95 (br 125 (k 4 5 0x469722445046d0a6a7e55da1 0x4444 : ClosedState 279 (0x4000000026000328000440800020000000000000000000, 0x1000040000002800208480000000000000000000000)) (br 206 (k 4 6 0x252d084ed5d33e4785a54d2522525bcaca765046b 0x5323 : ClosedState 279 (0x4000004000000026000308000440800020000000000000000000, 0x1000040000022800208480000000000000000000000)) (k 5 7 0x1692aed08af094aae1ca4a4a689d94d0791632e5291b44ed5d23dc1 0x4323 : ClosedState 279 (0x4000000026000308000440800020000000000000000000, 0x4000000001000040000022800208480000000000000000000000)))) (k 5 7 0x5a46314d27c2de5fc9f1ac7d82fe36845159306ae93e15c8f 0x4443 : ClosedState 279 (0x4000000026000308000440000020000000000000000000, 0x1000040000002800208c80000000000000000000000)))) (br 95 (k 5 9 0x27e2d2a082ac6b52ca68da0a115eb48bb94b564e50558685832ee94a7e564674b3a964ed5d 0x5323 : ClosedState 279 (0x4000000026000308000440800000000000000000000000, 0x1000040000002800200480020000000000000000000)) (br 103 (k 5 8 0x9485753b2c6b49562bca10ab0b658c62c58cab15e368c789d94b56457529164b9 0x4223 : ClosedState 279 (0x40000000260003080004c0000000000000000000000000, 0x1000040000002800200c80020000000000000000000)) (k 4 5 0x1992d20dc8481562c91e27cb9 0x4335 : ClosedState 279 (0x4000000026000308000440000000000000000000000000, 0x1000040000002800280c80020000000000000000000))))) (br 77 (br 99 (k 5 6 0x978bf58c575590bf2de27a14ab4a5e558478e92ba4f42dece88f5a529 0x4323 : ClosedState 279 (0x26000308000448000020000000000000000000, 0x4001000040000002800200480000000000000000000000)) (br 95 (br 125 (k 2 3 0x2c6a693d 0x4666 : ClosedState 279 (0x26000328000440800020000000000000000000, 0x4001000040000002800208480000000000000000000000)) (br 116 (k 4 5 0xb796329a14d5657f06955953557 0x4222 : ClosedState 279 (0x26000308100440800020000000000000000000, 0x4001000040000022800208480000000000000000000000)) (k 5 8 0x6855d282204564a08b798f13a9d94d23c276b49631694241122755d13b1ac509774a59d 0x4222 : ClosedState 279 (0x26000308000440800020000000000000000000, 0x4001000040000022900208480000000000000000000000)))) (k 5 10 0x4bc04095967cb786d4ec2443688d4a45723c2fe948b494118753427a4ed5d29a94b3a3a49f 0x4443 : ClosedState 279 (0x26000308000440000020000000000000000000, 0x4001000040000002800208c80000000000000000000000)))) (br 95 (k 5 8 0xbb96329ab482ca9baba52ca6a52296a084253b29653559 0x4443 : ClosedState 279 (0x26000308000440800000000000000000000000, 0x4001000040000002800200480020000000000000000000)) (k 5 8 0x5c90627c2bc574a69692822042aeac95d29a5049f4ec8f 0x4444 : ClosedState 279 (0x26000308000440000000000000000000000000, 0x4001000040000002800200c80020000000000000000000))))))))) (br 103 (br 108 (br 82 (k 4 6 0x2dc1512cca131c214f101fd63544548544b32dcab 0x5332 : ClosedState 279 (0x260003080010c0000400000000000000000000, 0x40000002000400400000000000000000000000)) (br 64 (k 3 4 0x156b48f102cd632dd41 0x4233 : ClosedState 279 (0x260003080010c0000000010000000000000000, 0x40000002000400400400000000000000000000)) (k 5 9 0x2dc8309faa278858cc5aa246420cb72e42cc1c4ad14229a8c8a916f2dc18359cb7aa2b1859cb74ecab 0x4223 : ClosedState 279 (0x260003080010c0000000000000000000000000, 0x40000002000400400400010000000000000000)))) (br 120 (br 148 (br 182 (k 5 7 0x2cc67c639812d2a6858ca10a14ec5994d55c2d64685ac5891e9f855ca14ed5d 0x4222 : ClosedState 279 (0x40000000360003090000c0000000000000000000000000, 0x40000002001400400000000000000000000000)) (k 5 9 0x1acab0bb13b2c6ae94b284588a594d2ba162505632cc53458a3218b52cef 0x4444 : ClosedState 279 (0x360003090000c0000000000000000000000000, 0x4000000040000002001400400000000000000000000000))) (br 142 (br 66 (k 4 7 0xb902aeb9966cc8b9544294ef 0x4323 : ClosedState 279 (0x264003090000c0000000040000000000000000, 0x50000002001400400000000000000000000000)) (br 71 (br 119 (k 4 6 0x29a45ad258cb115d2c65a4b5 0x4323 : ClosedState 279 (0x264003098000c0000000800000000000000000, 0x50000002001400400000040000000000000000)) (br 140 (k 4 7 0x17f15d2a218b2feae9575c53f1572b659d4d 0x4335 : ClosedState 279 (0x265003090000c0000000800000000000000000, 0x50000002801400400000040000000000000000)) (k 5 7 0x2e2468a520c172ab8b88955a4ae8d20574a597246b420c5a7612a59ad2296584b91a4d3 0x4323 : ClosedState 279 (0x264003090000c0000000800000000000000000, 0x50100002801400400000040000000000000000)))) (k 3 4 0x2e6b485cc8755d51 0x4323 : ClosedState 279 (0x264003090000c0000000000000000000000000, 0x50000002001400400000840000000000000000)))) (br 160 (k 5 8 0x3bc34ca897211a16d32e59c0fe58b3e34ad20b4ada5448d2e48f 0x4443 : ClosedState 279 (0x100260003090000c0000000000000000000000000, 0x50400002001400400000000000000000000000)) (br 166 (br 180 (k 5 8 0x1562c420c4f982628b6963102598634692da18a3bc8114b23416320cbf9de4646fd6d2c48f 0x4323 : ClosedState 279 (0x10004000260003090000c0000000000000000000000000, 0x10050400002001400400000000000000000000000)) (k 4 7 0xab0ae96762cab9624783bc5c59f23d6d 0x5223 : ClosedState 279 (0x4000260003090000c0000000000000000000000000, 0x1000010050400002001400400000000000000000000000))) (k 5 6 0x2ba584574b4ac62ba15d31477ad29d89d8978c1544a5 0x5333 : ClosedState 279 (0x260003090000c0000000000000000000000000, 0x410050400002001400400000000000000000000000)))))) (br 119 (br 148 (k 5 9 0x17f02345f8a16756b2fe11a10658b169f84ec5691e0b74ec8b0acb3e16e16229456b269d94b20d6f 0x5444 : ClosedState 279 (0x360003088000c0000000000000000000000000, 0x40000003001400400000000000000000000000)) (br 99 (k 3 5 0x2e60b22256320c5056f 0x5444 : ClosedState 279 (0x260003088000c8000000000000000000000000, 0x50000003001400400000000000000000000000)) (br 176 (k 5 8 0x15a1632de504692a45a852cb503896a9d85bd1920cb10b49994fc50458ac656481 0x3223 : ClosedState 279 (0x1000000260003088000c0000000000000000000000000, 0x50000003001408400000000000000000000000)) (k 5 7 0x2a25045649d9162b215256458ac62e216260d4b62c2d2ae82ba5a4832c5594ec8f 0x4335 : ClosedState 279 (0x260003088000c0000000000000000000000000, 0x100000050000003001408400000000000000000000000))))) (br 114 (br 148 (k 4 8 0x235592828c85a4aea7e5649d8b1a822c4b7 0x4335 : ClosedState 279 (0x360003080400c0000000000000000000000000, 0x40000003801400400000000000000000000000)) (k 5 8 0x314162478b323411acf8ac8a920541025ea593b235690b1ace11eb7a8215229610297823d6d2c569534ab 0x4333 : ClosedState 279 (0x260003080400c0000000000000000000000000, 0x50000003801400400000000000000000000000))) (br 70 (k 5 8 0x2841acab19927655c5a4aba96504b904a89f156478b19662ae08f2ed9f2841422e4850a094b2848f1ad29 0x4335 : ClosedState 279 (0x260003080000c0000000400000000000000000, 0x40000003841400400000000000000000000000)) (k 5 9 0x9f94d29616613b55cb18ad284122598478ad2859116f14d4fd8b0a694b2b4b294159c69 0x5444 : ClosedState 279 (0x260003080000c0000000000000000000000000, 0x40000003841400400000400000000000000000))))))) (br 105 (k 0 0 0x0 0x5222 : ClosedState 279 (0x26000308000240000000000000000000000000, 0x40000002000480400000000000000000000000)) (br 108 (br 157 (k 4 5 0x18116f5a55d62c14165d3f16f2fd67 0x4226 : ClosedState 279 (0x2026000308001040000000000000000000000000, 0x40000002000680400000000000000000000000)) (br 166 (k 4 7 0x15d1632d20b22153f1364bcab0ef25e59cc7 0x4333 : ClosedState 279 (0x400026000308001040000000000000000000000000, 0x2040000002000680400000000000000000000000)) (k 5 9 0x544c516905fad612f2fe5bcb35653d0b196b2ce5fa820b48d22055d053ad626d514fcab 0x4334 : ClosedState 279 (0x26000308001040000000000000000000000000, 0x402040000002000680400000000000000000000000)))) (br 99 (k 4 5 0x5bd3d16f5048701e52f58d4d 0x4334 : ClosedState 279 (0x26000308000048000000000000000000000000, 0x40000002001680400000000000000000000000)) (br 176 (k 5 9 0x2d45a42d29797f5345a8b4a76c585bc9d91e2d25645a9027d80f2a693b5a4c5 0x4332 : ClosedState 279 (0x100000026000308000040000000000000000000000000, 0x40000002001688400000000000000000000000)) (k 4 8 0x2a25a415d5c58b2c69f85c4fb5042825a5994ed6f 0x4444 : ClosedState 279 (0x26000308000040000000000000000000000000, 0x100000040000002001688400000000000000000000000))))))))))
  have closedCube17 : ClosedState 279 (0x800000020002300080000000400000000000000000000, 0x842400000010000100000000000000000000000) :=
    (br 152 (br 162 (br 166 (br 177 (k 5 8 0x2fa6fb7e0e91b22a5911ad342ba874afaa085485d9d23654f 0x4323 : ClosedState 279 (0xa00440120002300080000000400000000000000000000, 0x842400000010000100000000000000000000000)) (br 168 (k 4 6 0xdd1da4c8e921c16b264c719e0dd1d23b59137d8b 0x5332 : ClosedState 279 (0x801440120002300080000000400000000000000000000, 0x200000842400000010000100000000000000000000000)) (k 5 6 0x11e53c678bb0c70f333c5f8f214f3646a4bc98a1a91d2908a937575 0x4334 : ClosedState 279 (0x800440120002300080000000400000000000000000000, 0x201000842400000010000100000000000000000000000)))) (br 160 (k 5 9 0x152ba993374768654be9ba7485d8d39952d22ea559be29e5ac5b9b234e0d92f22a5a7322ba87931cfd 0x4335 : ClosedState 279 (0x800050120002300080000000400000000000000000000, 0x400842400000010000100000000000000000000000)) (br 178 (k 5 8 0x32a2f27987694f19529ea893f50c1d26e9b91b23243a53f5ac314364549ba5e575 0x4335 : ClosedState 279 (0xc00040120002300080000000400000000000000000000, 0x410842400000010000100000000000000000000000)) (k 5 6 0x1d237c768beaea15137486864afa05ab32b997d3b56b 0x4443 : ClosedState 279 (0x800040120002300080000000400000000000000000000, 0x400410842400000010000100000000000000000000000))))) (br 134 (br 159 (k 5 6 0x604b531a05f9326eaa20c537c7985aa22b481bea097e2f4fd 0x4233 : ClosedState 279 (0x800008120006300080000000400000000000000000000, 0x40842400000010000100000000000000000000000)) (br 144 (k 5 7 0x1511924ca8619231cf30bd05fb0e53d4d3f42b2cc94d02a4c55358702b2624832fcdd544df 0x4323 : ClosedState 279 (0x800000121006300080000000400000000000000000000, 0x48842400000010000100000000000000000000000)) (br 168 (k 5 7 0x30e639692f46f81321e4ad31ced0f316918e6f8644993f4dd 0x5333 : ClosedState 279 (0x801000120006300080000000400000000000000000000, 0x48843400000010000100000000000000000000000)) (k 5 7 0x324628628a7b56459870ac9be2b48894d0d2a820793154d3f563 0x5223 : ClosedState 279 (0x800000120006300080000000400000000000000000000, 0x1048843400000010000100000000000000000000000))))) (br 158 (br 113 (k 4 6 0x2d4bf19e17558cb495131c0b72fc9fb0e5a4c1 0x5332 : ClosedState 279 (0x8000041200023000a0000000400000000000000000000, 0x40842404000010000100000000000000000000000)) (br 99 (k 5 9 0x484a88a08b19592d41872657f1be399653745a4548b50dd1425a5512f416a5085a9652fcc1 0x4335 : ClosedState 279 (0x800004120002300080008000400000000000000000000, 0x40842404000030000100000000000000000000000)) (k 4 8 0x33c1522d47e9ba09fb4e594bf16a0a72d4c137cab 0x5333 : ClosedState 279 (0x800004120002300080000000400000000000000000000, 0x40842404000030008100000000000000000000000)))) (br 126 (br 190 (br 180 (k 4 6 0xa797f1be1951be5a94f51c1752f4c717537541 0x5332 : ClosedState 279 (0x401800000120002340080000000400000000000000000000, 0x44842404000010000100000000000000000000000)) (k 5 8 0x60a9a53ce9037ce90c49be54a9a079152638dd5056314717530ea6a420ab51d33 0x4444 : ClosedState 279 (0x400800000120002340080000000400000000000000000000, 0x1000044842404000010000100000000000000000000000))) (br 166 (br 168 (k 5 8 0xdf1da16326413237d9162c43c6fb4e6385f9c618931c1855fc99364f1 0x5323 : ClosedState 279 (0x801400120002340080000000400000000000000000000, 0x400000044842404000010000100000000000000000000000)) (br 144 (k 4 6 0xc8837d9162cd398e0a9314f1 0x4323 : ClosedState 279 (0x800400121002340080000000400000000000000000000, 0x400001044842404000010000100000000000000000000000)) (br 177 (k 5 8 0x34253cc1b4a624ba8ba87686ca8253da569c17e2dce30d93c461ca08ed31db5 0x4332 : ClosedState 279 (0xa00400120002340080000000400000000000000000000, 0x400001044843404000010000100000000000000000000000)) (k 4 5 0x638f10264bd3c43524c98931db5 0x4444 : ClosedState 279 (0x800400120002340080000000400000000000000000000, 0x400201044843404000010000100000000000000000000000))))) (br 182 (k 4 6 0xc88f2224ed14744417a3c5690c736541 0x4223 : ClosedState 279 (0x4800000120002340080000000400000000000000000000, 0x400000444842404000010000100000000000000000000000)) (k 5 10 0x51d691472d20a7b32ca82fc5e9c1356b19ad69d410638e351cc594f44575 0x5222 : ClosedState 279 (0x800000120002340080000000400000000000000000000, 0x404000444842404000010000100000000000000000000000))))) (br 118 (br 178 (k 4 5 0x60862cc398ea8837cab14d31d21 0x4334 : ClosedState 279 (0xc00000120002300480000000400000000000000000000, 0x44842404040010000100000000000000000000000)) (k 5 7 0x61d7f27ea18558c737c888614c69e218d645510c3afa112638f14854d 0x4223 : ClosedState 279 (0x800000120002300480000000400000000000000000000, 0x400044842404040010000100000000000000000000000))) (br 110 (k 5 9 0x5e830e69cc71c66cac616b1753166f98e0cf17e4c9c6a8853cab4840d99be63aa24fd65 0x5332 : ClosedState 279 (0x800000120002300084000000400000000000000000000, 0x44842404040410000100000000000000000000000)) (k 5 6 0x53ce93c43c4182be8479e2a7ac61871be63861d4f3c521 0x4334 : ClosedState 279 (0x800000120002300080000000400000000000000000000, 0x44842404040414000100000000000000000000000)))))))) (br 162 (br 160 (br 111 (br 85 (k 4 7 0x1da0811fc439ba5f81026e97e638cf 0x5222 : ClosedState 279 (0x800050020002300088000002400000000000000000000, 0x942400000010000100000000000000000000000)) (br 65 (k 5 12 0x15a53410e5485f4b19691025489d10a7485a54d09d21cdd2fc62cd38a73240e5264648d92b4cf 0x4444 : ClosedState 279 (0x800050020002300088000000400020000000000000000, 0x942400000010000102000000000000000000000)) (k 4 9 0x64cba9631dc8731c53829cc916e458bf 0x4444 : ClosedState 279 (0x800050020002300088000000400000000000000000000, 0x942400000010000102000020000000000000000)))) (br 146 (k 5 8 0x31c5f89d0c717e1662fc852649d99210a6782dd8f19e1a72d65d8cf53cd9 0x4333 : ClosedState 279 (0x800050024002300080000000400000000000000000000, 0x942400000018000100000000000000000000000)) (br 126 (k 5 9 0x264bf0baad6132478ed1ba638a781422c8b49d29f96e23c639b20852cc4b8c717e0c71dc5f9324ecc9 0x5223 : ClosedState 279 (0x800050020002340080000000400000000000000000000, 0x946400000018000100000000000000000000000)) (k 5 6 0xd90cf2323740bb37495364ad02ed4f05fb82b59ba364e9 0x4333 : ClosedState 279 (0x800050020002300080000000400000000000000000000, 0x946400040018000100000000000000000000000))))) (br 166 (br 188 (br 167 (k 5 8 0x32255cad2d26a86f9ab2fc0bb1e4459aa2ae37ccf97d2d27299e0a96543d23cad25f4c5 0x5323 : ClosedState 279 (0x100800c40020002300080000000400000000000000000000, 0x10942400000010000100000000000000000000000)) (br 157 (k 5 8 0x315bb67cc186a8cf6ac8b06f8ad33ce50cd8e519ecf8c8b566343146f8e55a53f 0x4444 : ClosedState 279 (0x100800442020002300080000000400000000000000000000, 0x810942400000010000100000000000000000000000)) (br 187 (k 4 7 0x7999e3941e2cd84c8d91933559118a5a53f 0x4443 : ClosedState 279 (0x180800440020002300080000000400000000000000000000, 0x812942400000010000100000000000000000000000)) (br 207 (k 5 9 0x3b462952364b482645399e3c8628d91be2ec3546c8c533c8b1190d56441e6d5ad29f86a8de99e37ce5 0x4444 : ClosedState 279 (0x8000100800440020002300080000000400000000000000000000, 0x80000812942400000010000100000000000000000000000)) (k 3 3 0xd50d506b394cf 0x4443 : ClosedState 279 (0x100800440020002300080000000400000000000000000000, 0x8000080000812942400000010000100000000000000000000000)))))) (br 172 (br 146 (k 5 8 0xbf1b216960cbe9ab22c08f2cc5f9aa2fa628d92740df1ccd51b262d51 0x5223 : ClosedState 279 (0x810440024002300080000000400000000000000000000, 0x100000010942400000010000100000000000000000000000)) (br 181 (k 4 6 0x67d190de97b67c6cb360df1cc728c999f43573 0x4233 : ClosedState 279 (0x2810440020002300080000000400000000000000000000, 0x100000010946400000010000100000000000000000000000)) (br 118 (k 4 6 0x791e2c281ecdf17ebd8e50cfb225cd0d 0x4233 : ClosedState 279 (0x810440020002300480000000400000000000000000000, 0x102000010946400000010000100000000000000000000000)) (br 111 (br 223 (k 5 7 0x5f95631436467833c911b25585b9164a82e6365632dc7b 0x4332 : ClosedState 279 (0x80000000000810440020002300088000000400000000000000000000, 0x102000010946400000410000100000000000000000000000)) (k 5 10 0x34ae78bf33e36e1b517e365912e6e799f58c62d7d0ab0dd1ecc7 0x4233 : ClosedState 279 (0x810440020002300088000000400000000000000000000, 0x80000000102000010946400000410000100000000000000000000000))) (k 3 5 0x5b8f3314728dd 0x4323 : ClosedState 279 (0x810440020002300080000000400000000000000000000, 0x102000010946400000418000100000000000000000000000)))))) (br 168 (br 197 (br 118 (k 3 3 0xdf2a45cce9 0x4443 : ClosedState 279 (0x20000801440020002300480000000400000000000000000000, 0x100010010942400000010000100000000000000000000000)) (br 181 (k 4 5 0x598bf18e46433c16e33c8337d73 0x3223 : ClosedState 279 (0x20002801440020002300080000000400000000000000000000, 0x100010010942400000410000100000000000000000000000)) (k 5 10 0xcf0990ad6e4b4833c836fcdf0cf4940bf15a5580b22a4b76446796920cdf0cf495e9 0x4323 : ClosedState 279 (0x20000801440020002300080000000400000000000000000000, 0x102010010942400000410000100000000000000000000000)))) (br 177 (k 4 6 0x2fcdd0638bf6543a4b737c2fced 0x4335 : ClosedState 279 (0xa01440020002300080000000400000000000000000000, 0x20100010010942400000010000100000000000000000000000)) (k 5 8 0xc716e0d51be74892a32152dc8644d51be33c5acd599331c9916b32616b2ecd51be0f22b4cf76c87 0x4323 : ClosedState 279 (0x801440020002300080000000400000000000000000000, 0x20100210010942400000010000100000000000000000000000)))) (br 144 (br 208 (k 5 8 0xc8853cc54642326a88c98a0cf354478991be6c92a19f31c29e8c9aa16653cd914f3147b 0x4335 : ClosedState 279 (0x10000000800440021002300080000000400000000000000000000, 0x100011010942400000010000100000000000000000000000)) (br 200 (br 76 (k 4 7 0x6385f8df16631cd519e24a37cd9 0x4334 : ClosedState 279 (0x100000800440021002300080000000410000000000000000000, 0x10000100011010942400000010000100000000000000000000000)) (br 244 (k 4 7 0x17e3646389d16ed5853cd518e36563 0x4443 : ClosedState 279 (0x10000000000100000800440021002300080000000400000000000000000000, 0x10000100011010942400000010000100010000000000000000000)) (k 5 8 0x1aa24a53cd9152125354a78df16e2fce905d4df29e548d50b99762fc6f9d217b55c6f925365b9 0x4444 : ClosedState 279 (0x100000800440021002300080000000400000000000000000000, 0x10000000010000100011010942400000010000100010000000000000000000)))) (k 4 8 0x31acf8e6b58ba8c537c868ed18531a62d4f 0x5323 : ClosedState 279 (0x800440021002300080000000400000000000000000000, 0x10100100011010942400000010000100000000000000000000000)))) (br 180 (br 146 (k 3 3 0x18e36460c8b 0x4444 : ClosedState 279 (0x1800440024002300080000000400000000000000000000, 0x100011010943400000010000100000000000000000000000)) (br 167 (k 4 5 0x33e37cbf1433165d8ca8478df62cc5 0x4443 : ClosedState 279 (0x1800c40020002300080000000400000000000000000000, 0x100011010947400000010000100000000000000000000000)) (k 5 9 0x17612a434c51ca33c18336ad799f58c3653f1ca18a3a46c860d6322c7293f6fcdf 0x4443 : ClosedState 279 (0x1800440020002300080000000400000000000000000000, 0x100011810947400000010000100000000000000000000000)))) (k 5 10 0xbf0953554f04a9b29280d52cc5b8e65ecb2ad61760bb254d51c13154f1ab05f9aa31479495a1 0x4233 : ClosedState 279 (0x800440020002300080000000400000000000000000000, 0x101011010943400000010000100000000000000000000000))))))) (br 172 (br 146 (br 78 (k 5 8 0x8c8c2867d930d95dd9d05f99286b221e66543546c8df0bf31d850628c92fc87aeeb983cd850ab5dd7d 0x5333 : ClosedState 279 (0x810040024002300080000000440000000000000000000, 0x410942400000010000100000000000000000000000)) (k 5 11 0xc59832fa599aa3250f04f4c73cc5b97e19e0b31426a8cf2d462832462b2e5f4df22c27a3b4d5192a88d9 0x4323 : ClosedState 279 (0x810040024002300080000000400000000000000000000, 0x410942400000010000100040000000000000000000))) (br 181 (br 185 (k 5 7 0x73c728394b521ac987289d5dc177354cf1d217e3a4870790b533c6f8c73cdbd 0x5223 : ClosedState 279 (0x22810040020002300080000000400000000000000000000, 0x410946400000010000100000000000000000000000)) (k 5 9 0xc699e31c5f9aa3a418a31d0d3cc03b9d25d86a98e438639320bb594354b533d0f19d0f337519 0x4223 : ClosedState 279 (0x2810040020002300080000000400000000000000000000, 0x20000410946400000010000100000000000000000000000))) (br 161 (k 5 11 0x1792d23263725a5952664ecc789f8cf5dcbcb6a18d1be375912d26c831cb499337c21d0f17933d73 0x5223 : ClosedState 279 (0x810060020002300080000000400000000000000000000, 0x2000410946400000010000100000000000000000000000)) (br 171 (br 202 (br 116 (k 3 4 0x5cd9310f1be36585 0x4444 : ClosedState 279 (0x400000818040020002300180000000400000000000000000000, 0x2000430946400000010000100000000000000000000000)) (br 106 (k 5 7 0x1912f25f4b98c8862afa5cdbd0cdb3e33c2846288337c87b0a3225e53f 0x4334 : ClosedState 279 (0x400000818040020002300080400000400000000000000000000, 0x2000430946400000110000100000000000000000000000)) (k 5 6 0xf30c918a364df0b51be2dc8506399e18e2d4df16e31499 0x4323 : ClosedState 279 (0x400000818040020002300080000000400000000000000000000, 0x2000430946400000110400100000000000000000000000)))) (k 5 8 0x478c733c9d82ec599aa3a431c6297326437d3b3b41aa6157d21a3b579 0x4444 : ClosedState 279 (0x818040020002300080000000400000000000000000000, 0x400002000430946400000010000100000000000000000000000))) (br 121 (k 5 8 0x1be6e90d062a1abc82fc13a5f8b52acdd31a9982d42cb0a2542749fa1a11627e869515e45f45a9914cd9d 0x5444 : ClosedState 279 (0x810040020002302080000000400000000000000000000, 0x2008430946400000010000100000000000000000000000)) (k 5 8 0x768bf1631dc1766a8df21c6444385faf237d830c8a7e43cab2d221e13a2f8b990f58d95 0x5323 : ClosedState 279 (0x810040020002300080000000400000000000000000000, 0x2008430946400002010000100000000000000000000000))))))) (br 178 (br 167 (br 200 (k 4 7 0x365ab6854331655c2ee4fcd0b666ad75 0x4444 : ClosedState 279 (0x100000c00840020002300080000000400000000000000000000, 0x10410942400000010000100000000000000000000000)) (k 5 7 0x33c2ec152c09a931429cc943c3145f835462aae6786a8f30cf14eab8bf37519 0x4222 : ClosedState 279 (0xc00840020002300080000000400000000000000000000, 0x100000010410942400000010000100000000000000000000000))) (br 188 (br 157 (k 3 3 0x15250c4fd57 0x4323 : ClosedState 279 (0x100c00042020002300080000000400000000000000000000, 0x10c10942400000010000100000000000000000000000)) (br 187 (k 5 8 0xb70c716a7997e1aa434cf1936ac7281d2ceb263f53f 0x4323 : ClosedState 279 (0x180c00040020002300080000000400000000000000000000, 0x10c12942400000010000100000000000000000000000)) (k 5 7 0x33daf27e0d58e5645930d52ea0ad55c6f9ca2ea3948733db3 0x4443 : ClosedState 279 (0x100c00040020002300080000000400000000000000000000, 0x80010c12942400000010000100000000000000000000000)))) (br 202 (br 140 (k 4 6 0xe518a3246395a0e55acdd 0x4222 : ClosedState 279 (0x400000c00040020102300080000000400000000000000000000, 0x100010c10942400000010000100000000000000000000000)) (br 185 (k 3 5 0x6d5931925d599 0x4333 : ClosedState 279 (0x400020c00040020002300080000000400000000000000000000, 0x100010c10942500000010000100000000000000000000000)) (k 5 9 0x5d4c581323a599192d79b9604264748c948417727ec0a8655cce87489f9a16ccbb98b5d591 0x5323 : ClosedState 279 (0x400000c00040020002300080000000400000000000000000000, 0x120010c10942500000010000100000000000000000000000)))) (br 181 (br 140 (k 5 8 0xbf19e067976568f317e6e86bc87316364d505dcd533ce5 0x4323 : ClosedState 279 (0x2c00040020102300080000000400000000000000000000, 0x400100010c10942400000010000100000000000000000000000)) (k 5 8 0x2dacc8d78da8ad1d287b020d51b3374bb19231c3758b06e85f8df64d8b5cd51 0x4443 : ClosedState 279 (0x2c00040020002300080000000400000000000000000000, 0x400100010c10942500000010000100000000000000000000000))) (k 4 6 0x5593b06a8c71bec893231621c5f4c8b724ece9 0x4333 : ClosedState 279 (0xc00040020002300080000000400000000000000000000, 0x400102010c10942400000010000100000000000000000000000)))))) (br 157 (br 118 (k 3 4 0x1be33e5fafa09d2fd91 0x4332 : ClosedState 279 (0x800042020002300480000000400000000000000000000, 0x410410942400000010000100000000000000000000000)) (br 106 (k 5 8 0x55c22cdf0cf17e37d251191251fa3945a9435a437cc693f0791be394ad5e595 0x5444 : ClosedState 279 (0x800042020002300080400000400000000000000000000, 0x410410942400000410000100000000000000000000000)) (k 5 11 0x2d47e8459be0df315790c549437c37d2510d086932214f315a4945f81cc8b13a2fcdf0c0aae3f53f654c9 0x4333 : ClosedState 279 (0x800042020002300080000000400000000000000000000, 0x410410942400000410400100000000000000000000000)))) (br 181 (br 118 (k 5 8 0x5cc15222cc518e3a86a86f9520a8981374bb1732fce921c31c2d50f0bf1ba2cc5450d5cc99 0x4323 : ClosedState 279 (0x2800040020002300480000000400000000000000000000, 0x410412942400000010000100000000000000000000000)) (br 106 (br 208 (k 5 8 0x2fa648d9019e3cb7abeaf20bf19ebd88b17613f2cc730ba976394664728beaae4fccf53d19 0x4323 : ClosedState 279 (0x10000002800040020002300080400000400000000000000000000, 0x410412942400000410000100000000000000000000000)) (k 5 7 0x395730ad0ad43d5109d1ba4f52104595a3751905f9832746e4e50e91993cc67a420cf22c5dce55e57d 0x4333 : ClosedState 279 (0x2800040020002300080400000400000000000000000000, 0x10000000410412942400000410000100000000000000000000000))) (br 100 (br 190 (k 5 7 0x33217537ccf0bc8cf22c31c458b513acc8c09215d4f3 0x4233 : ClosedState 279 (0x402800040020002300080010000400000000000000000000, 0x410412942400000410400100000000000000000000000)) (k 5 8 0x544674374ce8ad5443a52143c3cc928ad46420cc58418bcb7a458deaea27573 0x4334 : ClosedState 279 (0x2800040020002300080010000400000000000000000000, 0x400410412942400000410400100000000000000000000000))) (k 4 5 0x37c8b19e19e31c8c8d60f337521 0x3223 : ClosedState 279 (0x2800040020002300080000000400000000000000000000, 0x410412942400000410410100000000000000000000000))))) (br 186 (k 5 9 0x5f4d50ed6e45e4a7899afa798648ed27a0df31c3222d53f29e37cab090b2253c9935595 0x4335 : ClosedState 279 (0x40800040020002300080000000400000000000000000000, 0x2410412942400000010000100000000000000000000000)) (k 5 8 0xc9654be85e45a4bc951654d52fa7989f8df079af22f62d2cf8b52eeca9aa3b593 0x4323 : ClosedState 279 (0x800040020002300080000000400000000000000000000, 0x42410412942400000010000100000000000000000000000))))))))) (br 167 (br 146 (br 85 (br 195 (k 4 6 0x1b315102f9b2608b537c544f3 0x4223 : ClosedState 279 (0x8000800800024002300080000002400000000000000000000, 0x40942400000010000100000000000000000000000)) (k 5 10 0x609992ea23c79829ab4982274ba95137d7b1690971691826fab29982b2534c123c2b2534c137dcf 0x4323 : ClosedState 279 (0x800800024002300080000002400000000000000000000, 0x8000000040942400000010000100000000000000000000000))) (br 78 (k 5 7 0x106909593142f8ac94d2825f4bf14d282464535911755f4a7 0x5223 : ClosedState 279 (0x800800024002300080000000440000000000000000000, 0x40942400000010000102000000000000000000000)) (br 134 (k 5 8 0xa6b0e9085d8bf0df16a2fc5d8f214d6ac8b5a433d51 0x4443 : ClosedState 279 (0x800800024006300080000000400000000000000000000, 0x40942400000010000102040000000000000000000)) (br 106 (k 5 8 0x1bed58cc98d55c8b0975442d25a95108f1be11e499825f8ab8a68b51822fd691650c1535210ad544bb 0x5333 : ClosedState 279 (0x800800024002300080400000400000000000000000000, 0x40942404000010000102040000000000000000000)) (k 5 8 0x16a0d0a762f5691692fc37a6645a48b55cc697533cc1 0x5332 : ClosedState 279 (0x800800024002300080000000400000000000000000000, 0x40942404000010400102040000000000000000000)))))) (br 160 (br 126 (k 5 12 0x1654fcb48f113a64831617d356544b29693750d37c479065f821aa1ad2374bb 0x5223 : ClosedState 279 (0x800810020002340080000000400000000000000000000, 0x40946400000010000100000000000000000000000)) (br 166 (k 4 6 0xd92b4365a50d90c5b56bd90f5d437d69 0x4323 : ClosedState 279 (0x800c10020002300080000000400000000000000000000, 0x40946400040010000100000000000000000000000)) (br 134 (k 5 6 0x13f1761d278837d855441522d59508891e16a2fcdf6246242ed8750d69 0x4223 : ClosedState 279 (0x800810020006300080000000400000000000000000000, 0x440946400040010000100000000000000000000000)) (k 4 5 0x50cab0559b26eaca05aaea6e82d57537ced 0x5222 : ClosedState 279 (0x800810020002300080000000400000000000000000000, 0x440946404040010000100000000000000000000000))))) (br 144 (br 166 (br 106 (br 93 (k 4 7 0x77314d92d21632865d4dd16907b34e3b98a4b8bf 0x4332 : ClosedState 279 (0x800c00021002300080400200400000000000000000000, 0x50946400000010000100000000000000000000000)) (k 5 7 0x1be1a73048b08f07937c23c932fc2743d84b91e2fc6f83d8cf304ab 0x4443 : ClosedState 279 (0x800c00021002300080400000400000000000000000000, 0x50946400000010000300000000000000000000000))) (k 5 6 0x374fd0df2ac2d27e9e204797e4e8d5ad218a2f4558bf61d0d 0x4333 : ClosedState 279 (0x800c00021002300080000000400000000000000000000, 0x50946400000010400100000000000000000000000))) (k 4 6 0x6a90d1473b42861beb49574355906255f43565 0x5323 : ClosedState 279 (0x800800021002300080000000400000000000000000000, 0x450946400000010000100000000000000000000000))) (br 140 (k 5 10 0x182ac96518b06ad8b354254689b22a43057d5d41822ecd5067cd53057d5a4116314d13c54d 0x5323 : ClosedState 279 (0x800800020102300080000000400000000000000000000, 0x50947400000010000100000000000000000000000)) (br 136 (br 166 (k 5 7 0xfd304678bf0b49fa8683646d4dcaeac8818a548c10a73f5b55a58b 0x5323 : ClosedState 279 (0x800c00020012300080000000400000000000000000000, 0x50947500000010000100000000000000000000000)) (k 4 6 0x13a1066f97e16d3b4b48fd304354c9 0x4222 : ClosedState 279 (0x800800020012300080000000400000000000000000000, 0x450947500000010000100000000000000000000000))) (k 5 9 0x1a50beaae2ae58d893f425c6786f97e05f9e623ca903c94e7e98a187356a19573165dad22d257d51 0x4333 : ClosedState 279 (0x800800020002300080000000400000000000000000000, 0x50947510000010000100000000000000000000000))))))) (br 144 (br 166 (br 195 (k 4 6 0x314be9662dc21a5f4b71e65f81822f8bf2acdf 0x4443 : ClosedState 279 (0x8000800400021002300080000000400000000000000000000, 0x840942400000010000100000000000000000000000)) (br 177 (k 3 5 0x1912fac49a217e25ced 0x5444 : ClosedState 279 (0xa00400021002300080000000400000000000000000000, 0x8000000840942400000010000100000000000000000000000)) (br 180 (k 4 5 0xbe8f10f16ac8b01cd7d494c1 0x5323 : ClosedState 279 (0x1800400021002300080000000400000000000000000000, 0x8000200840942400000010000100000000000000000000000)) (br 189 (k 5 8 0x1b237c3226958b1255f4c10be9661bd624c897e06eb1208f2cc559b2c89195fc9d 0x4323 : ClosedState 279 (0x200800400021002300080000000400000000000000000000, 0x8001200840942400000010000100000000000000000000000)) (k 4 6 0x644342be86a90d66c6445f57f275bd17d0bb62cc1 0x4333 : ClosedState 279 (0x800400021002300080000000400000000000000000000, 0x8201200840942400000010000100000000000000000000000)))))) (br 158 (k 5 7 0x3326242fc6f8d561c16a304c59aab48342c49520b53746f8c13a4664355875a57d 0x4323 : ClosedState 279 (0x800004021002300080000000400000000000000000000, 0xc40942400000010000100000000000000000000000)) (br 172 (k 5 7 0x354c486a9896157d2be8682aebe95f614316afb421993563057d5a525 0x5323 : ClosedState 279 (0x810000021002300080000000400000000000000000000, 0xc44942400000010000100000000000000000000000)) (k 4 6 0x11ebeaae17f19e19e6a90d55d65 0x4444 : ClosedState 279 (0x800000021002300080000000400000000000000000000, 0x10c44942400000010000100000000000000000000000))))) (br 180 (br 146 (br 106 (k 5 7 0xb698d0af867afa458bf16d2fa3c96a058ab2c582fd9f5f4c1 0x4335 : ClosedState 279 (0x1800000024002300080400000400000000000000000000, 0x840943400000010000100000000000000000000000)) (k 5 9 0x6acab9a25a82b22c4bd8b529c5fb3e608534d90a69b225cc10b5182be8608d9664ab 0x4333 : ClosedState 279 (0x1800000024002300080000000400000000000000000000, 0x840943400000010400100000000000000000000000))) (br 158 (k 5 8 0xcfb16608559ca6a8664b517e18b2ac5f9aa6f82fa6fa9a2be2fce30a1abe37cd561c37c3954d2863f541 0x4223 : ClosedState 279 (0x1800004020002300080000000400000000000000000000, 0x840947400000010000100000000000000000000000)) (k 5 7 0x354d1062af23457d0d532ac5a9a1be16e7285e8c93f541 0x4334 : ClosedState 279 (0x1800000020002300080000000400000000000000000000, 0x844947400000010000100000000000000000000000)))) (br 159 (k 5 9 0x2fe3ccab9e23f434a55cf1464c6a9a29a0c596e6c8c93f541 0x4443 : ClosedState 279 (0x800008020002300080000000400000000000000000000, 0x1000840943400000010000100000000000000000000000)) (br 171 (k 5 7 0xbc8bc94d4640c1635792b217d5658149435e19e60b02394344608df61d3d 0x4223 : ClosedState 279 (0x808000020002300080000000400000000000000000000, 0x1000848943400000010000100000000000000000000000)) (k 5 8 0x5fd871a2c4878a32a693d0679ca14d23ca19e23f541 0x4443 : ClosedState 279 (0x800000020002300080000000400000000000000000000, 0x1008848943400000010000100000000000000000000000)))))))))
  have closedCube25 : ClosedState 279 (0x2200030c000080000000000000000000000000, 0x40000000000040000000000000000000000000) :=
    (br 106 (br 177 (br 93 (br 179 (br 55 (k 2 2 0x698af 0x4323 : ClosedState 279 (0xa0000002200030c000480200000000080000000000000, 0x40000000000040000000000000000000000000)) (br 223 (k 5 8 0x14d5fcab8ab8132425a134c2323c34c5f034d390d311aa691e55c6b 0x5323 : ClosedState 279 (0x80000000000a0000002200030c000480200000000000000000000000, 0x40000000000040000000000080000000000000)) (k 5 8 0x2f6d998f0cc1b42b84619535a6259716c6cc55d3f1dc34c5f 0x4444 : ClosedState 279 (0xa0000002200030c000480200000000000000000000000, 0x80000000000000000040000000000040000000000080000000000000)))) (br 188 (br 154 (k 3 4 0x16b084a925757f 0x4334 : ClosedState 279 (0x10020000042200030c000480200000000000000000000000, 0x800000040000000000040000000000000000000000000)) (k 5 10 0x6bd572824fc830588b22f45749528247815a3e8ee1ac18d55caea76524a084c98d0de9f91e698e1 0x5333 : ClosedState 279 (0x10020000002200030c000480200000000000000000000000, 0x800000440000000000040000000000000000000000000))) (br 206 (br 53 (k 3 4 0xb783c54d16b4d557 0x4443 : ClosedState 279 (0x400000020000002200030c000480200000000020000000000000, 0x100800000040000000000040000000000000000000000000)) (k 5 8 0x49569282424771692124189296b13209934c505353c4908635592824855d1414248f 0x4323 : ClosedState 279 (0x400000020000002200030c000480200000000000000000000000, 0x100800000040000000000040000000000020000000000000))) (br 215 (k 5 8 0x6997b2ad7f16e282b78a493955c5bca694914d292bf8a69852ea5249c97d55c8f 0x4444 : ClosedState 279 (0x80000000020000002200030c000480200000000000000000000000, 0x4000100800000040000000000040000000000000000000000000)) (br 54 (k 4 5 0xdc95d14d292c68565252ba50535 0x5323 : ClosedState 279 (0x20000002200030c000480200000000040000000000000, 0x804000100800000040000000000040000000000000000000000000)) (k 5 8 0xb10973445bcbe89aa4a3b83e8535255fc11acb8910fa1353c44697d5fc991212c459 0x4223 : ClosedState 279 (0x20000002200030c000480200000000000000000000000, 0x804000100800000040000000000040000000000040000000000000))))))) (br 105 (br 85 (br 191 (br 59 (k 5 8 0xd399338eae9090ae9255645a54d2121672f2c497d52dbf02655d4f45a54d1a95256b 0x4334 : ClosedState 279 (0x80020000002200030c000680002000000800000000000000, 0x40000000000040200000000000000000000000)) (k 5 8 0x16c368ac892a9a4244254b6fc1b416e9a9391f4929095ac8f 0x5323 : ClosedState 279 (0x80020000002200030c000680002000000000000000000000, 0x40000000000040200000000800000000000000))) (k 5 8 0x1bf1dcc78b718d2ba2ba5047d060891634a59322ba5046f23c296c68c98b7364ba89e9415ad6f 0x5333 : ClosedState 279 (0x20000002200030c000680002000000000000000000000, 0x800000000040000000000040200000000000000000000000))) (br 91 (k 3 7 0x204ad244428b647897 0x4444 : ClosedState 279 (0x20000002200030c000680080000000000000000000000, 0x40000000000040202000000000000000000000)) (br 73 (k 5 7 0x23d25304a08424479211b4534a493f244ad14124a574a5852d67424b9 0x4222 : ClosedState 279 (0x20000002200030c000680000002000000000000000000, 0x40000000000040282000000000000000000000)) (br 71 (k 5 8 0x4e4ac9821824c94112514b15d4249912e5c8534242425911b4ba8b62422ae52d091acad 0x5444 : ClosedState 279 (0x20000002200030c000680000000800000000000000000, 0x40000000000040282002000000000000000000)) (k 4 6 0x18a17f17f1dc4b2b4508212f798f14c6b 0x4334 : ClosedState 279 (0x20000002200030c000680000000000000000000000000, 0x40000000000040282002800000000000000000)))))) (br 65 (br 171 (k 4 6 0x69c2d92230415a9a8848d13145b8628b73048f 0x4443 : ClosedState 279 (0x20800002200030c000480000000020000000000000000, 0x40000000000240200000000000000000000000)) (br 151 (k 5 7 0x1793c4848608b612e18d564c11b42e65b4bca8248921 0x5123 : ClosedState 279 (0x2000000a200030c000480000000020000000000000000, 0x8000040000000000240200000000000000000000000)) (br 159 (k 5 7 0x2448f31464c2824896923cef016cc10a0a72488a09b27789c97565cb7 0x4222 : ClosedState 279 (0x20000802200030c000480000000020000000000000000, 0x80000c0000000000240200000000000000000000000)) (k 4 7 0xa694109298d1b2a58baa7a0b72442dcd95056f 0x4222 : ClosedState 279 (0x20000002200030c000480000000020000000000000000, 0x80080c0000000000240200000000000000000000000))))) (br 85 (br 53 (k 5 6 0x1324943784f4a59413bd6f0a09321de929091415ad2f 0x4323 : ClosedState 279 (0x20000002200030c000480002000000020000000000000, 0x40000000000240200000020000000000000000)) (br 119 (k 5 9 0x2966091e2d62444b82d6608ee23c4b93211e224488974957f0b59324952f 0x4223 : ClosedState 279 (0x20000002200030c800480002000000000000000000000, 0x40000000000240200000020020000000000000)) (br 71 (br 96 (k 5 9 0x1090de2d84b8c609caba5245b242139574a492118c524a68da6282feaead61bd35 0x5333 : ClosedState 279 (0x20000002200030c000481002000800000000000000000, 0x40000000800240200000020020000000000000)) (k 3 5 0x23a1b58915a2ce5fc97 0x4443 : ClosedState 279 (0x20000002200030c000480002000800000000000000000, 0x40000000800241200000020020000000000000))) (k 5 8 0x1932d6b78608af15d0c511a849250dcb5afe0d912e318a094d5ed2f 0x5223 : ClosedState 279 (0x20000002200030c000480002000000000000000000000, 0x40000000800240200000820020000000000000))))) (br 71 (k 1 1 0x79 0x4666 : ClosedState 279 (0x20000002200030c000480000000800000000000000000, 0x40000000000240202000020000000000000000)) (br 197 (k 4 5 0xb6a7a0e159c3bc4b8af4bc6b 0x5332 : ClosedState 279 (0x2000020000002200030c000480000000000000000000000000, 0x40000000000240202000820000000000000000)) (k 5 7 0xaf0b73bc7d0af2ce3584b84889707d1425685fca13047702b5354bc385671ada7 0x4443 : ClosedState 279 (0x20000002200030c000480000000000000000000000000, 0x20000000000040000000000240202000820000000000000000)))))))) (br 157 (br 171 (br 65 (br 188 (k 5 8 0x32e19332e9c91d242478cb9af2de5b82d2c6a725f4e1 0x4332 : ClosedState 279 (0x10000800202200030c000480000000020000000000000000, 0x200000040000000000040000000000000000000000000)) (br 98 (k 4 5 0x9f85b5392fa6885a58930a5f509 0x4333 : ClosedState 279 (0x800202200030c000484000000020000000000000000, 0x100200000040000000000040000000000000000000000000)) (br 206 (k 3 4 0x4944855d05f48f4d509 0x4222 : ClosedState 279 (0x400000000800202200030c000480000000020000000000000000, 0x100200000040000000000044000000000000000000000000)) (k 5 10 0x16d2ba048a12204b71c24d4425850d188b494182528b13456d23c2bab784d45baba5944258523daf 0x5333 : ClosedState 279 (0x800202200030c000480000000020000000000000000, 0x4000100200000040000000000044000000000000000000000000))))) (br 69 (br 91 (k 0 0 0x0 0x4334 : ClosedState 279 (0x800202200030c000480080000200000000000000000, 0x200000040000000000040000000020000000000000000)) (br 105 (k 4 6 0x8491e2841212648f12a5d84791d2fa284b9 0x3223 : ClosedState 279 (0x800202200030c000680000000200000000000000000, 0x200000040000000000040080000020000000000000000)) (k 5 6 0x17628458a6a0992ec508b13844e4ae97d06b0ee468b694d2fa13523ca31e4c5 0x4444 : ClosedState 279 (0x800202200030c000480000000200000000000000000, 0x200000040000000000240080000020000000000000000)))) (br 81 (br 47 (k 4 8 0x2844c82729a9691395b4bd234708b7 0x4444 : ClosedState 279 (0x800202200030c000480000200000000800000000000, 0x200000040000000000040000000220000000000000000)) (k 5 8 0x2f627cc51894d45343c56d15a272344594bea12628645090fa9a89c9c2478b7 0x5444 : ClosedState 279 (0x800202200030c000480000200000000000000000000, 0x200000040000000000040000000220000800000000000))) (br 93 (br 59 (k 4 5 0x1390b157434c4e4aca6a2c525 0x4333 : ClosedState 279 (0x800202200030c000480200000000800000000000000, 0x200000040000000000040000200220000000000000000)) (br 71 (br 120 (k 5 9 0xb694d2fa4889511a2f23e82721a58d34c534bea6a4c8b1 0x4443 : ClosedState 279 (0x800202200030d000480200000800000000000000000, 0x200000040000000000040000200220800000000000000)) (k 5 7 0x6d1391f4182c69392424c82646d10a468484991a24e479 0x4443 : ClosedState 279 (0x800202200030c000480200000800000000000000000, 0x200000040000001000040000200220800000000000000))) (k 2 3 0x2543e979 0x4223 : ClosedState 279 (0x800202200030c000480200000000000000000000000, 0x200000040000000000040000200a20800000000000000)))) (br 71 (k 5 7 0x60aba4c82b58d49417a5f49f16e2b5090c89796bccf85e8a11722b59705f50931a4c8ad59d6b 0x4223 : ClosedState 279 (0x800202200030c000480000000800000000000000000, 0x200000040000000000040200200220000000000000000)) (k 3 5 0xfa2842f2258ad1dc9f 0x4332 : ClosedState 279 (0x800202200030c000480000000000000000000000000, 0x200000040000000000040200200a20000000000000000))))))) (br 159 (br 166 (k 5 9 0xb73bc162b49592ca2d2b691ec186985b9de17967cd896931a47ad60c11793c46353923d67 0x4233 : ClosedState 279 (0x40a02200030c000480000000000000000000000000, 0x208000040000000000040000000000000000000000000)) (k 5 8 0x2ca1b228d5d50416ebc96549462cbc85c9161dc5748f05b5590b75748f60c1a25ad6d06291e2dd5d59d39 0x5332 : ClosedState 279 (0xa02200030c000480000000000000000000000000, 0x208400040000000000040000000000000000000000000))) (br 163 (k 3 4 0x8486caba2baa696f 0x4222 : ClosedState 279 (0x8202200030c000480000000000000000000000000, 0x208008040000000000040000000000000000000000000)) (br 183 (br 181 (br 172 (k 5 8 0xc519d18a62ccb8c599132e47bde1761c2519a211623cb7 0x4323 : ClosedState 279 (0xa01000202200030c000480000000000000000000000000, 0x208088040000000000040000000000000000000000000)) (k 4 7 0xa09690505f717d71def08b146688458a32dd5d 0x3223 : ClosedState 279 (0xa00000202200030c000480000000000000000000000000, 0x218088040000000000040000000000000000000000000))) (k 5 9 0x2b202dd6923d5942411e6985d9e226a2f2c6834c8f1622dd6913528cc10b73655d 0x4335 : ClosedState 279 (0x800000202200030c000480000000000000000000000000, 0x2208088040000000000040000000000000000000000000))) (br 179 (br 174 (br 207 (k 5 8 0x11623c4b8a303c460b1a2144950923cd30c5946364e1 0x4443 : ClosedState 279 (0x800000084000202200030c000480000000000000000000000000, 0x8208088040000000000040000000000000000000000000)) (k 5 7 0xcc828cc560c32a6248f2d61a63859162c2ac4f4a0ad618d5e4c49415357b 0x4444 : ClosedState 279 (0x84000202200030c000480000000000000000000000000, 0x8000008208088040000000000040000000000000000000000000))) (br 156 (k 5 8 0x67c8b12e28c5b86356b084b1ae799f5645e41ba6e4c899f5ad8d18d5a54d 0x5444 : ClosedState 279 (0x80000302200030c000480000000000000000000000000, 0x8248088040000000000040000000000000000000000000)) (k 4 6 0x459591b733e38667d5b4941256258d53569 0x4323 : ClosedState 279 (0x80000202200030c000480000000000000000000000000, 0x8248089040000000000040000000000000000000000000)))) (k 2 2 0x2ed5b 0x4222 : ClosedState 279 (0x202200030c000480000000000000000000000000, 0x8a08088040000000000040000000000000000000000000))))))) (br 87 (br 183 (br 165 (k 4 6 0x950ee83862d071ac135212838d645883 0x4443 : ClosedState 279 (0x800020002200030c000480008000000000000000000000, 0x200002040000000000040000000000000000000000000)) (k 5 10 0x3145baba1095b5290564c497922c594833142ba4188b2dd211250564a34d470aba4853d02356742541 0x4443 : ClosedState 279 (0x800000002200030c000480008000000000000000000000, 0x200202040000000000040000000000000000000000000))) (br 163 (k 5 8 0x15d2d24841695b5092ea4845bb862f64241e418a3c8da2dd5d0468c541c5bad216e06d574c5484ab 0x4223 : ClosedState 279 (0x8002200030c000480008000000000000000000000, 0x8200002040000000000040000000000000000000000000)) (br 151 (k 5 9 0x564bf831a62ab262d6b4e406b5ec41a124e4c685d4c68d15ed590775fd4b 0x4334 : ClosedState 279 (0xa200030c000480008000000000000000000000, 0x8200082040000000000040000000000000000000000000)) (br 179 (br 156 (br 91 (k 0 0 0x0 0x4444 : ClosedState 279 (0x80000102200030c000480088000000000000000000000, 0x82000820c0000000000040000000000000000000000000)) (br 112 (k 4 6 0xd631ab584698d14c6d16b2442b467cc998b1aca3 0x5222 : ClosedState 279 (0x80000102200030c010480008000000000000000000000, 0x82000820c0000000000040080000000000000000000000)) (k 5 9 0x3b9722b450814d1e48b2d6312564ae8ab0f2518a11acc5 0x4323 : ClosedState 279 (0x80000102200030c000480008000000000000000000000, 0x82000820c0000000010040080000000000000000000000)))) (k 4 6 0x9283bafe4a54b0ac98957490a7a2965d541 0x4335 : ClosedState 279 (0x80000002200030c000480008000000000000000000000, 0x82000830c0000000000040000000000000000000000000))) (k 5 10 0x62ca6ad226a3145598b5742845b8c515662d390b49165e46297b14670d5b07752d7f 0x5332 : ClosedState 279 (0x2200030c000480008000000000000000000000, 0x8a000820c0000000000040000000000000000000000000)))))) (br 197 (br 27 (br 159 (k 5 10 0x534ae96b16b1bc2e4518b722c14d2b2524ae98a2dc8b0284aea72424c528c5fc5a43694d2925756b34c8f 0x5222 : ClosedState 279 (0x2000000000802200030c000480000000000000000008000000, 0x200002040000000000040008000000000000000000000)) (br 165 (k 5 8 0x24c4e4b489115d2f40b491ebf9a63bcb922c08f5fcd315d3bc21245885314ab 0x4444 : ClosedState 279 (0x2000000020002200030c000480000000000000000008000000, 0x20000a040000000000040008000000000000000000000)) (k 5 6 0x1ba33eaca7297831aaca7208e29a27aae9a6cfafe0b75756f 0x5444 : ClosedState 279 (0x2000000000002200030c000480000000000000000008000000, 0x20020a040000000000040008000000000000000000000)))) (br 165 (br 69 (k 5 7 0x1b41624bcef3c45fc83ad218a1692c4ef1652ce9c862a12488d9 0x4444 : ClosedState 279 (0x2000000020002200030c000480000000200000000000000000, 0x200002040000000000040008000000000000008000000)) (k 5 11 0x20c534be95d0910ae91e1b4489de25c1691b47d112244d349441c4188f424ab056a5e5fc15623a0e23c93 0x5332 : ClosedState 279 (0x2000000020002200030c000480000000000000000000000000, 0x200002040000000000040008000200000000008000000))) (br 164 (k 4 5 0xae8b59212f69782c4569de34d3f 0x4443 : ClosedState 279 (0x2000000010002200030c000480000000000000000000000000, 0x200202040000000000040008000000000000008000000)) (br 166 (k 5 9 0x18d2d2bfad60d35740915acab12e28c1466291e9cace0ae90a5d4b49de34d3f 0x3223 : ClosedState 279 (0x2000000040002200030c000480000000000000000000000000, 0x200302040000000000040008000000000000008000000)) (k 5 8 0x14626ab78b4ace1de1deb5a7e05ca3a778d30c11b29e86e98d2fe1a625c5188f59c34d3f4e559 0x4323 : ClosedState 279 (0x2000000000002200030c000480000000000000000000000000, 0x200702040000000000040008000000000000008000000)))))) (br 47 (br 217 (br 171 (br 93 (k 4 6 0x5342feaea6a0b3afe5e5c3189167116bf97923d39 0x4443 : ClosedState 279 (0x200000000000800002200030c000480200000000000800000000000, 0x20000200002040000000000040008000000000000000000000)) (k 5 6 0x9c91e13e2e45ba4a02dd3923c9120c272488429722948b 0x4233 : ClosedState 279 (0x200000000000800002200030c000480000000000000800000000000, 0x20000200002040000000000040208000000000000000000000))) (k 5 8 0x1160b922c5d8b705c8bb16eaea7a15a09923cbb116a6ace0b922d47 0x4444 : ClosedState 279 (0x200000000000000002200030c000480000000000000800000000000, 0x20000208002040000000000040008000000000000000000000))) (br 92 (k 5 6 0x2da16922c2153938422cef04291615d59c42a8255cd3 0x5323 : ClosedState 279 (0x2200030c000480100000000000800000000000, 0x2000020000200002040000000000040008000000000000000000000)) (br 94 (br 105 (k 4 5 0x1592fa2422453d04fadea094d 0x4443 : ClosedState 279 (0x2200030c000680400000000000800000000000, 0x2000020000200002040000000000040108000000000000000000000)) (k 5 9 0x5acb7a6a13522c91050967244bd85fd3917f2ba5f5572de9a85bcf11227794604caba789092725e4bb 0x5333 : ClosedState 279 (0x2200030c000480400000000000800000000000, 0x2000020000200002040000000000240108000000000000000000000))) (br 93 (k 5 8 0x13229456ace132bfa7212a292569a616b2baab96f0ae9e24259d16f5e535 0x5323 : ClosedState 279 (0x2200030c000480200000000000800000000000, 0x2000020000200002040000000000040508000000000000000000000)) (k 4 7 0x29224a2ceaea7226a8494614624c9108f29a524d3 0x4443 : ClosedState 279 (0x2200030c000480000000000000800000000000, 0x2000020000200002040000000000040708000000000000000000000)))))) (k 0 0 0x0 0x5222 : ClosedState 279 (0x2200030c000480000000000000000000000000, 0x20000200002040000000000040008000000000800000000000))))))) (br 92 (br 156 (br 165 (k 5 6 0x129132384564a0862cd3594bd1591c22c62bd415b44a4b6823c8d3453d 0x4323 : ClosedState 279 (0x20102200030c000080100000000000000000000000, 0x40000000000440000000000000000000000000)) (br 132 (k 3 4 0xb2ab65744a557 0x4443 : ClosedState 279 (0x102200130c000080100000000000000000000000, 0x200040000000000440000000000000000000000000)) (br 66 (k 5 8 0xabada142ae8384d124a1c2ae93d5645b4aca520af1b416359da757541 0x4335 : ClosedState 279 (0x102200030c000080100000040000000000000000, 0x200040001000000440000000000000000000000000)) (k 5 8 0x5642dc244ab9a22b2929415b45942bd594f43c4368c51893845e96506247f1b22dd675055d 0x4323 : ClosedState 279 (0x102200030c000080100000000000000000000000, 0x200040001000000440000000040000000000000000))))) (br 146 (br 105 (br 160 (k 5 7 0x2159f58c58d4b058d1d264b51b20b6ac62d48f17a2dd69 0x4323 : ClosedState 279 (0x1002600030c000280100000000000000000000000, 0x1040000000000440000000000000000000000000)) (br 158 (k 5 7 0x5ead2214ae85ad8b1691b2b78ae9631b25a5675645a42da8eb124a54b 0x5323 : ClosedState 279 (0x402600030c000280100000000000000000000000, 0x11040000000000440000000000000000000000000)) (br 159 (k 5 6 0x2523825e4b3aca08f594a58b298b2fe2da5e5715751d 0x4223 : ClosedState 279 (0x802600030c000280100000000000000000000000, 0x15040000000000440000000000000000000000000)) (br 165 (k 5 6 0x19712959cc7b662de5fd631672fe1261fc43a0e2ba11d5b4b50ae8bd1a56923d8b 0x5222 : ClosedState 279 (0x20002600030c000280100000000000000000000000, 0x1d040000000000440000000000000000000000000)) (k 5 8 0xb2aba05a96923cb5aba5656f0a115a10a3b84748523d57 0x5323 : ClosedState 279 (0x2600030c000280100000000000000000000000, 0x21d040000000000440000000000000000000000000)))))) (k 5 8 0x6d23d1d14a5045a4296479675048d0aeae22ba6254b4640c494a9e95d0a095d2142ba9d9411651d2dcd9 0x5223 : ClosedState 279 (0x2600030c000080100000000000000000000000, 0x1040000000000640000000000000000000000000))) (br 151 (k 5 11 0x6ca7ebc82fa4c8851825a96b4540b5474beaf290ab20b308562d594f42c65e4f121236541 0x4323 : ClosedState 279 (0xa200030c000080100000000000000000000000, 0x1044000000000440000000000000000000000000)) (br 131 (br 160 (br 66 (k 5 8 0x5c420452aea2ceb6859cd9475630b6ac6a586956f2da16d34c5cce159d5d 0x4323 : ClosedState 279 (0x10022000b0c000080100000040000000000000000, 0x10c4000000000440000000000000000000000000)) (br 76 (k 4 7 0x479de2ba58cbc8b19a6788910be95d34d09 0x5444 : ClosedState 279 (0x10022000b0c000080100010000000000000000000, 0x10c4000000000440000000040000000000000000)) (br 186 (k 4 7 0x16f67cb3847ac6698204b53bc424b7 0x4222 : ClosedState 279 (0x40000010022000b0c000080100000000000000000000000, 0x10c4000000000440000010040000000000000000)) (k 5 7 0xb6884ac62c608f5b4f11b2a58788d90951025aaba1662845a82c59f23d69 0x5323 : ClosedState 279 (0x10022000b0c000080100000000000000000000000, 0x400000010c4000000000440000010040000000000000000))))) (br 158 (k 5 6 0x15b0698ef26470aba2b65a4b1870aba14262c6255d52cb5 0x4222 : ClosedState 279 (0x4022000b0c000080100000000000000000000000, 0x110c4000000000440000000000000000000000000)) (k 5 10 0xb496a365a31592155d15716a9482f82de459de17956cb29a6438af4854702e26257f2ce5a8d95754b 0x4223 : ClosedState 279 (0x22000b0c000080100000000000000000000000, 0x150c4000000000440000000000000000000000000)))) (k 5 8 0x2b209f5653f27a09d90934c8f0b311620ca386c84248f34d3b2dc0d35749904f8995751d30557 0x5332 : ClosedState 279 (0x2200030c000080100000000000000000000000, 0x10c4000800000440000000000000000000000000)))))) (br 148 (br 156 (br 171 (k 5 9 0x384042966b691a11a5b9a208d394ad0244a316622c8d16d27cb285b4b2a122dab597934cbd 0x5323 : ClosedState 279 (0x800103200030c000080000000000000000000000000, 0x40000000000440100000000000000000000000)) (br 179 (k 5 9 0x2c6598c697a468c496e17531a31a46965163504bd34c0cf92a23d4d504508599a22b4e1 0x5323 : ClosedState 279 (0x80000103200030c000080000000000000000000000000, 0x8000040000000000440100000000000000000000000)) (br 159 (k 5 9 0x59834cbd16ec5ad616b67cbf82b45ead62dc68b16a685a58b2caa585d9ad2da1972f4b6a8259563 0x4332 : ClosedState 279 (0x903200030c000080000000000000000000000000, 0x808000040000000000440100000000000000000000000)) (k 5 9 0x5b470a82b1831a468728f226a3bcf12d2b582845e8b331a16e38477b16b5ab2056b16b496352d7f 0x5323 : ClosedState 279 (0x103200030c000080000000000000000000000000, 0x808008040000000000440100000000000000000000000))))) (br 146 (br 114 (br 171 (k 4 6 0x33ecd9590b12dca685fcac97d2c535 0x4335 : ClosedState 279 (0x800003600030c040080000000000000000000000000, 0x1040000000000440100000000000000000000000)) (k 5 8 0xc49590c696958c34e6356359c5ad3f5345a42bcb1afe2de59c2b45e88d162b48b523d4b 0x5323 : ClosedState 279 (0x3600030c040080000000000000000000000000, 0x8001040000000000440100000000000000000000000))) (br 120 (k 5 9 0xb196931a5991ab685b433eb6a6aab8b49632aea582ae9a9662ae59ca596913558c8f534b104ed575b4b5 0x5332 : ClosedState 279 (0x3600030d000080000000000000000000000000, 0x1040000000040440100000000000000000000000)) (k 5 9 0x1422cac882b5574ec5a4aba9611e2d29e8b4975047ac6b28b396d4ed570bd2da5d5410c491e62d4b2d4d3 0x4323 : ClosedState 279 (0x3600030c000080000000000000000000000000, 0x1040000001040440100000000000000000000000)))) (br 131 (br 90 (br 164 (k 4 6 0x2c6bf834d7d0468b123c2b5795b557 0x5333 : ClosedState 279 (0x100032000b0c000080040000000000000000000000, 0x1044000000000440100000000000000000000000)) (k 5 10 0x2da32e5b57534c5b47096555c5bc68cbf811a2eb122b57d067ccaacec4ada5d569047820cb15e56d55d47 0x4222 : ClosedState 279 (0x32000b0c000080040000000000000000000000, 0x101044000000000440100000000000000000000000))) (br 132 (k 5 8 0x1470588bd51d6d05c4b69892fa51aae9a85685f4b697a2b547163504d3 0x3223 : ClosedState 279 (0x32001b0c000080000000000000000000000000, 0x1044000000000440140000000000000000000000)) (br 120 (br 104 (k 4 6 0x31a2154d5ec31a598a55b48d 0x4443 : ClosedState 279 (0x32000b0d000180000000000000000000000000, 0x1044001000000440140000000000000000000000)) (k 5 8 0x3bcb113211a5b426aab84d4b3534bd31208b3bcb69352c56b0598b68b6a9a588c95a541 0x4222 : ClosedState 279 (0x32000b0d000080000000000000000000000000, 0x1044001000000540140000000000000000000000))) (k 2 3 0x51cab93d 0x4226 : ClosedState 279 (0x32000b0c000080000000000000000000000000, 0x1044001001000440140000000000000000000000))))) (br 166 (br 120 (k 4 4 0x2f62823456705ac8f67d57 0x4444 : ClosedState 279 (0x40003200030d000080000000000000000000000000, 0x1044000800000440100000000000000000000000)) (br 86 (k 3 4 0x3c9570b72fa2ad6b 0x4335 : ClosedState 279 (0x40003200030c000080004000000000000000000000, 0x1044000801000440100000000000000000000000)) (br 91 (k 5 7 0x4c823c8d5ac2ceb18b1aae1630b32448d63411ad997b16728e5fd895a4d10c4ac64fd41 0x5332 : ClosedState 279 (0x40003200030c000080080000000000000000000000, 0x1044000801000440104000000000000000000000)) (k 3 5 0x1a25ed672ae1de59d3f 0x4323 : ClosedState 279 (0x40003200030c000080000000000000000000000000, 0x1044000801000440184000000000000000000000))))) (br 86 (k 5 8 0x5b4ba8ba94b594b505991a5d44ec9f424708b2811eb193b2ec21c9d946b5852d652d4e5 0x4223 : ClosedState 279 (0x3200030c000080004000000000000000000000, 0x401044000800000440100000000000000000000000)) (k 5 8 0x2625d58d1f44d49d9752f5653120b297a8484a96a2764d44eca48a393b2657d3948d 0x4323 : ClosedState 279 (0x3200030c000080000000000000000000000000, 0x401044000800000440104000000000000000000000))))))) (br 120 (br 96 (br 142 (k 5 10 0x5b48716d2ce9d84c9195355d0a31322ae5c411e0da574750fa508955a4d313527e2d25754d46525 0x4323 : ClosedState 279 (0x2240030d000081000000000000000000000000, 0x50000000000440100000000000000000000000)) (br 151 (k 5 8 0x14d04e58b10eac85f49e94d2ad633bc139564ab8fa0b79631f58d1592ae5ea1249535 0x4334 : ClosedState 279 (0xa200030d000081000000000000000000000000, 0x50400000000440100000000000000000000000)) (br 52 (k 5 7 0x2c4508a516f28c4e42643eaba29a52d252ac2725298a0c4a9a4c827d392f4d3 0x4335 : ClosedState 279 (0x2200030d000081000000000010000000000000, 0xd0400000000440100000000000000000000000)) (br 88 (br 154 (k 4 6 0x2c6558a35fc16c51ade15d0aa4782948331557 0x4332 : ClosedState 279 (0x42200030d000081010000000000000000000000, 0xd0400000000440100000000010000000000000)) (k 5 7 0x2f25a4a68a68a31f4628be8abab211e20c439571251321f4a353519 0x5323 : ClosedState 279 (0x2200030d000081010000000000000000000000, 0x4d0400000000440100000000010000000000000))) (br 94 (k 5 9 0x498872842ae4e4a682baaca7a4e46d2649a89c9354248f 0x5444 : ClosedState 279 (0x2200030d000081400000000000000000000000, 0xd0400000000440110000000010000000000000)) (k 5 8 0x16d0c90994d55d29a2e811ea693229455c11eab93b2de56d5d4d46d 0x5323 : ClosedState 279 (0x2200030d000081000000000000000000000000, 0xd0400000000440510000000010000000000000))))))) (br 146 (br 88 (br 154 (k 5 8 0x2aeae8ab95b29684817628c8755ca5a320a6b1ab185bd6d2b658c5fcb6b1aa582e89557589 0x4222 : ClosedState 279 (0x42600030d000080010000000000000000000000, 0x50000000000441100000000000000000000000)) (br 140 (k 5 6 0x5a91e2e243aba2baa5828cb318d2ba2d255c8723d4d 0x4443 : ClosedState 279 (0x2610030d000080010000000000000000000000, 0x450000000000441100000000000000000000000)) (br 119 (k 5 8 0x23c5584785a48f2e29f8a35740bf91eb48995f54b0c5ad22fe5acb185fccf916b48a323d4d 0x4444 : ClosedState 279 (0x2600030d800080010000000000000000000000, 0x450100000000441100000000000000000000000)) (k 4 7 0x23c598a687282822a91e2cad24248d 0x4222 : ClosedState 279 (0x2600030d000080010000000000000000000000, 0x450100000800441100000000000000000000000))))) (br 90 (br 142 (k 5 6 0x2f2478c5820c8f4fd5d04caba0c4932aea968c82ba47a32332624ab95d2256d 0x4444 : ClosedState 279 (0x2640030d000080040000000000000000000000, 0x50000000000441110000000000000000000000)) (k 4 7 0x5f4b491e5e56308d5b541 0x4323 : ClosedState 279 (0x2600030d000080040000000000000000000000, 0x50400000000441110000000000000000000000))) (k 5 9 0x312a59575b4ae82ba6054d2824c91904aaba2bab78aeaae9a9b20a08a69412cc8d5b4d1 0x4334 : ClosedState 279 (0x2600030d000080000000000000000000000000, 0x50000000000441150000000000000000000000)))) (br 151 (br 98 (k 5 9 0x16b2de17aba97d564a6b1616f0bd2d6ba97d564a695e15653563 0x5323 : ClosedState 279 (0xa200030d000084000000000000000000000000, 0x54000000000441100000000000000000000000)) (br 119 (br 172 (k 5 8 0x16a4997a0b51392f45593228ca104b8a31165882c56328e2d662d3f31a2c662d4b2d48f 0x4333 : ClosedState 279 (0x100000a200030d800080000000000000000000000000, 0x54000000000445100000000000000000000000)) (k 4 8 0x2d5bf12e2845289309ea8219d2654d2ad63 0x4323 : ClosedState 279 (0xa200030d800080000000000000000000000000, 0x10000054000000000445100000000000000000000000))) (k 5 7 0x5a89eb16ac94d2ae282b185bcb1ab255ca0858cc5ab252421d575ad35 0x4323 : ClosedState 279 (0xa200030d000080000000000000000000000000, 0x54000000800445100000000000000000000000)))) (br 131 (br 160 (br 182 (br 179 (k 4 7 0x14a2ccaf27658c14b2ccb495e4ec32aef9db58c8d 0x4323 : ClosedState 279 (0x4800010022000b0d000080000000000000000000000000, 0xd4000000000441100000000000000000000000)) (k 5 9 0xb796b29658c0b558ca3b1e17a234528b12c6b791e29658d790cfac65d59d 0x4334 : ClosedState 279 (0x4000010022000b0d000080000000000000000000000000, 0x8000000d4000000000441100000000000000000000000))) (k 5 8 0x4882c64c99214b21c245632f4b315609dad20b123d6363c2bacf9635bcef0488a35bd35 0x4335 : ClosedState 279 (0x10022000b0d000080000000000000000000000000, 0x40000000d4000000000441100000000000000000000000))) (br 196 (br 154 (k 4 7 0x14b2b25f48d04898a2c56d424166315570af5fd5d 0x4335 : ClosedState 279 (0x10000000000422000b0d000080000000000000000000000000, 0x100d4000000000441100000000000000000000000)) (k 5 8 0x11a2c5592929093101663148d3456d2ba18a264ae828cc51762bcd153539 0x4222 : ClosedState 279 (0x10000000000022000b0d000080000000000000000000000000, 0x104d4000000000441100000000000000000000000))) (br 70 (k 5 7 0x4f40acadaa6a72688345392fa0af52cb78628b1166aba6a8485645aa7a17aa6821d574d56b 0x4233 : ClosedState 279 (0x22000b0d000080000000400000000000000000, 0x100000000100d4000000000441100000000000000000000000)) (br 79 (k 5 8 0x58ad25349c8a3aba7784e4af14d2729d98a2ba17616d28cbea121923155d55d35 0x5323 : ClosedState 279 (0x22000b0d000080000080000000000000000000, 0x100000000100d4000000000441100000400000000000000000)) (k 5 8 0xd30479092d66996627262890816d24442aae52d094d4b1 0x5123 : ClosedState 279 (0x22000b0d000080000000000000000000000000, 0x100000000100d4000000000441100080400000000000000000)))))) (br 156 (br 76 (br 160 (k 1 1 0x167 0x4323 : ClosedState 279 (0x1102200030d000080000010000000000000000000, 0xd4000800000441100000000000000000000000)) (br 154 (k 4 5 0x5acaeafe0cb966b582ed5d5fd89 0x4333 : ClosedState 279 (0x142200030d000080000010000000000000000000, 0x100d4000800000441100000000000000000000000)) (k 5 8 0x2cc166cd8ab93e5e9a6ac8b59572ce2cc312ae8b5b166e862cb19661665e9a63bd4d 0x4323 : ClosedState 279 (0x102200030d000080000010000000000000000000, 0x104d4000800000441100000000000000000000000)))) (br 81 (br 191 (k 4 5 0x4d44d4bd0a693515caf15d0ef5ad8b 0x4333 : ClosedState 279 (0x80000000102200030d000080000200000000000000000000, 0xd4000800000441100010000000000000000000)) (k 5 7 0x21246adaac8295890b6ad646a9a14a2354101a2cbadaac8b6a9a09f1976256b4d557 0x4443 : ClosedState 279 (0x102200030d000080000200000000000000000000, 0x8000000000d4000800000441100010000000000000000000))) (br 94 (k 5 7 0xae8b6a120c5ad6bf95727c2125d87f12e4682956d19f59d41 0x5323 : ClosedState 279 (0x102200030d000080400000000000000000000000, 0xd4000800000441100210000000000000000000)) (k 5 6 0x528d105ad6d2942ac468624d12954d04f88495d6257f4d4c5 0x5444 : ClosedState 279 (0x102200030d000080000000000000000000000000, 0xd4000800000441500210000000000000000000))))) (br 171 (k 4 6 0x4d56b0cfa320b16bcbfa6aae8d1 0x4335 : ClosedState 279 (0x800002200030d000080000000000000000000000000, 0x10d4000800000441100000000000000000000000)) (k 5 9 0xc6a320fa2823456d2323156708b1313125e5df34e5f46fcbead60c51622bd1959d5d 0x4233 : ClosedState 279 (0x2200030d000080000000000000000000000000, 0x80010d4000800000441100000000000000000000000)))))))) (br 85 (br 197 (br 151 (br 166 (k 3 4 0xa59391162c636525 0x4443 : ClosedState 279 (0x200000004000a200030c000080002000000000000000000000, 0x50000001000440100000000000000000000000)) (br 164 (k 4 5 0x375354e56b0beaf24254b 0x4443 : ClosedState 279 (0x200000001000a200030c000080002000000000000000000000, 0x400050000001000440100000000000000000000000)) (br 165 (k 4 7 0x2625b49a845a72bc86ca1226a3bd25 0x5332 : ClosedState 279 (0x200000002000a200030c000080002000000000000000000000, 0x500050000001000440100000000000000000000000)) (k 5 9 0x8f5bc16eb59252f6b181bacf8628af182c688b2120e11b23758d0e54f4995ad39 0x4335 : ClosedState 279 (0x200000000000a200030c000080002000000000000000000000, 0x700050000001000440100000000000000000000000))))) (br 183 (br 165 (k 4 5 0x3bc6991e1652b2928b693542507 0x3223 : ClosedState 279 (0x2000800020002200030c000080002000000000000000000000, 0xd0000001000440100000000000000000000000)) (k 5 9 0xe51829a8e10b28624d916a23d1d07d4d5254ec3045a82ccd91ca928779254ed59 0x5222 : ClosedState 279 (0x2000800000002200030c000080002000000000000000000000, 0x2000d0000001000440100000000000000000000000))) (br 131 (br 179 (k 5 8 0x2d252c69a4a5ac2d4648c897d29634816a698dd26464aca4755d 0x4323 : ClosedState 279 (0x20000800000022000b0c000080002000000000000000000000, 0x80000000d0000001000440100000000000000000000000)) (k 5 10 0x2d62ba53419c2125a4ae9591fc2cc676fc23a574c49a63bc8b52d7f 0x4335 : ClosedState 279 (0x20000000000022000b0c000080002000000000000000000000, 0x88000000d0000001000440100000000000000000000000))) (br 179 (br 146 (k 3 4 0x564588d90c4965264d3 0x5222 : ClosedState 279 (0x2000080000002600030c000080002000000000000000000000, 0x80000000d0000801000440100000000000000000000000)) (k 5 9 0x13b16531a2341cf695651ad3855d4e4a58326b2a722322c4d68304b71c21c22c5692fa4648f5754d 0x4323 : ClosedState 279 (0x2000080000002200030c000080002000000000000000000000, 0x80000000d4000801000440100000000000000000000000))) (br 165 (k 4 6 0x3643eaba22c2dabca7211e3bd25 0x5333 : ClosedState 279 (0x2000000020002200030c000080002000000000000000000000, 0x88000000d0000801000440100000000000000000000000)) (br 181 (br 71 (k 5 6 0x2ba6347093d19f2d258cbea9219f4e42b2c696958d4d 0x4334 : ClosedState 279 (0x2000200000002200030c000080002000800000000000000000, 0x88002000d0000801000440100000000000000000000000)) (k 5 7 0x4888e498ae87295d2d2a68708494671166985347092222cb74e4b3 0x4323 : ClosedState 279 (0x2000200000002200030c000080002000000000000000000000, 0x88002000d0000801000440100000800000000000000000))) (k 4 6 0x6ca4aa69662ba1822c52516a4248f 0x4333 : ClosedState 279 (0x2000000000002200030c000080002000000000000000000000, 0xa8002000d0000801000440100000000000000000000000)))))))) (br 190 (br 157 (k 5 8 0x15d2d650567534b78ae864d5d2b2b7a4a28e182b38bd96757507 0x5444 : ClosedState 279 (0x40000000202200030c000080002000000000000000000000, 0x20000000000050000001000440100000000000000000000000)) (br 177 (k 5 7 0xc4aba5054d0a594d14d3957f05a9a6b3a4a0b72d42fe77a961896354d05cc9916e729095052f 0x5323 : ClosedState 279 (0x40020000002200030c000080002000000000000000000000, 0x20000000002050000001000440100000000000000000000000)) (k 5 8 0xa494d1ac418508831c25b88c8a59420ee7082d484a0e6e932304af 0x5223 : ClosedState 279 (0x40000000002200030c000080002000000000000000000000, 0x20000200002050000001000440100000000000000000000000)))) (br 183 (br 157 (k 5 7 0x1915742d608f3bd8311d11d3bc9ab26ae8b199756525 0x4444 : ClosedState 279 (0x800000202200030c000080002000000000000000000000, 0x20400000000050000001000440100000000000000000000000)) (br 177 (k 5 8 0x6c8b55aca58c89792da2d447a82978166284d95645649aa961892f25b4b50b7193474d950525 0x5222 : ClosedState 279 (0x820000002200030c000080002000000000000000000000, 0x20400000002050000001000440100000000000000000000000)) (br 87 (br 165 (k 4 5 0x18a3b8834bc374394b49c25ed07 0x5323 : ClosedState 279 (0x800020002200030c00008000a000000000000000000000, 0x20400200002050000001000440100000000000000000000000)) (k 5 7 0x9a8e15740e1574b6a0e49541090ab21092d2468c505a95d5a4e141d47 0x4444 : ClosedState 279 (0x800000002200030c00008000a000000000000000000000, 0x20400200202050000001000440100000000000000000000000))) (k 0 0 0x0 0x5222 : ClosedState 279 (0x800000002200030c000080002000000000000000000000, 0x20400200002050000001000440108000000000000000000000))))) (br 151 (k 5 9 0x2725acbdab252caf0365254f4b585a8b6a4aa586e8264e50b990a5d45b9b29e97950563 0x4323 : ClosedState 279 (0xa200030c000080002000000000000000000000, 0x20408000000050000001000440100000000000000000000000)) (br 131 (k 5 9 0x31260caca9627248416ea091d574a5ace63caf07295d59d3b 0x4233 : ClosedState 279 (0x22000b0c000080002000000000000000000000, 0x204080000000d0000001000440100000000000000000000000)) (k 5 9 0x23aa593516d5ac1594249291a9cac606e9321ba4ed651c22343946ea829c8564e51820b758cd949567 0x4323 : ClosedState 279 (0x2200030c000080002000000000000000000000, 0x204080000000d0000801000440100000000000000000000000))))))) (br 183 (br 71 (br 157 (br 146 (br 105 (k 5 8 0x36aba848911413122ba0e2c496e17ab696a19b27c1a9265912b25a56515d474c1 0x5323 : ClosedState 279 (0x800000202600030c000280000000800000000000000000, 0x50000001000440102000000000000000000000)) (k 4 7 0x12201c43e9622655d2d48b 0x5323 : ClosedState 279 (0x800000202600030c000080000000800000000000000000, 0x50000001000640102000000000000000000000))) (k 5 8 0x564d304596a2b40bdaba4caca109644b6a6a2ba3051d34d57 0x4444 : ClosedState 279 (0x800000202200030c000080000000800000000000000000, 0x54000001000440102000000000000000000000))) (br 207 (br 160 (k 5 7 0x1691892c672868cb696aae8614b697a84a0e0e558d25 0x4443 : ClosedState 279 (0x800000800001002200030c000080000000800000000000000000, 0x2050000001000440102000000000000000000000)) (k 5 8 0x16d3048734c5b4b59892ba7282ae4188b25e7084750734d47070aba58c1153852f1a315d4d5255653d 0x4222 : ClosedState 279 (0x800000800000002200030c000080000000800000000000000000, 0x12050000001000440102000000000000000000000))) (br 171 (k 0 0 0x0 0x5222 : ClosedState 279 (0x800800002200030c000080000000800000000000000000, 0x8000000000002050000001000440102000000000000000000000)) (br 163 (k 0 0 0x0 0x5222 : ClosedState 279 (0x800008002200030c000080000000800000000000000000, 0x8000000008002050000001000440102000000000000000000000)) (br 177 (br 160 (k 5 6 0x132624b68b39972daba95d02dd672da2fa5b5092d5b1 0x4332 : ClosedState 279 (0x820001002200030c000080000000800000000000000000, 0x8000000008082050000001000440102000000000000000000000)) (k 5 6 0xb2a4a31a4755903058d5653d15910913d2ca5ab6216518934d256354b 0x4444 : ClosedState 279 (0x820000002200030c000080000000800000000000000000, 0x8000000008092050000001000440102000000000000000000000))) (br 165 (k 4 5 0xbc8d1212838ac9351de34d25 0x5444 : ClosedState 279 (0x800020002200030c000080000000800000000000000000, 0x8000000208082050000001000440102000000000000000000000)) (k 5 7 0xb5925069a4ab4862535165312698e15743a673c69ae23841153852f5653f 0x4222 : ClosedState 279 (0x800000002200030c000080000000800000000000000000, 0x8000000208282050000001000440102000000000000000000000)))))))) (br 146 (k 5 7 0x15915946420c16ecc9b12853509ea6a135574106ac9414f4b7364122564b711628cef 0x4443 : ClosedState 279 (0x800000002600030c000080000000000000000000000000, 0x50000001000440102000800000000000000000)) (br 131 (br 158 (k 5 6 0x58cd908b146728594b5484364384b517a2bc2d4908d92dd5d 0x4323 : ClosedState 279 (0x8000004022000b0c000080000000000000000000000000, 0x54000001000440102000800000000000000000)) (k 5 9 0x2ea594ae8778364488b52cc5b9a6a085742ba45aae729094d42bd21 0x4444 : ClosedState 279 (0x8000000022000b0c000080000000000000000000000000, 0x4054000001000440102000800000000000000000))) (br 151 (k 5 8 0x26a2f87088516e26a2dcd92cc384628a08564e54f4b71792b483018d4558b4fca0935564a3 0x5223 : ClosedState 279 (0x80000000a200030c000080000000000000000000000000, 0x54000801000440102000800000000000000000)) (k 4 5 0x9a89a8a367c34c51a760834ecb7 0x4223 : ClosedState 279 (0x800000002200030c000080000000000000000000000000, 0xd4000801000440102000800000000000000000)))))) (br 157 (br 171 (k 5 10 0xb54749a863d211256349a8b284c9822b42f525017a2b49964445b5e63d35424d3 0x5323 : ClosedState 279 (0x800202200030c000080000000000000000000000000, 0x8000000050000001000440102000000000000000000000)) (k 5 6 0x15d29a0c153433eb1a4a69ace1672ba424b515d53547 0x4333 : ClosedState 279 (0x202200030c000080000000000000000000000000, 0x8008000050000001000440102000000000000000000000))) (br 177 (br 105 (k 4 6 0x14d31216a4254159c52d7f0849894d557 0x4334 : ClosedState 279 (0x20000002200030c000280000000000000000000000000, 0x8000002050000001000440102000000000000000000000)) (br 93 (k 3 5 0x504ac8a096e4d4534e1 0x4332 : ClosedState 279 (0x20000002200030c000080200000000000000000000000, 0x8000002050000001000640102000000000000000000000)) (br 89 (k 4 6 0xa0a0e5a8a087914d2824d47f1252d4e5 0x3223 : ClosedState 279 (0x20000002200030c000080020000000000000000000000, 0x8000002050000001000640302000000000000000000000)) (k 5 7 0x28225e5fca5884a825a8c10b513516aab85a94b28233e69c564c49416fce54bc83 0x5223 : ClosedState 279 (0x20000002200030c000080000000000000000000000000, 0x8000002050000001000640322000000000000000000000))))) (br 197 (k 5 8 0xbf80b534d25182bf831ab28bd98d5659734e97a9629603c9626254d38567 0x5444 : ClosedState 279 (0x2000000000002200030c000080000000000000000000000000, 0x8200002050000001000440102000000000000000000000)) (br 207 (br 67 (k 5 8 0x70a8e1352342925a94d26a17a4d48e982698a693538557 0x4443 : ClosedState 279 (0x800000000000002200030c000080000000080000000000000000, 0x20008200002050000001000440102000000000000000000000)) (k 5 7 0x1590e522aa6ace4bc46470a8e26a16a698c693538557 0x4443 : ClosedState 279 (0x800000000000002200030c000080000000000000000000000000, 0x20008200002050000001000440102000080000000000000000))) (br 217 (k 5 9 0x14d2f6574362839251076fd4b59cbf8c68dfa964d4464a49353955709a85e54d6bca499755c87 0x5333 : ClosedState 279 (0x200000000000000002200030c000080000000000000000000000000, 0x8020008200002050000001000440102000000000000000000000)) (k 3 6 0x29a5b91929238557 0x4443 : ClosedState 279 (0x2200030c000080000000000000000000000000, 0x2008020008200002050000001000440102000000000000000000000)))))))))))))
  exact ⟨closedCube10, closedCube17, closedCube25⟩
private theorem closedCube10 : ClosedState 279 (0x26000308000040000000000000000000000000, 0x40000000000000000000000000000000000000) := replay.1
private theorem closedCube17 : ClosedState 279 (0x800000020002300080000000400000000000000000000, 0x842400000010000100000000000000000000000) := replay.2.1
private theorem closedCube25 : ClosedState 279 (0x2200030c000080000000000000000000000000, 0x40000000000040000000000000000000000000) := replay.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro c hl hr h0 hc hne hav
  have h150 : c 150 = false := by
    have h := hne 0 (by decide)
    change c 128 ≠ c 150 at h
    cases e : c 150 <;> simp_all
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · have e145 : c 145 = true := hq (145, true) (by decide)
    have e123 : c 123 = true := hq (123, true) (by decide)
    have e102 : c 102 = true := hq (102, true) (by decide)
    have e146 : c 146 = true := hq (146, true) (by decide)
    apply closedCube10 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x26000308000040000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 123, 102, 146] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact h0 | exact hl | exact hr | simp [h0, hl, hr, h150, e145, e123, e102, e146]
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000000000000000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl <;> simp [h0, hl, hr, h150, e145, e123, e102, e146]
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = true := hq (133, true) (by decide)
    have e155 : c 155 = false := hq (155, false) (by decide)
    have e115 : c 115 = true := hq (115, true) (by decide)
    have e179 : c 179 = true := hq (179, true) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e142 : c 142 = false := hq (142, false) (by decide)
    have e92 : c 92 = false := hq (92, false) (by decide)
    have e82 : c 82 = true := hq (82, true) (by decide)
    apply closedCube17 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x800000020002300080000000400000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 133, 115, 179, 82] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact h0 | exact hl | exact hr | simp [h0, hl, hr, h150, e145, e133, e155, e115, e179, e112, e142, e92, e82]
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x842400000010000100000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 145, 155, 112, 142, 92] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h0, hl, hr, h150, e145, e133, e155, e115, e179, e112, e142, e92, e82]
  · have e145 : c 145 = true := hq (145, true) (by decide)
    have e123 : c 123 = true := hq (123, true) (by decide)
    have e102 : c 102 = false := hq (102, false) (by decide)
    have e122 : c 122 = true := hq (122, true) (by decide)
    have e103 : c 103 = true := hq (103, true) (by decide)
    apply closedCube25 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x2200030c000080000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 123, 122, 103] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact h0 | exact hl | exact hr | simp [h0, hl, hr, h150, e145, e123, e102, e122, e103]
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000000000040000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 102] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp [h0, hl, hr, h150, e145, e123, e102, e122, e103]
