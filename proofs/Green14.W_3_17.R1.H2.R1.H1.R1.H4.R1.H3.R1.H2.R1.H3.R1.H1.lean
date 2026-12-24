import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/- The branch certificates adapt Michael Siebert's Green14.W_3_15 checker.
   The checker drops a packed lane once red and blue propagation force the same cell. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1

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
private theorem replay : ClosedState 279 (0x22000308000040000000000000000000000000, 0x44000000000000000000000000000000000000)
    ∧ ClosedState 279 (0x22008300200000000800000000000000000000, 0x40000008880080080000000000000000000000)
    ∧ ClosedState 279 (0x800000020002300080000000000000000000000000000, 0x842400000010000100400000000000000000000) := by
  have closedCube0 : ClosedState 279 (0x22000308000040000000000000000000000000, 0x44000000000000000000000000000000000000) :=
    (br 166 (br 160 (br 151 (br 177 (k 5 7 0x3c44297d031cef3c43a57d5cc2d2beada063d691b2d292a0b71562ece935561 0x4323 : ClosedState 279 (0x2004100a2000308000040000000000000000000000000, 0x44000000000000000000000000000000000000)) (k 4 7 0x29247b06b6a7e0c71925d4bd9695b54b 0x4334 : ClosedState 279 (0x4100a2000308000040000000000000000000000000, 0x200000044000000000000000000000000000000000000))) (br 121 (br 155 (k 3 4 0xb3aba5f969 0x4334 : ClosedState 279 (0x41082200030a000040000000000000000000000000, 0xc4000000000000000000000000000000000000)) (br 159 (k 4 4 0x5fad69d8cf8355835a56d 0x5323 : ClosedState 279 (0x41802200030a000040000000000000000000000000, 0x8c4000000000000000000000000000000000000)) (k 5 10 0x5a405b4bf355691290af38469aba1e2a8b7e2ba5d4b48b49752fc5796e09490a5793b33d67 0x4222 : ClosedState 279 (0x41002200030a000040000000000000000000000000, 0x88c4000000000000000000000000000000000000)))) (br 116 (k 5 11 0x1672a20b4936c1a7e11e31c544ba97e2dc17a4d8a51521fc6c9690a90fed2a7eb1931 0x5323 : ClosedState 279 (0x410022000308100040000000000000000000000000, 0xc4000002000000000000000000000000000000)) (br 106 (br 179 (k 5 5 0x19e2dcb485a48f3d42bc2dd1d17d1f6b189499f5b4bf 0x5123 : ClosedState 279 (0x800410022000308000440000000000000000000000000, 0xc4000002100000000000000000000000000000)) (br 143 (k 4 5 0x2d65d4b08f519f2a252d6d 0x4323 : ClosedState 279 (0x410022800308000440000000000000000000000000, 0x8000000c4000002100000000000000000000000000000)) (br 159 (k 5 7 0x5b96926c0d92dc9b162778b697531a17e16b67c9152416d63d9d5a48f031a5fa76b587796d58cfb 0x5323 : ClosedState 279 (0x418022000308000440000000000000000000000000, 0x8000000c4800002100000000000000000000000000000)) (k 5 7 0x15e2ec4780b1356cfb3abdad20bf13e2d26bc8f15d19d5a47d5ed3b 0x4444 : ClosedState 279 (0x410022000308000440000000000000000000000000, 0x8000080c4800002100000000000000000000000000000))))) (br 143 (k 4 6 0x56cae9732ea15e5446cc57abab393f 0x4323 : ClosedState 279 (0x410022800308000040000000000000000000000000, 0xc4000002100400000000000000000000000000)) (k 5 9 0x2d263432ab1ac219e16958c0e558d7517b2ea2bd5d215290af31c01f468b42b1b2a594d958567 0x4323 : ClosedState 279 (0x410022000308000040000000000000000000000000, 0xc4800002100400000000000000000000000000))))))) (br 125 (br 140 (br 96 (k 3 4 0xbd8b4ada58cef 0x5323 : ClosedState 279 (0x400022100328000041000000000000000000000000, 0x10044000000000000000000000000000000000000)) (br 91 (k 5 7 0xb489d0c397351cc704aac617f6344a957574336be9615a4e1 0x4233 : ClosedState 279 (0x400022100328000040080000000000000000000000, 0x10044000000000001000000000000000000000000)) (k 5 7 0x31cc91a2b685758b1611ec558b13840ae98ab09c23c51d 0x4323 : ClosedState 279 (0x400022100328000040000000000000000000000000, 0x10044000000000001080000000000000000000000)))) (br 152 (k 5 11 0x31cbea8e5cd510e116e0ac8c91d2bd8d92ac324f12fabfac60e932433cf11c22dd57 0x4222 : ClosedState 279 (0x400122000328000040000000000000000000000000, 0x10044100000000000000000000000000000000000)) (br 142 (br 106 (br 180 (br 197 (k 4 5 0xc38294cf31eb38ae8ef0ef5ad7f 0x5444 : ClosedState 279 (0x20001000400022400328000440000000000000000000000000, 0x10144100000000000000000000000000000000000)) (k 5 8 0x33c2ced985b8ef4ec0c396e77a8e2feab936e1831eb193b2b46cc5fcc7a8e30e5cd2f26d61 0x4323 : ClosedState 279 (0x1000400022400328000440000000000000000000000000, 0x20000000010144100000000000000000000000000000000000))) (br 164 (k 4 6 0x5ec156478bb58d8d044b0a5fc13a779922555d 0x5323 : ClosedState 279 (0x500022400328000440000000000000000000000000, 0x1000010144100000000000000000000000000000000000)) (k 5 8 0x2ac31c2dd6b2b55102dd512ac30aab9472fe0b74bd7b26c0932dd7b3bd59 0x5444 : ClosedState 279 (0x400022400328000440000000000000000000000000, 0x1000110144100000000000000000000000000000000000)))) (br 120 (k 2 2 0x678ef 0x3223 : ClosedState 279 (0x400022400329000040000000000000000000000000, 0x10144100000000400000000000000000000000000)) (br 112 (k 4 6 0x52419eb488f96e4bcab0ae99231561 0x4335 : ClosedState 279 (0x400022400328010040000000000000000000000000, 0x10144100001000400000000000000000000000000)) (k 5 9 0x33cb08c705ecb752404daf65ba8e58cc72d20b29925685fd7b18e5a4b7584ef 0x4222 : ClosedState 279 (0x400022400328000040000000000000000000000000, 0x10144100001010400000000000000000000000000))))) (br 158 (br 112 (k 5 7 0xb493f66c2ec5b84fd8d33cd515106d4a51aa4d9615a52f 0x4444 : ClosedState 279 (0x404022000328010040000000000000000000000000, 0x10144500000000000000000000000000000000000)) (br 106 (k 5 8 0xc89695ec62c4daa24ec12a2fd5127eb184d8c717e27eac817a9793f26c528ad5a56d 0x4332 : ClosedState 279 (0x404022000328000440000000000000000000000000, 0x10144500000010000000000000000000000000000)) (k 5 10 0x11a0ef5a4ad1692dc5ccb6a5e2765941672bc678b766d591b20c766cb29d22c262c5cd594bcbd 0x4334 : ClosedState 279 (0x404022000328000040000000000000000000000000, 0x10144500000010400000000000000000000000000)))) (br 106 (br 172 (br 182 (k 4 5 0x7793f26c2ce4fcab18b294bf 0x4323 : ClosedState 279 (0x4010400022000328000440000000000000000000000000, 0x14144500000000000000000000000000000000000)) (k 5 9 0x32a634be8ab96928e13609b55cb397ebd831ca50bda8e4fc9b3bc26d516d40b747cbf9363bc7d 0x4334 : ClosedState 279 (0x10400022000328000440000000000000000000000000, 0x4000014144500000000000000000000000000000000000))) (br 157 (k 3 3 0xb697e1672fcb7 0x4323 : ClosedState 279 (0x402022000328000440000000000000000000000000, 0x10014144500000000000000000000000000000000000)) (k 5 8 0x4697e15726cc58b15a41562dc6093617e4e8b15245442ac2ec55af610626cb752426c778b75a563 0x4443 : ClosedState 279 (0x400022000328000440000000000000000000000000, 0x10016144500000000000000000000000000000000000)))) (k 4 7 0x4696eac851cb196e2b4cf3bc31ce9 0x4334 : ClosedState 279 (0x400022000328000040000000000000000000000000, 0x14144500000000400000000000000000000000000))))))) (br 104 (br 121 (k 5 9 0x11a5f8b718e5284fd9b65432a59a5e594062dbf5a56d29434c3d82cc5fada46b2a59529 0x4323 : ClosedState 279 (0x40002200030a000140000000000000000000000000, 0x10044000020000000000000000000000000000000)) (br 112 (br 151 (k 4 8 0x22a315610b309b18ec59954dd690a556425549 0x4226 : ClosedState 279 (0x4000a2000308010140000000000000000000000000, 0x10044000022000000000000000000000000000000)) (k 5 11 0x9514a11924c588949191ecad0c70c70b398b20c69ad25642d255cc74659b25218e464395292c4b7 0x5223 : ClosedState 279 (0x400022000308010140000000000000000000000000, 0x100c4000022000000000000000000000000000000))) (k 5 8 0x5b4c5ad2948bf1b208726c838b713a2c4d304a48c95e2cc7b11a4bcf1 0x5332 : ClosedState 279 (0x400022000308000140000000000000000000000000, 0x10044000022010000000000000000000000000000)))) (br 83 (br 112 (br 151 (k 5 9 0xab8852d2438c70b1ac25b82e2605632c26c8b1ad2524ab0d90bd5644fd490ab16327eb09375a595 0x5323 : ClosedState 279 (0x4000a2000308010040000800000000000000000000, 0x10044000020000100000000000000000000000000)) (br 91 (br 142 (k 5 8 0x3240d92d2b595d4fc5acb1a3e5588f83148aad66546355d5fd61 0x4334 : ClosedState 279 (0x400022400308010040080800000000000000000000, 0x100c4000020000100000000000000000000000000)) (k 5 7 0x2fe4fd6117d077a2a575610aeac23db362d25fc454aeac24a4b1 0x4443 : ClosedState 279 (0x400022000308010040080800000000000000000000, 0x100c4400020000100000000000000000000000000))) (br 86 (k 4 6 0x9518a348ab055ac28e87b 0x4443 : ClosedState 279 (0x400022000308010040004800000000000000000000, 0x100c4000020000100080000000000000000000000)) (br 202 (k 5 7 0x55c7b66c5582c655c9510a9491a23e5fc31c47ac655d1d 0x4443 : ClosedState 279 (0x400000000400022000308010040000800000000000000000000, 0x100c4000020000100084000000000000000000000)) (k 5 9 0x1695845592963c5a57f2ae0b09372523d8ab5fcababa11f2ad87 0x4334 : ClosedState 279 (0x400022000308010040000800000000000000000000, 0x4000000000100c4000020000100084000000000000000000000)))))) (br 100 (br 202 (k 5 8 0x3598b08c95634c3dace2323bc69a3e2c25b8194b089547507 0x5323 : ClosedState 279 (0x400000000400022000308000050000800000000000000000000, 0x10044000020010100000000000000000000000000)) (br 174 (k 5 8 0x6985789f17ebd9691670ab47c3bd690d307b3bd7f2b434c77a0e1de364b7 0x4323 : ClosedState 279 (0x40400022000308000050000800000000000000000000, 0x400000000010044000020010100000000000000000000000000)) (br 195 (k 5 9 0x17b0ab93127cd31de5a427c47cd3063a3e7795a1e22749489d93e2ad070d91293bcb7 0x5332 : ClosedState 279 (0x8000000400022000308000050000800000000000000000000, 0x400000040010044000020010100000000000000000000000000)) (k 5 9 0xaf58d7f2ae3bcb48b391f2fe23e31cb0ad2568c78c7aae47d070b49de364b7 0x3223 : ClosedState 279 (0x400022000308000050000800000000000000000000, 0x408000040010044000020010100000000000000000000000000))))) (br 94 (k 5 7 0xb341c10a559612dc8c8c582a57d15d4a48d18e07b2c6838c13c4ef 0x4323 : ClosedState 279 (0x400022000308000040400800000000000000000000, 0x10044000020010110000000000000000000000000)) (k 5 7 0x5ec22a173684c5162b4ac20f2136468234850852cc61ca52acd9 0x4335 : ClosedState 279 (0x400022000308000040000800000000000000000000, 0x10044000020010110400000000000000000000000))))) (br 174 (br 69 (br 106 (br 148 (k 5 6 0x2bc678ab16e08f2c4578b995719d316b49362961a63698d2fd59 0x4334 : ClosedState 279 (0x40400032000308000440000000200000000000000000, 0x10044000020000100000800000000000000000000)) (k 5 7 0xa49911e25a42d6bf82b25a46d23d3f62c5a46c8a89692fd67 0x4334 : ClosedState 279 (0x40400022000308000440000000200000000000000000, 0x10054000020000100000800000000000000000000))) (br 91 (br 148 (k 3 4 0x634595690b28bf6cd57 0x4443 : ClosedState 279 (0x40400032000308000040080000200000000000000000, 0x10044000020000500000800000000000000000000)) (br 176 (k 4 6 0xc6a3232459cbfad28e8d9 0x5444 : ClosedState 279 (0x140400022000308000040080000200000000000000000, 0x10054000020000500000800000000000000000000)) (k 5 11 0x31a2d64fcd91672324fcb4816723e5fc352fc5988c93f2d2629b28e9560e14657d 0x5444 : ClosedState 279 (0x40400022000308000040080000200000000000000000, 0x100010054000020000500000800000000000000000000)))) (br 121 (k 5 7 0x6c9690d954423c2529f88f2544a4af38431455d490c3b16b48c90ad4a4d3 0x4222 : ClosedState 279 (0x4040002200030a000040000000200000000000000000, 0x10044000020000500080800000000000000000000)) (k 5 8 0x2ce55c6c91d2526785a4ab04692a949c20b4ac28e8729621c22fc7781f48f95727cd3324ad 0x4443 : ClosedState 279 (0x40400022000308000040000000200000000000000000, 0x10044000022000500080800000000000000000000))))) (br 140 (k 5 9 0x1921ea2bc6788f18a5888d0629c25682fa628c68b162ce12c63d4b7 0x4444 : ClosedState 279 (0x40400022100308000040000000000000000000000000, 0x10044000020000100000800200000000000000000)) (br 148 (br 119 (k 5 7 0x9b9473545ec51cc3ad25b85699e0b597b2d26aab24c4c7 0x4223 : ClosedState 279 (0x40400032000308800040000000000000000000000000, 0x10044100020000100000800200000000000000000)) (k 5 8 0xb48ac9695ec9b3540b32347903ccb316e4a8ad65408d23c9b354e1 0x5444 : ClosedState 279 (0x40400032000308000040000000000000000000000000, 0x10044100020800100000800200000000000000000))) (k 5 8 0x5889f31c3245b85ed7f2aeba84698aac88f8798b28b162cbeafe0f127c58aaea4816e6498e234d9 0x4233 : ClosedState 279 (0x40400022000308000040000000000000000000000000, 0x10054100020000100000800200000000000000000))))) (br 62 (br 148 (br 180 (k 5 8 0x1191c20bd6742bc2bd7f7042dc588ad3823543549362cef 0x4334 : ClosedState 279 (0x1000400032000308000040000000004000000000000000, 0x40010044000020000100000800000000000000000000)) (k 5 7 0x46b1a1760e12b47799ecf8748709aab18648b307a9076348d1193c557 0x4223 : ClosedState 279 (0x400032000308000040000000004000000000000000, 0x1040010044000020000100000800000000000000000000))) (br 138 (br 164 (k 4 4 0x6988d3cc1a6568469693bcd5 0x4444 : ClosedState 279 (0x500022040308000040000000004000000000000000, 0x40010054000020000100000800000000000000000000)) (k 5 8 0x33cb485f5a92d27084784796134c5597a17a2bc23c3cc74afa31dbf2ca355e9 0x4333 : ClosedState 279 (0x400022040308000040000000004000000000000000, 0x40110054000020000100000800000000000000000000))) (br 140 (k 4 6 0x3bc479622343247095a0ef5f46c8b4963584b7 0x4333 : ClosedState 279 (0x400022100308000040000000004000000000000000, 0x40010054040020000100000800000000000000000000)) (br 159 (k 4 5 0xb2ac22342f4799e22c22ac564a4922364d5 0x4323 : ClosedState 279 (0x408022000308000040000000004000000000000000, 0x40010054140020000100000800000000000000000000)) (k 5 7 0xa918b2b2b387786a98b2c2c78be961316bfad2057b1e6a8634d55fd63 0x4323 : ClosedState 279 (0x400022000308000040000000004000000000000000, 0x40018054140020000100000800000000000000000000)))))) (br 171 (k 5 7 0x8ea7667cd50b319e2dc3844683549f2fc2fccf08f1d259cd367d29 0x4444 : ClosedState 279 (0x8400022000308000040000000000000000000000000, 0x40010044000020000100000800004000000000000000)) (br 159 (br 108 (k 4 6 0xc596e33cef02acb71aac5aa20b762d19 0x4323 : ClosedState 279 (0x408022000308001040000000000000000000000000, 0x48010044000020000100000800004000000000000000)) (br 180 (k 5 9 0x3424782c4d3232314f10d54a59f0e91aae385883bdbf2dc7483866dda51de2b5e90f391e3bdc13558b 0x3223 : ClosedState 279 (0x1000408022000308000040000000000000000000000000, 0x48010044000020001100000800004000000000000000)) (br 198 (k 5 11 0x11971c0e11d2464911de5b8ad62c19f24446ab26a8558bf38262d2918b2520b762c6a92924595 0x5444 : ClosedState 279 (0x40000000408022000308000040000000000000000000000000, 0x1048010044000020001100000800004000000000000000)) (br 207 (k 5 9 0x1ea698ef0d31762ac59b4a314644649195d4464628d28f5604911811d24a4294598c53c47f 0x5323 : ClosedState 279 (0x8000000000408022000308000040000000000000000000000000, 0x40001048010044000020001100000800004000000000000000)) (k 5 7 0x18b0ad54478b261662fc478548408e15248c9912b5a5 0x4443 : ClosedState 279 (0x408022000308000040000000000000000000000000, 0x8040001048010044000020001100000800004000000000000000)))))) (br 168 (br 143 (k 4 6 0x1d270cbf0648d9654316c7ad2b097d 0x4333 : ClosedState 279 (0x1400022800308000040000000000000000000000000, 0x48018044000020000100000800004000000000000000)) (k 5 9 0x354c596d63c2d2578316b0ad23658f47416e0b71aa55b7e1aa678d88d963d8b07f2bd67 0x5223 : ClosedState 279 (0x1400022000308000040000000000000000000000000, 0x48018044800020000100000800004000000000000000))) (br 180 (br 143 (k 4 7 0xef2bc3bd8b5fcc99871191de5f59f 0x4323 : ClosedState 279 (0x1000400022800308000040000000000000000000000000, 0x49018044000020000100000800004000000000000000)) (br 191 (k 5 9 0x16147470d592bc3824647a5a50b2b82694f496ee18b891936ec3b163161de464629e23823bc709aa4a59f 0x4333 : ClosedState 279 (0x801000400022000308000040000000000000000000000000, 0x49018044800020000100000800004000000000000000)) (k 4 7 0x798b11dec59610c59c294987 0x4323 : ClosedState 279 (0x1000400022000308000040000000000000000000000000, 0x800049018044800020000100000800004000000000000000)))) (k 1 1 0x167 0x4226 : ClosedState 279 (0x400022000308000040000000000000000000000000, 0x1049018044000020000100000800004000000000000000)))))))))))) (br 158 (br 106 (br 125 (br 91 (k 5 8 0x1872ea12a1165face2c22c258d591511592c2545633a4b4ade2de3325ccdd96f5a52f 0x5332 : ClosedState 279 (0x4022000328000440080000000000000000000000, 0x400044000000000000000000000000000000000000)) (br 103 (k 5 6 0x11624ca885a4ad5845ccb798b4bc1c2276389632ac2dac593b24d6b 0x4222 : ClosedState 279 (0x40220003280004c0000000000000000000000000, 0x400044000000000000080000000000000000000000)) (br 99 (k 4 7 0x3cadab78f62ac9b02f56f1ecef 0x4333 : ClosedState 279 (0x4022000328000448000000000000000000000000, 0x400044000000000080080000000000000000000000)) (k 5 10 0x9b0933845597616d58c5456b18b0a897b23c19915c9b69d612ea5ad6f15159cbf 0x5323 : ClosedState 279 (0x4022000328000440000000000000000000000000, 0x400044000000000088080000000000000000000000))))) (br 160 (br 179 (br 95 (k 5 8 0x1632da163584b71a12ba5d4d31932d65b4ba91d31e58d51 0x5332 : ClosedState 279 (0x800014022000308000440800000000000000000000000, 0x400044000020000000000000000000000000000000)) (br 71 (k 5 8 0xb51511a616a5a48d1ea4085b4af51c326585690a12d463aba1a61935a4ba9e631d9f 0x4323 : ClosedState 279 (0x800014022000308000440000000800000000000000000, 0x400044000020000000800000000000000000000000)) (k 5 10 0x5b80e11e4b58b6a52799422dc2dca897257815e4ecf32d65082dca8aea2bab59612e4cf 0x4222 : ClosedState 279 (0x800014022000308000440000000000000000000000000, 0x400044000020000000800000800000000000000000)))) (br 116 (k 5 7 0x2de614b58b997b2de5ad690ef0b096e17a63a5e17565d6f58c326675691615bd3b 0x5223 : ClosedState 279 (0x14022000308100440000000000000000000000000, 0x800400044000020000000000000000000000000000000)) (br 206 (k 5 8 0x15d2d22f661cb9963584ba8474acad25754716907d0778fa23c8558d2f 0x4323 : ClosedState 279 (0x4000000000014022000308000440000000000000000000000000, 0x800400044000020100000000000000000000000000000)) (br 215 (k 5 8 0x4bc58ce12a21762a2488c709122c25e5d5632d48f02d6cb9515bc97ac617b5845856f4ec7d 0x4323 : ClosedState 279 (0x800000000000014022000308000440000000000000000000000000, 0x4000000800400044000020100000000000000000000000000000)) (br 224 (k 5 8 0xb1a5e13a0f52bc78ad616326d2f0cc912baade2ea1295741c2544af5acbaade15e26c58cc74bca1 0x5222 : ClosedState 279 (0x100000000000000014022000308000440000000000000000000000000, 0x804000000800400044000020100000000000000000000000000000)) (k 3 5 0xb6858cd32a2ba92f 0x4323 : ClosedState 279 (0x14022000308000440000000000000000000000000, 0x100804000000800400044000020100000000000000000000000000000))))))) (br 90 (br 148 (br 174 (k 5 10 0x31a62db12d25857b17b16eac8284c58b597f18e2dd6716d6d07d1422b4e10635c10d362d6b0b959563 0x4223 : ClosedState 279 (0x40004032000308000440040000000000000000000000, 0x410044000020000000000000000000000000000000)) (k 5 7 0x2d25d5472b216d5d45645094b634bd16b0b0975654b5ac652d49 0x4443 : ClosedState 279 (0x4032000308000440040000000000000000000000, 0x40410044000020000000000000000000000000000000))) (br 172 (br 155 (k 5 6 0xb7b1a1e65fd690bf8ef635950c59a61cf34c57afe3bd5d 0x4332 : ClosedState 279 (0x10004822000308000440040000000000000000000000, 0x410054000020000000000000000000000000000000)) (br 177 (k 4 6 0x65d9d11a16e1676348d1616ad9518d3165fd5d 0x4334 : ClosedState 279 (0x210004022000308000440040000000000000000000000, 0x410854000020000000000000000000000000000000)) (br 232 (k 5 7 0x3a4c58c58af5bcb582349b2d69f826d6f27e59c4fc6cd9d2cebf85b96d5ad5d 0x4335 : ClosedState 279 (0x10000000000000010004022000308000440040000000000000000000000, 0x200410854000020000000000000000000000000000000)) (k 5 7 0xbf99351d6902dcb6936bfa7e0c5b82b498d5ac1422bcb3afe5ad5d 0x4334 : ClosedState 279 (0x10004022000308000440040000000000000000000000, 0x10000000000000200410854000020000000000000000000000000000000))))) (br 164 (br 112 (k 3 5 0x4dcb5afab495d 0x3223 : ClosedState 279 (0x104022000308010440040000000000000000000000, 0x10410054000020000000000000000000000000000000)) (k 5 8 0x15d2c6ca9652fa0715b45ad636e411e2bab58a16542c6caa3a2d25f4654b296131a5f57b4ec81 0x4323 : ClosedState 279 (0x104022000308000440040000000000000000000000, 0x10410054000020010000000000000000000000000000))) (br 180 (k 5 8 0xa398b30e5bc61d6305fca12ceb698b05b97f61d635f428e585e919d316cd8a3b0e5ad1d 0x5222 : ClosedState 279 (0x1000004022000308000440040000000000000000000000, 0x10510054000020000000000000000000000000000000)) (k 4 7 0xe13a4bd077b725b4ca89d965205990b91b23855d 0x4335 : ClosedState 279 (0x4022000308000440040000000000000000000000, 0x1010510054000020000000000000000000000000000000)))))) (br 174 (br 62 (br 99 (k 4 6 0x5ad6d2ca58c15e24c4f9420a11565a56f26d59 0x4444 : ClosedState 279 (0x40004022000308000448000000004000000000000000, 0x410044000020000000040000000000000000000000)) (br 108 (k 4 4 0x9f2e45685653f08d5acb7 0x4332 : ClosedState 279 (0x40004022000308001440000000004000000000000000, 0x410044000020000008040000000000000000000000)) (br 45 (br 103 (k 4 4 0xb22e45a4ad045ad64a4a1 0x4443 : ClosedState 279 (0x400040220003080004c0000000004000200000000000, 0x410044000020001008040000000000000000000000)) (k 5 8 0x2d205cab2bd9691761295ecb4856494af62b2b4afe5b91e0b7959252bd98d2dcef 0x4443 : ClosedState 279 (0x40004022000308000440000000004000200000000000, 0x410044000020001088040000000000000000000000))) (br 36 (k 5 6 0x1291762b2bf9652d61563cc564b4ad62d2564bb0a11633c46ed694a57b 0x4323 : ClosedState 279 (0x40004022000308000440000000004000001000000000, 0x410044000020001008040000000000200000000000)) (k 4 6 0xb719e2ec316d09656ec9b8558cd9a15ecf5 0x4323 : ClosedState 279 (0x40004022000308000440000000004000000000000000, 0x410044000020001008040000000000201000000000)))))) (br 108 (k 3 6 0x1c2678bf16e16eac965 0x4443 : ClosedState 279 (0x40004022000308001440000000000000000000000000, 0x410044000020000000040000004000000000000000)) (k 5 9 0x9f97f564b298b0d997f565371592ca7a82fe59d5916e4785bad619e2ac5ba522ca67c9496b5a45b 0x4223 : ClosedState 279 (0x40004022000308000440000000000000000000000000, 0x410044000020001000040000004000000000000000)))) (br 62 (br 168 (k 5 7 0xc5ade4bc62c5793b6ec2bc285591c4322ca8af63c2ac578c111a64563 0x4323 : ClosedState 279 (0x1004022000308000440000000004000000000000000, 0x40410044000020000000040000000000000000000000)) (k 5 8 0x62c276b4ab658c27e2bd8d0b1b168a85ecf518d58d695640dc9615fdb158c8a865d8b276372585635a549 0x5323 : ClosedState 279 (0x4022000308000440000000004000000000000000, 0x41410044000020000000040000000000000000000000))) (k 5 9 0xa881deac9494fc32a4697d32218b6458f544910e10ab17ea89b22b24ec4fd8b18b33e4ed8f1c13d569 0x4223 : ClosedState 279 (0x4022000308000440000000000000000000000000, 0x40410044000020000000040000004000000000000000))))))) (br 121 (br 160 (br 168 (k 5 6 0x2da2ba5ccba8ea12f56447575057ace4bc2cd6f65485 0x4333 : ClosedState 279 (0x101402200030a000040000000000000000000000000, 0x400044000000000400000000000000000000000000)) (br 180 (k 5 8 0x9b816ab3b3a5acbab3e16d5cd2f1650952da285c51d25856f 0x5223 : ClosedState 279 (0x100001402200030a000040000000000000000000000000, 0x1400044000000000400000000000000000000000000)) (br 174 (k 5 9 0x1954a4214d882d4cab4ab0a765656f16f2ea5cd370d32e61b2c285acce97567c564b08b92bc6753b5ed67 0x5223 : ClosedState 279 (0x4001402200030a000040000000000000000000000000, 0x1001400044000000000400000000000000000000000000)) (k 3 4 0x16d59ccb96f 0x4334 : ClosedState 279 (0x1402200030a000040000000000000000000000000, 0x1041400044000000000400000000000000000000000000))))) (br 104 (br 178 (k 5 7 0x8d2f6b68b697e2d22da9f96e3162ba5e8468bd2d45684796e698c7 0x4323 : ClosedState 279 (0x40000402200030a000140000000000000000000000000, 0x410044000000000400000000000000000000000000)) (br 151 (k 3 5 0x7085a4a8ada564b3 0x4332 : ClosedState 279 (0x40a200030a000140000000000000000000000000, 0x400410044000000000400000000000000000000000000)) (br 70 (k 5 6 0x1b123d6d05f56f5b4b709b16e129214b534c2dea88be9295b4bf 0x5444 : ClosedState 279 (0x402200030a000140000000400000000000000000, 0x4004100c4000000000400000000000000000000000000)) (k 5 10 0x564b489b2d48f070ade638d316e16e5f8151304bf29416e2fd51654f9 0x4222 : ClosedState 279 (0x402200030a000140000000000000000000000000, 0x4004100c4000000000400000000400000000000000000))))) (br 90 (br 174 (k 4 8 0x2d2b882c23c847902284d34a4ac82bc6388d66ce1 0x4323 : ClosedState 279 (0x4000402200030a000040040000000000000000000000, 0x410044000000000500000000000000000000000000)) (br 202 (k 5 9 0x8d51cac9493a4568565ab1712356f15915a674b68b6ac29f975 0x5444 : ClosedState 279 (0x40000000000402200030a000040040000000000000000000000, 0x40410044000000000500000000000000000000000000)) (br 181 (k 5 7 0x564b68a51c21c25d45ba3a0d32cab4a5217d2e2b789f97b5248d 0x4223 : ClosedState 279 (0x200000402200030a000040040000000000000000000000, 0x400000040410044000000000500000000000000000000000000)) (k 5 8 0x51c5656f17f17d2e25955b0295653a5590acaca5b5475a42feac91d11a2b2948b297321d3f 0x4323 : ClosedState 279 (0x402200030a000040040000000000000000000000, 0x400002040410044000000000500000000000000000000000000))))) (br 69 (br 174 (k 4 6 0xb3364bd05c8a111a69a52161254e1 0x4323 : ClosedState 279 (0x4000402200030a000040000000200000000000000000, 0x410044000000000500040000000000000000000000)) (k 5 7 0x2de74ad219f34c5ba7eac821d3f2eaa4859d6d02b457ad23656f2dd51 0x4323 : ClosedState 279 (0x402200030a000040000000200000000000000000, 0x40410044000000000500040000000000000000000000))) (k 5 10 0x7c89565452416e27cd31662bcf9454ba9651592523855d 0x5323 : ClosedState 279 (0x402200030a000040000000000000000000000000, 0x410044000000000500040000200000000000000000)))))) (br 151 (br 112 (br 176 (br 138 (k 5 6 0x14e2d2598b786516932a3c8c58c5ab25a4b523c2d4e9 0x4333 : ClosedState 279 (0x1000040a2040308010040000000000000000000000000, 0x400044000002000400000000000000000000000000)) (k 5 7 0xa09a116b62cc08b183656f0791bab5aa2ca8ac98b012549605951591813a46cac65a4b5 0x5222 : ClosedState 279 (0x1000040a2000308010040000000000000000000000000, 0x400044040002000400000000000000000000000000))) (br 86 (k 5 9 0x6940e29715bc9b51cb5ad258c14eb597126e2f61366c9695bd51 0x4333 : ClosedState 279 (0x40a2000308010040004000000000000000000000, 0x100400044000002000400000000000000000000000000)) (br 116 (k 5 8 0x63ade2742ad150565693eca502344d98b5c5692c60418b723d6f1632d263937564b5 0x4323 : ClosedState 279 (0x40a2000308110040000000000000000000000000, 0x100400044000002000400004000000000000000000000)) (br 56 (k 5 9 0x34a5c4c7ade4dd475a42ded298505acb56d4c2ad207d8d15a4a522ae2ab226e31d49 0x5223 : ClosedState 279 (0x40a2000308010040000000000100000000000000, 0x100400044000002100400004000000000000000000000)) (k 3 5 0x4dc5ad072deb4963 0x5323 : ClosedState 279 (0x40a2000308010040000000000000000000000000, 0x100400044000002100400004000000100000000000000)))))) (br 124 (br 91 (k 5 8 0xa50ac9632ac2c642a827285985394115a5282d6c596329ca0aea6c8d1 0x5444 : ClosedState 279 (0x40a2000318000040080000000000000000000000, 0x400044000002010400000000000000000000000000)) (k 5 9 0xe9262a888d05ac2154158d7b0b59cab681a2c5ade1a2505630364ab11a3758b0a758d6b544b3 0x4323 : ClosedState 279 (0x40a2000318000040000000000000000000000000, 0x400044000002010400080000000000000000000000))) (br 94 (br 168 (k 5 10 0x458e51d23446cade02ac579ca7886386395e3656f0e962d592dab58778d905ac85364a71a250563 0x5222 : ClosedState 279 (0x10040a2000308000040400000000000000000000000, 0x400044000012010400000000000000000000000000)) (br 172 (k 5 7 0x1dec683c56b2ded286c8504e95ec77ac64542d677877878b8a388c104daf62d63ecb73a569 0x5332 : ClosedState 279 (0x100040a2000308000040400000000000000000000000, 0x1400044000012010400000000000000000000000000)) (k 5 9 0x3c51d5a41365a9632dab085841d2b99a933abd82d5611367796d58d41 0x4443 : ClosedState 279 (0x40a2000308000040400000000000000000000000, 0x11400044000012010400000000000000000000000000)))) (br 103 (br 160 (k 5 6 0x15631cb085ad9f16d2c2b191e05a8ea2946748d58c85 0x4222 : ClosedState 279 (0x140a20003080000c0000000000000000000000000, 0x400044000012010400400000000000000000000000)) (k 5 7 0xb319d1823e91aac8b496314a0479dece961564b50b4a3a16f166468a5564fb 0x4443 : ClosedState 279 (0x40a20003080000c0000000000000000000000000, 0x410044000012010400400000000000000000000000))) (k 5 8 0xb882b22286929d8b1665582c25ec8f29c1491d45848723cb51693ecef 0x4335 : ClosedState 279 (0x40a2000308000040000000000000000000000000, 0x400044000012010480400000000000000000000000)))))) (br 116 (br 112 (br 160 (k 4 7 0x2cc2deb594a16f26e31cb096b5a4b5 0x5222 : ClosedState 279 (0x14022000308110040000000000000000000000000, 0x4000c4000002000400000000000000000000000000)) (k 5 8 0xb71fc2cc5b91e7c81fcb32343e47d01b4d316b2cc8f0b491e2d2564b596616e31c7b66cb50b495166cfb 0x4233 : ClosedState 279 (0x4022000308110040000000000000000000000000, 0x4100c4000002000400000000000000000000000000))) (br 94 (br 177 (k 5 7 0x2ec63863559187594b51592ca7d877867c8f1512fd67065d752dc779515bd41 0x4335 : ClosedState 279 (0x200004022000308100040400000000000000000000000, 0x4000c4000002010400000000000000000000000000)) (k 5 8 0x5a9412d62deb085acb0adea8831c26d7b0bf93f62cb796eb48a08c716e27e32a62d6f18e2dd6b54559 0x4333 : ClosedState 279 (0x4022000308100040400000000000000000000000, 0x2004000c4000002010400000000000000000000000000))) (br 160 (k 5 9 0x2c6c789f1672c227cb59662ec5b816ebd95159cbf0570da5d56f 0x5123 : ClosedState 279 (0x14022000308100040000000000000000000000000, 0x4000c4000002010400400000000000000000000000)) (k 5 6 0x8f2ac4f823d8b2c65b8634b4b1667c1a62fd6f4ec8b 0x4233 : ClosedState 279 (0x4022000308100040000000000000000000000000, 0x4100c4000002010400400000000000000000000000))))) (br 131 (br 90 (br 112 (k 5 7 0x7105f5692524784a55d2963db3614958c11e5acad5a51d 0x4233 : ClosedState 279 (0x4022000b08010040040000000000000000000000, 0x4000c4000002100400000000000000000000000000)) (k 5 10 0x13610eb491e364296292caa3a6782e227c3db365945bd1d5a457529040aca0f62dd71364bd 0x5333 : ClosedState 279 (0x4022000b08000040040000000000000000000000, 0x4000c4000002110400000000000000000000000000))) (br 83 (k 5 8 0x59ae24ecd918b16604491a2fd9d3bcbd05b9b27c83884795a08f2625687c995316b092a294e1 0x4233 : ClosedState 279 (0x4022000b08000040000800000000000000000000, 0x4000c4000002100400040000000000000000000000)) (br 174 (k 5 8 0x4a4316605690c133aac9292f466ce104288d2ca9484a5a5169252b697a0ad2525859b3848b 0x4233 : ClosedState 279 (0x40004022000b08000040000000000000000000000000, 0x4000c4000002100400040800000000000000000000)) (br 62 (k 5 8 0x5e9491f2584c58ce87c982ac87c88d58c1662dc4f8af3e551 0x5223 : ClosedState 279 (0x4022000b08000040000000004000000000000000, 0x404000c4000002100400040800000000000000000000)) (k 5 8 0x16f16e5245998b18b564b081de5ba3a31e3162bd6f3e551 0x4444 : ClosedState 279 (0x4022000b08000040000000000000000000000000, 0x404000c4000002100400040800004000000000000000)))))) (br 96 (k 5 11 0x695a4949592ca27cbd23a3e416e29c2ca728d323c3c44695e27c2de578d313e7797a11a3ec4f99e3e56b 0x5223 : ClosedState 279 (0x4022000308000041000000000000000000000000, 0x4000c4000802100400000000000000000000000000)) (br 112 (br 138 (k 4 7 0xb3ad262cac8b50a3ad28e8bf88127e51cf9 0x4323 : ClosedState 279 (0x4022040308010040000000000000000000000000, 0x4000c4000802100401000000000000000000000000)) (k 5 6 0x1a2be8b1a822827c8ae94117d282c6b2a16732aa08b1a3a4fcb5 0x4443 : ClosedState 279 (0x4022000308010040000000000000000000000000, 0x4000c4040802100401000000000000000000000000))) (k 5 7 0x65462cba97a0215a5655633e4b28a08b7a3a2d25e82d51d6bc61c2c68e8baa825956f3ecef 0x5323 : ClosedState 279 (0x4022000308000040000000000000000000000000, 0x4000c4000802110401000000000000000000000000))))))))) (br 142 (br 160 (br 121 (br 186 (k 5 8 0x19eb396152ca916f0b35745bd672dc5bc6155916f52cb09a60b79b2c885b8a959d51 0x4444 : ClosedState 279 (0x4000001002240030a000040000000000000000000000000, 0x404044000000000000000000000000000000000000)) (br 106 (k 5 9 0xb48b397d2e61722856b3ca17eceaa205bd69284af38447c4fcb791e15d5246ed69284d3 0x4222 : ClosedState 279 (0x1002240030a000440000000000000000000000000, 0x40000404044000000000000000000000000000000000000)) (br 194 (k 5 7 0x16f166152388beb3a172b081093c59d1c416f23ebdabab092a332376d396f09f96f5acd899d69485 0x5323 : ClosedState 279 (0x400000001002240030a000040000000000000000000000000, 0x40000404044000000000400000000000000000000000000)) (k 5 7 0xbe85757b584564b0b3a071675a52d459c5a4a8b3a58595 0x4323 : ClosedState 279 (0x1002240030a000040000000000000000000000000, 0x4040000404044000000000400000000000000000000000000))))) (br 106 (br 181 (br 92 (k 4 6 0x5e93b08f2acb70b0926778d3 0x5332 : ClosedState 279 (0x2000010022400308000440100000000000000000000000, 0x404044000002000000000000000000000000000000)) (k 5 8 0x4aa3e23c34ca10890c728434cbf7042c65b824cb73bc3bcbf3ec5bc3bc0892dcef17e7d8a15dd69 0x4222 : ClosedState 279 (0x2000010022400308000440000000000000000000000000, 0x404044000002000000100000000000000000000000))) (br 176 (k 5 8 0x5c83ed6f0fb47c9b5ec0a391eca8614b73ec8f93670824c2eeb198f26cfb23e2d25bcc796323cef 0x4223 : ClosedState 279 (0x100010022400308000440000000000000000000000000, 0x2000404044000002000000000000000000000000000000)) (br 194 (k 4 6 0x1de34cbd8a3ad227e1f6a3ab22f65a567 0x4226 : ClosedState 279 (0x4000000010022400308000440000000000000000000000000, 0x2100404044000002000000000000000000000000000000)) (br 206 (k 4 5 0xc693f1b22c6b984a85f8af54567 0x5333 : ClosedState 279 (0x4000000000010022400308000440000000000000000000000000, 0x4002100404044000002000000000000000000000000000000)) (k 5 7 0x2a2b386cd51142f282dd632a210266423c5097a1b25ed5d1946642dc69a123243255125591 0x4226 : ClosedState 279 (0x10022400308000440000000000000000000000000, 0x4004002100404044000002000000000000000000000000000000)))))) (br 112 (k 5 8 0x2556908f5741661772de429f659d5d61416f3bd6916758c6145a89557595 0x4444 : ClosedState 279 (0x10022400308010040000000000000000000000000, 0x404044000002000400000000000000000000000000)) (k 5 7 0x5aaba5bd472c631a2f65a5851775d4fb0d397b6145bd952d25d51f 0x4223 : ClosedState 279 (0x10022400308000040000000000000000000000000, 0x404044000002010400000000000000000000000000))))) (br 83 (br 151 (br 168 (br 176 (k 4 4 0x1921f65a4e103256b2dcef 0x4323 : ClosedState 279 (0x1010000a2400308000040000800000000000000000000, 0x414044000000000000000000000000000000000000)) (br 164 (k 4 6 0x214569c218a214d92ac384c7 0x4323 : ClosedState 279 (0x11000a2400308000040000800000000000000000000, 0x100414044000000000000000000000000000000000000)) (br 197 (k 5 10 0x558b90c91c22b4c701cd6f2c60350b22344289eb5956056b2a5a4ab384b7021cb90b958cbd93f2dcef 0x4335 : ClosedState 279 (0x200000010000a2400308000040000800000000000000000000, 0x100514044000000000000000000000000000000000000)) (k 3 3 0x1c230638587 0x4323 : ClosedState 279 (0x10000a2400308000040000800000000000000000000, 0x20000100514044000000000000000000000000000000000000))))) (k 5 9 0x6296e3bc61c59a9604fcbd96e558c73642dcef055ad252cab87d8b9ad252d6138549 0x5323 : ClosedState 279 (0xa2400308000040000800000000000000000000, 0x1414044000000000000000000000000000000000000))) (br 131 (br 164 (k 4 7 0x384384c705a8953842ae7095a3057d0b319547d61 0x5444 : ClosedState 279 (0x100022400b08000040000800000000000000000000, 0x4140c4000000000000000000000000000000000000)) (k 5 8 0x16f0e161c30e574315512c270a960c59debb95702dcc79c24785849f16e5c8ab5453b 0x4333 : ClosedState 279 (0x22400b08000040000800000000000000000000, 0x5140c4000000000000000000000000000000000000))) (br 96 (k 1 1 0xdd 0x4444 : ClosedState 279 (0x22400308000041000800000000000000000000, 0x4140c4000800000000000000000000000000000000)) (br 171 (k 5 10 0x1b23244381ecbb3845742ea614b28b318a9f93b2e42ee5ac31ab0afea48584fb2d29d93f384b7 0x5333 : ClosedState 279 (0x8000022400308000040000800000000000000000000, 0x4140c4000800000001000000000000000000000000)) (k 4 6 0xb18b5a3e4ec2d25ed771695445fc1cd77524ef 0x4233 : ClosedState 279 (0x22400308000040000800000000000000000000, 0x84140c4000800000001000000000000000000000000)))))) (br 125 (br 164 (br 106 (br 168 (k 3 3 0x1694bc26d57 0x4323 : ClosedState 279 (0x1100022400328000440000000000000000000000000, 0x414044000000000000000800000000000000000000)) (br 119 (k 5 7 0x574b496258ccf13b2c627658c8f15d2c65a49d9365b8b5826d635fcbf 0x5333 : ClosedState 279 (0x100022400328800440000000000000000000000000, 0x1414044000000000000000800000000000000000000)) (br 112 (k 4 6 0x2d257455cae969254b7169157284cf 0x4335 : ClosedState 279 (0x100022400328010440000000000000000000000000, 0x1414044000000800000000800000000000000000000)) (k 5 8 0x1570b1afe32aab9362ae5ac2ae2ad1f2d2bb8b5ac61612ae8f92f26d7b 0x5333 : ClosedState 279 (0x100022400328000440000000000000000000000000, 0x1414044000000810000000800000000000000000000))))) (br 96 (k 0 0 0x0 0x4335 : ClosedState 279 (0x100022400328000041000000000000000000000000, 0x414044000000000400000800000000000000000000)) (br 91 (k 5 11 0xce810aca98526c2044e98ab080aeafe4d9730892d2bba8e1695dc49ad64ec5dc2148a8b526d63584ef 0x4323 : ClosedState 279 (0x100022400328000040080000000000000000000000, 0x414044000000000401000800000000000000000000)) (k 3 5 0xab96ab09c22d655c85 0x4443 : ClosedState 279 (0x100022400328000040000000000000000000000000, 0x414044000000000401080800000000000000000000))))) (br 157 (br 171 (k 4 7 0x2c2614615a538416123cad16e2ba544d533c544bf 0x4443 : ClosedState 279 (0x8002022400328000040000000000000000000000000, 0x514044000000000000000800000000000000000000)) (k 5 8 0xb49aa5445bc0b52d25b9c217e2de5b9deae85a56f54561 0x5323 : ClosedState 279 (0x2022400328000040000000000000000000000000, 0x8514044000000000000000800000000000000000000))) (br 163 (br 106 (br 103 (k 3 4 0xef564a8961 0x4443 : ClosedState 279 (0x800224003280004c0000000000000000000000000, 0x516044000000000000000800000000000000000000)) (k 5 9 0x5a4e1584645510d2b4e173694bd5649b070ac234aacaee5b8478ac9515d408f60cef584c7 0x4332 : ClosedState 279 (0x80022400328000440000000000000000000000000, 0x516044000000000080000800000000000000000000))) (br 151 (k 5 8 0x5baae061c8f08f2dd6138417209b6cd612dcef5a461cb798f3066cd51 0x5444 : ClosedState 279 (0x800a2400328000040000000000000000000000000, 0x516044000000000400000800000000000000000000)) (k 5 9 0x26cbbafe5bc54468c9b2de5cc2d24db660c7574126ddad2bb9de5b867ccf18202fade4d9772dd57 0x5323 : ClosedState 279 (0x80022400328000040000000000000000000000000, 0x5160c4000000000400000800000000000000000000)))) (k 5 8 0xb362c15eb09c706a96e1655ec6956933d8b5bc33c26d6155d2f 0x5323 : ClosedState 279 (0x22400328000040000000000000000000000000, 0x596044000000000000000800000000000000000000))))) (br 132 (br 164 (br 106 (br 95 (k 5 8 0x13f16b5fc2d252cb1afe5dc5acbeaae69862d6b3065f551 0x4222 : ClosedState 279 (0x100022401308000440800000000000000000000000, 0x414044000020000000000800000000000000000000)) (br 77 (k 5 10 0x6982ae40afa5ecb197318728e4fcababaca834a5f47916a5b8d288f34d7f0c5b4a58c316d296323d69 0x4335 : ClosedState 279 (0x100022401308000440000020000000000000000000, 0x414044000020000000800800000000000000000000)) (k 4 6 0x5784f84f9568f85f5611955acb181e4b72c48f 0x4323 : ClosedState 279 (0x100022401308000440000000000000000000000000, 0x414044000020000000800820000000000000000000)))) (br 112 (br 176 (k 5 8 0x16a13a23c690cf6d40dd1a45692a21455cb496aca847caea3237585 0x5444 : ClosedState 279 (0x100100022401308010040000000000000000000000000, 0x414044000020000400000800000000000000000000)) (k 5 10 0x34ab496b11e9795618abe95a31c11a5a834ae098d5a4b19560810da5a89531d9d 0x5222 : ClosedState 279 (0x100022401308010040000000000000000000000000, 0x100414044000020000400000800000000000000000000))) (k 5 9 0xab15a21407519e2ae4198e1692ccab2dcd9162177102598628a131c5fc5fcab02057b5fd6134cf3 0x4323 : ClosedState 279 (0x100022401308000040000000000000000000000000, 0x414044000020010400000800000000000000000000)))) (br 168 (br 151 (br 197 (br 70 (k 3 4 0x428d933c2acb7 0x5444 : ClosedState 279 (0x200000010000a2401308000040000000400000000000000000, 0x514044000020000000000800000000000000000000)) (br 239 (k 5 6 0x18e32a594d90b796536420cc773c52c36426cc75bd9b 0x4443 : ClosedState 279 (0x8000000000200000010000a2401308000040000000000000000000000000, 0x514044000020000000000800400000000000000000)) (k 4 7 0x3645b969047b5e61c2dc59969192b78da96558cc7 0x4443 : ClosedState 279 (0x200000010000a2401308000040000000000000000000000000, 0x800000000000000000514044000020000000000800400000000000000000)))) (k 5 12 0x2d2324598654b333a5f5fd018f5a46e9c24a8a90dd205952ca5f5e90811c22fa63d1f166315ad 0x5223 : ClosedState 279 (0x10000a2401308000040000000000000000000000000, 0x20000000514044000020000000000800000000000000000000))) (br 121 (br 159 (k 3 3 0x1aa1aac8967 0x5332 : ClosedState 279 (0x100802240130a000040000000000000000000000000, 0x5140c4000020000000000800000000000000000000)) (k 5 7 0xaf17ec786796155c35a5c59d16132e364c506cb4a2fcc7b16b7833a585690cf3656f17159d4b 0x5333 : ClosedState 279 (0x100002240130a000040000000000000000000000000, 0x51c0c4000020000000000800000000000000000000))) (br 106 (br 179 (k 4 5 0x12aa396e14a2bcbf0b719e384ad 0x4444 : ClosedState 279 (0x801000022401308000440000000000000000000000000, 0x5140c4000022000000000800000000000000000000)) (br 143 (k 1 1 0x13f 0x4666 : ClosedState 279 (0x1000022c01308000440000000000000000000000000, 0x8005140c4000022000000000800000000000000000000)) (br 71 (k 5 9 0x17d58430e9d93f28e63d9118f18d55c9fb822de51c384acb22102e085a4812f59d14b2de4fd8b 0x4443 : ClosedState 279 (0x1000022401308000440000000800000000000000000, 0x8005140c4800022000000000800000000000000000000)) (k 4 5 0x578cf16f17a55cbf04dade27d8b 0x4323 : ClosedState 279 (0x1000022401308000440000000000000000000000000, 0x8005140c4800022000000000800800000000000000000))))) (br 131 (k 5 6 0x2f619e6c8e116130e62c2e58f4ec3640a9585953842a45c88f33d47 0x5323 : ClosedState 279 (0x1000022401b08000040000000000000000000000000, 0x5140c4000022000400000800000000000000000000)) (k 5 6 0x5f4c72d2a389d97519e32a708ca97d18a2ce31cd92dd57 0x4333 : ClosedState 279 (0x1000022401308000040000000000000000000000000, 0x5140c4000822000400000800000000000000000000)))))) (br 172 (br 159 (k 4 7 0x156274b318a1635fc5f9aa5b919 0x4335 : ClosedState 279 (0x10008022401308000040000000000000000000000000, 0x1514044000020000000000800000000000000000000)) (k 5 9 0x25e304b35ec628f31aa0bf11e18ab797f3cc6a9a61a63146746296e35547 0x4233 : ClosedState 279 (0x10000022401308000040000000000000000000000000, 0x151c044000020000000000800000000000000000000))) (br 174 (br 157 (br 176 (k 4 5 0x23d5734c2ce6a8c55ec33ce1 0x4443 : ClosedState 279 (0x140002022401308000040000000000000000000000000, 0x11514044000020000000000800000000000000000000)) (br 171 (k 3 4 0x5a585062ad22fd67 0x4323 : ClosedState 279 (0x48002022401308000040000000000000000000000000, 0x111514044000020000000000800000000000000000000)) (k 5 10 0xd2adec8834cc697b23c5f9671821af0b71c2c5967644d55ac2dc678c88c8af66a8578cf38507 0x4323 : ClosedState 279 (0x40002022401308000040000000000000000000000000, 0x119514044000020000000000800000000000000000000)))) (br 159 (k 4 5 0xab384d50d555c3142ac568d5384f3 0x4233 : ClosedState 279 (0x40008022401308000040000000000000000000000000, 0x11516044000020000000000800000000000000000000)) (br 163 (k 5 7 0xc8981385071820b492a07923cb498a70ac21c218ec882b4b759cd5 0x4335 : ClosedState 279 (0x40080022401308000040000000000000000000000000, 0x1151e044000020000000000800000000000000000000)) (k 5 8 0xd29e63166aafe0d519eba8b38cf584bfaf60bf41c2ccf33642cc6a86a9650bf2febb9a633d57 0x4443 : ClosedState 279 (0x40000022401308000040000000000000000000000000, 0x1159e044000020000000000800000000000000000000))))) (br 163 (k 5 8 0xc099e23c2dc4784d88f2d4cc95765413e23cd30c088f5a46784bcc7ad2ca9c2d9832ab796e30519 0x4333 : ClosedState 279 (0x80022401308000040000000000000000000000000, 0x51514044000020000000000800000000000000000000)) (br 165 (k 5 9 0x302614ad0ab9a618115633c4795a70b66464314384b318f30213662c8f34c1265798b33d7b 0x5444 : ClosedState 279 (0x200022401308000040000000000000000000000000, 0x51594044000020000000000800000000000000000000)) (k 4 6 0xb70a933c5fb6a06b18a678bf2b557 0x4323 : ClosedState 279 (0x22401308000040000000000000000000000000, 0x51794044000020000000000800000000000000000000)))))))) (br 90 (br 164 (br 106 (br 174 (k 5 8 0x2fecc97d31610226c64b2a328204499a611e7789b6d45f4b48708c9654ad 0x4222 : ClosedState 279 (0x40100022400308000440040000000000000000000000, 0x414044001020000000000800000000000000000000)) (br 202 (k 5 8 0x8f88f1612c6d58358698af2845f889044b8265c50ac632577 0x4333 : ClosedState 279 (0x400000000100022400308000440040000000000000000000000, 0x40414044001020000000000800000000000000000000)) (br 181 (k 4 5 0x2d22b2ce9b52fa2b25f577 0x4323 : ClosedState 279 (0x2000100022400308000440040000000000000000000000, 0x400000040414044001020000000000800000000000000000000)) (k 5 8 0xb08aca964fcab8ce97d34ab4858cab97f6346957d18b17767409f34c579422b57d5a587 0x4223 : ClosedState 279 (0x100022400308000440040000000000000000000000, 0x400002040414044001020000000000800000000000000000000))))) (br 176 (br 119 (k 4 6 0xb195d41c32a5751f18a0e12fe6555d23cb7 0x5323 : ClosedState 279 (0x100100022400308800040040000000000000000000000, 0x414044001020000400000800000000000000000000)) (k 5 8 0x55cbb8ae88f97f2057b17b2321e6629ba15d1242c8ae8ae99eda8d9851d2f2eeb486291f2eeab95d654e1 0x4335 : ClosedState 279 (0x100100022400308000040040000000000000000000000, 0x414044001020800400000800000000000000000000))) (br 99 (k 5 10 0x1365b858c679de15b2ae58cb588f674e141c2ae5a4429c2978f3 0x4323 : ClosedState 279 (0x100022400308000048040000000000000000000000, 0x100414044001020000400000800000000000000000000)) (br 85 (k 5 7 0xb588f2961c2b485754b0bbb3a9f832e59aee2bd6b3cc5a45757d15d52d07 0x4223 : ClosedState 279 (0x100022400308000040042000000000000000000000, 0x100414044001020000408000800000000000000000000)) (k 4 7 0x3bc58a0e3cd692ae2ba604ad 0x4333 : ClosedState 279 (0x100022400308000040040000000000000000000000, 0x100414044001020000408002800000000000000000000)))))) (br 163 (br 174 (k 5 11 0x70afe47995464649692ce17f2c256aae2c2156c0a0e14259cd5 0x4323 : ClosedState 279 (0x40080022400308000040040000000000000000000000, 0x514044001020000000000800000000000000000000)) (br 172 (k 3 5 0x2c2978366cc9a5674d5 0x4443 : ClosedState 279 (0x10080022400308000040040000000000000000000000, 0x40514044001020000000000800000000000000000000)) (br 176 (br 202 (k 4 6 0x18ab49de19217317ad9ad270919 0x4222 : ClosedState 279 (0x400000100080022400308000040040000000000000000000000, 0x50514044001020000000000800000000000000000000)) (k 5 9 0x2f4558e131e6643bc70b3a4782bc4d96e6282d247b3a3322fa6b569315a3 0x4233 : ClosedState 279 (0x100080022400308000040040000000000000000000000, 0x400000050514044001020000000000800000000000000000000))) (k 4 6 0xd28d2ade5f497ad22ca5d557 0x4233 : ClosedState 279 (0x80022400308000040040000000000000000000000, 0x150514044001020000000000800000000000000000000))))) (br 157 (k 5 9 0x2caab8b78d2aae3542de5a4c09e60ab5dd0762c5a56757418a2f6b7862aceae8c6862b2a17e3155d55d61 0x5223 : ClosedState 279 (0x2022400308000040040000000000000000000000, 0x594044001020000000000800000000000000000000)) (br 165 (br 174 (br 121 (k 5 9 0x2b20cf10e23d8b2c25c9a63841666957f2ce0fe27c5faee2bcc5 0x4332 : ClosedState 279 (0x4020002240030a000040040000000000000000000000, 0x596044001020000000000800000000000000000000)) (k 5 7 0xc91c22c20d362d593543542acb08578cf6b4c088f38507 0x4334 : ClosedState 279 (0x40200022400308000040040000000000000000000000, 0x596044001022000000000800000000000000000000))) (br 195 (k 4 6 0x2ca18e10e69b6a33a5f4ba9812b561 0x4443 : ClosedState 279 (0x8000000200022400308000040040000000000000000000000, 0x40596044001020000000000800000000000000000000)) (k 5 7 0x6756f2feb49570cf0c59a66aab21062fc478c08872b4354478c56d561 0x4335 : ClosedState 279 (0x200022400308000040040000000000000000000000, 0x8000040596044001020000000000800000000000000000000)))) (br 174 (k 5 8 0x14269423c26c5d5a562db52ceac9aa1c21c22b2604b4b666957f0e159cf3 0x4335 : ClosedState 279 (0x40000022400308000040040000000000000000000000, 0x796044001020000000000800000000000000000000)) (k 5 7 0x16ed292f18b0b726c64afe16e324b18b30694bd1566ab1659d6b 0x4335 : ClosedState 279 (0x22400308000040040000000000000000000000, 0x40796044001020000000000800000000000000000000))))))) (br 174 (br 106 (br 179 (k 4 6 0x679b22bd512d22d2284e1 0x4334 : ClosedState 279 (0x840000022400308000440000000000000000000000000, 0x414044001020000000040800000000000000000000)) (k 5 6 0x1072ea1c2ab8b48b4a7e0caa48364aba7e50b8214b5fc5456f15931a1426c9694fd8b 0x4223 : ClosedState 279 (0x40000022400308000440000000000000000000000000, 0x800414044001020000000040800000000000000000000))) (br 121 (k 5 8 0x34a5b82e44696e33d513645bc4fcb096f2cc2c2b495e708cf96f2ae16155cb9056b4ab48b0957524d3 0x5444 : ClosedState 279 (0x4000002240030a000040000000000000000000000000, 0x414044001020000400040800000000000000000000)) (br 131 (k 5 6 0x18b2de5b82b4b954410a5c85856918b2766c96e778428b492a314e1 0x5444 : ClosedState 279 (0x40000022400b08000040000000000000000000000000, 0x414044001022000400040800000000000000000000)) (k 5 7 0x51cb38fe2de3bd6904648515a19b4ec8cade5b8b788f17f08f5bc11eb48cf584b738557 0x4323 : ClosedState 279 (0x40000022400308000040000000000000000000000000, 0x414044001822000400040800000000000000000000))))) (br 164 (br 70 (k 3 5 0x2dc429662fcab 0x3223 : ClosedState 279 (0x100022400308000040000000400000000000000000, 0x40414044001020000000040800000000000000000000)) (k 5 8 0x628851a75845943097f0ce9aa584be98b5a45912f1aa16e2fcd90914fcab815a559613846c8d55a473 0x4223 : ClosedState 279 (0x100022400308000040000000000000000000000000, 0x40414044001020000000040800400000000000000000))) (br 157 (k 5 8 0x36a1aa18f23d9118ae08648b08ab17e7c9696740d5365b562d51 0x4233 : ClosedState 279 (0x2022400308000040000000000000000000000000, 0x40514044001020000000040800000000000000000000)) (k 5 8 0x578c78b318ae38324b711ac5834cf31de18b16ed28ef35421c0c931ac89aac5aa25953f 0x4226 : ClosedState 279 (0x22400308000040000000000000000000000000, 0x40516044001020000000040800000000000000000000)))))))))) (br 138 (br 164 (br 106 (br 125 (br 91 (k 4 6 0x4d9772d605fb2abbaae136b193b 0x4334 : ClosedState 279 (0x100022040328000440080000000000000000000000, 0x404044400000000000000000000000000000000000)) (k 5 11 0xbb936177655570751562c655c5591a4ed6d2a25f855ca397726cc70bf3bc2ac588bf957284cf 0x4443 : ClosedState 279 (0x100022040328000440000000000000000000000000, 0x404044400000000000080000000000000000000000))) (br 132 (br 95 (k 5 10 0x5a8d28b52d24489d11a2ee55c810b5102b285ecb49571e5a10d303889d7357b0b095747c5fd8b5b559 0x4332 : ClosedState 279 (0x100022041308000440800000000000000000000000, 0x404044400020000000000000000000000000000000)) (br 77 (k 5 9 0x16928e1a53a262cb1afe2fe46aca2ae32646834cf35fd5904791f5643c83988d20595 0x4332 : ClosedState 279 (0x100022041308000440000020000000000000000000, 0x404044400020000000800000000000000000000000)) (k 5 8 0xb705591a1591c4b523c2d658cd316916a09f19e2d24790222cd3654ad 0x4323 : ClosedState 279 (0x100022041308000440000000000000000000000000, 0x404044400020000000800020000000000000000000)))) (br 90 (br 202 (br 187 (k 4 6 0x16d05093e3bc5b0ccb82b18c9 0x4443 : ClosedState 279 (0x400080000100022040308000440040000000000000000000000, 0x404044401020000000000000000000000000000000)) (k 5 7 0xa10ea224204449a62b27785fcab97e2ae5649b0ac8bf2443c9d2468b18f316d585ab 0x4222 : ClosedState 279 (0x400000000100022040308000440040000000000000000000000, 0x80000404044401020000000000000000000000000000000))) (br 172 (k 5 8 0xbf8c984d98d19ebfa7e1615b4c6af634a635570468cf3bd6b 0x5323 : ClosedState 279 (0x10100022040308000440040000000000000000000000, 0x400000000404044401020000000000000000000000000000000)) (k 5 9 0xb49362fd6d2c6c185b8af17ebb96b18b1695dc27ec9a761e62dc779612fec389f8ad5ad65 0x5222 : ClosedState 279 (0x100022040308000440040000000000000000000000, 0x400000010404044401020000000000000000000000000000000)))) (k 5 8 0x2ae13a32a508578c713e2acbb95a0ea14227ccf3bc7d 0x5333 : ClosedState 279 (0x100022040308000440000000000000000000000000, 0x404044401020000000040000000000000000000000))))) (br 124 (k 5 7 0x32a5aac27985b8b31692f6b085dc5b8caac2559372d4e9 0x4443 : ClosedState 279 (0x100022040318000040000000000000000000000000, 0x404044400000000400000000000000000000000000)) (k 5 8 0xb08c105688f166b28b5909564f32c455c798c5811a5baf618ea89f616e234b53a4c9 0x4222 : ClosedState 279 (0x100022040308000040000000000000000000000000, 0x404044400010000400000000000000000000000000)))) (br 168 (br 104 (k 5 7 0x7902cc57b2a3cac214725e3e45bc9797d5a5612dce1 0x5332 : ClosedState 279 (0x1000022040308000140000000000000000000000000, 0x504044400000000000000000000000000000000000)) (br 125 (br 106 (k 5 9 0x5d8b724426c6d18e0bd26cb6963316b089dad60c719e41aae36662d75 0x4323 : ClosedState 279 (0x1000022040328000440000000000000000000000000, 0x504044400000000100000000000000000000000000)) (k 4 6 0x2ae609612f41652b5570ca9720fe558c73a4c9 0x4444 : ClosedState 279 (0x1000022040328000040000000000000000000000000, 0x504044400000000500000000000000000000000000))) (br 132 (br 106 (br 94 (k 4 5 0x1f48d2040fa468b49565c826c8111a55cbf 0x4443 : ClosedState 279 (0x1000022041308000440400000000000000000000000, 0x504044400020000100000000000000000000000000)) (br 194 (k 4 6 0x9313627c478564ca936448ad 0x4443 : ClosedState 279 (0x4000001000022041308000440000000000000000000000000, 0x504044400020000100400000000000000000000000)) (br 214 (k 5 10 0x19d2ce2b5690ad17e6382ca5f5932ea5f88d1121562ceb49722b46d 0x4323 : ClosedState 279 (0x400000000001000022041308000440000000000000000000000000, 0x4000000504044400020000100400000000000000000000000)) (k 5 7 0x2bcb911abe862d2f2ea31c5d5576541361025c88d5f46d 0x4444 : ClosedState 279 (0x1000022041308000440000000000000000000000000, 0x400004000000504044400020000100400000000000000000000000))))) (br 116 (k 5 8 0x594bead22d25594a16f27e3d8674d6ad21cd316284a96552f0b3234e1 0x4323 : ClosedState 279 (0x1000022041308100040000000000000000000000000, 0x504044400020000500000000000000000000000000)) (br 121 (k 4 6 0xc95bd6916f28ebd8ca897b3a054a5ecaac2234e1 0x4333 : ClosedState 279 (0x100002204130a000040000000000000000000000000, 0x504044400020100500000000000000000000000000)) (k 5 7 0x25e0816742a56111a0c5a5ece985097881655612dce1 0x4323 : ClosedState 279 (0x1000022041308000040000000000000000000000000, 0x504044400022100500000000000000000000000000))))) (br 83 (k 5 8 0x2ca56aae648bd25e2dc62c5a59d0b4b2ab088d12f05a52f655612dce1 0x4334 : ClosedState 279 (0x1000022040308000040000800000000000000000000, 0x504044401020000100000000000000000000000000)) (br 62 (br 157 (k 3 4 0x6bccf15e0b23cc8f 0x4443 : ClosedState 279 (0x1002022040308000040000000004000000000000000, 0x504044401020000100000800000000000000000000)) (k 5 9 0xbe99558c0b718e2ad953842dc638ab166acb16199354708558b315e7cada0b71aa2ac59b1655d3f 0x4323 : ClosedState 279 (0x1000022040308000040000000004000000000000000, 0x506044401020000100000800000000000000000000))) (k 5 10 0x6ab1655c0d515a47cb0ad211ad8b1615a3bd6d4bc2ec578b495723d3b 0x4323 : ClosedState 279 (0x1000022040308000040000000000000000000000000, 0x504044401020000100000800004000000000000000))))))) (br 157 (br 171 (k 5 10 0x2fc614b73a42d4046b2259d096d43ed6d2fc5b47099e30a102614832dcd5 0x5222 : ClosedState 279 (0x8002022040308000040000000000000000000000000, 0x1504044400000000000000000000000000000000000)) (k 5 9 0xc2862cd52d40fb316c2a7e322b79d216d23c53808f14ed2b9ac58478a71f6c8ade0c11aad297b59d6b 0x5444 : ClosedState 279 (0x2022040308000040000000000000000000000000, 0x9504044400000000000000000000000000000000000))) (br 159 (br 90 (br 106 (br 65 (k 3 3 0x16e16e33cef 0x3223 : ClosedState 279 (0x8022040308000440040000020000000000000000, 0x1506044400000000000000000000000000000000000)) (k 5 9 0x3bd851a331a60c2da389635fc51c1c4ef615cd0b704d8ea698cf156c58ae39a634d28a38ef5b46d 0x5444 : ClosedState 279 (0x8022040308000440040000000000000000000000, 0x1506044400000000000000000020000000000000000))) (k 5 8 0x2ac3bc16523cef2dc6543845e881694b69e6b08b08b0846956c681c2388752ac5c88d614e9 0x4233 : ClosedState 279 (0x8022040308000040040000000000000000000000, 0x1506044400000000400000000000000000000000000))) (br 125 (k 4 7 0x2ac15769cbf26c19e489de6a8e9 0x3223 : ClosedState 279 (0x8022040328000040000000000000000000000000, 0x1506044400000000000040000000000000000000000)) (br 132 (k 5 7 0xd509791e166748d56342c2c68fe0b319e29ce105fc9b1925b8bf35557 0x5444 : ClosedState 279 (0x8022041308000040000000000000000000000000, 0x1506044400020000000040000000000000000000000)) (br 181 (br 83 (k 2 3 0x182c6957 0x4444 : ClosedState 279 (0x2000008022040308000040000800000000000000000000, 0x1506044401020000000040000000000000000000000)) (br 62 (k 5 7 0x31604f9aa3056d67c355570b08234ab6651f17733eb38508b31cd166664ab62d8d 0x4323 : ClosedState 279 (0x2000008022040308000040000000004000000000000000, 0x1506044401020000000040800000000000000000000)) (k 4 7 0x6b1aa1d23544bc234e91aa16e77b16c6957 0x4332 : ClosedState 279 (0x2000008022040308000040000000000000000000000000, 0x1506044401020000000040800004000000000000000)))) (k 1 1 0x12f 0x4323 : ClosedState 279 (0x8022040308000040000000000000000000000000, 0x2001506044401020000000040000000000000000000000)))))) (br 181 (k 0 0 0x0 0x5222 : ClosedState 279 (0x2000000022040308000040000000000000000000000000, 0x150e044400000000000000000000000000000000000)) (br 163 (br 132 (k 5 9 0x2c27096e0c5584ba9673cc6085b8bd1566a8bd84785a8b715627c4eaf66a8468734b0b325c595384e9 0x4323 : ClosedState 279 (0x80022041308000040000000000000000000000000, 0x200150e044400000000000000000000000000000000000)) (br 125 (k 4 8 0xb08e905e93620c2ea5fc9b17a5b8ab19f33cd5 0x4323 : ClosedState 279 (0x80022040328000040000000000000000000000000, 0x200150e044401000000000000000000000000000000000)) (k 5 8 0x6a85f561314234614558e2324e90b317a3546d4bf8c52c213ec29713a595 0x4335 : ClosedState 279 (0x80022040308000040000000000000000000000000, 0x200150e044401020000000000000000000000000000000)))) (br 132 (k 5 7 0xd55fc40823c6aafe1aa97ad22ea2c20bf62cd50bf9aa74b6abd85e8b096633d57 0x4323 : ClosedState 279 (0x22041308000040000000000000000000000000, 0x200158e044400000000000000000000000000000000000)) (k 4 6 0x2c218b5fc979aa55c1aa5f8c713e2ace9 0x4335 : ClosedState 279 (0x22040308000040000000000000000000000000, 0x200158e044401000000000000000000000000000000000))))))))) (br 122 (br 106 (br 148 (br 160 (k 4 5 0xb19490b3ac6bd8b699d5a575 0x5444 : ClosedState 279 (0x1003200030c000440000000000000000000000000, 0x404044440000000000000000000000000000000000)) (br 181 (k 5 7 0x4789515a3bd65077aca023d9f55c8b5b53f08f2ae1f549 0x4444 : ClosedState 279 (0x200000003200030c000440000000000000000000000000, 0x414044440000000000000000000000000000000000)) (k 5 6 0x51c34d4b044936ac833c57a964fd651571692ce2bc59cbd51d6d 0x4443 : ClosedState 279 (0x3200030c000440000000000000000000000000, 0x2000414044440000000000000000000000000000000000)))) (br 160 (br 181 (k 5 9 0xbb5ec27c13b574b1ade59c8f34c1624584987b2bc699de0bdaba4a8469de1568f85bd6923cb7 0x5323 : ClosedState 279 (0x200001002200030c000440000000000000000000000000, 0x404054440000000000000000000000000000000000)) (br 186 (br 180 (k 5 10 0x614b6858c8f2eee0804f912479a62dcbd0b72ac67b3a08f2dd67 0x4444 : ClosedState 279 (0x4100001002200030c000440000000000000000000000000, 0x2000404054440000000000000000000000000000000000)) (br 108 (k 3 5 0x67826c8315659cb7 0x4233 : ClosedState 279 (0x4000001002200030c001440000000000000000000000000, 0x3000404054440000000000000000000000000000000000)) (k 5 10 0x15669867859c4d9761122e41725e99534e33d0923d5d07d14259c3bd971372ce1b48f58d7b 0x5222 : ClosedState 279 (0x4000001002200030c000440000000000000000000000000, 0x3000404054440000001000000000000000000000000000)))) (k 4 6 0x2debd82c64896e2c6bdaca08f5ed6d 0x4223 : ClosedState 279 (0x1002200030c000440000000000000000000000000, 0x42000404054440000000000000000000000000000000000)))) (br 197 (k 4 5 0xbf8468832dc0cf1652ac8f5fcd3 0x4323 : ClosedState 279 (0x2000000000002200030c000440000000000000000000000000, 0x414054440000000000000000000000000000000000)) (k 5 9 0x16b2ea08d5ad6d0b4af65fcabafa17d2dc698af09f2ac678c682c66793b594beaf608d33d5723daf 0x4323 : ClosedState 279 (0x2200030c000440000000000000000000000000, 0x20000000414054440000000000000000000000000000000000))))) (br 94 (k 5 9 0x1622b233d0914e5acc10a3aea05daae9d823468b3a0b396d1a4d35d54741d2916d1de2dd41 0x4332 : ClosedState 279 (0x2200030c000040400000000000000000000000, 0x404044440000000400000000000000000000000000)) (br 100 (br 151 (k 4 4 0x15916f59531077aea2dd41 0x5332 : ClosedState 279 (0xa200030c000050000000000000000000000000, 0x404044440000000400400000000000000000000000)) (k 5 10 0x25229c2923c40e6ba96d4a49f34c5242b4ba9654a4b716530557034cab1475bd310a3aea14e5256d4a507 0x5323 : ClosedState 279 (0x2200030c000050000000000000000000000000, 0x4040c4440000000400400000000000000000000000))) (br 160 (k 4 5 0x15967cb18b196d21458cb7 0x4444 : ClosedState 279 (0x1002200030c000040000000000000000000000000, 0x404044440000000410400000000000000000000000)) (br 148 (k 5 7 0x5a5472c652416ab68d302050934cad04a8ad594418b12dd57 0x4334 : ClosedState 279 (0x3200030c000040000000000000000000000000, 0x414044440000000410400000000000000000000000)) (k 4 6 0x4bc8388506098a0b72d4aea6208717d23d57464b1 0x5333 : ClosedState 279 (0x2200030c000040000000000000000000000000, 0x414054440000000410400000000000000000000000))))))) (br 114 (br 174 (br 106 (br 160 (k 5 6 0x508b90930d65f85b8ab19e2d8579771772de7d88f5a430a564491724a575 0x5222 : ClosedState 279 (0x40010022000308040440000000000000000000000000, 0x404044440004000000000000000000000000000000)) (k 5 10 0x2dcb581362dd8b5fd692ea04db4a5b8cf55c13b2dc558cf694578558cf3c45fd695ec4ec4ecef1573848b 0x4443 : ClosedState 279 (0x40000022000308040440000000000000000000000000, 0x414044440004000000000000000000000000000000))) (br 131 (k 4 4 0x2fe55cb78478564ab6b4e1 0x5123 : ClosedState 279 (0x40000022000b08040040000000000000000000000000, 0x404044440004000400000000000000000000000000)) (k 5 10 0xa4a520ac977464bd09484397633ce12b41c22f5191a11065d4a39312924ed292dd57 0x5323 : ClosedState 279 (0x40000022000308040040000000000000000000000000, 0x404044440804000400000000000000000000000000)))) (br 178 (br 160 (br 151 (k 5 6 0x2ccab11e0b35ccc296d2f42dc2d25baee0e95cd630832bcd5 0x5332 : ClosedState 279 (0x4000100a2000308040040000000000000000000000000, 0x40404044440004000000000000000000000000000000)) (br 116 (k 5 8 0xbe96f0bb1662fcbd0bf3545f458d292de5b8bb8558b74ec31ac8ac6b582deb487f2dd93 0x5332 : ClosedState 279 (0x400010022000308140040000000000000000000000000, 0x404040c4440004000000000000000000000000000000)) (k 5 7 0x5c8cbad2b1b9a56416e5c859d3b2c65b4bf0bf3bd6b 0x3223 : ClosedState 279 (0x400010022000308040040000000000000000000000000, 0x404040c4440004100000000000000000000000000000)))) (k 3 5 0xd2a7e17b58d495ad29 0x5223 : ClosedState 279 (0x400000022000308040040000000000000000000000000, 0x40414044440004000000000000000000000000000000))) (br 160 (br 151 (k 5 10 0x3e45e95e58c8f10a5d56f2fa0b196e5c858ccf284d5 0x5223 : ClosedState 279 (0x100a2000308040040000000000000000000000000, 0x440404044440004000000000000000000000000000000)) (k 5 8 0x172d2b3e634a88c6ac60558cf28458a921592c6bd85b98f5a4b90b93e575 0x5323 : ClosedState 279 (0x10022000308040040000000000000000000000000, 0x4404040c4440004000000000000000000000000000000))) (k 5 9 0x17a3e59f31aac94901e260ab25e8e11f2ab85452f15a988d5 0x4335 : ClosedState 279 (0x22000308040040000000000000000000000000, 0x440414044440004000000000000000000000000000000))))) (br 110 (br 174 (br 131 (k 3 5 0x284b0b2a70965 0x4323 : ClosedState 279 (0x40000022000b08004040000000000000000000000000, 0x404044440004040000000000000000000000000000)) (br 121 (br 160 (k 5 9 0xb55d42342e69fb2a558b697b5849b8678b590a674baab233e54413a2acb59615bd7b3242ccd9 0x5323 : ClosedState 279 (0x4001002200030a004040000000000000000000000000, 0x404044440804040000000000000000000000000000)) (k 4 6 0xe1162628c90a4962ba965 0x4335 : ClosedState 279 (0x4000002200030a004040000000000000000000000000, 0x414044440804040000000000000000000000000000))) (k 4 6 0x232b8992262654679c2594464c1 0x4334 : ClosedState 279 (0x40000022000308004040000000000000000000000000, 0x404044440806040000000000000000000000000000)))) (br 152 (k 4 6 0x192748c116f18e1715bc5699e978f3 0x4323 : ClosedState 279 (0x122000308004040000000000000000000000000, 0x40404044440004040000000000000000000000000000)) (k 5 10 0x2142ac5b4a899e2c61632a58d0ab54426ea899274854427ebbb325bc5446c91a1614fd952ac565373cd41 0x4233 : ClosedState 279 (0x22000308004040000000000000000000000000, 0x40404144440004040000000000000000000000000000)))) (br 148 (br 90 (br 182 (br 179 (k 4 5 0x2fe5a433c57a764fc5d541 0x5323 : ClosedState 279 (0x4800000032000308000040040000000000000000000000, 0x404044440004044000000000000000000000000000)) (br 143 (k 5 7 0x34a13e2fd772d616e5ad631612ea5ad410cc9632fc558b19a62dd3f 0x4335 : ClosedState 279 (0x4000000032800308000040040000000000000000000000, 0x800404044440004044000000000000000000000000000)) (br 197 (k 5 7 0x2d608f2fc694b49a62c65ba7e0d2ade5acc391e41d3b 0x4333 : ClosedState 279 (0x20004000000032000308000040040000000000000000000000, 0x800404044c40004044000000000000000000000000000)) (k 5 6 0x7b0cf2ae2d9630bfa922fe5acaba7e0caaaea4963285c1 0x4323 : ClosedState 279 (0x4000000032000308000040040000000000000000000000, 0x20000800404044c40004044000000000000000000000000000))))) (br 112 (k 3 5 0x2d2478fa0fa508ad 0x4323 : ClosedState 279 (0x32000308010040040000000000000000000000, 0x4000404044440004044000000000000000000000000000)) (br 105 (k 5 8 0x8f14223eb085ecbf142b38bb93b09b0499121e4bf6d41d44688f142e6b160ab23c4988913e22cad 0x5223 : ClosedState 279 (0x32000308000240040000000000000000000000, 0x4000404044440004054000000000000000000000000000)) (br 189 (k 5 11 0x8958c27658db52e45fc23c23e5fc79112da8478fad29371071655fd6326c28ebf96915a2fcb7 0x5223 : ClosedState 279 (0x200000000032000308000040040000000000000000000000, 0x4000404044440004054200000000000000000000000000)) (k 5 9 0xa3afe5a41447d08f8fa14927e3e98b2fe6d5632249b 0x4334 : ClosedState 279 (0x32000308000040040000000000000000000000, 0x204000404044440004054200000000000000000000000000)))))) (br 69 (br 171 (k 5 6 0x5645acba98734c142478cf384284b58c98e6ad69f8c397f16ea385a58d4ed6d 0x4323 : ClosedState 279 (0x8000032000308000040000000200000000000000000, 0x404044440004044000040000000000000000000000)) (br 54 (br 198 (k 4 6 0x16f2fe0d217f27c89694b3937 0x3223 : ClosedState 279 (0x40000000000032000308000040000000200040000000000000, 0x8404044440004044000040000000000000000000000)) (br 180 (k 4 6 0xef2fe0c995e778d33246745fc9f94b62da5 0x4323 : ClosedState 279 (0x1000000032000308000040000000200040000000000000, 0x40000008404044440004044000040000000000000000000000)) (k 5 6 0x59d8b30e15a7084dd592767782e4bfa7e51c2bc5acbf3256d 0x4444 : ClosedState 279 (0x32000308000040000000200040000000000000, 0x40001008404044440004044000040000000000000000000000)))) (br 45 (k 5 7 0x5056f2ce698b719e18b30e69862cb933c316b797f2dd69 0x4223 : ClosedState 279 (0x32000308000040000000200000200000000000, 0x8404044440004044000040000000040000000000000)) (k 5 7 0x13b5bc584bfa7e51c13b62cb396e15e2fc5bada64937 0x5323 : ClosedState 279 (0x32000308000040000000200000000000000000, 0x8404044440004044000040000000040200000000000))))) (br 62 (br 119 (br 99 (k 4 6 0x1372ee050b3aa3adaba815e284935256b 0x3223 : ClosedState 279 (0x32000308800048000000004000000000000000, 0x404044440004044000040000200000000000000000)) (k 5 8 0x418570f624c51ca594126eb485fc791923684d86489214710733a9daf62d96e05b24ccf 0x4333 : ClosedState 279 (0x32000308800040000000004000000000000000, 0x404044440004044008040000200000000000000000))) (br 112 (k 4 8 0xb71623c8ab23c9b142093284cf 0x5332 : ClosedState 279 (0x32000308010040000000004000000000000000, 0x404044440004844000040000200000000000000000)) (br 91 (br 189 (k 4 6 0x9b0b18b626d4116905fc5b26d9d51c5053b 0x3223 : ClosedState 279 (0x200000000032000308000040080000004000000000000000, 0x404044440004854000040000200000000000000000)) (k 5 6 0x18e6496905b2e4634ab96926c62c2d95708d2d22245a47926da5 0x4335 : ClosedState 279 (0x32000308000040080000004000000000000000, 0x200000404044440004854000040000200000000000000000))) (k 5 8 0xcf16c5081414dc8d19d5a4bb18e4d83242d97209f2ec284c726d6d 0x3223 : ClosedState 279 (0x32000308000040000000004000000000000000, 0x4040444400048540000c0000200000000000000000))))) (br 132 (br 77 (br 143 (k 3 7 0x32ab097b29655cbf93f 0x5222 : ClosedState 279 (0x32801308000040000020000000000000000000, 0x404044440004044000040000204000000000000000)) (k 5 8 0xbd93e17f2243c97e15e2de9d97f2962d29fb160f23040f69b91227413b296c5af6328ad1475b48f 0x5444 : ClosedState 279 (0x32001308000040000020000000000000000000, 0x404044c40004044000040000204000000000000000))) (br 95 (k 5 8 0xbf96b19555ca08a097f2ae52c9baf62d255c9f8baa825b862c9f0da55cd3 0x4223 : ClosedState 279 (0x32001308000040800000000000000000000000, 0x404044440004044000040020204000000000000000)) (br 86 (k 4 7 0x6482bc8311e4dce12ea2c219e3244f9375a4d3 0x4226 : ClosedState 279 (0x32001308000040004000000000000000000000, 0x404044440004044000840020204000000000000000)) (k 5 7 0x1470c596333d7b2ae0bd8c5ad247956698255412763165fcb3ad255cb7 0x4323 : ClosedState 279 (0x32001308000040000000000000000000000000, 0x404044440004044000844020204000000000000000))))) (br 48 (k 5 10 0x39a3525d4b092a1675ecc38b4820c579752fd7b1c23bd7767464c5acc9b8a2eace8b09756556d 0x4334 : ClosedState 279 (0x32000308000040000000000001000000000000, 0x404044441004044000040000204000000000000000)) (k 5 10 0x11e59c508ca23e59c9516705789f18e4a8b11361a650aeece84788f93659c59cb91692856d 0x4444 : ClosedState 279 (0x32000308000040000000000000000000000000, 0x404044441004044000040000204001000000000000))))))) (br 160 (br 181 (br 179 (k 5 9 0x6785797528416a5b9511a65b4bf04ec478af2dd7b2a233e6982fcc95b4b9 0x5444 : ClosedState 279 (0x2800010022000308000040000000000000000000000000, 0x404054440004044000000000000000000000000000)) (br 143 (k 5 7 0x67c2bccfada3062bcbd8bd8ef156cfab21a72b2c296d05c97a69cb70b73bd77 0x4323 : ClosedState 279 (0x2000010022800308000040000000000000000000000000, 0x800404054440004044000000000000000000000000000)) (br 183 (br 125 (k 4 7 0x1de2dc1922e5a5734bab2227623d85 0x4222 : ClosedState 279 (0xa000010022000328000040000000000000000000000000, 0x800404054c40004044000000000000000000000000000)) (k 5 6 0xb199f19f56cc28ad89db0a58ca105b8be3bc322b18cfa7647857963285af 0x4323 : ClosedState 279 (0xa000010022000308000040000000000000000000000000, 0x800404054c40024044000000000000000000000000000))) (br 187 (k 5 10 0x2fc24c3d9de0509a734c5b97b2fc1c24984a8a11ecef6745ec708ef6bc16e5f82dc933bcfb 0x5323 : ClosedState 279 (0x82000010022000308000040000000000000000000000000, 0x8800404054c40004044000000000000000000000000000)) (k 5 7 0x5a5831a71a73ece0b1a9d8c68d958c19e2fcef08f5b59f 0x4444 : ClosedState 279 (0x2000010022000308000040000000000000000000000000, 0x88800404054c40004044000000000000000000000000000)))))) (br 176 (br 71 (br 182 (k 4 8 0x2d20ca8b926da730e8f84d8b951c5a53f 0x4444 : ClosedState 279 (0x4100010022000308000040000000800000000000000000, 0x2000404054440004044000000000000000000000000000)) (k 5 7 0x59c5a4c19672245a4b916f30e5245cac618e5a459cd316f2d231ce10579632dc47c9b5ed09 0x4223 : ClosedState 279 (0x100010022000308000040000000800000000000000000, 0x6000404054440004044000000000000000000000000000))) (br 159 (k 4 6 0x16eb386ccb1b1a368d904d8fa47cb5 0x5323 : ClosedState 279 (0x100018022000308000040000000000000000000000000, 0x2000404054440004044000000000800000000000000000)) (br 93 (k 4 5 0x17e698b717723e69c1f47d9692dc9b 0x4332 : ClosedState 279 (0x100010022000308000040200000000000000000000000, 0x200040c054440004044000000000800000000000000000)) (br 236 (k 5 6 0x5f85786c9692fcb70b497b2dc26cef3ec1b359cb71a75ec1de6c8b55dd1f 0x5222 : ClosedState 279 (0x100000000000000100010022000308000040000000000000000000000000, 0x200040c054440004044000200000800000000000000000)) (k 5 11 0x638bf1772ce47c17e33c57ace13a7d826c4f895156bba3ed2815eb7a3eb696e38417b3ec9b13e47cef 0x5444 : ClosedState 279 (0x100010022000308000040000000000000000000000000, 0x10000000000000200040c054440004044000200000800000000000000000)))))) (br 186 (br 71 (br 132 (k 4 5 0x559a616e33c58c4d8dabd8b78b12ce58cc7 0x4323 : ClosedState 279 (0x40000010022001308000040000000800000000000000000, 0x2100404054440004044000000000000000000000000000)) (k 5 8 0x2c461ca3833c892c6d3adaa48b90c72c628ebd8c296d67d59 0x4444 : ClosedState 279 (0x40000010022000308000040000000800000000000000000, 0x2100404054441004044000000000000000000000000000))) (k 5 8 0x19d0b7aeec285b9772c66c84d8b3afabd8698b70b796e4d97608fa92564509992d42dc679513653f 0x4443 : ClosedState 279 (0x40000010022000308000040000000000000000000000000, 0x2100404054440004044000000000800000000000000000))) (br 206 (k 5 8 0x11e47c5a4af27e0af13e4dc790cfad25ecb691e4fca11692a2136177136a496ad38ad9734dcbf 0x5323 : ClosedState 279 (0x4000000000010022000308000040000000000000000000000000, 0x42100404054440004044000000000000000000000000000)) (br 71 (k 5 7 0x5ec698f25b430aac96d2842925a8b69691b49b05796a15e1695bd3b16d26c6d0d34dcb9 0x5444 : ClosedState 279 (0x10022000308000040000000800000000000000000, 0x4000042100404054440004044000000000000000000000000000)) (k 5 8 0x14935e508678b917eb391f05face2844d8b49a60a1614b38af545d905a97e33d3f 0x4323 : ClosedState 279 (0x10022000308000040000000000000000000000000, 0x4000042100404054440004044000000000800000000000000000))))))) (br 95 (br 190 (k 4 6 0xad6d43189d13730423479 0x5444 : ClosedState 279 (0x400000000022000308000040800000000000000000000000, 0x414054440004044000000000000000000000000000)) (k 5 10 0x595e10c5aca6849b8da364ab91a1361362ac9b97f365a50ca856895685bb34a4dd69 0x4335 : ClosedState 279 (0x22000308000040800000000000000000000000, 0x400000414054440004044000000000000000000000000000))) (br 77 (br 71 (k 5 9 0x27e67cbf8891821562b45d8a39692dc5b0ab15a2fab48af1b4ab8c7 0x5323 : ClosedState 279 (0x22000308000040000020800000000000000000, 0x414054440004044000800000000000000000000000)) (k 5 9 0x6c8c71f4c59570bf8f22ed3717f17f07951d9d3164dcaf05b8ab2ae3c8bb0b72ae31a3e1692dd3f 0x4443 : ClosedState 279 (0x22000308000040000020000000000000000000, 0x414054440004044000800000800000000000000000))) (br 86 (br 202 (k 4 7 0xbe9c214730e55cb191e47cd3 0x4335 : ClosedState 279 (0x400000000000022000308000040004000000000000000000000, 0x414054440004044000800020000000000000000000)) (k 5 9 0x8b20c3c85fcb490218b33e478d22c4d308f3857d0e11a55a42ae5a4d31e5a1 0x4334 : ClosedState 279 (0x22000308000040004000000000000000000000, 0x400000000414054440004044000800020000000000000000000))) (k 3 5 0x234aba3e5a4b7 0x4226 : ClosedState 279 (0x22000308000040000000000000000000000000, 0x414054440004044000804020000000000000000000))))))))))))))
  have closedCube5 : ClosedState 279 (0x22008300200000000800000000000000000000, 0x40000008880080080000000000000000000000) :=
    (br 112 (br 156 (br 176 (k 3 6 0x1a559cb69da4d456515 0x5332 : ClosedState 279 (0x100001022008300210000000800000000000000000000, 0x40000008880080080000000000000000000000)) (k 5 8 0x17f0b6b4ea59570ed22ab385a85b54b2b28a95d1572ba9a972062a7e52d832ae56529 0x5223 : ClosedState 279 (0x1022008300210000000800000000000000000000, 0x100000040000008880080080000000000000000000000))) (br 136 (br 138 (k 5 7 0xa12f2ac82facb9862f4336bc95d5654b061af208d69cc391e59c2f2619675854d 0x3223 : ClosedState 279 (0x22058300210000000800000000000000000000, 0x1040000008880080080000000000000000000000)) (br 118 (k 4 7 0x334b394b09d99a52ca8866a92ae8302ae95130d4d 0x4323 : ClosedState 279 (0x22018300610000000800000000000000000000, 0x1040040008880080080000000000000000000000)) (k 5 7 0x12ab084a8a54a45840f64a8439160bb2045644489927457574dd 0x4334 : ClosedState 279 (0x22018300210000000800000000000000000000, 0x1040040008c80080080000000000000000000000)))) (br 166 (br 101 (br 148 (k 3 4 0x9f957574314cd 0x4332 : ClosedState 279 (0x400032008300210020000800000000000000000000, 0x1040010008880080080000000000000000000000)) (br 134 (br 43 (k 5 7 0x11a2d2544791632c56705e47914ab3a962a26dc3122c56731557 0x4323 : ClosedState 279 (0x40002200c300210020000800000000080000000000, 0x1050010008880080080000000000000000000000)) (k 4 5 0x1670a89323d8c1963051932ab8d395752c6f 0x4233 : ClosedState 279 (0x40002200c300210020000800000000000000000000, 0x1050010008880080080000000000080000000000))) (k 5 8 0xa91e457069cc38ae1bd1519a47858d3505fcb3b4e61c8f45561 0x4233 : ClosedState 279 (0x400022008300210020000800000000000000000000, 0x1050014008880080080000000000000000000000)))) (br 81 (br 148 (k 4 5 0x15727e61c315690628a14fccd 0x4444 : ClosedState 279 (0x400032008300210000000a00000000000000000000, 0x10400100088800a0080000000000000000000000)) (br 134 (k 4 5 0x574bb1872ce6182655d179312a88348c35a4c5 0x5333 : ClosedState 279 (0x40002200c300210000000a00000000000000000000, 0x10500100088800a0080000000000000000000000)) (k 5 7 0xa898626a5d81e4b392a30652cc51873348f0bf9872ce618cd0574b4ace52d1531561 0x4334 : ClosedState 279 (0x400022008300210000000a00000000000000000000, 0x10500140088800a0080000000000000000000000)))) (k 4 6 0xcd2d21512ba618a59b2868548d917633561 0x4335 : ClosedState 279 (0x400022008300210000000800000000000000000000, 0x10400100088800a0080200000000000000000000)))) (br 171 (k 5 9 0x86830d914d419128c5894b4d452d1525215114b1bc9914b1954d457434cb 0x4335 : ClosedState 279 (0x8000022008300210000000800000000000000000000, 0x401040010008880080080000000000000000000000)) (k 4 5 0x56462a1a15128c58a6a16252d15 0x4323 : ClosedState 279 (0x22008300210000000800000000000000000000, 0x8401040010008880080080000000000000000000000)))))) (br 94 (br 101 (br 55 (br 134 (k 5 7 0xb158c9fa9a2965645444a54b16d4fda713f61d750baa962c557 0x4223 : ClosedState 279 (0x2200c300200020400800000080000000000000, 0x40000008890080080000000000000000000000)) (k 5 6 0x24218a28c589e22c627a55d6d0d3ac628c28d754d529 0x4333 : ClosedState 279 (0x22008300200020400800000080000000000000, 0x40004008890080080000000000000000000000))) (br 97 (br 79 (k 3 3 0xda19c2747f 0x4333 : ClosedState 279 (0x22008300200022400880000000000000000000, 0x40000008890080080000000080000000000000)) (br 199 (k 5 6 0xa593a2965d4a08b4899152a6a1a282544146ab9754d4604b1967534f1 0x4334 : ClosedState 279 (0x80000000000022008300200022400800000000000000000000, 0x40000008890080080080000080000000000000)) (k 5 10 0xc113a1fc7b05b4a888614c7f058cba89d33490ada0baa88f619da7 0x5444 : ClosedState 279 (0x22008300200022400800000000000000000000, 0x80000000000040000008890080080080000080000000000000)))) (br 98 (k 0 0 0x0 0x5222 : ClosedState 279 (0x22008300200024400800000000000000000000, 0x40000008890082080000000080000000000000)) (br 79 (k 5 9 0x15126a7890d1752964e42968694f2b4b9b2e2b21734949a9754a4788baa1a17513a5f94b5bd57 0x3223 : ClosedState 279 (0x22008300200020400880000000000000000000, 0x40000008890086080000000080000000000000)) (br 199 (k 4 6 0x24a548cba5226a5885056d33453521 0x3223 : ClosedState 279 (0x80000000000022008300200020400800000000000000000000, 0x40000008890086080080000080000000000000)) (k 5 9 0xab9510b14d407c9955d5215442ce9e84a55d2e64c4cd242b689e810a94a9a5d4b14d5a7 0x4323 : ClosedState 279 (0x22008300200020400800000000000000000000, 0x80000000000040000008890086080080000080000000000000))))))) (br 102 (br 182 (br 136 (k 4 6 0x59c988a1152282564c095d2e42ba9e82855753529 0x4444 : ClosedState 279 (0x4000000022018300200040400800000000000000000000, 0x400000088900a0080000000000000000000000)) (k 5 7 0x252788a903da522a4c153433a9496f31613a5d4c312957525 0x5444 : ClosedState 279 (0x4000000022008300200040400800000000000000000000, 0x400100088900a0080000000000000000000000))) (k 5 9 0x13e9f94b4945a5111312b2136a683d8c32ca27c5d54b046942a69414957b 0x4335 : ClosedState 279 (0x22008300200040400800000000000000000000, 0x40000000400000088900a0080000000000000000000000))) (br 110 (br 134 (k 4 5 0x6c84c8a94c42a22ca5489928d4d 0x4335 : ClosedState 279 (0x2200c300204000400800000000000000000000, 0x400000088900e0080000000000000000000000)) (k 5 8 0x54511051a6a18a0bb28d591b2a6828d672ae07b11a518dc90eb69594e4f1 0x4444 : ClosedState 279 (0x22008300204000400800000000000000000000, 0x400040088900e0080000000000000000000000))) (br 104 (br 98 (k 4 5 0x125272398146a5a4a55c6f 0x5333 : ClosedState 279 (0x22008300200104400800000000000000000000, 0x400000088940e0080000000000000000000000)) (br 168 (k 5 7 0x2ce5650d16522a9c85184e8b959c5a4a083d8872824d88d43525 0x3223 : ClosedState 279 (0x1000022008300200100400800000000000000000000, 0x400000088940e4080000000000000000000000)) (k 5 7 0x4944946f125272468518871392aebc90d04e53d24ab390d2356d 0x5333 : ClosedState 279 (0x22008300200100400800000000000000000000, 0x10000400000088940e4080000000000000000000000)))) (br 171 (k 5 10 0x565973021255bc2ea4d46288d594a68a8ab28692a10d27cbf 0x4444 : ClosedState 279 (0x8000022008300200000400800000000000000000000, 0x400000088941e0080000000000000000000000)) (br 61 (k 4 5 0x1251355bc2b292a1a48449426a92a1a3c495 0x4333 : ClosedState 279 (0x22008300200000400800002000000000000000, 0x80000400000088941e0080000000000000000000000)) (br 51 (k 4 7 0x49414a1bd3d05f98692b4ea884347892a2fd35 0x4223 : ClosedState 279 (0x22008300200000400800000008000000000000, 0x80000400000088941e0080000002000000000000000)) (k 5 6 0x4a93230417225412aa6a1ad39262f629618a4f4a569c6f 0x4226 : ClosedState 279 (0x22008300200000400800000000000000000000, 0x80000400000088941e0080000002008000000000000))))))))) (br 124 (br 101 (k 5 8 0x2d5754d49e961062a9e55c3147a93213527a3a8995bc0994d4c516a3356123c4f529 0x5323 : ClosedState 279 (0x22008310200020000800000000000000000000, 0x40000008890080480000000000000000000000)) (br 108 (k 3 4 0x4456f13519a4f561 0x4323 : ClosedState 279 (0x22008310201000000800000000000000000000, 0x400000088900a0480000000000000000000000)) (k 5 7 0x2d49b44431557054462aaebe87691518ab0a7227a314ab845462cb3a7a4c56d444cd 0x4323 : ClosedState 279 (0x22008310200000000800000000000000000000, 0x400000088910a0480000000000000000000000)))) (br 118 (br 110 (br 156 (k 4 5 0x31410ed39830d390e2ae59d4d5b4f1 0x4332 : ClosedState 279 (0x1022008300604000000800000000000000000000, 0x40000018890080480000000000000000000000)) (br 136 (k 3 6 0x5b413230c5d93a30551 0x4233 : ClosedState 279 (0x22018300604000000800000000000000000000, 0x1040000018890080480000000000000000000000)) (br 166 (k 5 7 0x1ecbb14930c0f2628c4976292619461353c42ca549753021812a589434c1 0x5444 : ClosedState 279 (0x400022008300604000000800000000000000000000, 0x1040010018890080480000000000000000000000)) (k 4 6 0x3c45b50d28d351212921469a93d584c1 0x4323 : ClosedState 279 (0x22008300604000000800000000000000000000, 0x401040010018890080480000000000000000000000))))) (br 104 (br 156 (br 67 (k 4 7 0x594b3811ac1a7e55cb3ada2ce69d51 0x4334 : ClosedState 279 (0x1022008300600100000800080000000000000000, 0x40000018894080480000000000000000000000)) (br 55 (k 4 7 0x2c20a5a7eb089faba545a712927665557 0x4334 : ClosedState 279 (0x1022008300600100000800000080000000000000, 0x40000018894080480000080000000000000000)) (k 5 9 0x1951574ec94852cb396114b2ceb695169c5b4b09792ca47cb3b1e3d8b38b393b55c57 0x5222 : ClosedState 279 (0x1022008300600100000800000000000000000000, 0x40000018894080480000080080000000000000)))) (br 136 (k 4 6 0x2e4a499a5756d1652da14162cb3b1a604a9 0x4444 : ClosedState 279 (0x22018300600100000800000000000000000000, 0x1040000018894080480000000000000000000000)) (br 146 (br 168 (k 5 8 0xa909b2965c821a62da72ae16d32a78ace5490e2ca10eb38518b952c99 0x5444 : ClosedState 279 (0x1000026008300600100000800000000000000000000, 0x1040010018894080480000000000000000000000)) (k 5 9 0xb096531209918621cc4ac25954b18b0c196562cb398952d3d1670b3ac652d7b1675b430c59d6d33541 0x4323 : ClosedState 279 (0x26008300600100000800000000000000000000, 0x1001040010018894080480000000000000000000000))) (k 4 6 0x16528d5129212110eb28c3584c1 0x4444 : ClosedState 279 (0x22008300600100000800000000000000000000, 0x1044010018894080480000000000000000000000))))) (br 146 (k 5 7 0xb9ae2b6823c872a45c8534b08c5a82bd8c50618c5584ab94d5b529 0x4334 : ClosedState 279 (0x26008300600000000800000000000000000000, 0x40000018894180480000000000000000000000)) (k 5 8 0x2c29e827c9b15294982046a520ea5349495727c594a95b511 0x5444 : ClosedState 279 (0x22008300600000000800000000000000000000, 0x44000018894180480000000000000000000000))))) (br 97 (br 101 (br 148 (k 5 6 0x43417569cabada6685754d17555cb78ba9570bf99769d6352cc5 0x4334 : ClosedState 279 (0x32008300200022000800000000000000000000, 0x40000018c90080480000000000000000000000)) (br 166 (br 176 (k 4 5 0xc7ace16754423c3c98ad3987 0x4222 : ClosedState 279 (0x100400022008300200022000800000000000000000000, 0x50000018c90080480000000000000000000000)) (br 134 (k 4 8 0x69c2a236460b4e63c54ace0de59c564588a969d63 0x5323 : ClosedState 279 (0x40002200c300200022000800000000000000000000, 0x100000050000018c90080480000000000000000000000)) (br 120 (k 5 8 0x52cb391a2a21622353560458c31460525544296628a91392356d0aba62315351e43d459c2198a3348f 0x5222 : ClosedState 279 (0x400022008301200022000800000000000000000000, 0x100000050004018c90080480000000000000000000000)) (k 4 4 0x3d8628cd1e4334b38b38433148f 0x4233 : ClosedState 279 (0x400022008300200022000800000000000000000000, 0x100000050004019c90080480000000000000000000000))))) (br 76 (br 154 (k 4 6 0x7b0a315c14a605750a352d8f0abab252c9f 0x4323 : ClosedState 279 (0x422008300200022000810000000000000000000, 0x400050000018c90080480000000000000000000000)) (k 5 7 0x11514143459410c298fe23cc50628a0959275250dd18a8a8b097543551 0x4334 : ClosedState 279 (0x22008300200022000810000000000000000000, 0x400450000018c90080480000000000000000000000))) (br 58 (k 5 8 0x1515644954116f1e20c14d4628cd5d4315255c4234548c5029575374628a94d595 0x4223 : ClosedState 279 (0x22008300200022000800000400000000000000, 0x400050000018c90080480010000000000000000000)) (k 4 7 0xdd0d39975648d29208d37486925544294c5 0x4335 : ClosedState 279 (0x22008300200022000800000000000000000000, 0x400050000018c90080480010000400000000000000)))))) (br 110 (br 98 (k 2 2 0x534a3 0x3223 : ClosedState 279 (0x22008300204006000800000000000000000000, 0x40000018c900a0480000000000000000000000)) (br 154 (k 4 5 0xddb0ea693911f0cd94623828d5923557 0x5332 : ClosedState 279 (0x422008300204002000800000000000000000000, 0x40000018c900a4480000000000000000000000)) (br 70 (k 5 8 0x2a22b417162d152ba53422a59c9d29a2655144426539 0x4333 : ClosedState 279 (0x22008300204002000800400000000000000000, 0x440000018c900a4480000000000000000000000)) (k 5 7 0x812b463c265a75454d1a72ce13a09d62cb7b4e3125bd6754511 0x4443 : ClosedState 279 (0x22008300204002000800000000000000000000, 0x440000018c900a4480000400000000000000000))))) (br 108 (k 5 9 0xca9a98204a9022947b05649d29a43595062a9a5657f2652502949954511 0x4444 : ClosedState 279 (0x22008300201002000800000000000000000000, 0x40000018c940a0480000000000000000000000)) (br 102 (br 98 (k 3 4 0x13a51a9a0a953525 0x4332 : ClosedState 279 (0x22008300200046000800000000000000000000, 0x40000018c950a0480000000000000000000000)) (br 182 (k 5 9 0x4a4295250671291e44ea220b210e53408f69d632ae94a4a11e29a94a2246849460a5213a24a94967444a9 0x4323 : ClosedState 279 (0x4000000022008300200042000800000000000000000000, 0x40000018c950a4480000000000000000000000)) (k 5 5 0x1994a44e8274b1a5247894815d29444252928c15eca9 0x4443 : ClosedState 279 (0x22008300200042000800000000000000000000, 0x4000000040000018c950a4480000000000000000000000)))) (br 98 (k 3 7 0x584ae96562d2952d25 0x4333 : ClosedState 279 (0x22008300200006000800000000000000000000, 0x40000018c950e0480000000000000000000000)) (br 84 (k 5 8 0x94a9650451869c51a82b3a4a2228a80f628d414950d 0x4333 : ClosedState 279 (0x22008300200002001800000000000000000000, 0x40000018c950e4480000000000000000000000)) (k 5 8 0x1a759d41494564b284e8a59e231623cb3af628213aca8992e2a8a4a0b3b4ea882649113a4a54b4348d 0x5444 : ClosedState 279 (0x22008300200002000800000000000000000000, 0x40000018c950e4481000000000000000000000)))))))) (k 3 4 0x11508a9a237589 0x4233 : ClosedState 279 (0x22008300200000000800000000000000000000, 0x40000018c90082480000000000000000000000)))))))
  have closedCube27 : ClosedState 279 (0x800000020002300080000000000000000000000000000, 0x842400000010000100400000000000000000000) :=
    (br 152 (br 67 (br 110 (br 162 (br 116 (k 5 8 0x2c4768102504ad5ac1652056b2a467cb503f9022c43b4ab37cbf 0x4334 : ClosedState 279 (0x800040120002300184000000000080000000000000000, 0x842400000010000100400000000000000000000)) (br 180 (k 2 3 0x2faba8b1 0x4443 : ClosedState 279 (0x1800040120002300084000000000080000000000000000, 0x842400000110000100400000000000000000000)) (k 5 9 0xc716a0429be2d463a823b5990b897d2ea1762fcba9fa17e664f350437cb10a79e60de2c4df534a9 0x5323 : ClosedState 279 (0x800040120002300084000000000080000000000000000, 0x1000000842400000110000100400000000000000000000)))) (br 99 (br 111 (k 4 5 0x991dc5482d5592ea2a4ab 0x5323 : ClosedState 279 (0x80000012000230008c008000000080000000000000000, 0x40842400000010000100400000000000000000000)) (k 5 8 0xb2829a88aba3b4a08f62422b2ae843d875456b0a09756ac5d4535871592caae96b43d43 0x4323 : ClosedState 279 (0x800000120002300084008000000080000000000000000, 0x40842400000018000100400000000000000000000))) (br 113 (k 4 6 0x17a4295229e61cae822d6b1432d6a78bf5d4c1 0x3223 : ClosedState 279 (0x8000001200023000a4000000000080000000000000000, 0x40842400000010008100400000000000000000000)) (br 85 (k 5 7 0x1762d42ed3f1be0ba9622a4df1e65f8c58b51115d4c1 0x4443 : ClosedState 279 (0x800000120002300084000002000080000000000000000, 0x40842400000030008100400000000000000000000)) (k 4 8 0x1751751ed112d40b522cfd1e616a6f97e2f42a4bb 0x5444 : ClosedState 279 (0x800000120002300084000000000080000000000000000, 0x40842400000030008102400000000000000000000)))))) (br 118 (br 111 (k 5 8 0x14504c91e1455049f94e5a8132a29fa1450f2559622d4bf0a88b52acc71212662ca2d4ab0ad31cc1 0x5323 : ClosedState 279 (0x800000120002300488000000000080000000000000000, 0x842400000014000100400000000000000000000)) (br 105 (k 5 6 0x16ab183a4b5574a2823cb5b3e61d4f0b52223a4608748c114d3f 0x4443 : ClosedState 279 (0x800000120002300480200000000080000000000000000, 0x84240000001c000100400000000000000000000)) (k 5 6 0x2c6544c396505aac6304534888a68aea224783c9511653056b2fcc7 0x4323 : ClosedState 279 (0x800000120002300480000000000080000000000000000, 0x84240000001c200100400000000000000000000)))) (br 126 (br 111 (k 3 4 0x1291062acbf 0x5444 : ClosedState 279 (0x800000120002340088000000000080000000000000000, 0x842400000414000100400000000000000000000)) (br 105 (k 5 6 0x5acb13a42eaa682554d5f42d5113041024788794f5acbd 0x4332 : ClosedState 279 (0x800000120002340080200000000080000000000000000, 0x84240000041c000100400000000000000000000)) (br 99 (k 5 9 0x15d2fa2d4a08a08204bea825acad0b53042eaa08b52f50f04ca822d45745a9822f4bf 0x4323 : ClosedState 279 (0x800000120002340080008000000080000000000000000, 0x84240000041c200100400000000000000000000)) (k 4 5 0x2c54f5f42fa5a47544575 0x5223 : ClosedState 279 (0x800000120002340080000000000080000000000000000, 0x84240000041c208100400000000000000000000))))) (br 134 (k 4 6 0xa095a2a20c716a67a865e8df 0x4223 : ClosedState 279 (0x800000120006300080000000000080000000000000000, 0x842400040414000100400000000000000000000)) (br 94 (k 4 7 0x182a18e90ba8b550c810544cf6dc5759f30e4fd6b 0x3223 : ClosedState 279 (0x800000120002300080000400000080000000000000000, 0x842404040414000100400000000000000000000)) (k 5 8 0x1952d6c691e18d23cdf34ce916b1432d64a57d0df2ba5ad590c3a52266be8c7444c1 0x5223 : ClosedState 279 (0x800000120002300080000000000080000000000000000, 0x842404040414000500400000000000000000000))))))) (br 162 (br 166 (br 118 (k 4 6 0x356a78c71bebc82fa589a6314e9 0x4335 : ClosedState 279 (0x800440120002300480000000000000000000000000000, 0x842400000010000100400080000000000000000)) (br 110 (k 4 5 0x2fa22ca88d08e91be26563 0x4223 : ClosedState 279 (0x800440120002300084000000000000000000000000000, 0x842400000410000100400080000000000000000)) (br 98 (k 5 7 0x5886f8b71cca78a78ae94f1e5ab09911a19f5f4b134c29e1a14a55d5f563 0x5323 : ClosedState 279 (0x800440120002300080004000000000000000000000000, 0x842400000414000100400080000000000000000)) (k 5 7 0x644bf05b97e4c9b22c43225885e4ca9326442fc8d364fd 0x4333 : ClosedState 279 (0x800440120002300080000000000000000000000000000, 0x842400000414004100400080000000000000000))))) (br 181 (k 5 7 0xdd16a1ba34d730d319e58837d731995f4ed0bc95d264c186e9e633d41 0x3223 : ClosedState 279 (0x2800040120002300080000000000000000000000000000, 0x400842400000010000100400080000000000000000)) (br 161 (k 4 6 0x16a1ccc50574868f24c8628c73b565 0x4323 : ClosedState 279 (0x800060120002300080000000000000000000000000000, 0x2000400842400000010000100400080000000000000000)) (br 201 (k 5 8 0xc525250417934c6e84c9b2a082dcc54a4fd062c64577265650c54a4e9 0x5323 : ClosedState 279 (0x200000800040120002300080000000000000000000000000000, 0x2000420842400000010000100400080000000000000000)) (k 5 6 0x5b8b134c1992dd7d16d1be4098a0588ba2dcbf0b134d41 0x4335 : ClosedState 279 (0x800040120002300080000000000000000000000000000, 0x200002000420842400000010000100400080000000000000000)))))) (br 178 (br 144 (k 4 5 0x608629d218e6f9da1325350d 0x4443 : ClosedState 279 (0xc00000121002300080000000000000000000000000000, 0x40842400000010000100400080000000000000000)) (br 159 (k 4 7 0x6ea863a43745e8a918a2221bec89b286929 0x4443 : ClosedState 279 (0xc00008120002300080000000000000000000000000000, 0x40843400000010000100400080000000000000000)) (br 168 (br 134 (k 4 9 0x549ba0b717661c5f9322f42646fb1653cd9 0x3223 : ClosedState 279 (0xc01000120006300080000000000000000000000000000, 0x48843400000010000100400080000000000000000)) (k 5 8 0x2f58b0798e91be1be6083b54d1be63b1616b3042654338cdd 0x5333 : ClosedState 279 (0xc01000120002300080000000000000000000000000000, 0x48843404000010000100400080000000000000000))) (k 5 8 0x18753c2ac639be7680f35e5a50795f4c51873226ca1a0c7304305590ad11618e609b23a4dd 0x4223 : ClosedState 279 (0xc00000120002300080000000000000000000000000000, 0x1048843400000010000100400080000000000000000))))) (br 98 (br 134 (br 159 (k 4 6 0x2525ad5d61cac89482dd9544569 0x4334 : ClosedState 279 (0x800008120006300080004000000000000000000000000, 0x400040842400000010000100400080000000000000000)) (br 177 (k 4 6 0x14e53c5f48f1bea1837da10fd5f42226cb4a5654d 0x4334 : ClosedState 279 (0xa00000120006300080004000000000000000000000000, 0x400048842400000010000100400080000000000000000)) (k 5 8 0x5e9590a391634d1109d91e2fc6f94f17d1731295f4c3b2a1b2d2a9aae84c8fd15d53521 0x5323 : ClosedState 279 (0x800000120006300080004000000000000000000000000, 0x600048842400000010000100400080000000000000000)))) (br 166 (br 174 (k 5 8 0x749590cfafa6945f4d2b4e1322c47331c564749e2067c696f4d38bd5f469c5f47365529 0x4323 : ClosedState 279 (0x840400120002300080004000000000000000000000000, 0x400040842404000010000100400080000000000000000)) (k 4 5 0x14f078b0e0bd3f57d0f169563 0x4323 : ClosedState 279 (0x800400120002300080004000000000000000000000000, 0x440040842404000010000100400080000000000000000))) (k 5 9 0x31c7886c8b1a527eada336067d293f57d4ecb595909d96a53c788c73b55d 0x4323 : ClosedState 279 (0x800000120002300080004000000000000000000000000, 0x400440842404000010000100400080000000000000000)))) (br 202 (br 90 (k 5 11 0x2b4888e903a4889a62f463aba7684fc90ada0e311e444be941252698dd574fd15904c9ba3c55d2425a50d 0x4443 : ClosedState 279 (0x400000800000120002300080000040000000000000000000000, 0x400040842400000010004100400080000000000000000)) (br 66 (k 5 8 0x2b2544ab17a31d5d031d87574a88f13b43c417aaea7e5441d24a55d34cfd 0x4334 : ClosedState 279 (0x400000800000120002300080000000000040000000000000000, 0x400040842400000010004140400080000000000000000)) (br 134 (k 4 6 0xd90dd0bf3655d17a29a908ae8ad1fa4453f 0x3223 : ClosedState 279 (0x400000800000120006300080000000000000000000000000000, 0x4000408424000000100041404000c0000000000000000)) (k 5 9 0x1210bd57454415a2c4ab18e2f55d1e27682523c4d31ba3645eaba544fd 0x4334 : ClosedState 279 (0x400000800000120002300080000000000000000000000000000, 0x4000408424040000100041404000c0000000000000000))))) (br 210 (k 5 8 0x2ba8881b255a227e888a1a0a6951156698a698e569da1fa434564504bf8698c74455d3b4b5 0x4226 : ClosedState 279 (0x40000000800000120002300080000000000000000000000000000, 0x400000400040842400000010004100400080000000000000000)) (k 5 10 0x1631295b4c68888a099b2225f49da52ae9fa0792b2b686449dab22b2a0aba7682f4949fa4450d 0x4233 : ClosedState 279 (0x800000120002300080000000000000000000000000000, 0x40400000400040842400000010004100400080000000000000000)))))))) (br 162 (br 111 (br 98 (k 5 9 0x15929a2b429abd9835a408b534bf14e1166782fc8b3742c4970cf1ed7d 0x4444 : ClosedState 279 (0x800040020002300088004000000000000000000000000, 0x942400000010000100400000000000000000000)) (br 103 (k 5 7 0xbeaf617417d1ac459566e8b696a0e51b2d085586b5f4ad 0x5444 : ClosedState 279 (0x800040020002300088080000000000000000000000000, 0x942400000010004100400000000000000000000)) (k 5 8 0x5b9aa2f61d229d3f12e0504e54fca72c45a9a60dd2fa4e812a1b54d2749f9560dd1b4375a122cbf 0x5323 : ClosedState 279 (0x800040020002300088000000000000000000000000000, 0x942400000010084100400000000000000000000)))) (br 159 (br 171 (k 3 6 0x5645b9a1316c899b 0x3223 : ClosedState 279 (0x808048020002300080000000000000000000000000000, 0x942400000018000100400000000000000000000)) (br 121 (k 4 5 0x5aad2ae9410b48ad31579 0x4332 : ClosedState 279 (0x800048020002302080000000000000000000000000000, 0x8000942400000018000100400000000000000000000)) (k 5 9 0xbb19e3d85e4b28d52ba3b45e5415841b23f46ab220c5aba6a8539cab4941534b7 0x4335 : ClosedState 279 (0x800048020002300080000000000000000000000000000, 0x8000942400002018000100400000000000000000000)))) (br 103 (br 190 (k 5 8 0xd55345a8568d50d51ba1aa2b59116acfaae50c1ba354628b567cf3 0x5444 : ClosedState 279 (0x400800040020002300080080000000000000000000000000, 0x8942400000018000100400000000000000000000)) (k 5 9 0x929432ca948d50e50d9494092ad2628ad4a4a0902d080b555d912d26a83142d4dd1e4f319749559 0x5223 : ClosedState 279 (0x800040020002300080080000000000000000000000000, 0x400000008942400000018000100400000000000000000000))) (k 5 10 0x1666981324b9a607e95724abe96208b2c54d1da5998a079b3e628d50d5047b3e62a9a05389913c9d374bf 0x4323 : ClosedState 279 (0x800040020002300080000000000000000000000000000, 0x8942400000018080100400000000000000000000))))) (br 146 (br 144 (br 190 (k 5 7 0x189274564c1060afe57cd314d37c0bf56474a9a16e2ec5f8b15a4d50589aa2d4cf 0x5333 : ClosedState 279 (0x400800000025002300080000000000000000000000000000, 0x40942400000010000100400000000000000000000)) (k 5 7 0xd090229a2ae342a6afe0d5314d09be5b86454d3b457c332674d55a559 0x5323 : ClosedState 279 (0x800000025002300080000000000000000000000000000, 0x400000040942400000010000100400000000000000000000))) (br 174 (br 172 (k 5 7 0x17d17b02c49d62d916843046c8798b13548697d5342fa2fad996219f5f42fcd53cd69 0x4323 : ClosedState 279 (0x850000024002300080000000000000000000000000000, 0x40943400000010000100400000000000000000000)) (br 91 (k 4 5 0x79b162f87b14d1872fdcf 0x4443 : ClosedState 279 (0x840000024002300080000080000000000000000000000, 0x10040943400000010000100400000000000000000000)) (br 190 (br 232 (k 3 6 0x2be6a9a6394628c1 0x4443 : ClosedState 279 (0x10000000000400840000024002300080000000000000000000000000000, 0x10040943400000010000180400000000000000000000)) (br 222 (k 5 9 0xbf1e619e589be1a15a45a4e953c1b32c56906f8d511eb49791a45a4e91770da9c766ccf4a59f 0x4223 : ClosedState 279 (0x40000000400840000024002300080000000000000000000000000000, 0x10000000000000010040943400000010000180400000000000000000000)) (k 4 6 0xab11e2fc2d256c67b92948608b4b6656cb1 0x4226 : ClosedState 279 (0x400840000024002300080000000000000000000000000000, 0x10040000000000010040943400000010000180400000000000000000000)))) (k 5 7 0x8d644b4a9a17e5a467a520c499f4a4c3ad21612f45a52968481 0x4226 : ClosedState 279 (0x840000024002300080000000000000000000000000000, 0x400010040943400000010000180400000000000000000000))))) (br 180 (br 190 (br 114 (k 5 8 0x63437cb108d18a304588bd5841426f8bd1825585a8bd16e2c4d5 0x4444 : ClosedState 279 (0x4018000000240023000c0000000000000000000000000000, 0x40040943400000010000100400000000000000000000)) (k 5 9 0x11a2c45e823c5e8d56f4acb3e2da2541bd392b6a525046a9a22f4b5 0x4444 : ClosedState 279 (0x401800000024002300080000000000000000000000000000, 0x40040943400000050000100400000000000000000000))) (k 5 8 0x25217a1aab690231616d4a46d54d5fc5e85e8c12fcb7058ada53559 0x5444 : ClosedState 279 (0x1800000024002300080000000000000000000000000000, 0x400040040943400000010000100400000000000000000000))) (k 5 10 0xd08cf0628395bd33d7d32a1295f46cb42b086c8d08c6afa60aca0be8b16f4cf56462c6c8355793954d 0x5444 : ClosedState 279 (0x800000024002300080000000000000000000000000000, 0x1040040943400000010000100400000000000000000000))))) (br 144 (br 178 (k 5 8 0x609da43462b422c25fd7719e06a96e0c13a4ed64430e74b426254d 0x4443 : ClosedState 279 (0xc00000021002300080000000000000000000000000000, 0x40946400000010000100400000000000000000000)) (br 202 (br 166 (br 177 (k 4 7 0x3141aac897d30ebf85b8c52fc354cf 0x5323 : ClosedState 279 (0x400000a00400021002300080000000000000000000000000000, 0x400040946400000010000100400000000000000000000)) (br 60 (k 3 5 0x2b25f8b735461cc5 0x3223 : ClosedState 279 (0x400000800400021002300080000000000001000000000000000, 0x600040946400000010000100400000000000000000000)) (k 5 7 0x5b8851325e84358710a768ac8ed16e6a85f8df2b219e5885b8b10bf1beac8e93557d 0x4335 : ClosedState 279 (0x400000800400021002300080000000000000000000000000000, 0x600040946400000010000100400001000000000000000)))) (br 174 (k 5 9 0x3a4ac9ba18a2fc6e8cf6842fab09895dc2f419e374b1069aae624ceab21a6a38b735569 0x4335 : ClosedState 279 (0x400000840000021002300080000000000000000000000000000, 0x400440946400000010000100400000000000000000000)) (k 3 7 0x2fa354bba1a5b4ac969 0x5333 : ClosedState 279 (0x400000800000021002300080000000000000000000000000000, 0x440440946400000010000100400000000000000000000)))) (br 210 (br 166 (k 5 7 0x1611611e4c50b728e3b44c833c5baba16e6f94f564d5 0x4223 : ClosedState 279 (0x40000000800400021002300080000000000000000000000000000, 0x400000400040946400000010000100400000000000000000000)) (k 5 8 0x315a13b416937c5a59f2bebe9aa0f35a47681766088b354dd5655d 0x4443 : ClosedState 279 (0x40000000800000021002300080000000000000000000000000000, 0x400000400440946400000010000100400000000000000000000))) (br 218 (br 106 (k 5 9 0x19f5a467b7a5dd7d06eafa2ae675695655d0ed02c55d5a4c4afa0cfaba5fd7d0699562dd695654d 0x4333 : ClosedState 279 (0x4000000000800000021002300080400000000000000000000000000, 0x40400000400040946400000010000100400000000000000000000)) (k 4 7 0xae96905a4792c45e89953417d5dcb48cf574b5 0x4335 : ClosedState 279 (0x4000000000800000021002300080000000000000000000000000000, 0x40400000400040946400000010400100400000000000000000000))) (k 5 9 0xb680f13b45bb42c3869da157cb4aba067b7a2fa356acad2ae861d7d05fab22dd69534d5 0x4226 : ClosedState 279 (0x800000021002300080000000000000000000000000000, 0x4040400000400040946400000010000100400000000000000000000)))))) (br 148 (br 126 (k 5 9 0x6086faae1beae816a584c50c5594810d59651b3312684d5abac39412dd3f 0x4223 : ClosedState 279 (0x800000030002340080000000000000000000000000000, 0x40947400000010000100400000000000000000000)) (br 134 (k 4 6 0x2b60654b755d5d1573953f 0x3223 : ClosedState 279 (0x800000030006300080000000000000000000000000000, 0x40947400040010000100400000000000000000000)) (br 114 (k 5 8 0x15b19e2829f8c68b118a19e1beb48c58df17aa0ac20b7166c386aad214e6f8cf55d5d 0x4334 : ClosedState 279 (0x8000000300023000c0000000000000000000000000000, 0x40947404040010000100400000000000000000000)) (k 4 7 0x4fc316abad206253f62c62ad25b95f 0x4226 : ClosedState 279 (0x800000030002300080000000000000000000000000000, 0x40947404040050000100400000000000000000000))))) (br 140 (k 4 5 0xac9cab68ca96518d08f5a4654f13154d 0x4332 : ClosedState 279 (0x800000020102300080000000000000000000000000000, 0x40957400000010000100400000000000000000000)) (br 160 (br 174 (br 114 (k 5 6 0x6c95a3f4534b096e0992b45085a4b73442b25f4ab33cdf 0x4332 : ClosedState 279 (0x8400100200023000c0000000000000000000000000000, 0x40957500000010000100400000000000000000000)) (k 5 9 0x3643f4b49433125a81e6265593745e8b717d3f5950fd28653565 0x4444 : ClosedState 279 (0x840010020002300080000000000000000000000000000, 0x40957500000050000100400000000000000000000))) (k 5 9 0xcf05b8bb17a7e8f10b719e72a9a02ad4d37ce55a43f4585650fd5b43945882c4e52dc5e4ed5353f 0x4333 : ClosedState 279 (0x800010020002300080000000000000000000000000000, 0x40040957500000010000100400000000000000000000))) (k 5 7 0x654c88beac65ec306c897d5742ae7883157d575790c886d4d58e567d7d57559 0x4333 : ClosedState 279 (0x800000020002300080000000000000000000000000000, 0x50957500000010000100400000000000000000000)))))))))
  exact ⟨closedCube0, closedCube5, closedCube27⟩
private theorem closedCube0 : ClosedState 279 (0x22000308000040000000000000000000000000, 0x44000000000000000000000000000000000000) := replay.1
private theorem closedCube5 : ClosedState 279 (0x22008300200000000800000000000000000000, 0x40000008880080080000000000000000000000) := replay.2.1
private theorem closedCube27 : ClosedState 279 (0x800000020002300080000000000000000000000000000, 0x842400000010000100400000000000000000000) := replay.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
    have e146 : c 146 = false := hq (146, false) (by decide)
    apply closedCube0 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22000308000040000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 123, 102] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact h0 | exact hl | exact hr | simp [h0, hl, hr, h150, e145, e123, e102, e146]
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x44000000000000000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 146] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp [h0, hl, hr, h150, e145, e123, e102, e146]
  · have e145 : c 145 = true := hq (145, true) (by decide)
    have e123 : c 123 = false := hq (123, false) (by decide)
    have e103 : c 103 = false := hq (103, false) (by decide)
    have e115 : c 115 = false := hq (115, false) (by decide)
    have e119 : c 119 = false := hq (119, false) (by decide)
    have e135 : c 135 = true := hq (135, true) (by decide)
    have e117 : c 117 = true := hq (117, true) (by decide)
    have e91 : c 91 = false := hq (91, false) (by decide)
    have e83 : c 83 = true := hq (83, true) (by decide)
    apply closedCube5 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300200000000800000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 117, 83] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact h0 | exact hl | exact hr | simp [h0, hl, hr, h150, e145, e123, e103, e115, e119, e135, e117, e91, e83]
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008880080080000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 91] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h0, hl, hr, h150, e145, e123, e103, e115, e119, e135, e117, e91, e83]
  · have e145 : c 145 = false := hq (145, false) (by decide)
    have e133 : c 133 = true := hq (133, true) (by decide)
    have e155 : c 155 = false := hq (155, false) (by decide)
    have e115 : c 115 = true := hq (115, true) (by decide)
    have e179 : c 179 = true := hq (179, true) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e142 : c 142 = false := hq (142, false) (by decide)
    have e92 : c 92 = false := hq (92, false) (by decide)
    have e82 : c 82 = false := hq (82, false) (by decide)
    apply closedCube27 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x800000020002300080000000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 133, 115, 179] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact h0 | exact hl | exact hr | simp [h0, hl, hr, h150, e145, e133, e155, e115, e179, e112, e142, e92, e82]
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x842400000010000100400000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 145, 155, 112, 142, 92, 82] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h0, hl, hr, h150, e145, e133, e155, e115, e179, e112, e142, e92, e82]
