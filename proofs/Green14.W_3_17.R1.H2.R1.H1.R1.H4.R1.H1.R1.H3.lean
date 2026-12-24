import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H1.R1.H3`.

The lane-parallel unit propagation checker on `Nat` bitmasks and its soundness proof are adapted
from the merged `Green14.W_3_15` certificates by Michael Siebert, from 218 cells and 15 blue terms
to 279 cells and 17 blue terms. The checker drops a lane once red and blue
propagation force the same cell, and each block has its own number of propagation rounds.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3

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


/-- Closed for colourings with the prescribed cells `l` whose first `m` reflected pairs disagree. -/
def ClosedP (m : Nat) (l : List (Nat × Bool)) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal 279 c → (∀ q ∈ l, c q.1 = q.2) →
    (∀ j : Nat, j < m → c (128 + j) ≠ c (150 - j)) →
    Fact 279 c true 0 s.1 → Fact 279 c false 0 s.2 → False
lemma up {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (h : ClosedState 279 s) : ClosedP m l s :=
  fun c hn _ _ fr fb => h c hn fr fb
lemma vacT {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (hq : (p, true) ∈ l := by decide) (hp : p < 279 := by decide)
    (hb : s.2.testBit p = true := by decide +kernel) : ClosedP m l s := by
  intro c _ hl _ _ fb
  have h1 : c p = true := hl _ hq
  have h2 : c p = false := fb p hp (by simpa [AtBit, Bit] using hb)
  simp [h1] at h2
lemma vacF {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (hq : (p, false) ∈ l := by decide) (hp : p < 279 := by decide)
    (hb : s.1.testBit p = true := by decide +kernel) : ClosedP m l s := by
  intro c _ hl _ fr _
  have h1 : c p = false := hl _ hq
  have h2 : c p = true := fr p hp (by simpa [AtBit, Bit] using hb)
  simp [h1] at h2
lemma xu {p x : Nat} (h : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := bit_up.mp h
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega
lemma zm {c : Nat → Bool} {v : Bool} {a p : Nat} (ha : Fact 279 c v 0 a) (hp : c p = v) :
    Fact 279 c v 0 (Nat.lor a (Nat.shiftLeft 1 p)) := by
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact ha x hx h
  · have hxp : x = p := xu (by simpa using h)
    rw [hxp]; exact hp
lemma pb {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (j : Nat)
    (h1 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 (128 + j)), Nat.lor s.2 (Nat.shiftLeft 1 (150 - j))))
    (h2 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 (150 - j)), Nat.lor s.2 (Nat.shiftLeft 1 (128 + j))))
    (hj : j < m := by decide) : ClosedP m l s := by
  intro c hn hq hne fr fb
  have hd := hne j hj
  cases hl : c (128 + j) with
  | true =>
    have hr : c (150 - j) = false := by cases hr : c (150 - j) <;> simp_all
    exact h1 c hn hq hne (zm fr hl) (zm fb hr)
  | false =>
    have hr : c (150 - j) = true := by cases hr : c (150 - j) <;> simp_all
    exact h2 c hn hq hne (zm fr hr) (zm fb hl)
lemma brp {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedP m l (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) : ClosedP m l s := by
  intro c hn hq hne fr fb
  cases hl : c p with
  | true => exact h1 c hn hq hne (zm fr hl) fb
  | false => exact h2 c hn hq hne fr (zm fb hl)
lemma yt {c : Nat → Bool} {v : Bool} : Fact 279 c v 0 0 := by
  intro x _ h
  simp [AtBit, Bit] at h
lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega

/-- Root state for a red first agreement at pair `k` with `c 128` red. -/
def rootT (k : Nat) : Nat × Nat :=
  (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 (128 + k))) (Nat.shiftLeft 1 (150 - k)),
    Nat.lor 0 (Nat.shiftLeft 1 150))
/-- Root state for a blue first agreement at pair `k` with `c 128` red. -/
def rootF (k : Nat) : Nat × Nat :=
  (Nat.lor 0 (Nat.shiftLeft 1 128),
    Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 (128 + k))) (Nat.shiftLeft 1 (150 - k)))
lemma y3 {c : Nat → Bool} {k : Nat} (hk : 0 < k) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) : c 150 = false := by
  have h := hne 0 hk
  simp only [Nat.add_zero, Nat.sub_zero, h0] at h
  cases hr : c 150 <;> simp_all
lemma useT {k : Nat} {l : List (Nat × Bool)} (hk : 0 < k) (hcl : ClosedP k l (rootT k)) {c : Nat → Bool}
    (hq : ∀ q ∈ l, c q.1 = q.2)
    (hl : c (128 + k) = true) (hs : c (128 + k) = c (150 - k)) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) (hn : ¬ Goal 279 c) : False := by
  have f1 : Fact 279 c true 0 (rootT k).1 := by
    dsimp only [rootT]
    exact zm (zm (zm yt h0) hl) (hs ▸ hl)
  have f2 : Fact 279 c false 0 (rootT k).2 := by
    dsimp only [rootT]
    exact zm yt (y3 hk h0 hne)
  exact hcl c hn hq hne f1 f2
lemma useF {k : Nat} {l : List (Nat × Bool)} (hk : 0 < k) (hcl : ClosedP k l (rootF k)) {c : Nat → Bool}
    (hq : ∀ q ∈ l, c q.1 = q.2)
    (hl : c (128 + k) = false) (hs : c (128 + k) = c (150 - k)) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) (hn : ¬ Goal 279 c) : False := by
  have f1 : Fact 279 c true 0 (rootF k).1 := by
    dsimp only [rootF]
    exact zm yt h0
  have f2 : Fact 279 c false 0 (rootF k).2 := by
    dsimp only [rootF]
    exact zm (zm (zm yt (y3 hk h0 hne)) hl) (hs ▸ hl)
  exact hcl c hn hq hne f1 f2

set_option maxHeartbeats 0 in
theorem closed0 : ClosedP 2 [(275, true), (276, false), (277, false), (278, false), (141, false)] (rootT 2) :=
(pb 1
(up (k 0 0 0x0 0x5223))
(brp 275
(brp 276
(vacF 276)
(brp 277
(vacF 277)
(brp 278
(vacF 278)
(brp 141
(vacF 141)
(up (br 135
(br 162
(br 105
(br 156
(k 9 17 0x19a1d642829c853e49d85b9da1b62dc9d96b09930cdd16f186266608bb8af06093a2b4c35cc55c29d733341532dec790b34ab28a996b2eeb986d817ee099e29d6b13554c36cb596e2ee54cb598642d5762c6b13b31e5dc1da9d9771b642d6f0ce98769c8393d17530e5bc3b57364461c839652ee1da9db16a9873b762dc659335dcc99751775ccb78196bbb6642c594bb96f4ecc7b2e2a616eb293b61d5b2cc61cb78ce8ed5dc2eaa996f18155d9115765c4ecab96f1575dd8b1571772d2c0a9e31618b604c10cd3e56b23c16aab94f0955bc1915dcc5a663b559063d994f45dc4f4b562d650bba662a69e98d04db3276ae631a3b4594dd0ad1dac0ad616231a664c39335dcb786ead60dd705730b16755d03e49d67476aea748ae876aa61572ba2ae549da758748eb1813b5772d22ee3b43b4eb33a2b55b06d8b782d5af55d3b16563ceb0eb5a43ac76aee56ccd074b0e55c20466b1e19a1d25b8c35dd070838768e75dd530b5aeead866b2e5bc36c548951d2162ae8ed55ccf0c7aae5ac11e75b3a0c33bc254e915333a7393a0a929c908c333430c748db0c339c6695a2e61a731e4d8c355c302a9a762ae54d6b2ee76982bc82b438cab5ac2e6595a731e6d8c78a095a7381527395a1c6c695d1b331e9e97213e08132cc79562666d8b596a1b6374931da6685589e8cf6cc6cc7c8dd0f9264db0274e92ad772bc5ac1b64986e9f2ab8116609692ee36c5495a738af30d67 0x5223)
(br 171
(br 102
(k 8 14 0x42c216bcb1e54c30ea98c7af24ec9318b18b4ecbc96e18b54cc799e27616e17e4f9d631e5b4f903b99e15285854cad27ce32d44ec2d50b1b614e5baba1f216e62c5e53b18b42ca71b62621c65a99eb5816e53ad6a781ca539122ca98889394ad1d6126678394ad5dc5dc6d96b41c36c5695919215a499461ba3e47596e13613ee1982618394c3026c9f11e6084f8752b4db0c10692b41d4db5ac4ec2a6569b64083597911e2765dcf71ca5b9a231e0cf13ed7aa609326cc30c32dc34417eda9812ea5b4c15dced 0x5223)
(br 84
(k 8 14 0x2e23ac989ce63c26273aee4ecb58c0a7a9e9d62e96d0eb2345ac9d0c30bc94e759da1773b46890a1773ac5791f3742626e8658a71ba759321ca37233ceb1a215e5dcdd2d6ce96e17211a688679ba838332674c68c6b72c9aca5cc37591067aca6456f0e31da54c5ad9d1ceb685bccf0e54c483af21774c436830c579ca67826ccf3b43b4dd604ad09f19e36c53c5b4ed0ed14e26d7906b33ceb09f27639c5ba2611a2dc7387395a4f429e7cada5c84987791a2de4e839c49b02568344568896bced30cc1 0x5223)
(br 66
(k 8 14 0x13b61cb397709a95aba86d9875b459ced2d65e4674bc96d1ce568d1ada2da5253d2d42656b0e72d616ebba9e1ba2f23e4db16d2f27386e96e688b59872e65b4c787caf25385dcad1ce26a5c4c11772dced64c2f23b4cf2d61d624437a760e096d44d6736c2e50b5bc594c6865aee5c42e464864b3a32685ae62ee54c5dd735e459c58b0e3426c4915742ba578b92ee0da6d4769220dd5dc6d57109eacac78da8b95adb10b28e72ee758b29592444d8da9726082e45c5b11827398f27642c3045bad66587c8e916d32453cb59ba3b415e5b9a224b4a18241c6e85a8a9916679770e91261d258a761165b90b17929e574458609da738182bc8bbb0e9d87499e1823b4e70e942c1d275aa64f83759d3e581 0x5223)
(k 9 14 0x5b4b88cb2f216abb8b38d50b71aac58d3af234a748b58d9aee654d3b3ab98bc981316e182b6bb8eb2dc2dcc59794eca99d2354658c31a12e4588b739c192748d50af2dccf6bc36ca98c321615e2246e8ce9d65bb0e1d22765ac3bc6aaee2645dcb5a0e61823cb910730c244bf36c30d0b0a30b5186488b58c329ccf5bc4ec5390b0b70b71d25c8255b10953a4b50e72ee1d28595e13d1b65799d3555d64c06f3a460a761d254c9f0749da678768b10e92d4e733c609070ad39c1166091e15a5b873932354c304a8f9604574b6a421aa2b4254e91e41ce4689d1866097213e04face5946936c5b8c344c15a15a4c86a9863c8264e9274af13d05aa7aee83a50b5745688d1da09eacac999d13d11a3b58108919eaeb661811a2ce8ed2ba9a86746a91a2747695d6942e461cb59822ce3e4d51673b56d244bb1a519324cb59d2588588c3354204588ae9725b8cc95a16f2ba5c8c359c4ec858e732c3ac354e70b71ce34a4ec8593e10b574953a4604b69f21d2112569da5a81da388389ba618cb0c91da4c86e9aa2b4324768dd26c5b4b9484564b293b2a6186bb96b09f27642c354c35bc36c578b51ce1aa2a642cad27c32ca7032c9956c5396e3b5930bb15e32c588b71861d25caba15a37442c768769d22626493e1ce30c30db32d642ca991615a3a4950619ba7cb023c81995b453b2630e5dd5d16d5bcd29aa0ad2645b9a216a2741c4d28b7574569d21124fced24473 0x5223))))
(br 131
(k 9 16 0x1862e6b29871651a52dab9ac611f59d6f1650429f26884caf25058f36c2665b9350689332ba5b8344b7266f18960dd1413ac7496ed98658998ae98f59ce91de19d3a55b2ac2ce6e8ef30d770b68a934e23ed9ac609334eb1a7e2821862f2d996d2ec63c1a256b5a1a2c699d024da731ea0adac985645e499b1e568d9a7ac095d59c2eab38b9979302c7ab62b22b2ce96d344a08ab3662a42acbb13530c30c9eb025b5670cf0e5af2d28d2b26b18ceab60af21474868b262d42dcd55757739c1812b4e91812c4548d3826485594c10ab18f39cb50ad11f5b416747d8d2dac996f13d0e92b581181574b904391629c2c45e4c126424cb50a739ceb06746d9527383756724c8f95d2de61867847c8f15228cdb156156998b514930ccd54c2ce6785d9b62dc61c30d6724c30c2f221d7313642b3a0cd5cd8f02b4e90e93745a93616f7043a5a52da898c30f71b614e7799ab28604ad16a3446684e85690a6e8bb98730d4916732d6b 0x5223)
(k 9 15 0x951591922ce4984496e5685dc8592a2f29d9530b77355d043ab22b24f8b3b1e31c15ebb89f2dd3d1ad2e26342b57933a362aea821b636654cbb96aa78428dd2ba274594cbae6ae8bb96561c39ca9ace63d9904e95d665793921ba664374ccaca2bace8b9b1a2babc8f231e332ae8aeab2488ac8aca162b661d3b16709361d532ee2ee59d8f604990a998126cbb86089b39c4ecb714912613a738bba76438ac95d244ed0b50a999d64c34e6d90b5bc9d0c78e72ee2dc3043964c3b46755b19d564b2b0234e5dc85ade136a995a1333342e64cca099a19a57b3a2ee17761dad2a631e7cada19a19a7296f0e230e266ccada484ad3545042dc2ec4285c9822cce70e542cad0adb26282b393a15a42d6f10b31e24c4f87596d2e656cb7334cb5d418659ced17709369c638499ee1bab3ae616d2ac618db1bab28bb9811ee9d83350b098aee1cab3956658b385cc9d9da5946e8bc9de6095a0cd32c594db1ca1867696e0cd14ece98d2ba1866e96d043b2614f31653853ada2d4cd18d15a5b46ea2619a61aca0f923c31cd3a6203e48f334ab5dc3e4b732c2da7c8bc91e11ece8438b711e2ba7bb169d9aa0c1564bc831d6f2b45bd8d1da16a2e6c68a49da1322b59d64c3b5a5067b1a2dc76b0216210a898568b11cc604d29361620ed21c9b16e5d9ba05bb169d8e0aca2ca3326c4c0aeea48375a55cc22433cdd6755d3a56b 0x5223))))
(br 154
(br 131
(k 9 15 0xb91ab2ee274c332ab38caaae7395d2d6658608b38b91672d5792ba2a65ac26c5c8898c32b47903e9862e45a9161762d61665c96abaae65e42b5812da5bcb584daae0bb11663cb910e30d67304ed1ee2ee68c24d6b0af12626d930cb16b30d73026d8f55c5dd7328c16a2ee61ace574b30609362cc304c354cf133c5d416b30c4a861b3a186bc93a2d65e461ada2b4c106084991369c61ace2e69d85d861a76ab831cb919114961ca91732ea5b4c154c54d6b3b4db05d4608c729433a4ed8713b304c33c47b8ad06394a14a788b68ad2ea488b6982182bc9de0449862a64595211648830d7111f5e4c10c798744c85089aa65dd753b42b42448b1e20c359ca91771712f233ab98c32fab385cc56b1a5b4ceaa655cc139c39c39cb68b6aee276ae8fa1ce568ae8ad0f163d672bcd1061ace142ae8aeafa0db59c9d859d7d2e2564b798618613628d570c359d770c35ac332605591b95b55330459c5bd59187574b98a9ada1731c57109daae59d7d0578c098238aee1861c56b1531673b430d5d0bb5ac8705b9d6176678cb63c7918f1b318f59ce72762ce28d7716d30e64553067aee3429d953574604ccad654862ccc97f5745fcb796b2e659d951b130e59cb784caba5ad7d15913330eb38acae65bca98b98bba7654c5fcbb986ae8aead6ce8618caab254d91274dd 0x5223)
(br 156
(k 8 14 0xbe8e70ceafa342569791772f255c11a34263cad2fa99ace2fa5dd4f39c0c359d7933c234eb3042ee6185f4598fa658c899e33aae8c68dc9915f4ba96a18d2d4a119d2945f4c13c42cca985cace1523ac55cb3975304db073966718b38ba95a0a730426c6195ab98b38609752b4e707d0c359d5733ced030d7d29ebb8768d09865f42fa61b3a0c36058759c2a659cbeb02302186b3b3ab98d29dd2fab5859d7d17d53ca9b220f25d8a315e146638cb17313a5ba6629c2bc54cc72645cc2cced2ce608b397713a304c3050b3227460ad6ac8738abb32316d0850ae62fe35ec184eae661d9d574dd 0x5223)
(k 9 17 0xf70ed1e26786d8cf0c35dc18e6d8bb0a130d670db375730a71533b4bb8f9153394688dd63c30d3b0cea6632239ab19ad33a3447d19316352cb98a5873a66bb86d90b0e55dd6f1771b116aca8cea66b395a266b68d296731e58c38c5c4dd1de588a78c094a18eb1858d9729e4da1633a6bc332be830472b3ac094a33ad2872ae63025caee1e22ee728728a959c3749d1821f2304a730d6b32c39415e6887199218638ce50b539d770c6986325310718b56541ca528b9136b586d8579c658cd10e50e52bc73986186146b189b3b4cf09b18617ec0858cc31462165d87b9923c84d8c32742fc3945799e549ba1ca39c31e3c9730ad274b59760eb374bf05cc51aee63ceb1866482ecb59463dc7c8c31ce688738b59f242c5ac3e50b30c3e46190b58cdb020d932e6bb876ac61ca3ac76b1e1ca85829ccb94620d6b16b24ccf2dc15ace91f344ae86887b38ce32a4f11ba1e2688d8a966559d1327298619320cb98c32dc74cd197327d771931633ac575730ba9ca4c42ceae99e5ccb19362b4394c3375b3326344830cf30c718bf99558cbaaee15a5c9ce2da2c6bfa762ee1c6d98bbac62dc4993b1952c673b1e0b1b5e618d7973051aee6199eb58bb8c917204d952152618b533ce504b981152728729c6528186b798139458c529526e87296314e14a5a95d64d0b0d1054aface859d7d1862fa63caf374c6975054ad63456d16d2d4f932c5dc42c73ac631654ceb1b60eb58c7c89164c5acbbae619617d13ab585fa9e6d8cf1ce1d66e859cbb1b6769261b62fc1ce5accb1b6a78679162d65387296a11e234d120c3e44f8b596e1ba3442d47699e1ec33d6b07b27d771a31963ad3b0f936c5b4a7a163325d42d6ceb025b55328c3427381fce71debb8cf13b2ee4f858cb7b422de604ceaee54c6056b1cd2d6ac85dccf2165ad716bc274f90ad2da2dace99916b5645b581244c330557 0x5223)))
(br 133
(br 156
(k 8 17 0xab9776acba8b2866ab65acabb0e1575dcaf0c3aa65acad96f29e55cdb055c569b6c385298e32c4586188b33c6b5750db14a382368cd35a60836d792b25a419eababa53caf3c426615e55d9d2ee15e3dad2bc96e3e87c94e6686697e0b75a428d7730c12e5b8c331c2d256c1f5772ea669961b619a30d79097266604a114f32cc10c31692b6669c61737045a5910cd266d785dc972b630579354ef0c71aa1665dcaf19e1575e4a798218253cb939c29433c54c8b0cf294bb13a2d42e4d51772ae2ae6795e1f21b64a9820fa35a4e99612a2f25885793a1965a987574e9 0x5223)
(br 151
(k 8 13 0x274e92d61d2b18b59ba2ee2d22ee58cb56545dc5bad62d2a09ca17d5cc2dc59cab916b18578ab9e25a82cd7332653832e519633c458ce91c314658ce55accf0a52d632c2deb2867aae322b1825ccb59c5ccb3ad272826497374c31670cf58c5a4b7830d495ac3265cc93196b38b28af19132d63394c717718716565c14aa48c330e638c9aeeb5830c2a4af18b3356518719671cc706c5915dd8f58c76c618c8b0ec099d061b0eb2b66302c198b2c62d62d63256564cc7ace19e19e4f82a44fccd62ca72ee1265786798614e6e85256b08b16b29c4cb4230ec78b59812eaca830c8f5dca555ce3 0x5223)
(br 171
(k 9 15 0x5295e28c54851ad61865a95a0ee22c6195d26c54cb984d9462bc6194e728578950a7304f105d88b1461161dc9b5ac54c51aba74832e5bac616e4d84d91e16e17226d6b18f2bc990cf2b626457af209718219a3a4b70e92bd6353c2dd5d0488509f226cc10c125c6e9866d82bc5c9b62a636c519762ee2e628cb729e1752dc5194e6681ca528568e52dd7730c2e65b8b995e15e5187c9866a82dab58e52b466af2604b78508b765c5e57307c9462dcb9aee618a98c329cc13bc2ee578a70af33c2d4a79721726d85d9ba35e16a5c94f304e70ae95e2e4294c90548cf30c5c86199209f53c24cb515e16333cc314e6695a16a0b525c6799a1725384b8cf1b624caf0dd2d61cabb9866a9c63025f4e51e22a4c0971654645632de322bb81bacab5e284b3ae631e142b994e0788e314aca9522fa1932946457705c95aadb2a728749f25a8d986f46e93a16e72b2632638cb9aee182394394b6946618b6ac6b586cd9731a5bc5f56d0f918d305713022c656d911911ab38d7753c38c374c315b1cab9993574cb 0x5223)
(k 9 16 0x2ca32e59c5785996707d3467299639cc396a2fa39c634995e42ec6585e4ad33d410bb86ab3aac836d8d59c6e8b397732d330cb0c909732c282b199e5789f9872ce5d84e8af2dc09b394cb2d45f4c3b021aa15e67922ae82e459cbb1823247393a0871722bc4b8b7182292648cf0e4ad0a49c6be83e59f0c75bc56d772d415aa485ab22b1b2a17215a294b50cea8266ace2822825693215b5bc0fa2b46696a18e98ac6d18a70ef18d3a47382e567167334e54cccb0ce8af2742d46b4728fa19616954ca7674cd0669ca2423895a6a82ce659876b41966d9f25256d5d436c77859d6d0f1186668c78c736c6e94209936c728c31bab284386d98e374930cd0cf3c430cba8c12ee778639672ee718334b714e59c608c737418131cef0c759c0c32a59d2dc538b391e729961721b66686695d15a374b6ae60508fa1425399a30d9d0c70770bf18e498b70772b43bc63942668bb5942ee66866aea19a674e50679ca274c332cd501367296a31e4e9962925d84e891182508a79260bb1962eac0aee5cc77048867aba304b765c2dd870cf0cf1dc594ce9812ba5face0db5942cabb96733c1ca2eccf52416e728e3604873a56b 0x5223))))
(br 119
(br 116
(k 8 11 0x306116498ab0bb95d2acaf156a984e96e2d63b4932665d8b2a7e5ac60d4f2dc4fcad9ce1462ac83aa66387688b1072ad5331c54c54cc724c519332fc2ac648649da6082ac91172183574a785b9464cc4995e6a8574b90b2a9e55c28d5d2bc274768af2fc3ac575072ae3e972282528ae95e5d8bc8b58a317954c326a9ae2769822925cc7387397629e5b8ac95e15eaea666d82d63957d1f460c998529775ac9d04dad6106112b98a35dc2dceb574cb 0x5223)
(br 156
(k 8 12 0x36cc10acaa62666d89316e09d5fcc32ee6686585c89995e6a843953043ad654c9315327c5dc4196b2dccd0ae996089564186bb96e2a64999ace8fa2ee644595871531863226dade2eecb96b05c9aa16e16eb48b29f26685dd652b40e2619332ca60afe0e316554c99afe65c55d916bc2ee2fe9d86d89354ccd18726660b3a4785fd532eeba96f2ca0cd56c335af5adcd0304ad59432aac83eaca302b599ae08bf86dae62e425cad9aaae82b2618db33458899899ae6186c398219aaeb3a5083b45c9b604da666d86d986608769c615e634ae8c33540812c424c9f0933b5530ed13e1d649a762661073b5532ca504db16b2ae2d6c79730830eb24d3b07d14620d772dc1a43c8af142304c333579 0x5223)
(br 171
(k 9 12 0x3961ecbb0d128c65ae61a2d9876841b561468fb261aac9875b1e5cc9f14f3e42f263d931c6b29b60e32e42ee7195e2ee2bd730d11b64d9ce0b69a21b6aeb261b63263446a906bca761b61965d864ccb1aa3265d9262eeb982f2688d55dc6d94638d6b04c4e765cb78c3b461f2b98728f920e14f65cb29825cc22c98843304758bb36cb9b4ed98274d5179142608458bb6bc3ae5da0e1822de4e86599a1825d9f2b58458d19792ec354284c09822f268ceb65c162634c15bcbfa7609d32c28d6b07d32432c344af1ca3888f8bb0e25b86485b86494a5789d05714a47ce50af5b4ad1590af3245b94b1465acd50b9b5668c47dd30a52ec5b4d1ade60aee6181466895a1a25f834427ccd41cdb177324274356569870ad275070e20cd1cabb9466188f861b5e3029e8bb8c326c6dafe61cb5b3a23e0c9284c35cc26c5bc7889f2ca618619d61866daf20c36e56d304083284c30db2fc20e6193e24c538619c62ee30ca335553 0x5223)
(k 9 16 0x26253c54c871861869d98f13110e4ec564c793b2bc54d331a1262a784386696e618b4953186186ac8acaee0cb564af1b10e6344bcaca2424c4bca9f0389a13369c36c1b67395e53c2bca796ec1857b1e14610e6daa60db5053b0cb2e654c9d98633847cc31ce54c9d8e68ad97365415eaeb3a182bcab20f760c5cd530c194b2e6579ce2d29d9b6cf8b28cb4cd9752cb78bcaca5b4f730e63cd3832d4b133196b9826665b66ad9ce2da033a569ca6896d2accb5dc2b45b4c79771c636ccd54c63c564d518356cb706d99a5b429656cb99b639ccb3057506684daa6b28b2a761761da6d86da66508bb85dccd29e594a130c29e19a136ceab65b85b94a1ee7c8b485b9f23048f14229e9887293330c2acc70b714630d7732c3345b466aca0db0b921ca316e5dd7307c9772ca509860b73342dd770b730ccb09315630d3b3556b0ad8c3068b3ab9aee0acade2deb2b4e56cdb19d2fe56c14e3b4594c35fcbb9a72f2b981dabb90624c24d5b09314ebfb269d83266dade0ed36c930db19d56cb99464cd8f0c71b60b7956c98c985b99a5d8c99964185d89309336d730cb4cc2742b4498d56646744986a942c38cb17330461d6530d6b1491730ad3323057f704274c7b0e09d70476b222da2dec898723c564b796b1775cc5bd931ab2ded3836dd11a23057f0c338a5ad870529a2354668eb63d9d03056f0a161cc331e19a4d8639263adaf0db0db2e46086185c9826883c4c30c3574d503056b30c284608ad9462a4344ad16f30cdb3357954d07 0x5223))))
(br 182
(br 91
(k 8 15 0x674bb87f982176332668992c67c8c30659f26d8b99813b431e5acbb99639d750ad96336c58d3b0dd03b9b633a659f2b58bc8bcad62e6c591f0549b62344fb1e7685ad733264cc618c11dabb869d6319d2f29d860aee758ae8ed1722d4374c105aac62ee58caf182689ce8389f97306587c9ee3056b1866e87397958c60c1bac1a7e5dc62ca09872f2b18c33ac63c18ea48cf5aced4bc1f46684c4ce8af32c619ba1ba2bccf09d9a222c594db05c86e99ab59f27b8518619b67685e4f93665a926d18bcac664c63ced1b319ac3a5e1a72fa4f96536c30ece9792c69d8674a32eabb89793b2ee304c33ac326a78c31775743057939d571651574ecbb8bf97560c22d6b0608910c1284284793e4db0cd14f2d658cab858ccd724f75c408524428c5d95e7b9a22fe6746756b0a355d5d0ae95e30cdd0af1722d46649108519d14e489a22c62265aaba12e608bb39cd5 0x5223)
(br 77
(k 8 13 0x18e3dd6b0f75acdb16333c7f93b1cebf873b1e1ba5d57703c4cf16531c30cdd1ee2a6326b29b61ba65ad66086d86d8c30cf31c5accb3042d6788c31ee6686d9773ac2ea5a8ad39c276605792ea1b6c58645530c758d1f0bb186739da0c33045adc515d2d64cc61860aa6ce9ba83827ccd18632628c6199e1ba334db1531863b42a4cf0b29b67b8cc94f2f27395a1d61a2bb86d93e2ee53ce70f130ccb06e98618f27cdb0eb5943c4768eb5dc6e553305570cf19630c638b517633a15231c5dad668cc39ba157714609530cf18eb185ccc099e39d753b40c75ad7316b68cb185d9a27b8325530930c95e4b51632ee54ced0cd50424d873ad2f 0x5223)
(br 63
(k 8 16 0x33c3444f8bb98671830d7939c27c344f91861869d87699e5dc0f930c89af22f26d9ce1b61b66186d9ee1da3c4cf5ac5ad753043665dc5199e0a333c266bb9ce558768d14ec2e43b4cd1a23756b09d9763742766896b30424c4c8c12ea5c889860ac65f9b6838ab8504e7186d38ff068d7d6747f899982325771331932c6a0aea2ae9d8689a313155c39c6da66c78608ab95b0a95dc3353138c2a4f91770f72eaa09e22262ee7f8c33756b32c2c6548850a90a35ac5aca504294a5dcb5186658432ea186ce952bb8c390a19355c2d56727ccd0bba4213e549722ae0cb5ad9d0cf5e42d642ace689c6186608689f21c65acb99633dc32c648c30c3334eb067963177182abaf219e19e5dce3186b39da13236659cd11673b415a678a70a932c58c5197e19a294bb0bb3056b04c93e304c33752f 0x5223)
(br 70
(k 9 15 0xc38bc8dd694694cb20e76a5e6785091632c55c55c9f37599075b32179284cf1b4186ab855d992e2768dc849aae2f2679ce1da5e52f2a423e1cebcb4a908f909daf22f2ab9a21f22e2d29b918f0f95fc3452f6844bc61c99b1ecc8c79790c11a13c42bd995c4504bc9f2498ae8bc9a2122335990bb19a7cad66a833c618c9a5e768dd1a11967886786188f9572e6679da171344cb09f12632c32cc312f33ceb099996196d28d2979344e70d2a5e1b9695570c35ac32d93374c10f90e309339da11a14bc34a64c6d13339c5c4f11f219668b1e6ac021c619630cdd1a13441ce8386e8e755c342b39a25685684c9a2978b58d10b58d13fcdd12f3ac7398216b684b88d0aba2ce688b58c7b427c9aaf6833cae861af261d571410ab1864eda11260cf3c44cce71533ad8f0f9196334678eb1ba14a68b6683861ca08d519e30c2a4a538c7c83fc5295738c7c9a239c758c38d13752f0a91ee3442ec332659ba7c8458659a1344f10cd19624210e549ba0f732cd115d354e35ad9d 0x5223)
(k 9 15 0x718b299e30c19d771f230431c609b618676829c6797732cdd09d9860db3e56b14f27658ce716b63c5ad77063d6512e6d9532ee1b66586d8cb176738bb9862ee58c738c315e3b4cf2b431e768eb2ca5ac678669f219ebb953179226226769ce1da3e4c33055731c678c327e61c36c738c31f433c6da62262b18af16730432654cb19da8f8df9a72a627663ca9bda346ab8344e764c64d8f36c54ce71632a6d38c32ee60832cc15ac64c36c2bce7276c78b3b4e1da19e7cad654dc50b5953186688669b62a66e8a99d6ce88e0bf963316d09874ec64d71033d4159cc397319354da70769462ac6589d9d611632c559ce13b24ca9816c9f44c75849ac66db1ee7861825d9336cce8dd1d60d1196568dd39c67432ce719e428ce8659ba4c80ba5d8b3996738499b62ac7c9531312ce47cc33041f254cc118f19359c39d5b0cf5adbd0ed2f24cca0875aa630dab30ee2b6683828c29d6b374618cb19e14e3fcd10b59ba7c85685d14a27ed182eb1a13131c990d2ad6262345a30c95e43258721426459cd109f16b21c49b0e6e89f8c90d133c1f46894a27e31ccd07707d132b58d13759d03729fad6344578668c91a2c38c36757738c28c344e71f230cc10c92822a65a8674c9264618bc9827581757918b29230464c609423165ada12f2372b3c02033ceb182abb7a182b38c08684e359d3f15761dc53b52f 0x5223)))))
(br 91
(br 203
(br 156
(k 7 16 0x22d7d2ee60d4f08b574999962cc5ac2ccf930c2845998e1732cd8b0ab9464ec3e4cb3540a15acdd33c2e64ecb33b431c4b86a9663e42ac599821f261831cc309d113166548fa2ba4d85095e6e9ce1793165d4cd0cd30424ccb076ab6598c304c8cd574c58c5a9e166619ba7584f4ae99629e6e87f99330653cb58ae9652d66e98e3042d4a795d3ac55cb58c133ce9 0x5223)
(k 9 18 0x68b5eb18674cd5cc3acce93356c56c19a3eac62421721c4e52b436c36ca31661ca4ec6d81ed1316615e499cec98674c790a9985c89316628c36d331224b81ba5195e4cc89aba0a73e4598478a716627612e23cb932c679ca6686d86dac661afe6a8618284b298230cdb1333dc32c28c9996333411e65b26186ae9ca0294a92c6334f932c0e520cb185494265aee11664c49865ac644d651866e8728850659f227632ce53343dc67aba374d55ac31e5dd5b11359432c8988b274c70c728c64caf0cb04e9ba6389e96a28d5b0af18e9f8579121ca5985c8911932bc7299e16a1ca275933ad5d0c109f56cb28f90e51462bc146bf99d56c4493f163146678eb57432c3e4e519237460815e6e996304c198e13a304579790e5182106898af11e26c20ccb58cdb057aba0c759465ad615ea099e2ca2c6bb865a7675b26308b293f0a3266bb8a08710ccab26cc5c4bc9413066db26b18ba97d31e2eac197733aad8ad86daba24c52449ac62b65945956344c09b11ca123e518ad85c9324cc76966bf92e748b183ad73326326898bc8eb30c0ad5e565186b187697963c20c58d6522630db336c186b98609ab44c30ceb07698d5c5630cb1c336c75b262e22e25ccbe8b1b92548898c36dc3745e4c36045f4e195b64c22c6195b1d6aeb6615b22c36d631633acbcb1e7387395d15d60444d6516530cb18334eb0eb30c6daf29d844cf90419f2594db06e4f936d630b190624ccf0c584dac6679461ba334ae9ee2c622cc35ad570cd32616622c5cce7193166678cb19344c1265a9d61ca3acc35940a32bd731261464d865a2664c18d5c424d792ead1849b261da1712cad1926899d606091673986ab8898b998b2cc618eb5a52f 0x5223))
(br 116
(k 8 13 0x15d0738fa6385d9aa15632c518eb17e14915b574c70a33253d09faba1d664824cc94f4734d51712923e43255d32c7d2d41ce5a9da3741f26d9aa2045286d9ba324af15d2662ae5a95b32c2ee504cb0bb996ae87c94136c60c1cd7725e649d62d6292bc8648d51ba32d5b0952fa5dcb5881292ac83069fb623743246ea92ae97619353c53d8315d5cc5fc5fcff0ff60d5b0c1afe4fc60d310999ce6e92f20eb186e9075ac3fc5cd8325e5998e4e83b4971f212e6e8a78b5254c1 0x5223)
(k 9 18 0x608850a91f4b586093a33a09d6756b0d155c33ab59571aa3e99a10a244ac9572d62759d08d6342e55d3545acc90db30420c3e86385e47d3e4d5182668b996b15d58ccf16b2fe2d6ab8ae8af354d13dc5c4da847c30cc158c5cd6b13d5741828f96b2eeada0e2e69c92f03e94636c61aae76833a9f9633343b44ec62c5196333abb8c3324276428429635dccd55c5943e49d851aee30d5730427a648c599a17d324304cd5e419a9fb0618660d770cd182b8861ad21322d433cc11da30c2d4cb18b335634bc2e4768db4e4eb032d572e4638bc89914e2b655ced29e608b51570912bc1f43395211355c55caf2143dc9f854ae627a1eeb190a55d2f12f16355cb50269da4bc9e821513186ab9826885c8af33a15e2e456c22caf2d45fc9133aae85793a6a9ce29e574b18c313a07c824cf72c6d794f32c30d4917f1aae08fa0d531c5d8a9284c5ad61422cabf8b5ab653cc1024c61afe2ca28549316b58ceab61655fcc391f58c4fcbf8b2b0e30ead87bad623eb1a762d2187266ceab65ac355631632cac5b1e1333dc5789d1876c41cc61830db147d6315b2d660aee8385f4f90c7ae2366b98d8ac6738674851a716363c61b62b287c99d18b5956b0f91521527389d1864c8b18c397d346ce85ccf72c62bc21499186d8aee0d12ba578c33546e44d96b0eb1dcc155c292b59731495c44c4b898b58c1ee645b132a5ad69042b2a0eb61c609321962ed6b0638c1214548cd19615e898bb344304c35952f159173594ae820ca914261c1f55d0664a9142658bb5adaf0aca6630c5dd5d6742747c8a11821d654b160c15dcac854aca574b34e4dd 0x5223)))
(k 9 13 0x6796516536c332ce86387c94e50838d7723c6756732c63cb2853a7609b36cc30ed18667861ad61b611ebe867ae24ecc79ce0af19e18f15e679c6b28b58cf30c38c498609b630c5e53b39cad1711a11b67386186557339d7d0718459267386d99ed98b295d4ec1ba7cad6346142594b1967654b5b1e65aae08d634be8bea9e738cf2d619ebc98238c182758ab0eb30c30cf90a31826799a0c13ac55ce30b395d2cce70a3332304cf3b41822665984995d32ce705998216653c53c60cc7916b3996306594c71467f83fccb5ac3b422d6b33cdd4e46199d5a4c08658e32d2be85f4de9ce5ad7916b19e38d770cb2d2b99710cb5bc29c2cce514b30c29c32657aee0a764d6b38c22c9d859a96296619ce19e324bc84b98661ceb5941826182f21ca618be518af0a326ccf1711955ccd196b32c24c6784985caf26197d0cf5bc68c61ae27585e464aca0eb5e58f058af2be971193146b59c6ab819e7396619e5583349f09f32419cb30cd2bc44c5799e718ed88b183504b599618d39cc359d2f 0x5223)))))))
(br 102
(br 146
(br 117
(k 9 15 0xb183145baca9782a52f30c186b2a9e2caac81c6b2aaec782dcba8c3565770b997730e2b25dd753bd534dc192b2891b1e60c2cd7706592e29cc3062ca95dc152bbaba25ec7861ab213e26c28426c7b11e2c66595231e53acacb823c932ae19e11e6daca14224ca30c31266598a19d564b28918a52eabb98f16919d17f142ccab2a99dea58499590a72ee4dcff17748c2ae91b1e31e3065dcb32dc1652f6abb1e2f262d5329e698bb8c31692ea5dc1426d8cf594ae98a09354c23d6505947f3057b2a45dc2a44985991aad95d2b25b8b28c7aa65ccad9a6d986192316536c2de438b9a6e2eabbaa615765430d775e42a65e8ac9b62dd8f3bc5dc594b70a5aca30c3fd5930631ebb88a2b21a648d8f1fe60c32d7715731e5b8b60932dc5dcc34dc55d7965d3915d2e2306b68ae8584ff63c574b716133c2c2c79696542cc678b188748d7123434c16ec1b2e2c2bd8c08c0b06306b9ada55c306ad9616545848385395b2dc48cd1aaec793e2fd6d27c2fca90bb26c38ccf1662286296e2c255c584ab96e3c85194b0b753d9717b32eb1aee0caa463027faf653c2c2bdaee13e19e4d81ecdb28427c8f18f2dc33cc518f29d970d318a18356ccb96eb18c08b898163c64862ac66f431eab9636656d5941f44786555718163c5b449aca2f6b0b4618b5b4594c50b7126bdac615b126bd966062a0eadb0697a7e146146b6834a5b96d16d1dea9aea17561c2a6b6b3a14a2dac7aee16363cb75a4bd1631635b46655b1772dc274b1a9e2b65dca58b09912da24d6363ccb0598cf196c78c31832ee53c3156316362cba96e2da2da54861af61665ecb196e7f8d985b8b363cdb59541 0x5223)
(br 120
(k 7 14 0xad865a8231477a9654c27e32d6957c694ba8b4b3a6355703bd950a1674d6a72bc8b3859d752be579795044ccc6865a82b8aee08d2ae2ae628649573bc3bca115b32d770c51de3fd7317562d5d0234cb50455c6598a0cb5a55f2bab186598d0cb5c4aea9e077a96ae8ae8ef4fca7b0218f5042d2a0ac65745055b2ae15d31e57863863ccf1c64fb0209f26c574ad9765dd73067aee1361c6bb93eaba7e54d6d 0x5223)
(br 118
(k 7 14 0x1570468d358caf8c78ff5d4bba7e604a58c0a9e3021a22be585ad167214bd18e2be54b02126284abb1a31e5d5770a118f25eab9776653f041d914cd535b45d413eba8b897915766455cba94277a6e17557c5dc2eeba98277a96ac8af9612ea05b95f5d456caf9536742a5812f419e57d79186abaee077aea2ee5b89d0911126997a04db3aabb32aca7231a5b458d750c8833d635b4af87189b1debb869aceba9792f541 0x5223)
(br 113
(k 9 15 0x3243fcb1b1e25eb5a7e25d5713f2bc998cb5dd0d051b1e7042bd6350456ca0863caf55c31e2ae64a7e4cd7767458d791575d45285295e2ea4faee2f65aca714161c29d4f0af09f08f5dc7730213e53a7e18d294598cf057aae9f97958d5f2c2bb8aca961fea086cd8b53c575371331562665998b58c52cab95d302ce8b4af2266316a08478abac69f89f9572a6ce8a0af2b68294870872bc2c6a094f61c29e2bd69166538ce8b30b329d3f0af27eababe46852c6655b5dc56c9bb021652babbb1628211eb89371653254f14b5e5bf6f56527eb2a1a5c4a08b2981574504a5af219e25d8b58c1dc6acc08f22bc5dd3f03baca5e4c08c68c89791dc32da55a46055d58d5f09c857d654fc24d411ec27c27d6519224cad0ada8253ccb5ec196a08c7ad215e9f8b292f55ca98a98b4a9e55c0a35a5574fccc84fd9d575770b2a7e30297857d695046655331d6d2a42eaab828caf17956c528aeab29c82aebba72a98af95b50461cc08ab98b1f54f0b4a82282c58b2af2b189c85653906754d772cd0b057afe2da32c296bbaca2daab82db024782bc9cafe04fab29c857a964fc15e3ea6ebb8abb2a27e246a58bba6ec089f865ad21b6ae9592a655c99adace85dc975e4a79de10b24633c5655f4e453d5b0a7a72a98498cf16356d411231570ab29d8f1262ca6486491e2d6a7867ac69f858d5f2ccd3 0x5223)
(k 8 17 0x4f8d996b3063065ba8216b504ae8a0ada548a78504a958c2c69fadab284e4a7aca2caa09a619617ab68a094f2ae24c2ee4e96332cb70930b72f42e4db19e272919a66a861c6997a32cc796f0bd10e10e6d8af96e2be6486355f5953f08719236d5d15f2d6ab9330c7ad231ec995754c2e65e4c32d6b996e2f261aae5d430d654e4b089cabe2ae5d55d05fa722ae61aa62a6584aea6e09196e4d8a34fc2be5b953505770c198f0c35dc60561061ad2177284c7b32246c09755fd4b19d33265433a2857305bb3a2bc704c35fc33a2dd995dc570bf977284bf07d1422a62eeaeb3aba815e5eb3a13e1826d942c7a7209d14ac8830ca998341d9d0deb2221617630c4d8c741c60b3a50865ca110b16e32e2dca30af30d9d5dd3714b0c10bd54d750a992eaeaf2ac8595bd35a5c49c96d34a2825c469485adac6868523574594ae8608a5604304918a532cc553cef 0x5223)))))
(br 182
(br 164
(k 9 17 0x778f141c11e326bca0e90855c2a68fb2a2aeb584f8c361d990a997d55c83a422d613eab9530dd3e5817b43dccc92119512357c64cd1b1e12132c484ad30c1dac79d1345990c930c246688c372433c9187796e9095d5dc7c8c099954d5716b1a661ccca46332bb8bbad616b2f2ccaa60d330ec08bcb3261aae2ee54c664c318134cc3ade30e246ab8618df9e2b5953484604a9a661bf5acbb891abeaea0ece86e89f8dd0c34c4bcb3260438c1a2718eb0afa7e76b320d12ee718bcb023ac5dc26d813b5570eb1c6d284fce305dce322483b0e3ac30cdd4859d4bc2a648cad05391f2dcf907193e5ac678c78dc9925b891b0ebb832adcaee2eea0891ad62ee372b59f26586e47d57954c54d6b1311da4cc74498b0ebb8a98a99b68fa0e051ad65dc4d99333c5d8bc96b16b4c4e31f23dc6cc6cd9518732a769d6136a9a5eba8c38c31b62ea7684485ac8961c0d15dd8732a505750c3193344a096b6941a2bab92ce8d6861d77674675a15742945ac76a3ec0813e50461d771f25b8d2b2a4bd750dd342ae83747c96ec0b162a628c0ef574758f214a0f27caea4846884b8a094a3ac912dc36cc095a14a2045057532cc558454cbb841c67850a46f0826d1f1423c9da19ebc8679232626d826c790a92de61840aea15263811eab9872f6bb9c619e38c68ac60cf1232a4ed34c20e14258d933b4c396f2ea6d832450986344dd66429c2447684d95215226ca12f215215327d5729d993ac25eba827ca1102344dd1b618730cca9752f253ceb694186838478d348c175284af8ceb0e919c61731427699e0a941c919b614213e2848d3741222853b0c397e5d577069aee548c397757ceb57511 0x5223)
(br 159
(k 9 16 0x1922bd230a734c375650bb0af2766d8d32b418b29c850eb2ee3b8af5cc2145798e15eb18758f90a73bc1de9083c9f2ce85a8a71ba868909da49829cef0db3dc58ced47c3bc34cf71b61de3ac594d1126c383156523ea786890b0f71deb283dd6529c53c689f217a53d775ac42cbba661bf1216b468ac25fcba85d5611a6bb9da6089082d4eb1da36c9f1f22eabb84984984994e14e699d63b58f0ef42c3b5631770bb93e2ee549c616e77827d7716e688679f229e31e689b630218f33ac38c7b2234eb59a14843bcf914f27cc793e518a738c778428af36c5b9673450b2b41a69183e4b294e42c594b39b613ebbb0e18d594bb858cdb42d4f06daca1a2bbad617727c5dccf1b676982ab82dd410ab8649650af63ca734c34d630cf0ee2bc4b84294e859c61632ca4ecab1632ea498569b62c264cd38ae9615dcab89d94e14e324b18875acd304ecab58c8d3dc31c5d46794e2fc468579b67886984b9b62ba12ea7863a66858568579420fa4b9922165ac9d8baabe53828c99a1636c53c932dc36cb993310b2ee518538a31b6b5857d752d66990e779aa2e614e758a319d1760af2ecb196e28d830d363c58c9d89b5ac13629ceb1a631d5f13b18e0a74ec60d5f3ac9f0f71a655842863c4395a9d96317a18327c6aaba15616e2ac5489b2c63ead611f27cb99da6da0e17718731e146d183d9a20472fd6b55c6545d5a32c22ce61c585775ac58d411dc15e14a3258b31eab87faca0c92ed5f29c302cf8af1522d6b198e718b59f20e35845ac5daae7b82ecb70b4a16719aa2be5d409b2dc479265a8e3161282b19833ac5cc2b6c19633ac157284a31262eccf054926638ce85ad9d55c58d75157584e33b52f 0x5223)
(br 157
(k 9 14 0xf10ed0c134c2fc618a729e75a22199444cb1992a6978698f7181305611a6bb8f71a6408629a25b97f504bc9873541a2505616743bc18aa7875a82b0b262be2be688bf98656cc3a0e1d61d6a78d14443ad2f5a436c658d30b496e69c305770ad0eb2dcd358454d2f48430c97836c61a0e6096b1071da3dcd3ac21b62a675a221ee6a8978c6ac2a0ac633a5dc48cad9aa1a61a632cf707baee5b9635843246a9611770c361c61dc317756c792c6838758d330e1e434cbb95b65c41c75ac61d66d8699873751157458c14e7687697632c6a98613e17632c3549f30cf100fe609f22bcd10609f2a786287f13661861826cc3304ed36c53c30cbb9da1125b8d50c11da6d9a618631a3e42ee30d9d6647909317730caf1a6186bc94f2bc4c4bc9a60d36755d0c366424d5b35427c29441c9b2c216ebb9861a626d933041862ed991a61863b4634cc9695e4c154cef07685192361c61cc31872f230cd32bace8c08538a12f434c5dd872a434d5d0c797929c2a4a1665110d358430d6314f16e61cbc8b28f92a6538649632f261982758688d9b0e30eae8ca86dad613e698a98d31966887596a1aaaeb761b613ec99a31a316a53c68d6b10d64c9369454c7585b9a61363ac9309313e2dc3049b36d790d52c224c3e869a9e2a6ae87596a64834cb50b7345633dd57 0x5223)
(k 8 16 0xbb969193167375111752d264c5dc60ad613630c63cd341c2c65d4e31a688aa69983bc57caf5a4ba96305a43acb70b4a1663abe5ac63d7715f59d75063d312ce2857558c1ab4c4bb8f926616ee49ed38ac790b34ab4abe2eaae81b698aea5a5635fc42c16eb4b1e15e3dda507c98a675752ba169314c7ac6b099631a33a61d690bd16eb185baba1a62dca98af9b61773bc5bb1e2a67c85eac65757503e56963cba88faba58d6116319d2a63e463d635d4788ad8cf5756b35405dabe718eb5d47b8ba9670ba9d6c786aacab18ce8c797a3ac38cb19963dd694bd41 0x5223))))
(br 174
(br 136
(k 9 14 0x4fc4cdcd33a1fe58c3ad3b5243b42eec19872c675a9e2661fe688c93741ba6184ece532c0fa6e9b6149276729661634fc9c99e1865dced0a30b129c6582c87d26c30c8f166758ce8dd1d61fe4e49d89da9259ab6071aca7f875a7619eb58b48bb99e17752423d3b3ac5709f9fe0cf38c61ceb5944fd831bf4edc30eb3861d69f8e1a76ce8c086fcb28ccaee3eb5e2ee27ca109f0b325c5bb3a59d5b2a5970cb0c33ac30ced1c12f2718658a485c49d30ee085baf27585497938c7d1770b3177234e30619ca2fd3b1771974ec26c4ecb73942dd7513b61ceb6740b73fc9d8469864b85885993306b53b2eee08fa5b93a1860fa4ccc915e0fa4084e91a13b2dd8727c30ca1030ce5704ce9366eaf609b16638c679ca15e3947f1973ac166758e361c13e54de53b453962578bd93e718c71ba1ba5b86593633a374bb1491362eccf072b161cabc82c4e56745258717958ceb15c136a59391814fc674bcb9abaabe2f20b157c62ccc9795dc47d9516f2d63326ccaf9795dde55242be3262b63ad975dc5acaf8728e35dd872b2a4b9a16b0cf1332dc56d232bebba92ce817ebb89d15f0c35dcb1524dd1232ca16ebb8bbad62ee2d6589ba1732cc61cba91e59cceabe9f87682c42c59d62ceb0e6b1659c06a48b3aac8718af9d6bca721773b426c539492c29182e57914e758268bd98b16e5f96623e23e538b337465d5b4ecd3 0x5223)
(br 156
(k 9 14 0x18b1970ab60c59d8d32a61c3dc9f8ca95661d7f0a715661c3ad41386c5b822b6bc8919532be21617aa99832ce316afab215228c56ccb15b2dc2bd7b3fc366ccaeacc987246ad8658b71dea08c98afaeaac8fa1ba998bd90d0b7504c305f9522743b2269222be3bc5b8d3224ed5dd9d1530ed19933a61d5b5dc5dd8b22607d65470c7b836669dd173c63aeace83e84689109b224bbb3a285991ba435595cc54cbe9b319957c73c4349b31a5f58b33265dcd05b97329c54cd9b1ace8ed05fb3a1a64d99931a618619baac8a996b44c42d4f1592fa16a9186999e1de3dcb7077b926cc2dd8733a5e4c30bf12e768cc98756c146718ef16e85aeeab8698bb90730eaf90b09f9d636c5e4d31a131a674bc9de1de5e4f718d3426642359d3b4196509ba228b98b7704b08b9b3a2e6ad861af2778504ef3dc36c6186994123c5e4619412ee56cb73b430cdd1e411e758c196e2b21865b9de2e634cf70eb0a091e699da1993aca31c10b72b2ce85bb426eb2e3161da3ad790f71bacb97b0c33bcb090b5f53b 0x5223)
(br 106
(k 8 15 0x14f16b4ec4ec9fae62ee4ed0713b5e42dd750469ca3bd6104dcd797356595077a0e55d791951655e455d4f6c45e4c3864afe2b261cadaae5ada51c11412dc77b3221619230e5bb4ab085b8ef1715ac5cd751712ee56d570c5b4a216caac2fe8fa1232c45c8b292209142c8d0e357c2f42f4e52dc42ca117729e4ecef0cc8bc9a56f4b70cf9595fcad8bbaf253c5e53b3bc362b29611655e45dd57276858fae6818677a962163bd3f031ca742d0b326216b5885aee9b864cb9a6e778b59a657c42d530af053aea77a96ac85cd072d248c17332c508f2e188597e1dead856d6b65d3b0a11962dc1de1a6b58b72fce189f94b2a65dd755653306989d9deb584dcef2dd4167414e5c8b11333dc2ee246ab96b4fc29c4fcf72c29d9a611238c7baf614e1c65d4d357d0d 0x5223)
(k 9 14 0x1cabba922b22b2a4856d495dc69cb5a6e19770c65d5b4ed9d11313f3aca48898a31a6bbaea0eca76b28d8aee2d69b83b46886997e37464cef5dd490db1733bc29c689a68590a19d5243ad370e51d62ac2cced1372eecea761632ee9f8b5a9232a69c5791f504234b195b17d27c23e72986504bba76d286e8d11668589f851a9218a3b4c98bd96b2e660d9d2b69d8a0862a92758c995b306306bca9e77ac22460b75243bd7705396e6e90a1860f73753b1495dc9185dd3b56c5dd336743fc56d3b2c6112bba82149214292ac89190b1862dd7767442d4f1d933a9daae2ce3ac3bc48d5f1563fc6da9617752cc0a660758ef2dc31477afa27d7715b5ac3145acad9de9185b9fea4aea13e2824ec4ecceaee23ea796e13b1fe46830c972c62cc4eca49d633a524dd2dd7b0810b73ac698db31416e8f8ce861a3ebb8c53bc1022ee394b74eca7a16b09962d633a5b9572f61655ac675771ba5b8bba461331d6ce8dd30d7b1a62d616e2b6918c35dcef52458c316c196336c594b1ad69f860437587524ba8a4b3aaf861c999773bcafaa60eb5ec0eb1ba5dda51a53b4b717b1da62ac21da1da3ac524bf5ec5ec5eceb2dd9d1d90c30af315611615e4634bd861aae54cb998307b97ebbb3a0b995373d9d56cef16338a6755f4ed07 0x5223))))
(br 178
(br 119
(k 9 14 0x1960a12bcd518116b2ae9898231a568508c996e2d256af216e0a13557f0931aa5686a9960bd0bb15ad9864d9d0936ccb756420c2dcbb1c632d770b71392ec484cb4ec3265b8cb53d6b1f460c634b58bb9315d4cb0c197536c21c6d9c65ac699aa2ee2f234d3b4e5410a497956435448c285594e41369f96eca8ac90718255d3109f1925acbc9972fe2ed3913934c8f15f0874fd0704c56b2f2699aa15f4e47596117955c224bb2dc194568b598a60a761c6216ab869862982b585bac2a794e16b2b427ece96e2d656cceaea15eb088f98215abc826e5d8cb2dc2dc5249f41cab8b99231c634d6b5dc2dc628c153c11e29cc116e1795a5071912a6326bc82b4db34d5711f06d98234c568cb485614ecd116f30e14f304ad1762766997b0acaf65b852c52cf90c92d6bb95a2765dc988ad2dc32e5fcbc84796e9d85dd7952c0b13ac8f4dcc155c5bcab95317f0d18a7304325ab55d3b0cc95aa4a0e069ad6b797b16b5a4276b48245695057f0d198d4ecbb94f262ab8bba966a85bd3b1a52b26099529e2de55d770b1182c08469811226285dd1f18a56ac22c22ae5dd9517728416ebb94b2a6ce8bbaf22ae54d810ccaf265c15e5bb3a2f2a9a76142675594e4c3 0x5223)
(br 114
(k 9 15 0x42cad03c89126c4996e1022346589b2ac15a5b858d492ae659112a43744443ac609112dc9b0b71561ba549961a657c858d51312dcad0db02b46e9b63ad572dc15a6d8ab4442162acad3544842a5a5216658faa785889116916e33c971363c869097bba4885b8cf17931a988c22a4ad0568b73629782dc913542dd6143415a2eab096e10b2b471a5e0d50972b4792c20f242d7532c15a659523ea821c623c4d8c70549962c611abda2242c609561112acd31230f7222584b30a90ea23c484598a4ac64699619625c6e8b326c1412c2469962cd0b0b09752cc918dd34c2ccc12dcd10ad08d0ad16e488893545ac9b8b7304152244b70d9ac616e0ae3f8bf4ec9b94b2b433c4b83596e2be479820ad2dc579aaab85b85a55f16e42cad14b3045ac5b9aa978448ad0859964684697757c6984888d1825bac22ae2c62c65b957296cb8b194b26ebd8bd936177524d3444c30c105d4bc33c6195a0ae63d110cb1753ac4ec9f9665b83ac851524446a8549a222421454982d287582429dad6658659863fc30465a5e1865687188935432c9d8599fe19661830d572ea7596ebd855c5b886982758a594f3742aebc8aba76504a7ad225e2dc3ad5731e445311313029fabe27629e9f8674569221934ec893542b453cb70931aa13162cb74ed570b72762accb16f27e4c51134c33a5ad5905bab29b9410cb0d355d3b42ca7 0x5223)
(br 117
(k 9 16 0x919362c6d296e13e698c51960b765c2a42be4f96e6485bb4a8885bac20fa634584c6a9e3829c8ab832cb741c6583ba5e4d95f5d426c204b70b32a4524d344457d6115b2be34d397345d45d531166272664665712ea2be27e5ba5e3e85b88508520e27e5baea58488b0eda856c12640aae5b847a5e41c1495d4b732c08156cb72e20eec3ac26296a0d3304b085ba220dab328886995f1492dd752c22f657c5b95b1a69c8478102ba9265b98a5aaf217a062926ab8ff20ebc815323c9d926bca720ff63ccb0bcabe34d1118f0b0a763669caf22eaa493f2dc08f3153920e26e4e455d3b18b564585492dc2a4aba22ca8af89daae4454f09f161183222a796e27e1528891e16e10a9daae27e54ca78a7ac26085b93b41d8729c57c3fd750792ea2ead286295f2c26596e17732c5dc65abe1b3306af98b05eabebc8c98ceaf619d1dc49b32ad96e9c83e85d4bd67413e4d826c7d0a498b2cd9d17e5b87b8b196e65af613933a5b95209b0cc8fa5996e1666cd8757c4e41025baea62a5ea081265ba5e32c2dc69a0e25e18a34d071212dd610a5ac229cbf859a5e13e14e54aae2f62a4a1304284093664c523c16a479a61b6838af8c132c57c5e5572dd39048852d7b2349f09f2dc52cb314b2a653ca9444c3 0x5223)
(k 9 16 0x4fc32c27ca90cb2dcd10b1996a79390a496eb58b085257b444568c12be2dc9c9860d313f2dd6109da0ece8850c34e45685ad3b29252ca799611e32c56832e65ac65b853cb709b96e68853cb711f2966290b2b43329d9630b753c60996ab8688c313b2c613661abe2dc69a0e14f31aaf89db4ab08658a9821c4b95a3156334498aea0bfa7661a726d85983e885986568d3354f918709b152688a48d12c62c6ab96e1a55846955727269856458d4926c658539a534d6b0d30d32dd4f060ad629255c17569549276b594f0b3504b70b709d95a27c3049b1526882dd5753cd336c58cbc832c53aae4fcb194129e5b81061b53b2b2538cb05a8da56829d572d6a794134cd53dc58c674a596b4e426e4fca595a6749caae2722eec994b14b0b62bcad4bc15b53d4b19958cb49390b1aaec6a2229255cbf888ad62f29c8a594932c52c29688996222ce830d1155c5dd610c314b48c4856b3548d5eca58c32ae524a0aee1965a53115b296c0897911177262ab91a1923fc4bd314fc61d4f1111873465fd2f2aeb18ce852d571574fcbf95a2c655ccb0479665e53914f1a288952af84c4ab9aa2f22cd39196177444d10d5196a78c786aad62ee9ca8227e48c57d5729e33c4fc524cf262b595329cd316b1a229c15e2a6ba96a29c9b8b4a9e29ec69aa1634bc2ee97a7e13e15ebf8cf55ca995a2825d4cb15b2d62d6ac832d7730d3942ce3 0x5223))))
(br 186
(br 98
(k 8 15 0x9c96a4e5773b4b595305dd113b451a922923c54133c171584ed0ed524ff1960ed3fcd104089127228c60aee698f91332c62ae688b19da266988ff36c4e483827c68aee6084f953216c085ad7728255ca496e266262a0996778584af9621612dd49028c47926978584ab843a923c824d49204b708f0631025b85b840a925859509361cb12d44e4a48a59492ae97af214214e4994954c2dc5885894929c7d0c0a7212f2a6478a3524ed05ed615249c8af8ff1632dccb504eb 0x5223)
(br 210
(k 8 14 0x5dc5c48fa7e769114fc979a2b083450b2ee2f297aae216998afa961114cca5a6231e32cb08bba3ea0842d95346b0a7e52c5dc6586591f5854118714b4cc32265a8298842d57282bc8ad86ab5e5e4c59610244b758caf91f2c2a0832c65d3f57c5dd5b1715642dd574c5cd1f43bc69863dcd1fe1a21572b63e9d69796e0b74bc7cad6a489798b1612e257d87062d5963cb99114cc585a303b55962cb9ad6099885ad6c5ab25e5370345633e42dd2f0aba5ebe897ae225eb5a922ee13326cd185eaf2af85dd5f3bd4b6d44bc3b5770db2ee7782dc355332f20b75dd6b16b26685ab29b85a4445772b6999cd0b73062c2bb85ba5e7685858f16157d8706aab26056b4fc4cc678ff2d61a25ad2f524524a5832c664a14c43fc5baeeaf96b5059d0b099515f61c584d115f4cc5dd6b4fc26c57d3352d0d 0x5223)
(br 42
(k 9 14 0x5ad994e4a08b59872829889790b09c9412dc346cc9b157c54cef216eeaf2322504d10e35843e4b88cb29217a47c2625e972a0857cbd33252431e2d6abb2e524ef0f11613bd1f29c0cb304a5162688a0819c5194e779421b62d41e4ed1a25044fca99492826987c8cca626048f8504eb1f2bcabe2a64c44c5411793b410e8f9a27789c9332828589a17a55c6a8cb2e21631573ac4bc9c9dacb96e2b265d59159525af30213956c50865a92bb8bb865a928f841d595e4564ab95b4c4ef09882dcbd505b11a226232c8fb3217a66476b02af8fae683bc3fcb14cc4ccaf9422b276838d611fe1fea58cb860a1613ea5ab26882d2bb868ab234cbd54c2844bcd15045643bca98d11f4345a30ef29c31e98af22d64e4ed0d51a2a0b320d31d63bca706da9668826e6a977564af8afa9654d330afaa61a62dc598bd5dced12f0a1355415c42cc112599da32c688db17b17b3ac9b0b7099aee4f8b128254cd312305b9a23b5772820c7564c097754cef5259d12f0e332c5b8999b612f1b6af8539d6cb97b0bd9d62663ad5f26c2d69f86a8bba725a8d12661774cd5334d0d 0x5223)
(br 238
(k 9 17 0xcf14136c5046d9962827282cd2f2825dc504bb9767682bc97a9613e4bd3f12f1964e57719d196a09c618736268ca0b3a282bc9d609f32c32cb59ca0db28232ce50cf28236c504cb1a278abe17957ca989789c865a62af96a25ea09d6075a92979412ee3025646754157ced26c196bb8ad8b09493b52f1f22ae7b8524e55042827b9aa08952458d411416545058712f5e455cac84d8fa5a8a73ac4fc728eb11f5055f09994136c2ee47d412921a2ad9572b27289c862cdb27c979413b432a9c8bbab219218f55ca7524eb65cb717761d5341cab96b2ee2b45b8b597732d4926217756c5dd594e454cb1a822921aab58769330ed4e57717716ea0af61572d6a49592ee076aee5ad5b4e458d4165c0b75dd3f1775641675dced2f25653911f33aa085386aad615a675414c55f34c282ca85b89c9da0fa47d5314934454d415dc246b599526633a107734ed0d3b665dccfad62b699aa6ac8ac8ad8c10a73ad535e431e16eafa660b75dc6aad619d196afa82989de2d22c656417ab5aae30eb09814fc16e1ca60ab29b82b65e8fa4ccac9794e432d4102d6ce9aa1c6978725912fe65abe2d6ad9594c50b 0x5223)
(k 9 15 0x26213f34432cb50cb504539c619e728bb9da2f2504eb0eb0e532e1b6ce8a09d63025657957c4443d8c13b49b0db13f2eeb08728bc9d632e76ab616b1a23b4304d565d590e51b63ac44ced55c5044c4bb981394768a08a73ac1d6c0a72af96e2be2d4688ed2d62c2346afaee23e0893b57752457d3105babe2d65dd491771aaaca660b556c2d55914e3b53913314e2eeaf94954c2be658d515f2c25ba826985b9410c11832a6142224d54cc2859504daa6b5ab223e2c2a0848cb71aa246658fa0fa292a0942bb8355590c120e3ad535e463cb58b5a925e4a0a62778658eb1da1775242ee2d697a92cb8cba825a432e32e99aeeac81d697a924dd572dc346bb9b528236a674b718728216e99a6216e5045655b734272c08b72b2bc8988a090d3ac4cca9941394504ed26d5f15b0d555cac89fabe6596f2665ac5653f2ae2b69c89fabebb8479070ed4e45393354c2b4a4a82698bb8bb95352413335454d6b67454cad9977342dc2dced5dd5906aab2505790999f22d65e4d52ee196a0a62778ac89baae54c16a719594e4a08a09594c50b0f914b4bc565390b316a34499aee196a083957712f3ac768f91ad25e2ee9cabe272a98978b1996a09361d6ac9495dcab8a48bc9d6978a49633e41cabb8ab9493ac56c769632ae978759f2bd8658bca92a083d876a5e2727c8c799d5055f2dc3e4ac8ad859cb5266bba722ee4c48f97905edb95dcca9596745ddad52416a4e44e4ed07710e41d3315929db354c2dd4134c366e6863db3674759ad179266654f91230ed2dc2dcd15dc16e65a827789b8ab9774fc16aad9532b29c9632621964c48f99d5050b85439 0x5223)))))
(br 198
(br 160
(k 7 11 0x31eb48d998757c61cbcad65c45dd9d04c5695acce99609dad25e55f18f58d2f05e49dad2a78ce89daf2366bbaa62f2b58d58eb02ddab33af285e99d276bcad2afa722be32a166b1b1e6749f966b19692dc674768e52341025bb4a1563b4ce8bd9ee6990b0b5983674ef4ec29c7b8858d353c306b494f2dc5a4a7b3e6543b58b47d61 0x5223)
(br 156
(k 9 18 0x32a2c262d6b15f6044340d357caba1ab0a9e30e434c78a7a1657cd98bd2d6c58b30aba9e868c58dab82434b0b0e276cebd216632e86b2ab48c5862cbd53c34ca9a1a21a28462d99655590e30a9869a76b49de33c838ab849abe29e9d84995f54ceb5e434c858102abaeebc8c09572a417755ca99596cc5e49fa5e758cc9613e45e4c384095e7896a1de356af8c097953c1a6bbaa6077b3a2d657dcd2f5594cc2f2af842d8b2f20eb5ccbeb2a2f2bbaae2ae3562ee68d5711444d79075af2caad22964ed610eb052a76af89d88d584276654bbaf277aa60c115e18249b020ef5ac61cdb179434478b74ec4ecb59791795dc1f2c5a16ab84e88f216658a153c6742f4bd8d362c57d6716b2cecc8674894355930c55c5ec5ecc116e0bd304409a6bc9812b2181795610ab94f07791a2a5530bd9d6afaf2302b08cc84459962cb3ab2da8c08bc9810c12743c8b91023296173455ca98af8304afaa654a76059234449210ea9125eab2152c0961674ed 0x5223)
(br 172
(k 9 15 0x4444f86e85dcc10b5aee889076d441d612342d6136ab9822ee888bca0e1ca569860b5b325c460b6a6a8b090704fa2241ced1775e43556b0eb08395a304b098627c6aa762c2a786aa66af8bcb2e182b595f18b5ecc30c31ee6a83b49f2ee6545dd6b1aa9f8b5a6231665d330df8d558cab9771ba2d660cbbb3a1b63546196b1774cd974dc27eb086a8c35ac355571575dd4f2dc186ab827c27d112d6df8b58b3a6653cd50889da53c2ad6b5dd3f11108896e15a2255708f14e60986111182618f75ac53c7b95727c29c7b860a9e5e4d54ec55d5334c6ecc88bf8a7aae0c127e8f97958432e4c4bc9825dd6b0a12e214f2fe5097e63cd5734584ab97f1611828f8bfa6205f98f3048d102355796d42fe5ad1f09720ebc8a7979284ad02f5532762fe9fa0e1861aa19778cc34ec3553f2ee54d6b13b1da2f26196b0ed26e5e4294d154d5716b246276c99830ab9a2a9ac2ce9de11a2e26048f8cb5ac30c196b8a6627e68b3a16e59c64d375844dc584568c5b6aa79cd0e56746d4b0b2a3264ed7955d0b 0x5223)
(k 9 17 0x5ac2f2bda962ee32c186ab982a7855cca85b95f1872d6445773453f0d31a218b34c32d0b0af93a16e6456b0ad346bc963216654c31a6c59876ccd198757c57d7925e3168599510b63ca755c3ac13e889a63dc57c57d571573bcc30d32223041b677a0e68aa69d857d114cc57c316afb46061aae6755f2224bd79088abe998bc8d53bd4b177028c699829d91f5ac1b74c4bbad6658bb82dcc15ad930f9060a766185b9a532eb585bb6609f1866985696ebb8b59773542dc5c4d50a5304d9a16aba9eb48ab94b29e2763169f825e9fb166055f086af6a796e16e276bc91f3bc4ec63c9daf618b2769fabe2d2a99a61574ecb5855d3b27e5acb705a9813ac3e468ceb1da9d8abaa61daa58658b753d5f0b5953674ef0ab8cb53c344a7a7685bba27631e53c4bcc796b4fcb70d5b161d6186728ed4ec1da9db0254ca582dc65a76a7abe1e50a724214a68b3a3b53b29e778a79370674bc982778dd4ed0b1540eb1969daae2be3fccf876b0258d4b0c11872be2be5a9d633c71a7e26e0af9da2d4eb4fcb70af9573ac718bd996a78af8af8a796e11eaba76698a7865a768583043b455cc319f344b5b3a9d85ba9e7791a10b2be63d571790305ad24cbea9e12f3acb519d3b53b01caababe468a79dea58778ff3162c65acd107fb16c3868b2a23e1a13053b53c5c45c47452f674ed0e318f2d6f09812d53f69561 0x5223))))
(br 190
(k 9 16 0xe34441eec5885b3a1861867790b5e465c5e51112f67413ebbaae25e444a70bc9b15dd572b41deab98232c17abda2261a9617738c72a661571871b36559d1575e4d10ff4cd5b5a40c3445a716307ba76608694af85eaf2758d29793942c6549c68889d977216abad2a78778c51571ca58da51a56046acd2ad25b8c51de5ec3bd0b4ec3bab4842cab9ca30467cd198b604c3963694182d28394cb42d7b53c29e3ac69d63314604ef52d611072f6222af9610ef05689d0e52451115730455d7f2dc2dcaf89d9de838694ef14b57cbdac261855cef053c9f19e889072ae4cd5f072a665baee0e50cb4ed5742d5915915f5bc5ed5b0f929e0c315b5e430cd9b0eccaeeab8186ccade6049087c8ccaeeabad62ee4c4c08718f7302394a91362ae5b8c54bc1da5bc1a297ab61daab959664382382b79316641466945dcc35bde15ac2ee0c341cd0af6b59590449de564ca98b55d2105bccb1c15dd6b2be2d661c76aae18661cb58538c339476a5ec0b3a33a0dc8aa90af6242af855cc0abe2f655c295812dda50af30e3b4c5584244ce8dd0bbb2e5641da3aca95bc52c758e31773b4c38b58ed5ed5f062aee32aacaaecca22a48162ca9d616b0ed186b9aee7783ad2f18618a3acf90b519e30d776cc5dcca8ca91130c1c6ccad661d7b077b5636c2bce31793045dd8742c1865b8bd8cc98677817a65cb72f676aee32a85ab21862f29d981061af233276aee1ab3b473599564c3abe0ed5dc5dc664eb3143043aced332bd82f2bb986778768ac95e362bb86c5776ac35a6093315ec08bb861acecc8bb8cf1823ad7957d4b1570609de3e4c50dd1de4dc5dc559ee1814dcc10c12aebc98765c444c398157c4449b8c15ec1b32bcc3862982778bb98738d0b53d39 0x5223)
(k 6 9 0x2b65aca7ad229eab85a4699aaac8196ad863ca755d690d32ae28cd33ac38d975e454c5a8c316eac8759590e35a57b4e4274a7a5ea093f204528c90269ca3ac912dc1872dceb31561 0x5223))))))))
(br 174
(br 117
(br 116
(k 9 17 0x1fe2fc1367f9962763749f19230658c136b1ab612a6044ec58d7707360c7d32412a648bb565732ae282658658c20c29d8db0a48659972c4648fade8a4941694648b1b2ebb8ce97360c162649971ba9d8db6542e625c58ccb5dd592749c83f8bf07f1652820e6bbab66585e8b936c2344a99e728508b90b936c912dc2c4a096507d19628232a7f832d732e49d09709528c605b333d770a313a2dd831b62ee32a788b91776053b0cf13aa9854ccf1b69c84383e83e8954ecc096e2767f89d9720eea996a057b66bb857aca2ca6d93b03eaee60c9d96e4898a0c54ec53c3953b60ca98bb8b70b713eb982ec9d54cc90bd32a37a3e84eab2244244b936cef0ab9921c127c18c3947f0e516acb891366196ad96ebb8589972ae2dccf15336c2c643858ade2f2ab8b71870b75dcd9ab613e2ee2724f8ee2caab85dcb28ae27c589392dd974ecd302bd5733c598b51761a65b8db1652926283fc19d3b0c3aae4faee13a13a69861157394b720e5c82bccf0af1bb2455713f276439070d32dc428658b70b134c1165e99e2e4e50b713b16e6983146d324b560409d32577107181196bb97527c23417a469ca2ee4889f2dc21c32cb709f34cb55655f 0x5223)
(br 156
(k 9 16 0xb10a333c26aca8b505791a598af9426586d85485196e6785b95734ced0264b11774fcb31425d462c1c6ce975744674cb1f422228c5b854996cb81f4cb1b6778c5a6a2f262c2457734dbd15f18665c5d4cb0b31855d58b033d775d4306afa7e50865c658e32ccd3564bd050816ebc99e3e85d4a132c6984b833ca916e3eb1608532c2c4d32ccbd2e466439c48c3e83e9cebb860d974ec2bc2a5570a34ed7d0abb661a4adacade89f9751352be5dc2b65996e30a33a6f57f2ea4789939c1971dabb94617728dbd33c2bc5bc8f32e264276bb8b128cd324420436c204e723c5189a8a3234246678599ce5b8ce932244db2ca6d90230c5085cca333c204204b739c7044ec73b424c8aa19e1662642448f39cb10b11320a139c268b12ca409961ce19e55c3b46da0e23c6313215e658318cb2a45f4b11a417733c5fcbe9cede9611f59513b0d31ce2bc27e5bae64ec9115215e1526997532c25c2b67399633cb52e4c51351a61966284d454b32382665a52c218b59460cafba21d12a5776746cd7d1f418657cbd94219930c429320b3264d3564dd 0x5223)
(br 136
(br 114
(k 8 12 0x13b1a65ec5cd3516e13513529cc31530a728cab9a61972a4af8aba6a67853d350cf2a6ab97e061a9e3069f94e0b24d89f97e5bb16196548b73162d4c31c12922d4af93533c65c61d8b2920a9605c12f465b06738b72a636ca90ae5d4adaee16ec19532f414e65d3b29661b3a3e852c53caba6a618b709f96a1ce30d4934c53ca59964782a42a4db16e698cb056cd339cb504d83534c56cdd16a4c829d531532445b84c891234bd0739a629c5b8bf2c417ebb97f033a96cb865d3b2dcc32cc2f44c834cbd60413b26ad78abaf6c08cf2c579 0x5223)
(k 9 18 0x13505a4ef14f2c65b99626c7d316382478588c32841b15d4bc8c1b327787793565469812abbb2a54c9b2bee884589188f08f30c449de2fc508bb936de8d89351793bc3f8d31365c9921b15c4be8675b12e23e8cbb32276b4860c9a8fae881625098b0fa18662c50b2e2ccb70bbaae1f4ce8cb96635ea7a6a2ee69b2a3163324c85bcd32bece861942ac9ba0af9962b6699665e433a309425e8af850823450ab26585c4cb1f4bd059ab2698255810bd96e1369a84d9661796055f1f4c9054cc913e4d88d1a65c96a08b54c58cc313f0cbaca33a735777d427ec08da3e83b86d15432ed998733a5ed651f429667c7d30c2fa61cc099d2b64fc7d5ddbd02749530cb28cb9872760cea6a6184dacade9691f437a704b48fa0de0ae3e85a2fcadaeeca8698bb8bb97117b22dbd1974fc38d8717d1cd605631f45097a37a5243258715729e4ecaf0bd34c54c61d8b58d6d18117a0459c62ae4d8b316e64856cc932c57ccf1f4b118105999229e362664ca95f58ccb1f46996a15334c36c6996d65411e5389b1c6053a764f4d32cd811772be2eeb699e76816d8114227416c7d0a10c31424b86596eb188f1665c9520b334c6784a94b30c27c5d45cd3f1c635eb1aee15e61cb19862a61062fcc336c59854d8115316e27cb334cbd0a926a0a711ec09a65a8598699c60fa679622c636c1524d58b16e678d09422cc604d32e491 0x5223))
(br 131
(k 9 15 0x58cb75dcc18bba7657cbd058d3b2dc5ccad963059a7e1615056360cab9665cd7315eb096316e132bea764d429d5339cc513515e2ee2bccb0911321965486596acc98705fcb0b0665ac66189f861a6a0fe30cbd0b32b65b8acaa6698b689b1721529a848abe19d3bc4ecc196e2a5a52849a850abe136b6850b1634e3dcb2af215f2dc6989b1534d4b32f4091674b0a761365853f13b306a08654b6b326c469d6354c0de4889b594c536c142a4861cbbb3a1cec597307d3065dc62d592dc6989d89d8fabd85ecb72841c44c98a33a5655f2744fcab9530d31835ec605356bc0e25b95f2844ec7398a276306768db0d357ca9857c9f1ce54d3516ece9526e85ccb29812da9f82dccea7a16e9b830c59af65b54915b27d7716536c2dc4f983186af87b98708519d2f5351a626ac08b9ada2da6055f54c0b51c461953714524b68e2af24c85cd3f16d61cbd8b99537dc1532a49913a2da4297ece84f99d56c26a3e97b0ef5a45e4628c316a5c96d13f605614ecc9 0x5223)
(k 9 16 0x3bd734fca78c98bb8d29ca9d9735f418a9db0218a1a5302392bdaee9d86e97918762c4ecc50852cd730c50c52cce758c2e69d8ca9815f4bb8c0af6a481ce629222925aada1a32e61769aaee48cd98bb98113d27ec5abe2e6176b09370bb4ec5ccf75f45944d4b997d5dccf1b311e7b8b518634c6e84e8913157708f11326d5f0699ce30c9194e16257ccf5242926cc69aee4ed5b1130b134c0a739cd36ccd3873a761a6b2857c8f14e61b2eab8b684d47d33a4e865453cbba6a4e8d32f65b4dd135166214b90618b32e44ecbd98126a4c9ca2e256cb50d30919a6bb85dc738b7274614c096ab198a062afeb18b68b196e3663666284eaee7f8508c517f2eead9ce48d4926a35e5fc28c3157f3fc4f8cf1ce69c31467b2ea58868b69596755f5d433a618e8b025943dc2749f1a336664cb999e1522747298619eadaee32e5cc5cdcb32622665c29d750f75cdb30c534c69cc98d3ae632e2ea4f5950a7565b30479ee5d577274132cc8e530c6cd5b39c57c5b46556f16164cb9833a5daee62a6a18157c176d9aeea496548c5bcbd9930d3ba62ca5dce5b26ce9970ccb922eeceb4616d675b3051afaada76ab9963020ee284cf18132c32ce70d3179164b509d2ccce8ba8b52855909a99e32c7d0b32e45cd6d0b3142c08306d28fa0b96bd710678c31f58107d2ca0fabb953674296bb9535e45e4c09425482ee5b96d07d4d4cf18134c34cb3244bd0af0bd5b40d8a46578fabb8a9ab20b913f2dc7d0a133ab687fab2b985dc65d4b674cb17714f48c6182dd771865c85caa63325c4bb9975b42d434cccaa615e618beaeeacaae1360d8b2e5edbd2a425559594c91772ca60c366738b78e70a333d7726eab823d772ca33c6d85b97739d3f0cca6a26ad896354c0e755c39d9d0c35942a4db23c36c6f4cf28c39cb197732c5f4c18cf6054b31525 0x5223)))))
(br 127
(br 156
(k 8 12 0x9b2765a8ca95907d19e195234b32c4cb026cc739ced0e72e44d8b915213648b12166af92e5dc9f9672be659662f6ad85996e738ed0af9e26785793f0a30a932d970cb0a933c672d627e478a32441fcb962432d7b19d4d4e32f40b32dcce85b8bd594c719e3065ec5ecb332c2b2598cf2eeaf9d208b16629ca926a162146704a917f0b162456d7767432c5785b98e33a5182b6bb98332c1876255b5fc51952e88fa2d62661325189d186cb8bb8ceb169a8c5abe17f2bd7b564dd 0x5223)
(br 136
(k 8 15 0x32c17f56d632a4b4854a7e2b616e9f9661b62c42c4c70bb0bb1366482ccb713326cc727422c2dcaf9921965989f89b1666396a7485982ccb714f4d59505b986ac86586589aafe2dcc3074afe32cb32bc654c49466e8af8b1859d4b2ee524cf0b1aee4b81f54b5a46bc59d6330e17752d9d56c292ad966549c629e62c30d770c35ac2cd5b0db11a11e5e859ccf6bcbbba23e8bd0ba2359d2ee679631492cc7d0cf186c2b7a548a499e36c5f8c32a45a848962ca84db0216615b15b2cc5e8b199ea48518db4fca9276cb8b48dd2ee1a2738af0c331c30cbf0bc986718654acafe59af60b138c52c58cb333c6d85998eaf83026e97a31c22428c53d7f374c30bb8a36745599e2cd350b30999666389f8b28fa28ccf13f12e18e598cf2ac14ea482fec59ba2cc2fd774ccc32dce5 0x5223)
(k 9 15 0xe30c539c17752c9b0cf57c1767398a2ce9a8628315632f659a82ba8dd0598395732c67297b2daa493b344345632ac39458cc72cc6286297630ce71960a49cab1858ce51462ed7333c116588991866eac25b80b9b3a549693dd3b13b36c2a4e306e8c716ed78918dd1ee1466d8e36742747898a08f33a788c513a0c52b6549babba920ed1ba32c9d96e5b432cc55856b02d4b315e166374ad93a6586597e34e27e32ead97709d37456ccf196c48524c727e5dd6b1133121495ecb3063981625335fc9b17716a29e505b33061ed5b14f2c661ccba7e6382d55b32c0b9274c7122598728ad9961965782fce528cdd00fa5895e4899e5b85c8c916e176638cb1751a731c604ba8bb32c60c718649764cd7f2cc274dd0951365642cc9117267abe29268429e7392e282c28a49ba0531a433a4b8fa3740de2eebf8d259b7a0bb25cb9013259b2a1665c93f39c6596a2b62964b851a7ec084ecb30ad97727659b024fc604604e725c1f4c099e1ce2cc56c5d0b323439cad8fa0fa67b2a78825cbb27e2fe23c5b93f2cc2cc9f9b627e2bca30af33c91314e90177274c195b6f45dcb49ee73871acaa78548af9872b658ce315f2da1d157c32d7767432d813c458caf9891892beb285ab027485b859ace15eaf9ce9e818ec09d21713025dce95cc6f46d981594788b69892ee31257d653022bce30d2b4e34eaf8598c72dce74fd25 0x5223)))
(br 137
(br 116
(k 8 15 0x6a8614cb15e788b539c3945c8e71892d6638bb0bb92e2766e9962966793608b2d46d8c197f0e725c60c83ab63065998e0cb9b61ce6393a2ecdd053c9d9ba2ec9d17f5dc2ee4b96a2cccb09133cb71590e71b65fcb30b541c6e852ce533d5f0db16e2761b62764e8d22f4bb09f1812922ee9d96613a6e99616e5784f85c96612e5b8408b50dd2dcaf025d951724e95331c2cc2e4c70c2b2a2e49d16a9c80ad966d9b2a4086547d5f4c09e220e36c3b4b308116a2a663ab6489ce15e4e4cf31405b93a13a5caee739670e7166739732aed98bb99e0b339cb71b62ce2eeb9ab29c95f0b719e594a09815ac15b39c55aee36cafa9e0b33b4ac9b316e36caf96b15f41c67a92302185244ac9122f65dc5d8bb98756c342bbade5982bd953022dcdd4ecd3 0x5223)
(k 9 19 0x2cc2ee6885a89d18634d5739c67854856d5739cdb07d0e755cdd0548ba97a918b18b55dc58c58ca933c0ab17abb98519eba89d39c0b55d4971492ccc50719526d82c56909d2c6142ba9675dc2feab84cada624baa462fe628c29492ccf1189099274dd0a4aee2be52575067a96b387388f0b49ce8683faee59d572c2156292ba966729962ae2ae17948cb52346984886782dd77584ab9a60de564374b719e5785b850ab65a9ce16b14e9d85f8af14eab8bba7a2b248c34d6b2342e42b2bb9122cc55d2319eaf9ca1ce5ac246578bb0a730c6d8b357c32cc53c4d50a915313d6042a4b6a926782dc76b321363445bac62c66589d9353145d49a97d315355d45b8599862646585b9a2355990b72fa60d632d41532649a98a3549d09e94957c525332e656cab96734c4ecaf39c181624a9276152429ba26a2dc6283385c8f239c4d4af93a1ce5cd632a4638d336c1aa4584ec8f17329253b0e18a0de6a95e0b35243553b32c264264bd0cb2fac484c9863124ecc5159354ba9ce31cf141c24633ca916717955cb58cf34c2a68382a4975dc41d691672fe54cb310756c13a4b8b32dc41ccf033c638a96f47d13a0cf166579222f254d751bd34cbd17d31a15ed085bb0a2ce699755642745e45996734c0b7274971a62bc41d5b17f2ce56cb319e629720c715e5b85b8cb9661562ce59ab233cd30b3314d539c0a9314698b39720a9274578d32f4e736c19626d7b0c18cb20e2ccad9ce629e21990549ce5ac9d85bacade8fa15e4d4274b716b34d5937539 0x5223))
(br 157
(br 97
(k 8 14 0x2f68882ec8b2c6688ce8bb1974442ed5736c275610a316e30e83a7218148c5b84e939374d30b51a62c25a4584dd1665b8bb8dd2642dccbaae2ee0971669c95265819ca90b51764582dcbb0bb12a628b52745788fac6839ce0c91763c8911aa1072a48b02d6838b72ecdb1963549d0b706aa72bb8bba46183176bba0e32eab95e1575dc29d2334cef0479ce2ee6a87397732c35462cd19995a4c392355c09b93221cbc9a25d85658d2f618a5d9aa30e58d8341cf10d396e65cbb82d59506ea9e3926dcbdaee5b82cc6e96ec082cc4b96e5c8374bb96e4c865946b08d785889912e5a49196eab82256b0972dc2f2aba466a85f819cd32f62ee5b9872ae9182fd7730e55cc28b717b5e5690c1ad2614675772f630acb92e0991f4ce93a65cb72ae16e4382fd9d29c2dcc0b0e0f24a88f92e6e82dd8707165cb3444e5 0x5223)
(br 72
(k 9 17 0x31441cab16120e5d8bb83950b2c626cb72ae16e0972dc4fce907693516eb9a0e5d98a0811da74874ac208b3b46753541c5b8312b198341cd12cce70b496e30a5b458cb72ac47c888b72d620e5dd2315942cef07496e5d8a33543f8c54fc5c8bf076a7e5b83e8ed1990da628ce2bc3a56312327417e6a9e20c1a0e444a91e259841ced10734458c5797a3547892e1e23a4a30871664dc3156d08398a3bc5853527418abe9351651aa3c9836f44e4768628b32be74b0e29262c39eceae661455d6d16b1955cd614fc1d25995e5d839ca08e92e454cab97a1722fcd5394db1610a76745b853a220bba2259b021852b6598d52ae0b3112b0844aae5b9ce1772f4589391770a747cd506d246629de0890892c4c0ab61773145ad5916b2c4222588c56042c4b94fc36c438ad99739c44476aee2e458822cb12dcb33a417e888b72461aa4485f8b714e32669c5188958416eb09aa8f82dd612ae868558b91622dce90298d38ce888a30b11cd12ab08e92dcb3394d3 0x5223)
(br 92
(k 8 14 0x48cd51960bb98a9c9a627417a699524e88f1322dc2bcd10558b32bcd50b332c2b659b2e9c8d516e55cd30ad9961352d56158ce70b093a32c4446cd8909d15e659526d85a49f92355c2a468a0e0d11b65bac21a636d39058c971465b8658cb8a08f255891916778589a62d4d53dc1a24b9da19613a598a30b31965a8c29810bb0b74e416e5893a599a6748518b311f07f4d4599963bc27e5b9a62ee1621963d96eb58c48919a621a65aae2c23bc2dd6b1c9624af822cb75a42ae918890a72ccd33542dc21c5b9a61a61fcb30d33bc5dccb3a4e5 0x5223)
(k 9 16 0x48c3bcb70ab60cb70d52ec599ce34c32a2dcd536c1f4698d539429e7b8d528c0ab3946e872b3abb83bc9ab065ec6bd632e67b9960d564c64cbb9960dd354d30bc96d3dd2355c5a45b858523077a46de85ed85564599aa0a932c5d9ba1695645e9b632e564d30f128c30a48cb0959354166738ef3146db2a9c816e65c6757732c5e8bf1667280fac18e532e658bb1666a80cebb8a716e8f8ab91e2ccd30b309932c2dcb137461c32e5b9aa27cab9b6888548a30599a22ece70e73543449186a8d160cb99de2ae0fa35464cef5dccb0e718911639ca91466ea0e16a3241ba2cd951390b5604d308b166604cb0dd36c551a1312176838374d36041bc4c873916598820b320434cc08cb4446d8d20c565404e96e658db654dd1f45dc60c658c50dd2ee698cb865aee598de3062cc8b06f6041a62cc550b332cb50c28c4869b26c096ab181aa324ab176c186e996196b18b19b628c7d6f432e9c89c96629e2dccbb261ba64d570ef41d593a439468c6d9461ee9185dce516e2d27b82dd970cfb3a284f73745dc374d30d7a9e302ad9972da12e628d7b3ac9856ce548d5732c3b464c28d770db58c7d061d932cc684c49baca85b86eb2a36c654d35ac32acc872b425e55719332e55d590cb1ca4fc2d4369a6043b262ecd32cc2dcdd604e90c48cb1526e83e8cb2f42c6658b539c74858ce7314648c48c98b30b6b4e6555315328c5b56304197a28cb1b12549b68383242a4bd16a6984f9a21d22b65a9961572ee699da37419954cc49526d855c55c6f14e2ee438ab34c2ac539960b19964b8dd1662c4b719716e6d9ca8885ccdd0d30d33a40972f4658de314db17d3b439c7d1c11c11f4b49bade86584fc64c5dd5325ce70b33c4768599a6628769b6ca87b87b99617609f2dcf73742f4659a62d5594e49b 0x5223))))
(br 97
(br 172
(k 8 16 0x8896a1ce18e509ba3246a89c8d53c436c57c6d97a1853543559d32c5a48388f9aa1aa649de37a55c8886745997a9c85da0e2e4e719d3b46bc26a5db2a16e4446a8444e731d7b3749d031d7b4446a863a4ab1824448d110994e46797a2ca17952d110ef67448d4b3bca79375fc3bc38d7755c3bd3935424423e674910915dcef34455c2dcaf9573549c9b617a4e45dd0716e2d4e70a30b532c4e4990c697755ca59393545dc4d4cf306839e215f4e45b84ea2241c1aa9093955cdd2bc17a47cce9222666a88885e4bd41c55cd52749c8ab85e99e2dced15709d444dd0911721972ce9c97a2d4e734c32c16e48c7757755c9904a97955c654cc9a534eb28a5937137296ab8bd6744dd6b354195332d7872595332c586eb4a11ec28bbb3a0f2bc8b352448cbb85989b5ed4b444e5 0x5223)
(k 9 15 0x2ee698578578d3114858de997325571232ee2ae69ae62ee41d871ba33299861c73869b3a8382bece95e33a33ab597a6a857996a082d5571250a94443755728455c55cbd15e0a93b5110b539c54d8162c0e32a51117a3548386a95e32c7395759d3d1572be16b55cb79732be4582d46e93210ec491166433c6e8bca0e69855d231075ac3c4768e35dc48c11254aee888dd61d4904d447cb7394cb08f96e738a311f2c2282b29aa0788e51baa4996b58a48a48d1525893b44c873ac216e698d50e736c6e8c4819e76b12a48c095e292658524ed39cb99e2838bb867867891a7ac09e292865c48cc3b121ba1ca3e8395892446bd9569c35ecb98720eb5872aee152b6a924d41ce17739c7d3445a8bd1aa36c654dd2ee65c5dd673025496d16e34c51859977244ed4f45fc9a867b2e2fe166cb95259c38d7752d1158c494628f11aa2227686a8b197b444e509c8ab91104597a315396cce709742ca9ad20d30d339c39ccb22432c97023cbd1aa718ab8a31aa7882d4e332c60ce99de34caf0d52c234a254c2a222222f652ccb1464b9ca16d55d875dc55c1ce8893a16e0fa162264b3b2a8882dc65b2ab09ca3121a6dea7219617739557222c08c4ada6e86a852ccb18d32ad98d996eab8c09571813c52507683e9c6548b1ada2dc61cbc8e53bd1148d4f 0x5223))
(br 92
(k 9 15 0x9a8b71de6d8718ef48c1c6cf9a757c16a748b9a4a15f4fd111734e4156698cf0e932c8d1cadf855ce31ee19e48c9993f34c2bc7b8792dc4844885794625c48cd33bc57c5ccb7394d51750e31ca1de6aa4616a2744d4e532c16a394cb2ac222718659de2ae728e934c1ee6a89e93932c3a4729a65b86a93f0e35d42ece90e934c7b99ebb89a995083969654c69de2e61cac0b0a1a6b6aa60baaae30292a6a1aa55c614cb92e17332c3bcd55dc678af89d092b4e4d9352cd4b0d309d184354793025a41a6ab9ca9e877834d8b57c57d8316930a316bab4a32660c5aada9f8654c6afe2f660d850ef30aa9860d8d0d09a6c2ace30a30aba86596a2742ccc71ee36669ae69c9ce0a938c7291f0ed41c3dcd50e318134c6d82e99e748394918db2be33d4b282658698a90bb952a59530599a636ca986389f95334c174cf2441a6a996a748548c71a227a31ce31b676a2219657c354f71071d232c4f4d31ee67857cd536c395235cc2be3154b26a5b432cd3b4a5b8d09415ec2dd6d0cb16a6293558416e36c9111f2e657ce516a6a81965a9361669e89d0599774f44f55b2a416616e99b4a57d3f0c2966a9a2211a1332ccc50db18a32c9d0768ab3142cccb2d427e4e96e16a09d4ccad96633cd33a40b54fc5493d2825989b196167504af95334d0739d630ef1d239c274b49776f439d6315e0d35dc16eb482bd251a655c8f0d3434ad9ce2ee2a4b69854448f9121c6196558728ef1ee5b838c315332aca986a8b71c6b188307ba6660cad8e50c52b6b19961964d9ce4b8558559a61a61064cda70f62dc4d82dc69933694ab39c16e3147795638d831110e71336245f95723e60da736d3f0779a215e3bccb1a616a6a8779b63b4624e548d4f 0x5223)
(br 167
(k 8 14 0x698689c63546285fd331c632d5f1333168587787b96e30618a998c19b65a4e71693068592e4946a9c64946a9c6bf885aae2ae6983dcab1a65b842c55912518718a5afec187258318335e99860cab52c1565b5890ab5fcab8be96942db332c39c6a8a59962d24dcb714910d39c3dcb76cc6998764d7718b2fe1570e74cd8b18b342718778729a661d935dc39c39cb71c642d8318b0b760cab99336d3f0d30999d22c27b8698cb5dc1d265abe5b9522dc998a318338c698c1b1658c2a5931652224e4ab9891aad996d36c2a4628b7136739ba1792ca6a8f119634c3c4db1ba0b72be3bd1139439464c859b6ab8c08cb2fe1a23bc67d5f2da5e51117709f64d571772ae61cd538d23 0x5223)
(k 9 15 0x1aa9f88d2da16e7784fcb72ce4f89e9a532e11abd84fd4b3bce71074d44d45fcbb1c634d572664d4342aba962f65cd3917b07b0d355c47a7a5b49aace7387395726e5bb661972ce55c9f09f0e92726e96e27227ccf06d9662c6296598d31c64e4cf13937465cce8c2aea55d3f354444ba9251aa1a61c634db326660d691752fe55c9c99e272272ba9570b35eda115733e60d3f39d5f0b71ee41c1a6b38b38b757c9f8c9aae4f864cc59a62dc77aca2ce52cb68ef0c72722f6ababe2da5ec5fd7317f16718eceabe9e8bf96d17557caba7e6aa4624a1a69c9752ae1aa374306689de32658c999961121ca6e9a65b8788f70a33946ec65ac61634d4b30e51d2c98c99c62ae2ccc98cb0ab8e924a4693538db31571d216a729a6678658689de1ee6e857ccb1de6a89c9a61ba4943442f4dd44459457d9d2ae6a86a99671a4626a3c65ccbb2c61aa345330bf8c62da6759338c41c6745d8e326623de334c354688c999e1a23546e9c613964cab9a6d9871b0673839cb71a63bc2fe0faa49335d4cb065b2614932cb71831467787299e112699d22f64cc9ba0e1c635452cef19e2964cce749433cb28b29aa675392ad770cb13f0e72cce9078874966658d30749e26d8274b99d255cef3241c639c5aa4a16a659a205a8992dd571d2728af85d4ceb0a1cec58ceafe183674e1b269f97319318b2e69caae18b2aeb49631a12ae6755f19d342b9a7a19355c6cd650cf5cd373550b 0x5223))))))))
(br 156
(br 157
(br 110
(k 7 12 0x31a18d5ac61862a9e528a78a7ad20c4adea78c89895ac615696f4afafa34a1da52ac206155b5ac61b7ab2857d611615ac32e6954f2c2be87697d6741da18aa78a7b4a5ad614d45ac61d5361430c6956b595810f717a578d30e93045b86350d264bea9e2ca53c7d15f0f715e9a85196e34c6094e18b09d4354f30c16e698bb0b33040f2618bb1822cd8d0c10c32757d3b559 0x5223)
(br 109
(k 8 14 0x1610b71822e58d0c3873982c695a0a1634c297a30a5850d0c19ce182c4afa2a61722b4c6ac230a62c62ad21ce172c4afa378698a990d3060f7434c12b65c99506a8c5654975e468cbc8bc9595fc2d273860ce7634be8b753cb782ed9d2ca5e5ab5fcbe85dad6176c58b584eb2a5e45e57d12eb7aae15f32ac697d2f25958730c1723142e57d53cb58738628ad1aab09532b6ca8635955942d65fc61b1a1aaca97d56420e3acc50f709d54c305572e413acaab6bc93220e61c2f4d699d05697953d8d5a431a2e4f730eb584e8ef1a6b0834cf75bc1d65cabe2de61cafacaa08bf8b91535e45ac5e45483cb6a5c85b94ac68b08c30ef1a6a9b2a0ccae65acc196f4d45bcb5953635590ef15739caf9ad5f4ed 0x5223)
(k 9 15 0x758604b756cb987551332e5e98632accaf2ab9732bebe80b32dcbe8ed655a533ab08ad94f0b75a4654d0ac25f5850664cfabebc85d85ab562bd614d46745e97d59473ad211ec29791412ccb282b49a8cb91e7398a19718a738c6ad60e72e58d35a5c8c32b423cbd6057921a6084784348f146628b59821ce5e9f20489325e813260889634b93dc2f26099d166135604ca89131423c146b0869ca32aebc98a30215b2aec08b92bebc982868246c0854cabb1a5caf25642dd41179594bd3ac604282655611615ad8516b0b56555917767416a7595b16f2d61cead8c0ac2c2af215a2d5653a45dcb0854b021d62a659ab22b22c2609770c10c53ad811592cc5dc2a675b2abca6a1571815dc48d6b5e45cd532be1d63045998b56430561634ed34c69429c6187bad615e2f5792b2de82d5952f2d6853cb08b96b4654bc83a49156c31648a8230dbd1bd565851612b25e456cb098519514f5ed5939c24c2d6c296e564f74341722bc53c86ab22cce70ab89f8c134cac9727b8a78b084aaf2ca861ab212630c112479a65c9dec69aa0eb2c2629591610e71595f455d612caca8869a356cb51a30779aaac860ac257cc30748d32dcbb8f71692ca13abeaaeb582d2de8f76143047885e8e73157d1b30e730464c5dd83366d78a1634304275853a54f1b515b0a55ac3dd69614af8bf9850d5635611bd07d65565504cb 0x5223)))
(br 127
(k 9 15 0xc097e2c2594c30c35644ccaf0c1059982564e71ba3a4282b395e185564f132c5dc30ce70c59871ceb48b49baa78768bf9ce2d66d8cb1baad8adaca2ee166638eb1da2b656431d653a4604274d289996b615592ca6eaf64d96914a4fcc69c6304758b38634bd5a4db1da0c1196b498137438c604dd0c11bab28b298e1c636c614c1165374664bc9dac48658dd32a5957b56c0db5e55b0c79da0c799d5e589634c2ace0e727a33a59d8d624624dd5a426668ca7ad22d2bd819e769c61da304bd8cb30c30db359d7d0579862d4604c15954b2a432c56418263a9e3022ca5083068696a658c117518e304bd56c56c3056b33ce90bd19e7682f55b1331976bca78cb94f14f5657b1692b62cd7f14f1669f98e738b498118156c15e6146950d60452ac22b6b2830abb95b4cc6154f1655ac254254c11332f5a5564dd2dc5e46f433c60af23b469d4f2eab385dc16ebb95e6e8608cf05998231c9f0ce9ba4697a1bac786944ea9e654cb177050aeec08274bd5bc6ad671772bc5ecbb96732cc30bfa9631a13abda9e2ee5ecc7ace73ab21da30639c65a9eb0a6a196177694ba97a3c46e836c434c15d4b284cd752f44f4b0824a5ead25059d14f3326ad7d0bd595e52440bd5a53d038d255a4a0b3a0a93742bc659c63c43acc10cb584a0b1a05eba2ceaea1896ad7d2940b51dc5b99638c6d85989d15e4fc608bbaea7385dd7d2f2888918db0e732d8f2e431c5d8ce96b29e658678cb2cc62424cc30b35dced0cb3ac27e598c19964cc2f660d4f30ce70cf1da14f32cbd0bd30ce30579c6356a79872661a50ad1622dc508e2608eb1672bcc3076a7e599bac0860ccb1c630c3c61825e98660ced02ddab30d4f2d61ba9984942f4af29e7186094f16e7a476b06169644bb95b4cce75655f 0x5223)
(br 137
(k 9 17 0x1e44e8690abb7a608b497515729e584c127a5f4a505494f32c2466195e0a9294579b62d653cd33745ac6999e0b736c698628d3654d50b28db2b255ca796e33c2ae9782d56b2ae13aa796e658ba84e833dbd5e4b297a2ae53d7d3140b55accaab22caad82dd770b75ad4f09185bad636d8d55cd33a42fa2fa5d4bd6242fa629960b330d7b3c42f40c15e4a599e5382ae8697d5e49909195934c28d5317d3142f267ab62ee564b092f2966596a0abaee32cb71b6a786d88698a2ee69a8275819652b1a5e4c08c38b59bab28558b599e2d62caad86e8bd55d2334c18d5e5235ec59cb58bba962ee37a6e8c3564605534d4e306f430d81594c78b2aee1bd1f5791811865e4bbb1a17910d2e5b3302be8c796a698a916e2e46d8c31aa0971d6bc98acaaae2ea2f42f47d1852e463dbd0aba1a2ea34c788ba98a5a86283145ca1abc932ca8588b91aa2f2628a916a15a3566645ab2a3565c834cd513ade8d597ac28cc86997ab2a8237a5d439abaaee6553356c2e4166e58594c52ad8f06294e33c558315bd0ba98a5c902d98615330c55e57d030ae09a7604605d10ba965315bd63c63c69d652b655cb385e5572cebd85e58f2b6196594beace2faab85991e62b6649863d7d08f5e461a6aa58305790c726c2e45e4c12a462454b2a04ea82c29791ab6542f26250d1b36557505fd795d53531553185135185375670e697aba8b38b3b1ec681855d5cd2f46e8c28b7055b0a69991635772fa15a18e34cb50b71a66ab2a2664c85cd9729c059aeec2973060af6b3a662ce69986ac8de8deab634ab09691a52f6ac834c5e89d2e5791a72a6c086ac6ccaf15b2c25a49d2f62ee6995943435656c9d6b5951773025ec375610bd5e535034c614c15dc2ac60aceac8614868c2b4ad9ad25843046cc60972bcb1a37a16e314c11d55e57d53ce7 0x5223)
(br 117
(br 172
(k 8 12 0x69434d0d0bb97b34ac29ba2ee2ee60830cd32dc6d85b977306af830cc194217a869ce26aa9b1a0b75dc618e75f42a66986588f27a19ebb8db1a69e92a12abe86d8da60834d3d2d416e3dccf0b79534d5750ef10a6d85a8f732c32ece8c7842aa68688696a2ccd302dcdb2843a4cb1666097a9281a67496a2a65cb2a1b639cbb86e96630c604605610b519d305730c15bc39ac586dae6baa6a16e30c59af63322d438d3f1733042d423cc12ccbaabe17516e136488a31532ee59865cb3264bd0c0abe166b9861ade1ceba8baaee5a86d89f17a2ccc134ced 0x5223)
(br 192
(k 9 14 0x17554cc508697d315570b297d5ec56cb726a10754c4357716555cad9a61ce5f4c51752c25945f49eaae16e4f55b654b517715f246ab85e8c118a14e868b554c1352f456cb71572a68698a18a609ce2a671aa65bcb99612ca31ead95f0a998a153434c129c2a655cb295f2f4628c795b15b57c2ea60aa68696a67af217731473839db32462ee39d8f0ceaeebeaae0d32f452cc514b305650b717733c21a629ceb0863c34cbbb666782f58f39c65c0b7434c539d8356d25034cbd1ba26a629e1073abe5fc9bb9e664374bc935305530c525e27a6ecd31a33044f5990de95e34c608e24dc634314bd5e5570368673145a86cd772ca18a979732462eec195f2bc2cc6784d4dd68cbc982a598606194e30673abe5dcb98c797b16157c2beb0ae60e75854b4fc57d6f062b663225bc41d734d414ec697517539c17abaa0eafaa619733c5dcd32a657c39cc50b710d0e724c39a4897a628a99a6baab60ccb2e4d4af99e3326e8cc98a31e314afa7e1524d45dd0d11e2a662857ccf5e4c1195186366a995f31e26a6286cd772be54d7934d573b416f4d5531a10c34d430ced0ed54d770ed16e4d55f1792bec18bb8c31a53067395f5f54f 0x5223)
(k 9 18 0xe70e755c678889690c555cc32b650476816eb2b4a2ca1573157919d0c555ca0ad22caadb7a2f2594b506597a2d462aea3e855d931615cca99411532d2585250bd50425ced2fa628c139c33cab862b326f4609861522be5a4ba97a718a08bd086a8218a619623b4d3244494615411a558432e9285ea82ba855d255f4a505857530a5f4c50e730c26aa98889572be718beae630ccf17918f504d31411852e6a58beaae56cb09965c84fcaf0c317d3b4bc85ca82af833aafa82b2837433c61ad2549350a10b499e5798a58415e444b294e15e33d7757d4b15f2c20b934d6905397a4d5751d15955304d52516e34a15eb0986bb861a5e0d8ac2619a357c4d5531252fac78bb8bb834d77694a995f30d690db24a63d650978434c154d8d37a37a57c6f52f5f418adeacabcaaec584d5772a62ee54d851a560cc8854d61634af8af8d2aeeb48bb8c682e58d39c2be5ca6ad59112aebc8bb89b97934ade98311157d7d53c15316133ce90a51e2ce8ab8a0873aa655c3d3148d0678f918637a33a7c98aab8a7ad229eb0afa17b1a6748be8bbaea2b6b094f13554cb50738738cb6155b2ae1a6a98bb96f1775cd7d0cb19739ca9aea2ee32e55ca0b6653ca9ad20f21776949116ab098a86830c5aaae5bcad9532ca9e85dcc51975bc1c697839cc556c63cd31575dc55d730cbaaeb7834d570b531ab9aa62aea7af225e5dc173314e754d750b50b54d4177435a5315613b595 0x5223)))
(br 167
(k 9 14 0x16e13a17a57cc11ee658c70f71672d2d58d18b5b26ab864d575f4db0dd0c71965483dd6b2ee26aa997a16a31d5f0bd42ce31811a60e960c196c19ba06b3a4d32dc4cc71aee614bc8acafa5a5b30acb265582f5596cd771b35a4d305b8c52acacb067380d3435935a4b08445351836256736c5a4bb8ac9774ccc58c685297a5f4e3069af61aa38c738d35a434d576cc38c584db17d2c265b06858c18c19ce0bd5a4e3074b1a658634f934c36c6585b9a66e8659815f55f2bc2a657ce304e97d3a45b8f732c32c888f73541123bcbd15e32cd317d0bc9690a53ddab2f4444af0c71ee659b60d30b5b1a5f58913e6d86d830474ad66996e1a617a7197d42c42c32cb75dd570b71521ec638c9886b665782bcab18a5a417a7b8d993a6592e0af2ac628444a093a65aee2c242cbb8b3b069f8658a918ead85dd9305e88f59c614bba1a4495b34c2fa2cee18b39b6c29350bc906266be8bcb8654854ab6609ce5c8698dd1595a4b390e1824b86eb020673b46eb02bb830ad3b56b38c734cbd0718b39b6d58dd28438cc08d31b6374af026a5797abb86a8c13bc768bb9a62d66e8b5842d8d5a462d7d2f26daae179304718ed135375110c512159c484dd0ef274609961833746cd850dd18ab49771215ec3146e8b48b4afe30a5a57b222e787c9692eeab93a2b259cbc85fcb3862af2d9ad2de8ac9791670b5565850c298a15a634f11952a56910d18a6eb561772ce44862ad2698c08c296734abb8b3af631ab0859c8b5a46345a5850a92e5791795f4c139cc3 0x5223)
(k 9 17 0xb98c598f17f55cbd97317b16a869aa3a41665687397a2be718b387390b2be609b631a59c08d59d8d1dec29aa33a06d8c7674ad61412abb869ace2eeafb1a1ce31c6d97a7485b86149f5dc6d8b485991a739ba9985b826a568da234638418b39b62ac698af83d99e304b32f434cb50ad17a2cc869aa73811e5fcc136c658d309197730a479aa284ef059abe2fe9184299e5dc6a8a513d21a5a9c60af99e2dc5f82049d32ca5048a1a6a82548d1854f4c115f061354184c715f2e664ccf2f4e949421ac68778c71a65e871a6a6140b72f6869aaca8658c288d1364d4e70e71aa6996b1c65a82dc9a88d3049d2ccb516e2bc10aba99e30457c5b98e748ca8c10e742cd28b735427a166868ba859b4a2cec297a739a6042a1a5f4e71854f45e9a50c29d24e9b616739c694d53dc17a6990b26a71a4a2fa26a5dce686a86d93a34a274d361473473439daf1d2c298b5d436d7d2f41660d51cef48ad3045ab0a1ce3a49d06991a4a8275851de9a873839cc71b634c9d2f58d4cc20e9a8af8ef26a1ce5b98e0af8f25d99e26a5a8ba8e716733cc13b4b909d1972ee698a119717f31a5085e8db266ce8ab996608509722fa08ace8ad13d2fa368b38bba6a26a2d2c298d2fa4ea66133614b50c29de468608b99774d441c60abe182bd83e88f166578868af96723cd32f4e70c297a1829e8a117e6a8634122af97a16a43499aee579c62ae06093a2425685291ac694230a30a608b5b165e826abb97f2be739732cc2d6af85ea6ab3817a6d93a17a5287d11a65456b3a788af8368c14d44d49d1a62fa634305855ecb59ba13a3045cc59d0705cc9d1e4604599825ecdd0c0abe679260f217f3749d17230659c57cb30c75ecbb88f3045a9ce1de2eebda222222ee2e66795a2d45cc479821ba4458b060b4216b274dd2eeb39a60d364434c60b1a18211e69b4a0c157d7d0449a60712b44483893a294c1674bd3b4c3 0x5223))))))
(br 144
(br 164
(k 9 19 0x2ee2eea795e177078a4636838d232d56d1ba0549dab699e6197506297316a61c68a7e3756d6943fc618b6a7653cacaf60bd9a229476a762da75b26326b18538b6a9e30c374568619875f4e50e52d4324619dac08ca9790ef18633c738154c337433ca55b55717d1b63bc528bb8a53b453cdd1a530261ad632a5dc3ad6d2c61775b4ff17955cb5aea5b8193564d15f4314dd11f5b430d9d1636543ad751230c49955b4c30c358c6254f55c16333c729860f733c48ce33fcad8ba82dce55f4a50b131253c1ccc33756b32c38c6e8de9ce2a6314b68585771815f46055f1535b4ed0b69daca85e8a998abc8af85eaca5b461d6f30ceb04b8b31a27382ec9b1ce6e8578a532c30a738dd17b394b798730c6045f4c09da1dab68bdb2a2f6bc85959d61ceb4ec0b9ada628bd39c648b68b0992768e517b1752da6543b4b6976b99a22d60b75ece50eb5b4c316517530eb69c67fa5e1ba1e23242f430d7d33a688dd5645cc2f2688bd8d139c5e41a23eb3a2b4f11ba61ada1791795b42ccd32f45f42658732a186b699233a284dd3ad07 0x5223)
(br 157
(br 176
(k 9 14 0x39c6a8cb05db4a55cc096e13f6946958134c55c55d5f0e534a728ed2dc6eb021ce85832d812ae779892f6be81921d6628c1435a518933a21ad2aae5ec216694bdb3a34a3ad0d64c16e32cc515a325811570e56057d5942d442caf9ca356698f70972b27b4c085685298276af62f6c983754f5a43bc6e8eb1da1de728f75bc65468d9f0b59763b57b1a32d63b43b4d3694195374315a316a5b85b9dac081a6b594e1a65a8739dac9a7e1812d47698958d8504b8bd8acb2a53caf354354b90564e529c53ce71ee658af90b3122be3bc6997211f166bd8d3216176afab2608bc96b0d12b29f8bc9720d14fc868dd1daca8618dd1723b5810dbad668d5f1a51935e45e5811833268f8c1b5ea796ec68368f69821a234669c11a5db3a5bcc10c10a5434dd11f2e58d0ad0b59b6608b919610d3042dc3fcb5b3a5d8ce95e1b6c59a20ed1d6ce98b324851811577b4c5039cb73146d85b8c53743267b8dd32c30c3746d9da176b598218a374d369419616e5d8c339c32cd105b8c13b4d32d56d 0x5223)
(k 9 15 0x2b60c53ac658e74bc2b6de9820e71debf8a795e322b58c33541b6d29930c31cac487b8ef0bb196738578bc9896f45d9b60d55dcc31f46246a8deb3aca88686d825c5db9ade97d62418639c698c49b6de99567435439cbd644910cb1a616e73b02ab8342d28c3abe608c3ab613e1c1346c49ba193344ef1773b42c634d932ee738918b5264d19f218aad82bca118a6e82d5931936f43155b6241bab58c33462bd9d32c3bc6986298b2f26d9f2344618ef0db3b5bd0af1421b4619ba1ba14f1a2c49b632c850c09da5a95a34a1da5f45acbc8da3264d8b95acd1979186d297631234a26d792a461cbc847b422f2d290a0c33b4778d29ce4b982ab817e758c33b41762bd571913ac619ba18657ca99ce0e72d6655571d665a5eb687b8d30853946e856dbd0adb7ab5853d6b2e4ca9aa0c2ad6a799618953cc88beb1606db165f56b674c38ce97d5e41de2c66d8b7196688609ce16e304738619b6bc8bf97736664c1ce315ab36664d8953c3266d86d9e2c3ada33a32c1a23759d5b46ab2aab865854d9529cc3855ca71aabc8be8e70dd5b4d118697ad20af16e674778dd65421ac2a9e1de15f1de579a221aa7b1a19339d790c29ee2dc594b7836d652ecc10658d329c5b9861970ab5ecf7048b3a634ef0b90e62ecd33556b042d7d5fcc5842d7d5e465c37aceafe62c6085d872a46bcaca1ee2ca30cdb1da2d27385d9233266986186195a6e834cef09736c214c99ce1a5284dd3056d55d59 0x5223))
(k 9 15 0x14f1831612c6618ff1533acadaca14f595570ed1a525c5d9930e5604ab8e08ba95718d355790c11d630657b3a77ab29b858cd50bc94f57c2bd7b30a1775e5571576755919d0eb1fe605794bc2b26181a2719fe1821864c9d630272a5e0c353c3fd2f0c33bcad057a9e2aec095932c55c3bcc335565073abe3141ce2358d15f614ce8afb4a0b99832bd7912317960cc31853b4ef5640e53acc3604316608678d1196468608c0aca629fe31211f30430c1da60b06738cb6141b61d669cc357c57ccb1dec6a9e58d6152c3066a9570e75ec5fc838bd96d58443575344654b696a2d616b38d6d18d2ea584d118b1a28695720e264b0b2a17ad287356b5d4142b5b0a37e2eeb5adaac9722b25c4b29ce5c4ca977073a3eb68c994a604b28bb8b196e3029195eb0864d8d0b7614c085bada5956b0ef1232d658cdb0568d0982b68b6b4a5c8bb86ad6d48caf0549c632eb1acaaba9e0ed5b43456516519d5641b62ed6b5b4c10b98639da3242bcd12dc2cc16e599a27385d9c636c05b8c15cce72ec2ecb314636cc5584ff06055f3b461c63c18ab9862862b022ece73b4214578648b298a49b0e5bac21da177062a962ece73b56130439c628978db15f60d8741c0d3594b70c539d4f3ad3f 0x5223)))
(br 120
(br 171
(br 182
(k 9 14 0x30ce3163182182619ce2b66581b4c30c3494cf0759822d63049299619e6490a0c338c6786256327e54833cf70c13463dc9f30e9a83dccb0cf304bd0eb186b896a18631468861a4a61cad1895ac2b49d9a21923449909a98692bda2f214a6d8c91ce344c12a69a986186bb8e7494324688898af1867395a0eb33c3ace730432c30d6316333c68b125a861cbb0da2d48989d9866ab3234653cc392509117630e579aa36c5d91307395a4d9a227666468cc118758cc30c15e49282b460a76182bba9e3682f258d3b27e68810b2bd3b345950db61c325250c9989704d19b32c6a790ab4830ca119917ec598731e59c16336c718af53c79c6cda10af0713052312342c3057712358cc319d04688f30ece9820cf3058b3ad350c31990c31822bcbd35432c619ce1da2d2304ad0c3294304bc97a354304cb36c33a60842cc323c30c7baf2186c385e4c58bdb3a5695e58cd14ec31265458d6b32c36c36c549865686d96b304c3a62c68d19a70e32c6c796b0eb1c6bb90b0688ed30ee2850839d8f2eed198730439c7055f31e186bba4a9e88596b53c18a738b199618639c6d8509821ee6597a1923041ce5e9b61865acd570432c16aad9873542d42c6529863b4c16653b0caa6218639d07525a50bba261b6919350cb07398a2f417a629da30427d873169a9d61771ce759491a258d3f0ad1a31771cea496a15abc8a4b0e18936d6b0d18659ce304b52d661d354c575 0x5223)
(k 9 14 0x2ee314694ac8618c38ac986c09891811255dd71675351971594d59517921648d7b61d5f2d6136d99354c426a98b160ef5ac57aee12517e32d3518a26a5e85e94e7588986889a97aac87789a98f1355ac604c516b34658c26d79624bd4c5cd5d417b18a75aea17132a604c303059d30d5918f17e604ac8c50c918aba8ba847ab2609d69a9da302302a78a798152c18a3ac33ced1871caa7b02a4839d3b1b33bc53d0b32e1d6226ba86d8539d64e8d2a9e0711f4c31973b444cad52595123175196494e7274eb2760fa618910eb29e528304c9196382738e519ec0a6a2f22f29d94f12314f5dd7b0bbaf2af8658ad27653c60a16acafa29e2c6c08c09d65d429e30d811954ed6906186d8d14ec36c56a9e495690b19c61233454f13536c59c7599eb894a1da62c3556b20e30c30cc1344186609b633a6aaf20758c357c48cd9b2ebc8bcaf6a58858c99dea7860868a0e3ac67a6e17a18b34465b9a2fe35ea78618619da5adb53042f44e8a56441863aced1a2cea6aac81a3624ca96b30c3126585e8c130c56a9eb4869cd989aaeea7860af213530d6b1775ed590b58b54d5754c58d06755f0d9860856b66d197730d3131eb499511312558c186b18b1aee1623245a9d644d955f44ec608654b524a65877aa63421cebe9531ca0e567577038afa54c1c577304304c930c4bcc78988b19861773ad254d4cf13b42d810c919d30c5a8d50db19e2f6604cc982768354ceb2a304d15653d 0x5223))
(br 186
(k 9 15 0x2b4ce8af86755f52d791797341f45683eb9a688a49923bca9864a6a57c494db0cb204e70e724c39d5314a629592742a69a854cc941c3152f15f2b2609da107196a495f2a60cb314afa8225e32c9ab020e75e5592f4eb039d251532bea0858cc532ceb0d115f3acb1a7e0a097732ceb5256d0ce892b7a9f8b1a82282af8afab22b29a80d157d254fc59ccb2b24d56d1350cb314b685b43a58926c33c6598ab58b9a5ea49fe18a32a19539c7694b0a51965e869cbd54cc550415b2d6639d20fa688b19962d62b64bce716b32c39d53315490ca876ac605298e38d95196b5a9252c39d595ec31ea0abe15f2ce738629aa2be658314cb5256d44c61cc1842cc710b26d6b12f30631ed1833cc18e36756b16b5cd5f0b558c4bc7392f31c67b1232d7d2c60deab6c497a5b4b514e0629d26390b18932c14e678c518e32c71a5e1c62fa67aeeb5a920e55dc5e8c78bd3544fd952f2ac8af8c50ef18a6a825e39d995f44bd790c4b46c68315a326ae684d8c52bed896a12f5a44bc65abe53a9617a32c216638cb9b633c62ad65b4b38738bf99633c1d20e66d8c72f42fea499685865ada18f19639cbd1895242f4738cf6b4c558c67421636c33e59cd1902394cb18ad695a18e38c38cb199e3546d81023157f1a3675ad04db3ac29965e8569850bb1073ac718cf1b65e86d8cb187614d55b55f50531 0x5223)
(br 151
(k 8 15 0x27e0b9ac61ce61d694f5313021a330ebe98d4ec5ecc1a6262d6931263463c31462463d3d4c4c5ad2b18b1af21d630c898cb61427ab1acea08495690de95a3b45e875985675412fa05fb3a75865a6215639c3fccb65c5f49da161694c55f4f55b0ccabe58cc498d03fcc31830cb63c3065e4e730d3118958c63d816143ac4c58918157d8d1312c665cc5892b1e262ce8ea99733abc9815f5690bdb1a181614ce986b8a96061a766556954c3ac5ac1fe6055b186a5867461a62afb0a1794c4af876b02be8c086653116b1ca61d813262163126286295a3a5bd5f43fc1961ca67ad6988de9993ad855bd49 0x5223)
(br 131
(k 8 17 0x1490c756ca98ac86656d302a99860e71ab32c6ad2530eaf861ace18f614614bd1b3675310cb3ac196d5adaaf96b50461c22d5b0ceada68830c65abe30e57d6d5053b063d6d4ecafab2061ada9d89dab231a898649d6a9ad22b229261815f32c738aca7661a7ab495b5ec5245b45055f19d2a65ad490c13025cc65949564c30d528227a679590c3525310c32be75ade0e71362fd5b02ecd14ec3bc6897b15e26ce75642622ccac9ce31d5f0c193e16d57cb498a75a7e1a232c5b49e89d9a2614a49861866384f4b318d2842cca533c344142af8d10524d12b56d30c1d6b682b2bd92e6195f15e6589e96d15927a2daa49862bccf234292618c499614932ce7098a82678c2898a7a186beabe0cb30c32ceb0b39962ce619ce14930c30cbf33d6d2a43ac54ca4941076a92c499e0c30cf505310cf2848f996131504ad8a099e08b33cc339c9b0c785aaa64cc9f8b4a82b697d31563 0x5223)
(br 146
(k 8 13 0x2461c6c086d8e339caf0cf1ce15b33c57cdb1bb34e739635b457c57d692c62b62beb4846ac6b6a7a2c62c659cb68c558c4ead22cccb0b339d410b196932c638db16d3065a4e753cff039d6931ab68196b4833d6916732d8152d63057ada16959cbbac6a0873aa62e216313a478c51692da11a2749759ccb04e996508bb8b698231a5f4b68c55a4e753cc3033d7728239d5b058d6d2d265a9e1776046058d1815f4bc8324b98cf5dc658e70c56056952c284b48e754ceb 0x5223)
(k 9 20 0x15f31ec2a964ec6154f0a7b0a065abe4ea62655412e216953c57cc2863c9daf657c8d17918677b1a061af2c6b3aac8c2830ace88d4c5691695641ce468af986bd830d311710b495e68ab285829c57abe5bcad898ab22d29d9de9e8b48b4b0e32a5e55927e3321a234a62a82b186280fa57b826886d9230972466297a1b639c9daf227eb8a9e3324cc30d6354d6d02f5bd14f276c6ad2372614cc8c2b7a0c0a16c6b8a216605cd17731ada8c2b4a30c30ca990b6755914f2764c4c0a6a17730c98861ab21b134aa48b484c58915aa4b7a0ad13adeab2c282625dcc35259d16930247c9db1a30a16f6145dd694c54132c4ec18a7f91304ea9258d310b49ee9d996be8988c10a098e3056307f96333c6da7eb68332ce9410db0c76f4a0ada15f675694c432d8d1312e65b453ccb30c1eeb69694ecd55ac30216b6056f524ac8be85a8b18999de3025ad0b73549072ad6a0b0a14f2ee2c62b4c71962e258cdb53cbcb122ee0bd624c75ac32c7390b2d464c0ef28c85adea78c98bcab6c48314c75ad7d5244c4778c9af62de59cadb12a0818eb5a662fe5acb50a599353d7d565bd07597d524bc898a82d681715fcaf9892f549057ca52f5412b22762ee6254f5f429e5646397d2f56b69413abe8b58858e758cac9531bd504be95aca84c4d29bd2e2282654bf95f26213131d6b52475b0a2d6acb3a0b58d24c45acb894a57d410a59932f6a7857c3ad972f615e5ed9352d792d613164c52a66acb1a1315045059514164c196858af858d5f4c4ac898b0218e39d7b5fcb54f4e9 0x5223))))))
(br 114
(br 192
(br 101
(k 8 15 0x3ac98b2a37630d7731eb795f0dd0e9615630bd5d43acb995f2debea9209b0a55d44d4c285aafa35e56a2613129c5f5572c661a92b5898ab62d632a6182b59518616b67499525590bb9a534eb09491495ac2eeb58a709714e61ade2d6b486ed492c25a5a316119d10d1d2b0b2a17d584c32d6aba762925d4b29351572ca584c352c52cbb95f0739a63bc9a8618e757c63430565744712ae5dc5dcc130c5dcab16e2ee738d5b4e22656d5f0c15ac2d6b2b06d283dd6b2ca69c304e70b760c3a55f057a6abeac618358415e5188f55cd78b0ace0bea92529d285a9e13155cb396104bc859d2b194b1891654bc6253b0b7186bb9a113163d5768d3d 0x5223)
(br 151
(k 7 10 0x2d6b299e0ed33d3d1892faa495227a5ed571575f47fa7ab29521a35ed4b098aae166bda9261824d3f0599c73fd5b0b19d66782fca355c14eab9865b8524c30524b330c769d629608730d6338c30e9885b98663abe13f31d0b 0x5223)
(br 136
(k 8 14 0x5b846b4a2765ecc318d62430a619de57c15e16a75a7e6982d6c6a7e54c54cc6854d8729d3b15330c52d7d0dd2fa2fa618beb4aa7ad21da26eab876a9654d752963049db1a674b59752fa11a608ad132c68a5b3a5acbe9861a652ca987798630a9d9da02b4ef1a69d9861329fb2a2fa09930da553d59061b0a1cd52d7d0ac99e2fc1fe4d98e2965642a491a9e61857d4f4c46995a04d9826195f14f2dc22c5ecc316e16e57ca72c43acaf8b7264264d3375650618a798d3054b33a17d30d612a61875f5571535d535 0x5223)
(k 9 16 0xad19e27a5c8eb1790e73b4214cf1d64ecb3099374244758b92fc674598b289a95f2c44349e93b2d4eb0dd2bc4f4b934c15e5a54f2924f4c309f96518617a9aab21ee9d82c69a986a9829cc309b31c28cf71793bd4f0a70c33ac2b46e88f1667386198e296678678e705ecc49cea58bba6e6191a16627a6189e8375634fca793b6944eca793d624af96e36a17730cad0ad5f454ca79ba1869e89d8c36753505c95931c67a160e715e6199d23e77ac26093b3625dcc3a7a0a73ac61d3d5f42648d0539d67685c9591da2ea8696527a5395b3acd30c30eb4345dc61a7a3b4bf0b90773acbd0eb1161624d85f9da0bd0852c4b29d626ca733c53c758588a529c3ac7d15e26c34c594eb2b24c83883583f8fa4c9866e89887197e48c7b58ca90b1aee9a8a5abe2622ce4c56317b16add9ce2f638d7926e2d27783746142cc30588538539cea785396e262458489da4289e98613516548c5c9ce30c9316e9885c8c31634c45109897a3682dc993746116509308b2f4768b28c3a7a262bb96930c5f093374a934c31e14e4d56b0912d53109113d26a988595312f259c57c953662c24f4ed58c68d4b30ccf2b44997b13d65c5389e94f26277852c8f6742f62d53d14f565350b396339c52cb191ebe858ca591eb29862fc7b8a78ce9792621774f45b8ed11a479867580b729cafa1a758759360a71ac8f9861865e53133cc155c1722927fab65642c54f2dc15677ad629658cac94f1655ac9b2a61665aca7abe638af8a796e75862424d7b53c5a8a79de5f8e3056a922645e46156b16b5953b14910d4ecc696a16b2c4434ab1592dc374578b71232d62dcad594594acb1aa78988b09930992c458cb72aec3a7a69857c57d310ff22d6b33ce9 0x5223))))
(br 165
(k 9 17 0x52430561161634b483dcd50739a21666ab1a32c5fcb0873aae61ab22f21fe2f23fc5398644c345596f5650689ce26639ccb0cb55c34e32e73a2232cbb98626258c2666f44cd8d5a43fcbcaea2c653d6544429e69cdb1fe5dc504cf3a42caa78baa62abb124d8be8c786954f625690c4a9eb28695490ff312b2831ec4a82b4a5e1d653c29e4c5b5098a66cead21a253c2445a47d30d65444a91612ea177695651a56742d4618a7614c692f5a4c297d13d292c49411571fe44ca7ac22eeba94a18930c5a5852f20999a3625cd2f22f2ceaea988ab8978ed58423cc12821d258497b0a1613fc98b3a177694cc9575948d1310ce9d60cb68d314bc4c4c117d444a90b4aae5c8444748738c3584ab8abaf2c6ab218e33c634266c2aea674cb0a998e2ea68ccb5fc4c4768989861861b6609315e55719d31a262bc8c58bcafe5d476ab229e1a25e4998ed5657d2ca88936af8658be99d05d5232bc2ac919a21825caf21ce538bc97f2c2182ab9862f2769335643a42c2608e95f455d8d53c53c5d52318339c222c695930a61a62778af93317736a674c49991a35d4beaae3325f4ce8d19315d435a16ac699d4c57944535 0x5223)
(br 183
(br 186
(k 6 11 0x37aa4836d494c5412263acac8b965ca9829255a6277869869a92d28505d10db4c4ab95957c5650b0a98cea6288814e67a623ad570bba264c47595932d35 0x5446)
(k 9 17 0x5946253d14107fb3aa489e99d594be92218535a5f49153c29eb28674e916b1feb285ed850ff6245dd654445952f5244f429eb29863ad576f442c675572a62aeb08c29655059509eac20cb615412e41ba16b25e5eb0a1a657c61b3aa48c79410ab3121b6698ef53c1855adbd33a15230d2f061b3a6ea92b2857d9d5e5311410b282ca439a62fce9134594bc877ab26a92f4ec195564bc89aab81595ad3b2ca6a89d8db19eab89e96519d56433c69aae7485495f4bc771592a61da03e952beb7a3742ca61b3a14a16a295bd06d95f2b5316154909895f67430cabafa54d3544433c1b6a4898abe1a6ac8a4a6a898ce9852fa4f4b284d56b2f657d5930c1f44f5315045ac2d6ceab26144ecacafa3469e8c4a8252996cc832d611cd131674444dd0b5b3aac8ce8ce9961962ccdd0ed1ba60ac229e445794d453c4ec7f888a5e6f56b1963a4bd0a9375492625e425e4c4a79526c4b0836d3b3542e4e9505850de9593a42443bd594446f52f085a9eab8aba6abe86753b0978e90ff67488b7a1ba9886eab2a489baae2621d65ea821772b2304bd21a1826ea9eb28be8b293b5844ec585772626583aca51bd1bd3fc2aede986292529524c52f1411a63bcc39d21d2aca7ad2897853d951894c5650a793b19544d650c334a63d3155cbc82f2ab9954ec1896bcd2a762165ca9eb081fc55ac21726a8a793111f2947f9d22c257d2f50432e674d318f3bc26ece860a16468608bc8bcb724693d5ec55cb0812a4690b305e51ba4f442d9d161725a513b57c2b47f42b59155c304abb3a9aab2c682aee08ab9112746248890e2aebc87fb4a42d4f12f085a9e65a823826b43dc6f5876145acac98567455c6986bd4f2c2c48e499d0ef30497b4a196858c5abec686559d1665e46d85ad9d32d7d4ec1723bc32d5f58457d2f0d197730d574f569 0x5223))
(br 201
(br 180
(k 7 12 0x222d6a9e16b53ca7065b3a2ca6a8d331ec68ce9966b4a714f17229c29c47d4f32d7d05bb3a2165ec295895f465421652aae1a65c959634d14ec4ec2faab9130529969d9593453d05caa69981614ed3d2e45949ea6265453c2c65ca5ed684eca513b29e12a6a9724c497b1a1852e42b6b0b2a31a98898a1a0b95853d32d41 0x5223)
(br 186
(k 7 12 0x17a599ce5b89b1a60c265a824d442c2bcd52a64dd0d292675951da15ebc865ad6ac8ce85642dcb5a825c9a358d770a08d326ab185ed415844d55315356c182bc8b51daac9d618f2ee0d32b45e9d24bd4912f56d13029cc397a6754926600c2c4b9a5e99d5256b05ead60b706d96ecb97a17a69869839cc7b9a6f5892b5630b7196c6a821bd594ca97926632a7397756531 0x5222)
(k 9 17 0x9eb2e32e1b6988eb2dc69a9e32ea0aca5f461c246c298f524be953282c48ad93d2821dac29590a4aca5f4a994162432e595491874f4a08b5ab269b3242c53c62549332564bc97d4d418953d6513b16b65c65d375642f285ac22c29e8cb86aaf2312b0a82c68b58b59352fa59416a5bac29d85849796a2c2688ac9da9e863cb51874f43756b1a2a486a869d8936c584e73061ce60cb5acaa783a579067a7a344548bd13d17a658c69aa5ad6510d1774f561505a5075b2a32a4f58919d17b654beab227ab28655655e4584ce97d0ceac25f5952ca0bd2cac49794c5b108996117753c4dca79775642c26d8cb4ed7d14f18b584769591772b25ad9d19529ebea6a05b9a63ae658db0dd33aaca76b2816ebb863cb5595a31771656f42dd3161c624ed4f5a50caaca31216ea799d322988624a518953c42c9db2ab08caaf214e19e2656b0b753c688ed052ad65e4769822f214a688da867af22f268b661b56cd6b0e72466cd4f05b8af14ec79826742dc679da30835467af22d42ee579a2366a78bb9da0db63cc125d596355718518959416e5ec6daca29e0a74bd4918f5ac9e8b5a82c4a62172b0826d4f1312bc5954103bc6d94a9d8bd98f216624b958465409dac2df9a2bd8ed29e5ac5acbb9de13753c76b2eacb1a2b614f27a5c8244d50a72d434cb30d32e46e8c11b69dac227658d490548bd0b71b66a8c14ed6502d4c1594524a70d5504c2a620af222654d10dd31aa796b33a2ae444ed19d2d653c23ced305596953f11306a999614bb8bd96b634beab226a5056705bb1e5ad5b14f54d33 0x5223)))
(br 210
(br 75
(k 9 15 0x1ba4ec6a85fc2dc85b16a798f14f5dd612b25d45dc584a7ad21aa5d57f03ad8350468d754bd5b05c93150453cac8244bd31a5b9aa2f253c05caea5e98d2dd41062d8f504a4b12748d38e48c12ee9a8e3969634acb1e4dc0cb4f5412b2bb94f13d0b34ed771663749e9ce19ea48c169cb718f0e753cd397742d610b28c2b121bac7a925dc53d310c329e5dd37179292ac830d594ed110ed1612fa3b53d26e07593132c61af61b35fc4c4bab4662c4ecb289d97ad78294cb1a22fd8f2dc85a8297ac60dd58c688b308f93b2ccb91630b913b5fd4f18556c4ec98aca564d5052963172b09593043fc6a9595d45843fc504b758c52460d652eea79593a458c9d8558b3146c79772f660d1113117558cb485bac21ce18e7fab64ed2f4fc13619563ceb0eb5dca786d8a34eda313b09d996978a7a1610b53cdb05c90d2626584d9b6738434bc9d64c4cf58c2ee758db0cf2bc5c832d4f13d2e50b38c0a4996d99ce2f63053b0d10a932d2f0e75dd131652c65e4c5862cb1afad38bc9972fe0b7179654c4afed198b4ec3045e42dc7d39d7b17918b5f435e65af6858354beaca58cb4a5e3164bc4f5312762c65f4719594d57730d57 0x5223)
(br 57
(k 9 15 0xad86592f44c98a92262af8276bf97525ead85dd3b26eb086c5652c29e8b5852a2216b594445891d26e8caac25d49ea922c22c26353b1a75242b615298a5e1315fcd52d6b285eaeaa0ac61752c2b18445635dc3b44dd751bab58e4b1a2eabdab206e94f445592ea159614ba99d1855ac6e97d524525414cc61ca095b0db594ac82453b2446a8dd1bab19732942b26e93215e3fcd12dc2bd771d65b8ff27642ca30b71775cc8f93b2e5610b91aa3fc1a65b834cb71465fa76b58b1831d855ac3fc5c93b584675591311fe565750991220b74f4b51b12f5653a414ac697519d3165dc1dae4b0aac873a9233a3756544416e988b58c73745f8ba898aca6aa5e9f84eca515b65431a5f49d1af4f4ad9721724fc505312b22caa785b96b4ec5dc9d959674d5058d415fc5056b0b2ad6a786553b0b94f4a7ac26589f8578a51aa2f45f8c750430662d4132a538b08a093b57cc34bc62cac9312662b25ac2759529e3453f44569 0x5223)
(k 9 16 0xceab29a9790cea6ab09690b916955c2d6b485c9952f2ab8bca62a785a56b17958d410749ba27e53c9d9410dd654a5172b082d6c5a222d6c88b5963584305791696745acbc9692ee2d6ce8ed0b1af260aaeacb1a2b657c44d572922ee4ec62c2e5415a41af5dcd117761c2dc5c85baeea0ac62c606596eb189daf6a085bb1605bac6a0aee14a76bcab0818f345636fcabab29e8434910dd0b32aeca93227e6f4ac9a229e5645e4ac94f55cbd0ab2ae29e5ad593040ab4c4bc9825644885e5592f414f305311493749eb62b18434911593440b753d3127a60855d4f0ff5acbd5a56517905acac9912823e860af2de97a1d61824bcff12f4c59d05052f1f4305593b41fe15f4cd314fd0d5d427e53d691635045049faca0f758d4918914f14f2764c58d10d312ca861a7ab489d8ca99d3ac8989e986a78bf19633c624b503e88d2dcc314f36d310ca996374991313056505953b3ac4c49d982bc8a7873861a9ebe9312f2a4aae09d93156d651951694ecc6861a625f5570c30ed2d252868cc3acade830da330e98a7a262276af96319537a4c5655045ac4c49daca113262c49655ecbea92978234b1b0a274635692fa26253d65444a9 0x5223)))
(br 219
(k 9 16 0x1650c8961312a795f0d32d642d596340a54ec5edb533ab58b594f30559262c686e55965456467426257b1acaaca35e2cadc9916f4bcaae13f2a653ca0b1a5253305e5572b63fdbd2260d31967587d15a3b42dcff654524ce8a99da33a9a89a8eb5e559055db12b21b11a6cea92b58abaf22bea0a62ba8053b3aca96b4ec7f8de97953c56cab843869af2a79414c413b5ad9d32a53d5959457cb59412b632aab9592a6ba832ab09592ae5387f885ab2276ab9a21a2a98aca6613b5ac654c48858c15dc5e5b355c6556153c4ec6556125ea0b1a0ff3442dcbba822be564b084ecd55057f0b718757d2f15955d3d5a43325f5111492d613129ed88c6b2a6f5654fc4bca0897a7632c4c45ad3b32a262ceab654c56ca9a222624ec0fade995444262b5996a7ad21991373ac618d8a9e1773a2d898f32298aca2625f549075aca635790b298953c2d6a7b2a16e31a98833d31654654eb4fc9e8c5995177316a78ad98b5ad3b5a5572a431263cacaf62b2bb8cc94f17b21661aca0c15646259932abe8a4898b1abc8c79891655ecbb8bdac25e4beb62075aae5b90b098977316ab9614d49b89b9351355e5592821d6a9aea29e55c625612b659c635771595d456d834fc53c2c24454f27e5643aca7ab629eab96e2b62faa782754f2f2ab9520bca46a79570cb3069d9de27653d0b5a497 0x5223)
(k 9 16 0x17227e54d6916950458d490a799618298aca27a31a624625d10ceb62ca8c48c32c63a2191625636c436d794c56513d32aa48ca8b28659b11862758933a635310e2af25945e59d19d5f4674c4b2a9d86889d97768c26258cbb95a3625b8b39313045dcc495f68cc34f56955c794312b19953321316c57b1576f43aca9941635650d1186abb122aebe830ee28b1b629eabe316b28b5b1a27eca8b2857d3d714caa822ae4ed9d2a6b48aba92978c28614bbb7ab199533a0c4ac653cab95ab284c4615632caa4b322cabe89894f14f614be8a9b3ab48a9b1a88832e42d9556ca995913b17f2eea09592a630a5854f5a4276b494f2b2c685255b1595a44454f5ec2765dd610c6ac2a797513b19553d5b1755653f0c49d23125f4baa22c79751616c4585a71aa32a7497f13d14a2e498a5e1d21866ab2e30a1493b5750cba82c697d1c458431a1225e8ad4c541624b714f14162430d2f2ea8588884897517d62d614d563031a9eac6978ce93b0d1444a080ff4f49d9953452f56c4bd5317d53d691850bd58d492a5c9 0x5223)))))))
(br 96
(br 180
(br 117
(k 8 15 0xb29a654c584ac8c797919e39d572a652ca70a91765bc548b9346738a70c6b46ab84eaf229486a9656439c978af8a915f5bd071a30a958c648d893aab8838bb2ae604b7b0e9e833a5e55757ca590725ea99861232fa5dd571772c258c585a52fe1b6bcb1a21a314bcada0bd13abe8beaf22a6c296d44454cbb8dd06594ac68a721a5b59353c152bb88f19731e6042f52f0f760c314e709b19639c678c55dd4b0e713d4bcb6ab62ca3022ca86b1e316c18c792f1ceb68674c930214658ccf2dabba7e2e210a598c19771ce4a86745993aa584294b2f5591232ee3154f14b54d25 0x5223)
(k 9 17 0x58415f44c58d574f4b68aba9e6885cad6056a0e25cd12d69d8ab8659574f4a789d94a2aea598629e998c3828d3153c9986d8a34fc2c23149798e186bb96752cdd0bb133374a59530d53443442dc5d89b37465a7627654c5ac6a96ea78ab9310d129e5ad3b34c4345ad3b1fe53c988a9ab21a254c99ada26652d7509db46312a79871895ac999252a6529b67b89e8888c995e0246bfa962ecc349432d332d6478b5a3eac8595bd1816342ae6dafa1573156d53c2a455d6f17617934c8b069ad6538919533462ae3465b4beac25fc8f08f5ac8f85d98a0852deb6af22f22f2b692e6885dd2318634c32c69b26a7a7614e5ac52d330be98d36d4f09e89997a5b56f0abafe5acb79b6618ab864d794ec6342f56b53cd34c4ef0314b30b329c89a623fc5c87f88994e9d8b6aa613a58cb29770a957cac8cb4f45f5bd30a5e4b28acaf6222d182ceb1979346c08910cb4c48b52c1a122d572f29d95330c27627658d3d2b619634cad13d296be8a5aea5c852d1314b58c4f5571794edbd0ab98a152bc854a7a54c9fada27e4ecc9861a96ac9a21833fc0d6b98c788f2e42b65c96615f2cd4b1fe1811bd52c7130ca9ab2928b688390e1072eaac95e2be5ec929752da7f8929072e46345d498a220af5d463cff67430c44ccb18f64d7d18b494196af8afa4ac2a962ea2da61aa6998498cb26654c2c25b49344c5ec999630711333bd4b12e22254986226c9865cc6aae494c99a60972fe2dcdb2260b92dcd30c526265ab616110b5f581181494ab8929575b413c911114c48b53ce7 0x5223))
(br 198
(br 172
(k 9 15 0x1830598579deb0a961de4d57f1112965857b14b0e764d630ef5bc44cb18b09667f81365e8af96aa58354b54dc2f45bcb50b53553b26a2a62f67393526e17b39d4b13712352c5bd3b3bcd113b13b3542269d9530b3226a59ce13a2a65e9d653af20ef5bc4ec7589dade09dadec09de1debdaf21bb5e46745ed795fc57c5e4ef58457c77aaea59862ca3544dc48c69a761a25285bd3b26e618dca627785bcff37431ce95ac5e41ce6996f3a426a65d6f30270c4fda516f2cac98c0af6b588595f1930d31a2c5b4a1ce42d7b5841d23bc9a97b5fc23439cef5854b1cedbb56262bd8e734c61b162953b0c31d235652a462da5f456834a6190b6bdf70d129577077b6e64d6b0c314a14a75844dab1726d8b59933bda7057af25fc74836c4995e32c2e44d9a609339cc37dc30ca56cc1a69d96b2466ccbf55d4f0698b30b72eceb0b89b612e689722d67f87f8c29ce2fe2fe898bfb7e5dc61889aaeaf8518c198677a962ee2e55317730664c27c55cc30ef5dda50ef6cc3fcb5877aee30d974dc41c0bb55cb19b634c5bcd12f6618b1830cd155c64d6139c2fe738d3186c2877aa69d864cc096f5ac41d9d1531ceba8d798b0a5986da8afada1af30c69b3a1b635e479d6aba6a768b68971962ecb78738d552ca985d464ca5af630aaf9ce0bd32d7719342c2e469aa6748b185ece72dac18c32ee1a630cb798154d0715f07f8c32a65eb721b654d8f196b5830a73af60db614bcabe2a66996d44533 0x5223)
(br 152
(k 7 11 0xb79811ba0bd1b6b18b2ade2c624d7f05e9b648d9304d8876e56b0c496f2f4b8afa74829cdd0dd69461873b1e5a85ab122da1ceb8986276b2b462e20e95c46ea461a35c4d99ce1a75c4b79b6a78b88ef5ac1b6a7af2ab8619890e914f2d41ceab9864cd711a32e253d7d09793539c75af20eb4d5751573bd4b 0x5223)
(br 182
(k 9 16 0xd083ad6519339d253120dd1a636d3f5ac3162d6674c396523cb889d86d9712e51f4fc3fc6954f0758d34fd3b0d15cc1769fb0e86ac234661ceb30648c998d30539d6284b39769f84bc999521ba39d8158cb78b1a6a16b1262c29185bac634d3f0ed1d637473b025bd3b57c31228439d8b0e70e72856357cb3a7a0e720e69d5f12529edc993075a2264c23e61a0e2e6928afa5eb7839d131d6ba8619072ee99aa62be2bed097706d8e758cb90619ce8986855f0d190d63c595a72be5dd3f15f1771b69fb0e5e4eb05a8ed30e5e4eb0eb30d2f2a6246372a98b9aee1daaf886b1e2eec387c8eb58c30e5dceb2bc61c6047c9c912eb180db28cb19dae497b0db3e4758e216b36d0b30d350ed34231612e2ec76942e68698ef18632c6d868461b4a5dad61b65dc6946ad8f332e6af234667450830d9d316b58bb9235e46dc36ca918b5bc3bcbb3022c66591e0d33b45e4eb4355f18b0a13162e56b0f91a22e45bcd51c1695790db981196b591e1b63b50d6e4312e48bb177695874ec3429d96b1652d634e5acf90d34fc4eda16e469cd99935dc39264cb79b6354698dd1c13725e4eb48c36c625c91776958753d57 0x5223)
(k 9 18 0x30c4d4c49fe0c4a96b297153c5953b1230cea6a6185c5353ac33ab2a76ab861a7a27e614494494c352c614bf96b53c30c9d832ce917d39c69a9e13730c9285494b306a79d6e68ab8979534dc30cff16b4fc9d8748ab9ce34d4f704c498f2f6c79d61d65cd5f1735ac3fd4f0ff2bd3f03fd8f4fc8598958c11a6e96b0739a734c6ea9e9d8698a79f21d686863caf9d667aae54c44c6acff1d624630a768c29fe2bed291a1f2c48ef52d6101de619a6a78a79ce29e758ce95752c0eb44489aa619eb595f11152d794d414b39cc30dd4ec2ee9285f52555c34d533ad3d60429e6d8a78cf10d32ceb0eb0659d61d653ce90aba766dabe0ff1d69f93b2dc858a9865bca53ccf9811d677ac22ae2649285f5572a62e2af8afac22be6d9d62c244cd10b0a76604ef1813a53d29459c5c56330211158d79039d631633ac9daf2222c0aa61ce5ad4f06bc50a9e47c8697316359d7155c53c196a7868a768584b96e2d653c568eb30212a2b436d1f1669d9a61d239c2f269a76604ef1a53022766055f14f3bced0344974ec276aba9e12619e418c59d62ec3fcb318f2d62ecd34fc1feaf8eb0c7abe738afb4a30258ca7b123bd4b235610ab9ce1ceaf8ab94b16f54c62cc0ac2758c0aee2c26053b034ceb1ce5a8604659d6386739863023a4b8a4a34463c5b8738e95ec3a50b585634f4b9 0x5223))))
(br 192
(br 115
(k 9 18 0x2da4f42cc9d9613b45857956c2c22cd3d2f2ac8b68afaf22ca5b49e96aa983751104592669c64ca9ac25fd351115f54f0bf9da1c15b461af20eb1b411e5e9860a130ca90c35dc9d98f34c898b5254494af4f45f430c54a7a5c82c661a7a9883ad3d54c5b4565652faa785b4eb27a0e26ec674de97d27ad88d196758cc30bd95a2da5084598a1d6478619221869d85d972768c797312631e5c8d307130d250c32c65b54f4d5570c997d5646f4889794d4a9864d4f5b53307f81665aac6c795f614ce831455ca13ac7f8629721a31a6c79832be5a8c1a4a4cc6254f5b40b93b56d0eb4945b54f5c413b1d6d698368c24c6991153d65034ced3264cd850d2b0a6e899b3aac8b18d30d3306759730eb4c457a7a9f8a795f2c23bc92844ca9ac20b534ab092563d851610ed1a75855f05eabe675250cb3bc18677afaac858cc30ef564316be8dd3ac69c97861ac22c6629feb283ad7b0ed2a53d05ed6730ca787594f16aab95919d0b36f4a78eb4942ee8899d5e53552c0dcadaa996124a2a676857ceb226bc9594d499863d6d0ad49417256a662c656457c27d6d3aced0eb1fe5fcbd4fc4cc3ad25092a6a1fe658ef2f40913149a96a172999252b4226af8ef0eb4d4ed52d75 0x5223)
(br 116
(k 8 15 0x5ea66a58cead613f1de9d9da54c5dcb595f53c18e76a96c28bb8b713f34c54d5f2ea8687693b6756124a14b584ab8d28b919642d4f5f40ff4cd4b29eb885e8bb9533b42665e86f4bd53c1fe999ba2ee52c9d8a593e54ced6144cd9d0ed16abe89b8bb8b199ea5a4aac852cff1d617a658d313116b4eca59161d643434d3b09b1d6a5af21d63bc63862996216c58c59a61962feb1abe1265795353c3ac6386994f4342f4e094f5f52559455c658bf1d62dc638b18cf18e3ac3acd34941533ac9d95734c778c761c0d321c839571762dd3b3b53d 0x5223)
(k 9 16 0x2ce6186196553c4cd5914f5b452c1862dd0d14662c62a9e27ec3ac229e4fd6b09daae2765854f2662b253c53c9b5acf737415330c34e2b6bbad62b6172bcaae9d8ab93153c23c9d9314f4ef0ab9364c44f4b93dcd311309a95a28c4b8a711a2cc509860c341c9b089abe5f4c48bbab20b1aae57cc30c32aeaca6a163051a0e898ab8bc97a16a509869aaa615222c54c2855730c2ee61ab22c6585134f411a918a32b204597255ac69f99e16d56cab961057d6d55c5853b30c55c2c6b08b1a7a2c2b69860855b49154c4f49d95356458448c24d613125ac4d55730d4f16b0bbac29d97513b55d1334ced15f1634eca9857ca9b0e26561153296618a98bb9da2da57d870af9da2dcc396688814e628b72be215611611862dda5042ac2b6a9e0ed29ebb829d3516e1c4c313b4f41c56d14f24616e4dcc35944f4b68c354d570a997a17aab89f9355b427cdd2a6c38508b32f49913d16627a5083743d17927a3692a6184bc618ac95327d070855842fc2fca90b6aea5089e936ab9da26a1da4d85ba7a262b684d91e5a8584b70c324626abbaaea799208f13d68d5703d29c55c25e4ec4d57731eab95b68cb50c327a56c55c9192f52d2515b13129c315771eea79960c7847acaab855d6553caca462ae585770584ed4fcababe54c11154d6f0c3aa6b18baaee2c241d5f14f5643e457c9f09330cbb8da96d33aa98919535bd574d43b4565232ae17755d534f453c0a7434610ed2156116d61c33e869572dabc8428a9aae2aebcb3a09313e56c6e4c394eabb260ed1575e48f4453b34c4dc4345e94e13f26ead8baaa616aa58a594e14e21a12a9a8a9a7a1065d56d10d314b555da319d2964d42eab0a1a5b57916d0a72aeb092f2a62da43450a7a0a985faee868c555d353b41862e6bb96525eab8509774f448c978d689f2cac78b1aee9f8508c50ceaf23153552d2533ceb 0x5223)))
(k 9 17 0xbb14a0bb1dacc979326b681cec987392eb19721ce2de6d8eb12e2ed1303b4c39760f95b4a9ade758b697216b4c49b0c3ada57863cb785daa675b1616d196758cf05a9d6698759ce3b57712512e3b56355d3505d85dd353ad531350eb55d632b69b854c55cdb1de2a673a4a4ccbc93a2a6e68ad0db1d62a6738ce9a24cc6e5795b47345c834ece9853ad533b5352621fe5dc5dce91d62d660cbb9332a6778768ff19d54c3ad774d42bd0b4dd5919f14a2624d9611315b415f6b486a622627f898aee58c17ad0875a1a58434cc9b121a558cd15b4850ed0429774cc76b26ac85b4ac8315631635b4ed2e416339d612ca0e73b5593fc2b299a624b8b28b08b93fc63c3465cceb584ad8344b957d6d19d1333b4266e697a3445b56b5640bd39d3321a1b6b5a625da7e13362c748ed0678cb4943629ab16172bc86794e7586f4e70bd16a75839d352e42e5791dab183453544c1d22643fcd11ce5e82bc7f9a25682267397a5386889f13554c44c599351de739da1770bd48c675531ce778675851a2af82a65dd9d3ac29c3acbd39c568538b93b5354942f2614e70659ce9a86d8e73bd3356436c29ceb0bd39c32c67858d7d0cb2f4bc9ce1792f4eb2d41fe638af9b635432c5f4c539c0af2f4e73bd334c54b 0x5223))))
(br 180
(br 78
(k 9 15 0x6718a1572e489854a7683850447d4f2665c96e0d2157654c30fa33a489aa1b60929366d97a2fc29e4ec53c999726d96e17a6385c85ea9e3545853b34c354c91890b95042dcd51a6659ee2ae15730cca83eaf22f2a7a7622241caba622ea2665e82bcc9494568b95642bc618b91072d64453114f10730c54d2508f2b45cab26984f49993b12552caf0b7a764f437a9295752cc309db2a30a62a9e18a27e56cab8c2a96ce8ad94f6b429661a7a989aa778ba8afac229e6d8444d3034d5f41c4c52f50434c9795349424a6595715941c4c469a226186195720e494a9831e839a6262afa826d97a1b612636ca9a0e2dc49461aae4bc52ca78a7a4a35a6754132cc513b06757752c6752f17754d25032d7752c9d9866b4a786189da9e29e30d4b5f415723c2aebb8adab2ce84db162ae97a4a9e992758928999410cb52cab852ceb49455d4f6f455d4f19629e698a796e5dc53cad9fe92853933186495070cb24a9797215b31e31e658c70b318618665a960b96945d9a654d2529eac8504ab8af8d341c97972163276839867c89994b29e5849299d50456c75a7e2c24bd3b2ae10d694c9a9eca8a5854ca7a4aca98510d5d4b912514f6557d1252ae0974954f0614c34bc44d5717544492a9629e9db7a62852d3332a53c53c9105d9225653b1ad099ab2c693d44cd539c30c1f2a5b625ac32c8882152f222c384453f5aca50a54cc0d5615bd53c6f47d0aba9e4441a688b3a176b5ab20539335f453cc3444978634c355cb5a622d653c53d610a70d1aeea7aae54c2ae9899d10b584354b094f614614a995712a157354f930d3b654dd 0x5223)
(br 136
(k 7 15 0x1bd33a052ce32b5bd33a3e89d94f5b453c4c53137aa799d31a5b4e30a983393152ce330c58ccb0c333c6984fd9d13f62c988c593153ceb2f47384ed8d0578ad31a1c6cea961fe9f93b6f453c9db2a276b69a209fb7a738c297a1de098ac62bce753d7d077aa619339d4f5b4c5 0x5223)
(br 146
(k 8 14 0x2825c82f56b53c24615a6da9e186b686594a2be56ca784356332cff058c675dc58d5717727e7f9892d65ddbd1bd5f448c7fb0237a52831d0d2eeb6a9e5e8ad8528bd53c12e6595730cc90af1bd1bd07b11ad2842ada3e97a2ccb938c53c17a32ca514f30cc53bc4349f89f98313f4bc58cb29770d31bd58d8f50427ebb858d3f4bd572f458d531530ff6954f063cb28c52facb99e30c2f4cb0b936d4b063c7d2eede97d0a54f45dc4bd3f2a653d6d324eb 0x5223)
(k 9 16 0x5fcce9850e31ba58c5c4f718aa789dab627a53c0b94f4654bca762b6a78c339c14a6194f3bcd105c9a639c1ce42d4f17e6d97a1d61d66199214a4ec98858ce744c4ecc795f2ee759ba18729eb689db3a2ca68868a7a03d9a2ce8989baca8186d1ada9d8c4a62f684ed871869e89dafa3682e53b2626742626185c9a29e85f53b1bacabaa262073a2668a7a30c36c34671a465ad4f17717d2eea7a961631867387397934c53c6acc315b344d196f1366d8989ba9db7a1861b69d86d873986988a786793616353caf37434c6d8bc871ac66197229e0e72e53b1231b62dcaf0b744c22cc33458d2b44ec4c53d0ad58cd88b189ea262c69d9a226256c628d99a32c6c8b2a13e694c49b313127659ce70c6b4a5f4b6aee34a5b4c506eaca5f4c9062b66b190b53c6442626ea9eb5996ab89d8578ff29c3fc3dd3b34455c9f9952a61923fca9af20ff4fc1fe9f97ab586c4ce8ce94a98a820a527a898ad94b3fcd10c3aae504a98cba96619c617a31e30ca9b2a18a30c9d9535e465456c5c96d16d58d3d1631fe38cb6a7e54c38cb1a966886786245ca7a18f58d6d0a59fe5b59d3442dcc797a27e2dab198aa09ce27a3141f5791b150452cbc9950bd2bea09872a6ce833a5ea82429d69787587587591f1e939c634d2996b6a8213f39c4fcef061b46758dd4ec1a6a08a097213b3ad874f415a9e8b68eb0b6b1a6542f5b10688bd5b58939d4158c4ec0bc9ce9dada689331bd0db1131632e4ce9ce17a75adaa085ea7aad8b58568bc9ce1ce3da6887158730d6d17d62424c648649866cc39d936741a2618568b197a6d8dd6353b0c38c930d3d55c36c0e7634b958c89861cf70c31a277858cdb39c6ea760c5192ce8dd0dd634eb54d07 0x5223))))
(br 90
(br 192
(br 116
(k 9 16 0xeb057a5e57cbe85d9fe4d90b0ab82ee4bcbd2be3e9362542c698afa7596e12a1b43b80da98afa5d816e7c8f22c24ec3e54914f382558bb166a5a62be8be8da23430a4a84da92769ce628bf0ed1495f4226b1889a9e5b8a585ba7e7f82f54f17d52c2d6bea924f53106d1da09ea620d6a79592acb71c42bc98abe2ca2c69e89893f2d648c97a922c64cd5f0989131795645fcd3ac67392316357d4b0b2a2648d4f11354c9b31c2ae1dc3f93e27a0ee25d3142c2bcc738c2923ac8b14b051916a494f4c4524a505854b58cf916313b296b29590c718522d4902dd135246247350b4c5752f437a4c5651596148d10b17158c57cc2a965658d0aca9686845860c525a558cb70989361564184196e5257b0558b758ca595e26255d0b4f4cb036ac25642bc6f49b12337a48a92276b285c94f0a7ae298853cb5a7eac9536342b629291a2615b39c39cb0a76c29da09169461559075ac25d53f43454c2bd590b8ab655ca9985185564b90e716f6ecc4859b261d6aba7617755cb28adb125c5314f4d3 0x5223)
(br 118
(k 8 12 0x13e27e7389189a986698698a4ac62e4cf15b2ae34c2453f1632ea4fc30c4d99214e0e72f253aae699d60ee122b099e294b70b713618ab68b917529658c5b53f2cca585ba7e2645cac2738af8c313f5b4e3071ac663858cc317544c2dabc8a1049946629d667a5e18a564a784ed5913b4f4d30b92b2678bc823c59a7e11e2cd3d34ceb4441422cd4927a2e40b0a762c275a7e2e655d3539cc515714933c54c2a54958cc30a498663813e598953ac1e49b0c712a5c8c332507 0x5223)
(br 117
(k 8 14 0xb69a621abaaae18729d612dc11a4c886ac2296ba94f32c2923889909aac661ca5ac2173525750618b755c55c55ccb2647152f09d94f56c9798758425e3e5a32a6292bcaeab6833d350c18a94fd6d0e753c1b54b49419e0b733c4d45b95339d7555c55c9f8cb58453c4fcb715b33c61a4a8698a13229e29e1f5572624bd636c44c459a222ae7b8508994942dca59355d4cb0b7058d5732c594af96ed88b28b196e1225653515b27eb68a1494284389355d44c4bca22678ad8b29594944c839d255d424ca9a0e26265865a222ccd32f44bc52d1113558455d491355d44c420ec387b98727e9794f71435a9f9531535257514918ab0ada16616161c2a462ada979111b42a427e5b85d84292628ca9a5e12f4c51126c5d424d2f12f4c4cb15f26a32c839665e8ad96116e222ab88384d553444abb0e15326d2f4f4c9 0x5223)
(k 9 15 0x2b62ea262a5858d3120eab898ab64cc58d4f32c32ccf09f9fe928838284cf55c52d2530c29eb19314444446d52c4d55706d26aba9610cb1bd4bc655755245f4899535d46f5575240f25f5311b40a2488a5883afa3ca6a0b1a222c697aca1fe9f9352a4ad135234614ad9750d19354c5570b1aae6789284cda52c65ccb74fc266a993b0ab4fd075b444c568ba9962a652c9fa5e296928ba8b1b0a16e9fac28698a2a60ad0ad4d4c355c292bea5e1612dc44c6189b15e56883aea2da12622cad1322261ccb7176ab8ba84fd8f5b458c8996e5f52f3142ca5d4932c22da585351630b6aea4d8b196130d491574ec5854f32cf91330f72eab58ad85952314a0a558c9fadaa7857ca5565250cf15e2ea2165286244c4cf14ab198665aae27a44cb68ff18916d4fc5d54913f2c6af94b4c52f09317214b5d411661977216ab886ac2658b290b14b5f49e85ad5f08517244c61aae1724f55b2a6175295495b404fc85714a55b456cb1a2612661952979927185c92519626233c054a62ab972292ba9962922f463d3f0bd54c4fcad27a838ac94f49414e7c96e444e70b93dcd3 0x5223))))
(br 117
(k 8 16 0x1fe4bcc79772b232a2f5350bb97aa483a4529312dd410b71491364e8deaae5247d26214b2b24daf65e8ab9590bd48d3512f3b420e598ed54cc91792b232c5f53121aaf83329f9362eea48978a485ea82988d9995434ad99625ea9ada12332c29d5f38c1492f476b4a1f232a97ada0a769450a6e18f2ee5e8ed5045e55f065a625e425e5e9412dc504af9da38808512ed9aae564a5996086aae565b34941af2f47d316435712f23b53533c29276823c23c911322dced39c9889a9492963e839d610e754c39d732ae16e32a54c51a5ea493a2c255d0d0bbaae2821769f8bb92f524e70c99cea9ada25e2ae5b99e2462ecb7831ed997725eb68b795b32a5dd7d5241ce3e873a1a4954b0408795b54132cc518b27e27eaf9232ee19e5256f15f50456c20e9aade292b6aa62625b44c49286790d2625e56d2b25e85dca096e564ed214d3 0x5223)
(k 9 16 0xb083b4c52dad29531574d4274634b6b2618a76a821114d4858d30659ce3b55726ee48a0ade2be1ce9aa9612514b1954fc599a22966a9ce21a1372966a95a21a92852c9ba4a28c9997a216659c613f39c858d33a424a09b39c5b50b724d10e734c5b4d50913a4b90cf0cf4d4ed5642825b8858b329658c2f4d30ad2da0c2504bd057cbd26c9aa96658c704daae2ae1f2a08b1a92b68aba1a1962b54b0b197352c52d5b1992ee525335f4c50ac97a2be868615412b6b69570bd52cd539c10a678a49922b45049a8a4a162e45799615f43419e489412f4695570af52cd538c32c2928585d96e1ce1ce32cb71cd42c610d1a96af97a1851b47c813e638a2325492b462457d4b039d99524c55f4e94c434419e56d4b13155d5f14134c9a85696d214b09675041075b54157cad95903986892e2ee2fa4b98aca8cf524366628dba6aa986884d8bb8cf0bd4c47d0c526a5c996354aca96738a982bea5a460b5a82b195f2ae564b732c31cc5098aae7182964d926126628989495f457d5919314925cb739c24639ca089f2b4869a674817aa094925e678b69ce0a5a82282b69ce55c5b5493143a439d57282699da8989a89fabe2c657c2c257c435a51995b4c50b72da68a7e7383143451139c59c56ce728265a9615f0c732c1cebe98aa582966393618e5b8e30b718e5d8c54fc6b5413a42f4718156628bb4fc17262a96738cf3b4ff 0x5223)))
(k 0 0 0x0 0x4222)))))))))))
(br 144
(br 182
(br 161
(br 123
(br 92
(k 8 13 0x196758d309f36c1321066894a2e8688ea1ce34c67ace2dc2ed7316732c6853b3445791a1a612e7396a608ac9571e61f21f26592338c55ccf13b19366c58879aee54cd309f0a954c7c9b6568155a531a2d40ba2f65eb2617a8392319b6848507ab7a31a33654d91342428458db1e421433d8d2a438cb51f256b8a2ee60c645532d63662fecd9d119354c634d0aee34260ab22a62a6ab86da3ebcaea173336c68c6b8a10ac88c88c997753c635872fae48c89c92ead687399b2ee3e5a51751711875f4bb96b69425c185a510ae2829cfb17153dad2f4196718e72d561 0x5223)
(k 9 17 0x17f306df86d9b719e2f278b362fe1bf5fd6919e73867cfb2665e5770bd95319b624a519b19b61cdb0c994a36cb71a60cf66d570af2a630e5bb561a20db694c11ab33ce753c2a65dc36d9b30eab86d98747c191344b717632d730738cf344648db18729e6e95e1a633c4fc55d7734455c214a11622b455d9d37419eb597634a60936a28608bd0dd2dc2c2d2842b22624cda9e29cdd32c2d66e89f2ec624ef0778bd969326a78d0ade6589f0db29c12e5dcef2dcd11692f20a737464b2a1b6a78bb96f3ec17ab4834569304658b7a46268738b492338cb52bc0b72f4ad0c395a698b50569b61f653cef3042bc5b8bb3262ce9185b8b0a5e6fc6854f1875ad7712f12e2eca798209f36c5a4bb5bc624428ad1825a9a24888f92f0c48cb39c69868457af664cc39ba2d2312c39b6a79369d89987d99e0e726c5fc4d8bfaee5e46ad4f33c5bca798729c7197a2761365e9a62ee15e1c6428ac9772a6509f616e525330d290aa78bf8ba94213ec389da9e5e9921831a53265bd3b53c999961532142b2214fb2a62b2ca8aca66ce82bd7f12f26c538bba66608c38b118216e7dac21f617a304e702f58d5a45859130e9da9e6e9d615a29432cdb1a61772d654c264b598748cd30d329e758a79ce31a61cc48c6987264bc96b0e7312999b65e82a44283794a2b42b48b3126587157b2f4998654a9176b59ba09fa462dcd31ce5a85e822ca316332cca85d9a65a85d9a55ac2d42d2c497a3365885a90a33656a9e6784bc5dcc396e2b254c9798764cb3aea2fe266d084ecdb07f685692d62ea3423fb3615772523065afe3bc5fccf2ee59c5a54f6cc2929184b9b6c385aafa30e146b196f4bd890528b75a45a4a792618955d49073ab25ada507f17f29e4994566c2dc694cb4bc6245b92f61c2d57d7142ec9185b8469521365e83a95ee58b38b3aa64992f1a55f59d344f5 0x5223))
(br 117
(k 9 16 0x1ab16363c53c538bb97f30632ab985cd3357c5dcafa92085584a4b0e17a2847a98753c36cafac65ba7e18729e6d8bb99e33a61b0ebb95e25c718bb18736c698ba97234a61cbb98a4c8cb0ba8852e4214ce9611770faba99215f2ec4b98a2c2524cd2dc4cc31e61d5f2ee5086d95e1692dea79774ec65982778b094f2be18610a10a2a4770a93747195ec385fc60d5f0a910a3054f3746742eac39c608561c7f19336e695830fb2ecaf99230e6685d55f32cb705bb062bcb78619792ec970a4aee67a5e10a265ab2fe10a2657b2c2d282dc69b4ac99631832d22f6c79822c6c881a65bad2664664b49823da2fe5dac60b7434c885b93332d7557c36e5ecc12c2322baaee16e3140d65b98230c2a4cb0608ed5fc658c32ec2c67699e978608284bb3ec5b89993213e0772dc57cbb284ed0991a53054f0bb1821e2388db0b71ec3048505d5a531436cbd1a63049929d3f39c17aaf85b85c89b3246d8c52642f436d872e62bc5e4af9ce538978bbb3e58c5cd6f16357c608ce8f5292c398618f17d39c2facfaee13e63d7356463d634cd07 0x5223)
(br 105
(k 9 17 0x654619e61e61e6669da1e6bc8578fb0f52dc3d42dd491bf266579570cf59cf34fc2bc0ad3d42dcbd33c48caf38d4f066d772c626c5796763c5dc5a4cc9822c629cf957c11eab99e1ea3142beb39a229c4d8684992c25c8689e614e60a7e0a93e425d930f91a54fc990b49a22c4584b90579123e4b517a5b8694a912e172c9982a79ce2e664c1eac99495d43d4b0871a92bd899abe17724657838c8915f48d4961c08712e7aaee5cc5dcc395f31264d491772be304e74fc146c493b0a32bc2ee7a8b4a76568d29ce27663cc10b48c139ccb53c126668f90cdaee304e71b618967c579773cc18a7c8b48f919f5dccd30c29e5e4f93361a526456aee29e5e4c14ec36c5dc58a76c9819a61b46146ca8bbaf20c163ccda9e67aae7781616fd772ac61c5dcc130c3055f17715730ccf17919f29c9f8971792ee655571772d2c39e61c75ecb71691862aecd8b736c12e3053b0b516e7a8b918673a3e0548ea12611e4c8a73e58b07530c58454c408618d25699a2beb189195e30e57cbb2463245b98664c57cf116b5145c89196b1870c955c7717a32a8f99a19a579620bd4745ac5e58f3d439c4d8bd1a50c497a2dcad18a7a89195e4c819ab1abe5ec2467c848cbb3343359555c654cfa3e0d5a463591f1262dcb5b0e6186fc6fd5f1ac6fcaf0c91fc11e9196b2ec1762dcf515f1de618af15364c9334449054b3e19ebb857ca921c61c15723c7396a57c679524d8c98d1116788ab8ab98757c8f9862bc0fe7783fabe2bc116478af16a8f8cf9571866799acd8cd8668ca9a25e58f0f318f48cd3b0e30e8f8c318f54c970ceb3e0cd91ecf82ed8f2bcaf87899333d791ab31eca8af9ab61c33e33ac39ea30ec78e76fd6708b18659cbb83c4ab17730dbf0b91865b8a48c30abb1e15aa49e62dccd4cd07 0x5223)
(br 120
(k 8 15 0x1690af4fcc39b63cc4b818953caf2c65d4a342c25ce355c2bcf30f35dc32d6733c068932578cf18612e5d8b7946bb8669592be53c618a797b2bca70c305dcc31b6578ab0c7a9e4b95a18f53cbb946c386d89fabe1b6a78b495e15e9d8688cd5dc2946256930c53ccf55cef1751774cc5a56327e16332c9f976132579ce10b123344648ab3bc2bcbb04595a1572bc4585f55761cb18ababe689861793346185e45a94630d570335575e4af02ed5f6256333c31459cc30c31bf2bcd139d07 0x5223)
(br 93
(k 8 14 0x6d99a30c55cf547c23e6e99e2c615757c8f986186678dd374ad30c5a8c5044986668618c4ac6688bb96b2be2d4558aba46679ea8385eca727e59cfb1da20e061a0eb79935849f87d9735dc4fc5f5772e6ac8bf9833664bc47cb9aee4ed69060a0e16e9f83353f15e2de60aee5d44fcb4a66af870cb9a162ea21630ccd19ebb842d7763c5a46d841868b2625cbbbae9d8304459a211636da30c333c768bc8ed33231e6093f33430476aeaafaae7789f85a5c30c32acef38c2d2628c7a0e47c5852f06195eb384bd0717d31e31ec8ace18663d1f0374c15f4c49695fc5a42e4c79821f62d476aeaafac62fe2feca85c99e2ea5387784c96368cc30db07c93241cb499d31467af215f19e6198219e304ed55c15931e609f62643145c89b2d4694af9da9f8c19771de2ee41c18a8395e59cb1b1e1a52645b82dd9d3746d8c14fc172609690a12ce2dd3f1755dd5f4cce7 0x5223)
(br 96
(k 8 13 0x1f62dc8f90708f9b67682bc63cb73ecdd0c392636d3f14eab86693f12e8f84593f33c2ae678ab91f25d6f0539611f66e95e20e20e57a667986594f0c3a3e53d3f17727e1bf61cc797d20e2fabbade2de584bd97917753c57d87334af18f29e0cd2dd5f4cc57c9d84f84598612e9d8428af2dcd11920af2dc9d828c5f48b2bc65a1615e15e999e62f25ecc3857aee57cc333429e4b8a314f2bc334a7a66146619b61da12ebb8d084bb4a6254f17d3366199eab9de0e62a45c94f0fb23a2e430639a9ed285c94f042b362154f69424cb395257853c979671ccc35ec2e59317b1521cc36c39a9e15e4883cc6d95e5c839986ab8558548db2fa63caf58c53c6848e95f29e2bc8519b065abe33a684af4747b4ba98d2e4634c32a533031ebd96953cb395e1b64eca78a7a3a1e629e68ccb2e44ccc355c1f6d282bcbfb4a624c198d0db64d4f4fc6245fd7d13363d6325ce7 0x5223)
(k 9 15 0x798af9deab89985b9a22845a8a71626b53f0858b71629f857cef19e29e9f9332bc9313f4bc2bc3bcdb25e2ae798979c6c384981a24cd3f3cc8f9ba33c11609b4fc6196e6e826cf32bc67a0e2ae4fc579632666d858ccf053a4661d3f38c162ab830d5712e2dc8385b8c361c5a483a664581e6ab98741c336ab8c3abeb48c3aee5782dd4f2ae5dcb995f4fcef2b430e5784598707c9161f2c39773bc61c8f9231875dcaf0a71de3cc15a579861e63bc8b41c65425d791da67aae0af1866e830d8717f18f41c41d872bcef4cc07311636cb7024c9b2dd3315726c1cd772dc2dc97156688cf0b71b6579e616e33ced0c3a922bcac9de1562bc12329d4961c4b9c69fb3a23e41c58c2165b8779863cc7187989194667861a0eabb5617708b41cb48f91ba6185196336c3bc8f9e61de71b0e18614f33ce30c3ade2de838b4aae37e5bd230ceb0e5ec61d9f5dcef2bc3cc58c4b8a315e6d8ed0cf1772bc5dc9738c5ac5c557157292bb8c395e57c28c344af5ccef4fd61 0x5223)))))))
(br 164
(br 131
(k 9 17 0x5d8f70f72f4db1a516f66c136648c361ceb0e73c412e70c22c99b3608b30c5acf31b6c39233bc5bcc393f2a67599a0bb99a30ca318718639c2dc619fe9982accd16e9f83bc8b2ea1e69f83ccff61c3bcc31bd3c4c702acef1b6d297d2ec7b8d98c7a6660c918919ee39caf3444cc4d8694c390a8e8c30bbaba7583396f1164fc4ccaf334dd1991a51a55ac60d5f7b45bc999575f45ac2d6d297d1d6f6b260679e25a84298f0f75f4c90e71a664cbd7145acc9b0e05ad871867a8b799e5a8af8db1ce3c4bd62455c6993330e6681d63e8750af1d6429921863fc579933443c4bd1332de19318f60c99b0e77830d873c45bcbb9533ac16ebb9a66685accd48c2aec38668c74cc55c4cd7734c61ceb0db19e334688c35bd9b06d9522b4648bd0c3ade5acab99abeb3a478998a90cdb3a17631cf52c42c4eb17a39c2bac49750a92144c8a50f72b4db09b1ea1de6682c4cd0f52f4ad0cd57cd30102568c9932698bb18631cf519a5a80af2d56f2c60b53d44db26678c78a734c7d4cd3c4214ababe7791661cb198e36c7386f5893c47b8558f11ee39caf0579bd1ee2ae69b8a0ff342ae8575a130e64ccf9a3785891a116b6f59d11c694c38c3c02ba8bb82bd9b5bca9864d7d246ab95f2c619f6ad8723c146778778d236c34c34da1674cd345790698af1fe7882b4d33343dcdb0b117a73845869986294574af3751f 0x5223)
(br 151
(k 8 15 0x3bc71833c33ce31e6ab8af1bace8778b58538719dec3b3a14279a7e1de30e4fcf31c63756105786ea8a1ba619f62ee27ec987057355c664c33bc5cc769fe0c185bae69f975314678dd39c2dcab97738cbb0859a213e312de88755c9b22ca7b262bccf30a3326e8ccade17368c5cd6b17364cc195f4fc2d6c98b599e2d69faea12e3cc146778f34fc718dd61cc70970f333c39d7309b14e344a78a29733ecdd0c919e11a1f69f87f8fa64cd10b5a7e19ec997a1952c2684850a1136b58704f489b5acb0b3a6eb4a14615637a6944297a16b674b706956b674b09926e8ce8f31ba3ec4b9a2c39ee1ee4fc695bd0a7b4a18aaf93217a07d9bad297971416ee2abe429870c9b0e5dc3ed3f061b0eb78c3b865f4cdb3a1621f63bc214b73243747d97a30e6698b0c3b4a4fc6698ab08b79535d4eb 0x5223)
(k 9 16 0x2c61fec39771a51d614a5dcc29a51a53ad8753c10abf8c3a9e29ed29ba1816955f0bb9a53fc2bcb1a9e57c1ce5d8af0ef334694ca9d69f8668dd18e36c3fcfb0cd3bd8731427eb582ee75a7e2d67fb0ece8be839ca7b26d28d347c33c858db17912331ce30c710b26c5797739c2e6778e31630af136469ce5d82848f9ba2ee9f8cf0bc9ea919ee1ba47c9198623e1de30ebbb3a66819d33419e619422bc16a2bcc75e52338c33661c619b68f86d8578bb38cc989f98e34c0c334d7727e6686695f1a61a653d9b33cef0db0d1987704ce87aaf29188e8bb9362bcdd19e7b95aab82a45fcf7374b79230c98be9ee58ccf30a3ac2aea7a462aeaf91e29e2deba95f0c98f733c3dc578cf0c339cdd246ab9420e755c33c334a524677831d2319e7f818653da52ba335b716f5d4eb31418e768971ba33d1f32c19a579750a122c334d30cf29467ade5ccbf9870b7b3a584cd2ee161334af1752e655cc39a677833d6f05398e615870cd15e19a99aee2c25d4c38c39612eab79d67f85d45aaee374e7066c8b30e58461d6f3342c2668dd2bc34ac98bbb0e0669dacd83b57761d5734d1f0eb0fa34c2ea3e8cf2a41f433c8d1527885dcc91a633cad0cf2d45e425d870ae9fe9187f99e688509770be8d11923e875942bf85cd5d30eb78c4a3e6e9ee3261d634c162778b717eb5b3a668b598ec385accd0ff345a508912e5fcb71a531c6e8c90b5b4a66824c8d2dc558af334344c70cd1366eb0ece8fa064b4ab58ce99a2d4768669890768dfa66668eb1baceb0e508c38ed05b99a33d6b47c2fe63863b0e7d86d8cd0c73ed734fcf3 0x5223)))
(br 157
(br 151
(k 9 14 0xff1ba30e5ecb792e14e519a214e618c395e0ed55ccb3cc2bc32e61aae64c2be7d8f34fce71930d15e43453f3bc2c616e9f9c60adb26182ab9de38c4fc59c9f9c67f9a23744fc315571ba0c113f584c51ba768c30c15e4e72ec0e18bf29d3f13f61c61d6338c4fc718629827686189f9871825f8ca9792c2579e60e62dc5a4ad8c127e64c8b0931e64fc9703059355c9f89fae657cbb3bccd05a8c1a9e2d25ace332c29eb48b58b54fc5499217b39230edbaee0b1b6ec88a94fc25cce9b71b72d425ded5a42aeb493f2ee5ccbb2de1cec99a21362dc16e5e8c90b73445aca7996518a7861cb71364295e2c20d12d25b886b0ea792e1a530ea7864d4f5a410a695952d653cc3aae189345632a4294b08b0ad6344bb374f7179186594c39530a292e3dc5b94f7b4c90bd1da53ccb19d314990e20f71f62a6ce9873246e8c399a428c38e9942342a785a54f2a67d8b498a3a6bc9821da0856054f14f186b49531a357c64d790628fb2f2a7b0ee2819a6296e39c4fd7717767453cf7584eb 0x5223)
(br 121
(k 9 16 0x34c3045faae0cd5bc5e46d86d9420d130432c25cb722ccd0568c15e4af55c04b91aab8cd1572b460af23ecd33bc3346d8ae813656ab6c38b48bba8a169304c3aba16eadb260c356caeb1231e2babbac26982bab785ed5d5dd9d0aeb3ac38acafe584af47c36c58412e6dade57865c2fd8714ece97f3acff17f2ce07dafeacb3a624b585cc64d87664675912b26256506696e3464b83acb75cc36c32ece96e16eb391f61c59c7698734c68c2646891f61c34ec3ad630eb397ead82dcdd0ad98f25c214cb906668b52dcd10cd38c3045b9b62ce2ce5f9a61a2334334b50b515b344bf27c1b6668d31427785a95e32a73aae1821821825f8b9694578b51a52d664c56c8f96a698674bf23e33a6dc3b51f2dc2dcdb15e66ac29f85dcc998123eb096716954c1b6ca8d15bcc386896b0c161c5e4c3acea28d29811e21a63223c4c99a23221a6d2869b26b5a7e0bc8d173cbf30e4f8688b52f2b786556f2bd570af0dd47c15eceace15e48c62c9b55c2f27246259572d870cb0a9374648ca9b6b78c986859b674b998718762597574f7 0x5223)
(k 9 17 0xac98929e7b9ba14f11e7b83dd653fcdb0d31a70bb2dc2c4d32ee9f8699ee7785f4699915ecc996332c6942ec18a7594e7f91f0fb05d8c333a668629d653829ca795d3147d91f34cef0fb1d61d62bac296b3bd7706d8ff23eae8b99a30b964d3f17d58ce70ef23e2f6326b4a9e14f2d65ccdb19d34a5acd34fc34425cdb5bcf707f97634e6dc53cbd9fe29ebb8d5abe75823ec99ce57cd306dcfb64cbd9831932d28f9773dcb19953ac738d31c636e64c5d991344634768dbad6ce8608d30af3245ad9d69434c7396a1de3ac6d99a1c63dc698ed1d636c8f0ef1b61a673a3e0675953bccd0b4b2a758db1ce3263746d84999a3ada50ff2d4c54fcb7060ade57c39d4f0c11a6778f70d32de1ce19a69b2658d1f32d610ce96e047a1659c6e8ed2dcd31b60b70b932c25cc31b660858cc12bc2ce9f8478a73043055f14f32cd307695f0ed59cb71821963057f0b51da5f97673824c6691609318657c5f91617e9f8f10c3335d713f3445f8ed13f2d26d8d1abe5d95a0e35e45a4cb2bc2c24b9890972d25687c8ad2ee4785a4975e4d30d315b32c196ad93f2ec99083179312af85d9ce1a55e4d3177162162b598a0e72eda30cb1a61a6738db64cc107904b9a24595b14a32638d3f049a7e065d9d20cb0b262fc2fcc32be4599a2d2176618973045796e7787185b9ba1ba918b49a31a35dc0db5a4b764c1ce6e9776945dcd9b360b728c718d361d4f0574d29a630e6da9e6086093e0b738cb19232bc5dc2dd890649c639c16eb599534c6e8db6445dd691821ba3046d86e8c134da54fc32c64cbb8bbad2688479a61a6609de2ee36c304cdb2648d6f3dd57 0x5223)))
(br 159
(br 121
(k 9 16 0x931d61d6654af3c4608a116a1a2638162e398e284f50db2e417314260b3a2d42d268867942639fe0d13fc6987f98e8681422dc5f9da31e99b3a7585aa3ead88f88f9820ed714c897330e508b98d29da1dac3863d732d6356b29a23425c53367416a3b4ca96b16b61c9305f9da8f88f95eb099a05fad6cf838cff61d6704d8cd3325bd652ee38a306306b58af6744ccce8ed2d619a2d5652846747a8ce9425ad770c133a738668b50cd3b51f0c717b2bcfb6942ce999951a233a7dad2ac8c38d08719321622e6df9a2ce87d8304fb0c10c13ec3345ccc398268b3a0c3b3a66860b4ab5b321f6c099159418167c6ad832e2c387d95eb3a8a3ae48c28d6b16b2fc34a6056b0b5645a70bf4bc3042d4d30b7344678a511f3d43442d4999a65c810a5b8bf3445a8ed04f84296ecea6666aee34a0c39a2638609ba1426d8cf0bf34d1d0b95142842d6b39a67a833c9717734c4f8bb8ed2665f88598e66b3e2ee1956acb52e61c363c9192f2eec395e182182c98c99a63c423a4cc5a9a62dc57a1a06d8bf34442c2dd774cd9d3343440932dc57b3a668fa0cf5ad1f0c119a2d4a126d57 0x5223)
(br 151
(k 8 14 0x18e2ed952d6ab8ce8c741c858ed0f733c2e65d9fe1da7d828c8507f96e498a295b64c7a8c99830c509b0a75dd5717e56ca30adb2660c5f8b9abe5d99a0f71763349304daae5199e778d285d8ed1453ed730ab68c6545d8ed58cc19ce0933ecc18b095f306769633ac6042bc7f9a21ee2ae5dad61761eaabb2a1a35dc5856530633a58463ad60852c2668e717e2bd5707598eadb4a19d5946746058b15eb08c70b0b162bd5761c39c18f58d57654c38fb5a4e3 0x5223)
(k 9 15 0x176689fe3b42f46e9d62ee48c638d31b6c38638b9976b58778eb15e15e6d99a1da049aca778af3346e8668af1732be499d636c2be5cceb32658c5a9ce628a7861cbd1322c4628af9812e62e6429da7582bce31d639c2ed733fc3accd43453c738cd0db5ac334ed47c2ee2e6c49fe23a7b8669593125cc594a123e7786396516e0e0b4ab28acb3a47cf736c37e2c6a795e1ce2145ccb2ade2de7c8ce8428429dad296e16e18a738918739f27d976759930eb0db19339c6d5733ec5942dce731429e738a79b68f9720b748cb197317339c1ceb18a319d3121a2c6a462dec38b58a3695bf3fc3bc30e5cceb19d3bca70ef344674ed0ef1da8f99ab0982050967326998e495e1a664c694db53ce70db1ce48cf71da2d619e52834da52e4578858a799e669de1932d60c3b4ec99b61262e66dabe7792318916b69c3345799e19ac78334bf19ebb869cef36ce3059cd333c2e6b59b61ea919ee1b606698e13331ca136c699e23225ac342668af31ce305dd8738caf8c3b2677a16568304af9a236c6e8e71ee344b59330f52d6699ee42c2666290b0b934ce7069b3a2e4e35dc2d617e3a6b9aee2eeaf9de2666d99a0ed1cee996723eb189187a9a632234d450699ced28b519116b694f71931932fed0873b1e31eb498709190ac49821de66a9e1c60d138c698cd65434cb50e33561b648d6353c63c858c39de9995e5baae1a63acaf8ce8db60c55c5ecd330e2160cd42c61d8f655930b09fe1fecaae61cec18c1abe5382c2654af98a7396a30657cab856466a1663c6fce716531e2e6499fe2b22b27fb06ce8334db1fe035b7e699cec58578e72b22be36cf52c60ab2dcff0f52ca6698a322306c395f59cd116318f0688e7675593127f8ab8ac9ce8587a8eb31e0c5674e760d3307f9760ff2be5d8789566887b9ba2ce42c2f4b29562dc7a9a63265cc70cb9b8e37e64c608cd62c2a4668c71763e9630bb3fcdb5ad07 0x5223)))
(br 162
(br 186
(k 7 12 0x39a768fb18f61c7156b11f0adb36d68768fb2d6eeb3278419347cb3b363367d8c7b0ee88ab98318133a2a6e6854d817141d6a99dd6d59b5e459c3263ad2f2ae47c699da25e55da37144bc8396f0c99da8fb9aa98a98c3acec7856d1f2ce61c61c64aee2ee68ba2c88d197907a8eeb3ab586995b5e45acfb66da1 0x5223)
(br 226
(k 8 12 0x31c60432d9b3dc6998719330e11f64d6f2fe5ac5ec5b8c71913dc69873b26b39e62f666ceb182306604f70eb31ec9a9e15eb78c08b89ba1ba7c83ad4f64d871815aca9a5e30e0cd18134d8f5e45e51f0c79a231e698684d35ac34cc9b0eb395d0bc9d65bcc8847cc8b26698f754d070cf39e0d35ad810f90604ef42c38d2f63d870e085fb16b5b4220e64c32c64d1f057ba660b4a1f9326c38fcb7abc864d796857112f023cd35acc3b02071a9e34da10e79ab684c3b82c78c7ba2cd8e99ab1a51b734ade8f9326bc9c93821ba38c7b8ed6057d10733610b336568839326985e57131e2f2699a3336de8f718f61c64d5364557 0x5223)
(k 9 15 0x5bc33c61cdd2de97861cb18b9976978b39a632d931790cd66464cc7b42b5836ce098b0dd59d87066b32b58c999b68436c6887a9a62a658cb299abca0e0b2b0e56cdfb4a2ca0f3594c5b4a1c1695571a55cd6b0f312f3ec779bf0b3a0ec382eec39362c6dfa3ec98a797d31e1da575570f366c31659d575ada110736c838c39e636ab992f6945757f2d62ba47c55ced2d625e7d96764c20e5758b2ae66ae21572ca668abade1656d463cb2869a3ecdb2619a382c9afa0a5085b66d997b1dadaae2ab95b15b5f4b584683ad931a666acad2af214f11f1b623e6e8ed55da50abb4ada86fd6715747c5ccfb17f61d990c997f47c5dd5715753cbe9676845fc33557342142de8b786d5771a165d576947345dcb2869aae39da537ac987f9070af3cc41ceb157344594d30d337ac78c995736d875e61530415734d9b0839a6b5869b4a1d664866c9118331e688cd992d087a875b02be8838839ee4bca7b220b5b0216b3d48fb4220e64c2ce69ad6e0b361676857d1652a628464d4f2cec88604cf1ba7d95a3266d46845c5b53a2704b5b3612f12f326d0a9e56da51675f4c17b42ec7b96730e1ee7f8c3834cef5dc2bc609875bc738ad96f2ba0a356d8747c644574738ff5ecb78c730eb383e4d0ad654c2bcbbace7b9e60f730e30ec9ad630ec887b99318619b5e4d31935ac63cb599361d670d33460eb30422c594c133433cd15e433e69ad60eb146668759ba146688c78a334d8756c684b5aba16f326cd86eb22a9a0e2de17630e63ace1ee31d6b2a6978c895319169ccd869aee1a6c78b292f165644be8c79995dcc0b0e18f1770c341c6d9de1f2978d29ee2ee32636c30db75f46999eccad60f75ac31eb5b36d08d0aba1a51532d663de90c319abe98208d305dd061982182568b29a2de8608cd6857955d9d 0x5223)))
(k 8 13 0x18634a738738658cf1feb18ef25c1da3755728c1de1de694c155c58ce305b8c355d8733439c2dc739f62c27195e6146e8cf58c2dd690c13bc30473b26326c38c39fe2b658c5fd6932661ce331c304326c7af63262bd8117958c182c7965302c3864cc11a330664d872c6428f698126463c6946698a2c6738b187db0ec0ac2758cf9b72f234abd85fccd97b39d690dd23ec381822dce771c648bd11f3d593071b0e322c69a559434a6e8c9b3634a658694af17271aae1f21de678c90c90cb0bd215c52c2758584eb1f271b027b82d265839d672de79834ccb13e7586589f3358f0bf5dc31d7f0c7b36b78ce864ade1bf34c66b1ec8a0e57d53073b261822fc2e4f75a43dd7706099a19a5f8669a61e25bcc318f39d0717757c18a5e47b9b61c6bb80b72ced9b121b332d8f5a463cdd0d35dce71770ae9ce608dd42d4f55d33 0x5223))))))
(br 162
(br 161
(br 188
(k 9 15 0x1a612ea5aee3ac2e4c10beace2c632aabaee578344e50973542bcc10c12ec75afe2963e42dceb0ed3054f035425cc152d5930e17707c97763d875c473a9e5bc2766190b3049734cc132a6893e3cc5b99a0ee61aee0cd3059305b8608b129ccd05399a699f21763045dce50ad334a555cef0b39ce3bc718579a21a23bc739821de66858ccd3ad2f0c98beac6598798cd99336c7398215e2ae69830434c9755cb79de1a673aee8f86743558d2fa4b856856afa2946559d34408d674568be9872debb9a234cb30728db2b42bcd0b3a1a2be98217f29e6d97d3ac26cbe9f27b855d7715763c63d6f2d60af30468ab216a1576c4a3073ace3dc1ee728ef1ceab98231e9cafa0e730429e52ccd9ea2b2738aca3e16752cc996f63c8d6344bc3bd771ab53c58d1f058afa31e5dd4b47ca58a59623cdcd0af0ef664644be9ca58c9709b14229c29d7767463c799a6ab879ace6687394f06a9ceb384b8be9e21ce5d8d355d1d1cd13629439ceb0d10c129436c66942328204b50ab142669ea768a78668409ca3260e542ca31762bd7d55c38c7dac631e0c13cc12e6083b9ca77aee65cb3a96177326ab8cda3e59cd31391572fabb99b2de7b95a678b38c3aae30ec7858db32d61eab3834d9b56433c69b1e0f73547a88f86a9ea6993a1e21aa7b878986344778cf1b656b1a0af15a698c983e9766a8eb4741b6608568db1827b80af2b4d13bcbb0bb1a2618eb0d139c4e4608578f72b4cf5f4078986698cf2b4186568db1593ac1864699e6083cc4591a1a68e85d9ea15a5785790a15e2ecde8fa688bd96f0c313a1765788b55c2344e85795a2c4d30bb15e7b84d8af304d56740f359caf16f2ec33c6dac62c6c3854ccf1e62164f879aee17633d8f17331e58cc39b6ab85d8a70fe2ee5acef1571ea678a99632b28f87a91f18f55dcd0c7ab2579a631e58ceb33507 0x5223)
(br 184
(k 8 14 0x1d619e7a8cb15e47cab8978c396e7b86998d30634a6a8c139c5bc738f731e9f8eb0759ced58cd9eea7839cd5a9ea587ab0e16a0e726ced0e71b61c6c7a9eabafe6ec25e738304e753cc385bcf530e838568a78679ea4b96f3dc3cc3dc8b1875d4c9a3e0c139c758a7a965bc83b1ec5833c69cef55c3ac978a59de61c3bd5715741d8f1573dc34c3bc9730e19eab8678b716a7b8ab9871ee2d5073d5a30e70f12a67b8694f718f11f1eecda7e35eb787591f61d4f07398f53cc393f1ee2168fac61b6216678609ce19a718f755d970d311d3c46e855da533454c3246e8cd53c5a90a0c953c374d516a335c50e696aba8759753b43c437ac3877a9e3b4a92b591 0x5223)
(br 172
(k 8 15 0x7686eb26ec8cd6545ccd515a2f6655c51c532ad085ac3dcb59aa6e8cd6947157d0f51bd3465f4ad5d464c2757520ec787baee60cbf97d04f9ee33c73ace17664c66975654d114b17310767d9530c34430cd28d299e66d7713f60cbe85b8a75fda30bf9ee33c34cef0c135e1767a85399a19ecda7eb58ba8bb2ee0c1326bb9de1a61773dcbb326b38738bb95e9f9f6ce86fc6553b31e66d7b0d5afa64d73060b26bb815abe97731ebdb7a33663c5f5732eed296b3423ba3ec305bd07b9673ed7d17768c31ed2ad61aacab3237e41c3ed670fb346be8d299b19f3ec67ca59a56fd7717d6543dc9fad6ceb822d61c65ad8b075aea4fc1a6b5a0ec789f8cdaea52d7f09f9ee5d583047c7b8e76657f10b5d427e47d7f2eac6ac62c641c41d575f5cd 0x5223)
(k 9 14 0x7b9b12c655c9d0689fd47591068b9a322ab8644a954c3d56b2b42b4bb8c8839d9158c6455773455c56967684ed11d16b7343d4ed76458c6e56b05d8fa14a5685d9ea3aced0eb05ab1eb18b19da1d6b7b5aa480ad345b130e1eeb599559c644d0ade16f41c1924e8ad3dc6791f54c3428e9950bb9e2c3aaeceaea14b3627383ecaf1ced0830d6f41c41d870374c13ec678788bb344f71071ce0df9e25bcd13dd910df8374af6c54b0bd8af39c679072ec41d6f10761c61cb79eee085b87b9762ee05b9ee978cf1de2f6839761763dd6f5256b0e730e1a34bcf70e70c7b621ce5d475b3297afe09939cc38d09ee8f833d2f30e47cc78e741c276bb9a236cf71d61a28389798f33c1a27ba3e036932689951da374e70738cf4bc8f873a0e3aca9645630db304578db41c5dc5dd731736bcef072aee2de0ded7ace62ccf0cf19b6bce739a20e33c6e8bb9e6c88bb8bb99e2ee6188e9b6316644e4b1e1e63dc678db66c3bc5797f31e7382ec2ec729863cd77336d79a216f17668830cbb3745dc5bcdd394394b51cd362079986d5b3a66b2a0bb986838688ce986778f70ef16e718db61c66c374e71915dced55d7d 0x5223))))
(br 133
(br 171
(br 174
(k 7 11 0x1c11790e7304adafa1ce66c718d359c3368385789c8c15f46999e17d304579cec58b7b3a32e62c639aa2d46e9162f2668186bc9de374739820ef30c674f30f35dc7195e0cd6742bc6092a374d369441cd58db0ef18e608609ce34c2fa8399d2bc30cdd5cc30c2dc41c354c130c649de15b3bcc7079a3e698609b638c3045b8c737587 0x5222)
(k 9 15 0x191675771af1c11823743e462dc13957307c8dd182ceace37a6bc705776457d2e20f167462c186d09b167430c4bd8b7057d1c159423a59db539a382be872b3a18e23e618b7375811cd5c462c8f8d397731e6859d1cd374fe82b5716f59161c2e664419adaace62c0fa728e75f4b50a99b319d5ed9132e0cd3e467cdd142b98bd9930dd0cd6d57347c33c6695919d594bab165386a91d1395f420e224cd0d31aa678669773942fa83ae61de33cf9674302394638e219667863a5e354dd30d95023d07050b9a67b16a48b714930c1caa49161865d8d30cf62daf077b5e35e67869b16cb8beae659c2cec08685675f433d970cd20e34c394334d333d8b17d25eb9b8213f18167cc709798f334a712f2dc2e6669de18e3bc32c639ca27e6d93609b22ccf15937a1c333ce52e661c67cd330d9d5ac65459c3c4668678e71c6e6b5eb88569656441877742b4d33344e4718dd1a6e6b02a786187c8991426a819e77986608394d50cf3049b0c70c70bb41cd50e50af3c4d309738c304db0b51861cac899e568608e71c60f92dc5287398272836cc10cf14a30c33cc9b827295abe8326838e70b516e679aa8e86a858ccf0cf2143bd071a11076c4da8fa795dd0679e630e7795a1420fa7c8b5869b2a8395b1b532abbbfa16e1871076bc394cf7043cca92b430e77834d8f41c6bc5099e9c85c88d09316e5886d9420fa7c9aae685685c8e50b93bc568a122c2e67794e60858cc3a7215e38c6c4d5b8256825cef14e608d88c115a72afa11a14e5483bca730471841c678972a42a4c12b42bcc38c12859d33579 0x5223))
(k 9 17 0x1de31e508b3b3a5cc23a3e853b3a5e416a23ebc8e2568382b299d2929f89f9de1de63ad66a847cb50ef5accb06386399a2bd6f0b9aba56d8705e57b15d61c61d5b15d2b6c99a615b61c5dc674d52bd6f47c14e5ed7739c19a30eae99334d671951935645659d2ca0c75256b0a4863acab598756c594594b518759d914fcf30e71de18712e2bc33cad98e77ade9c8c793f0b92e5871cc5495a23e618c9ace18622ccd0c119aae8af34c1862bcd531c2de2d6c39aa2f26085756f0c3986ad96b3342b2b78af16f2ed733bc2bc18ec393f2c62e65799a32c234574b516f1a658c58caf334cf0c727e2d62deb998623e32c5aca1334126b19592bcd53c434c56cc59792e6668b99826d82ed631a62e4574b515d304e7163069986ca9871493022ed6b1670d330d5d375070788e51bac88644b50e36047d8c396330d670c318759d7119118d2fab38dd5bc1e2b38cd1c6bc831d811965cd6b0cf1de38c0deb8256975302529ca3754909f99a0f33341e65e4cd31c5d9aa18e19a9f9c619627e6686698e12e2ecc3182186679cab284b8af53d2f 0x5223))
(br 119
(br 188
(br 106
(k 8 12 0x5dc61ade5ac5ad39564f109764c34d4b29647ce51a6ad853c970e552ccf2b5bd0ad0f10e52964e9360a75dc4e95e19e1824e9860b717e4d855ce530c5dc7c95e16b30cc12359d0c104592e734b913a2b438c25ca31592d66194239a2d6ee962668668ab92e18ec9825d5719353ccf1570f134c4b84b99a31d5b0bb95b61ca78adae658a3a13a0cd0c120e6189b19eceb9e0b72349b13a28457b3a2e497051caf304172d092e2b22dd770b90f31a64d8c333c951472c55d19d1e241c20e4e8c22748395a2d65098e186578638a30c741c5799a2b62dc5c92e04d95a1492ad1d31c4e86394637a728e690715d25cce99ac98394970ab3dc30ccd15b19a51aee19a0a3334af3e47d 0x5223)
(br 131
(k 8 11 0x3e8c318e08b1866796218d2ba5c9a61b634c618619e2568284a318e5cc6d855c9d2ba69834cbdad61a6bb86cd5761cb7986608c98d32ca5acb9867d772fabb869ad6ab8578579733056f16561cc30acb3a5dca3aba1e60a355d470c35bc30d5b0f318625e50ae618e1992c5571a6b591630e5cc284c30a316b5cc7985698730c8b0971062ee519732743cc3cd472bc7d334186ab8853045c8b1334304428f52342146094a1935945f4c39735241b6d9869aee2fa24cc355c30caf2b42ae574b2b6221430c2148b1ee28e5795a193475751f4d1 0x5223)
(k 9 16 0xf74ec34d652e61da1733348e8ed21436653c38d7733c10a669f2d888e84d99e0cf34461aee1627cb3a1771a236ca50e305499a618459a20a32a44b9b619d2765f4c31a7594e511d1865dcd356c23a518669c634c1a6bb9863dccf2b419333d7715e1772dc28ccf27639cbb16536c3358f0ed5dc3356b33c594db1ce4ec234b934c4ecbe8379735ac34c66858a761652eca59ca16b5f4cf20c11a7395e14a0eead9b630e5f42ca5d94b3943b5b55dcc33055702dcb294756c67869982abaea1d613b56cb59861d66d8d30db25c28c568569862fd770a316e1460a92b4c31731865bab62ee53cb79d666828c46881152668e506999a5c86748d2ba16e669622d6296b296f17755cad33c28cb29730cf0c799a41aee0db55c73841aee698ab867ad653c1a6388af5dc6856f06db0ead98660a721ee18e3ac7ba9e19e15a638cd04599a5d4eb5940a5335931a233c334e317714f2ee6794619a294c355c10628c3b5a308364d5706195ab2868ae611f28cb98c30c98c355cb996b2ca4199a60a5e13a1f21066791630e2744592e12e33c2b4c352c2eeb28e717728c1b663d4b25c30c2dc4188d34422c30c8333c26d751b6ab9821472ee668f92bc39c19a52b260e73043055725c5948e8c317230430ccd56c51c3d56f0a555ccf31c5d43451d0cd1dabb8618e72ca4eca3818641aae668b28bbaae0db64d5d47cc10a58a92b41064698228e5dc6748d1026699e2ae334f934cf3 0x5223)))
(br 125
(k 6 10 0x1650cf5ac9332660c5bc5953f2962bcf307d1a27b8c71a6b58b297d2b2568758f912f3443cc36d6b3059d0564d33cc97b6ab98b28ba842aca688648528852ea689e6a48634c0a5e5ad4f 0x5223)
(br 143
(k 7 11 0x1a2b98db14629c56cbbababf856ca364c618ba8baab6658668ed0a72ee25d6f0cd2bc2eeb2864ced186ad85ecbbb3a5cd5d34cf30c12ee978b29950b98f36c57d0d32e62e6354cd19d2e615abe9a2538bb85ddb15ccc30d09e6bb86dacace8b89861b630ccd15b5f58712f0c916e3357715b30c36aba8bfae2609da15b3cc604bf99e51c30ece879afe5cd7757557 0x5223)
(br 80
(k 8 15 0x19738a5d46a8c0aca5f430eb5b3230ebaab62e2a78ab8b2a5e4e4b58c3986cbb9a15ab98babb21aa3025f47695a17f38c4bd8307b86aa7e71863b26b58594b897d55c41d6f30dcd6bc186ad83dcc9ad630c64d492bad7bca2ca25e4e4c30cd2fa1d35d4ed55ca7b222ee2feb2837aa4b7208b0fa668f718208b33460976cc9815ac32461cab93f3343356b2b2ca85fd5916b60cc3973302ae83fd07107296bb96b0ff2fa5649c96b1b93056f1872d6978678b5a0e292564c89123e42d6be982ab986ce830d5725e18e65d6b0ad19a19a618d567415d67422cad334768d564c61c38ca3aba0c713f2ece31a328d6b1dabf8b796b2ba302b2a9e2de2cabb85699d2faabb2227219a3559d10725e2eeab986186c38608518c3182668ce9aa27ec6ad63b44e4608d51076755d5cdc1 0x5223)
(k 9 16 0xbe8cd2ca2ca2ca668c161cac8799571aa2ca2ca6099a19aac823abf90717f30441cabb22b296f234d10638bb5942ac26ca3126ad8c09a6b585f4b79832f6ad81a6b2a0e2b6ab96f0e55ad8708398756c57aee618bd9811a518230657879a96bf836d5715ec3aba322574a396b2de2d6cb8558adaea27e9796b60c3446a87695a1a25f5c10b7272ae8ba9b11652d61a2beb823b4ae9062725d42b26895720db55cc27eb29591771daab95d1771dac88ba8baaae2d69c8d556ce30b711652c9f82b454a922e65bd070b5a0ebf860d7f25c5949c8b29aa39abaab6085344a518727e2ae52b22638af3cc41c7585f5570b59572ec5cd6f41cad15b20e6a9862d61a21e69f9075945ac6bd7f5641a283aba2ca2eeac863ad62cac38ac9865755b0d12b25742de55da314b574b586a8f361d5b0b59592ba30ead9a22ba6a8ac95d2d630ead99a838ba96b322302c3a7ed08ad95d3ac1d6648db0ad30c5882aead98672855d872de5cc5dcad883aca61861ab20b62ca24d875ac52cb985bb0e2bd5d3343c45d8518af1560932ec6696e2b62accb1242ba5d8af214d12245cc6a85bad632c334c33e59d1f46943055d0ae9e62ea698355a560d4916f2ae768bb95730c60c69b2e17d55c55d6f0e33b461b22176196326558458d330c31cf30c360c5da92b58c99772ae35e64d6b0b2aae326b7b222ca1da3463456538cb7828da330eb58c394b2de798b7b260af38c799931d63055d5fdc11751b715761d6516552c15aba9a3322bb93b3265fc5dd570ff2eec394b594d10b29a2b782caa5aee2cab79861af5fc5fd9556427e27e558839833265dc61b0e18660c31cf36bc5dcc09a6a4ad630e1d6bf98314b34a304c38f35dd5d6748f 0x5223)))))
(br 105
(br 131
(k 9 18 0x16562c24ca496515d2d6b3b0216518b574c099d55c66d67326645771ab0d8a8e1ea6056b67c51cac9530931eab598f64c574c891d0f30cf5ac6d99aabaf22ae5dc31ea9aca3162cac0ad61655acc78b759d871470cd31a2d6c0a7e15ecf89fb1e28e564bc98d2ba5951f5cc19d47c574a395e558b39795ac2ee32ca497e4fc5e4af19d1796fcbb95d30e292caa3e79823e598b5172bc8a718d0af474d10af1bf66d5d39c0d657986bd839c63c9317651c55cd59870a396763d951ac39cb32bc33ea398162cbc96b2b619ab28c0ace152a48af3cc59cb59862dc6d8b38f10f161c932fc22c5a85a88b5e433ab58ceaf2b3862cb516b59c2a49c87a99f335791572ce61b360cd152bc8b3179186b3b22678788569ea11a64c9b17217955ca71792d43cd870b29721ea468448b70b72444699a0a92e575344564b396317732aab98730d1f6cc28ebc8bcab228e5dcd10b517130456cd50594e7344bc8a91aacea3a0b333632c8d5ac2d646b1a1220911123a88111ace811abca3e23eb28cb304cd18b11f11f30c5658b55c47d5b37461cbd8c58ce8af5e5472e65dc33d6b575a5 0x5223)
(br 156
(k 7 9 0x18118b55cc7af217955d6b0d798b55d7718b1863ed6733c31a3b4aeace0c359cae8b38b391abc99e31a3b45e476aaec78bc9632ce1795dd5d53ce71570e0ad62aebc97e17eb38ae85c8aeac6b397733c5dc1369d8e0ad65fb0e3021ea6056b53cf7 0x5223)
(k 9 17 0x1e213239a73b2632c2b4658ed59c26c654bc8cf16e54c6d9762ee3029d85c8dd1a5304bb8d293ecf868a7e53c730cea7e33cf10d10b91962ee68a3a16e768ca8474cf5e4d50c588f4747698206099333d790cf6743045e4d533abbaba7386445c5732ba1aabc9751931873356536c36d5315d5dd1f55c1ba17e1aa32da51cc15a9f9e22ae5dcb385e53b2fcbb0dd0b74fd811811e2a79ee022cbb354ae9ee1ee6099eb581727b8af59c0c1574bf05facecf853b1e18f2ee64d7904988b17c0ad20d7930c57ace05a92625c458d629653b1667aae33a2d65d4ce8789812babc8aeb0e5f835eabb1664419a26d5733e574c98458a752d7905a9eab399e30e57a8e17756c33ac8ace1a756c56d470fb59d9315b5cc64d870644a764c7886eb021956059d0b50b711a688ca96530ccd0c9af259cc599d19d5cd5d55d1f0bcb3a59451c3353f5cc47c2f2c5a8eae88f863d9d61c675472eead85b8f717e33ca3ad6302cf8cf5e42fcdd1792eeda85f867af2d19492b65cc355910b299e27c5784f9ee1aa30466af20f95e48e932d78b983048d5945dd5d30217e33d7913f19e66b3a1653042e2609da2e66e8c0846af2ce8305791935dcb9aba8faaed2859d5d1470f759c61cc0a7eb589f91f5cc3265754717747c172c995d59d7918714709faca8fae62b2b38b29675ac2d656430d67375810cfaee1935cd1f1772cea3abace84f85f99104599eb5864d8b604b98d619e19e56833cb91366085499a19a7caf20cd24c604ae8cf8c315ebc99e3dd670d8b02302c383046799abc8d099330e6046bcd2aee1bab9aba8faaee08ae9670ab8334f95e4b397e2bd471470cda7667c934fc2ae5e4594aeb3a5f93f0f1172b39ee0dd564b2864ced5d4594c3b3a34a33ac9af21da2cabc99d56c12ebb8bbb3a34264c3424db3a608ce9baaea3e23e59cfb5ecf3 0x5223)))
(br 189
(br 77
(k 8 16 0x618b99634fd7f2ae27e5d9aa0dd55d3939c0bc9aa5d9ce9784fd7f3264bcaba3e1ca2d6689fe0a11f27387fa3e65830cf11762d66e8654bcac673a0e12e39c55caf15d09d1160d52fd1f06eaba57aae6684bccd1663ec3b43457915733aaea3e6085f8ce9821aa648e71ba16a1f42fcac9a2668fb4fcf3051cff1ce4fcf316341c58c3ed654bc58c9f9471e60f322c53a0e668bf94718353c53d2f32ceb0eb18212f1755dd7d15731a4685d8b32b4ae8bc982688ab8cb39467468ca796b1a52dd3f0b70c196e9f8932d65d95d0ce88b3cc5ba0e19d13457495304674f93542feac96305da92b59811f6322a78ab96b0b33cd5d374f7 0x5223)
(br 70
(k 8 13 0x19aeeb321bad086e9656546f4694deaca37ad08354dd655590f52ba2ca9c96b6340b59f2658e57b438cad19a2726eb0203d58d34472bb21ea32a63539334344ad08f8e71eeee830cb5b1a8383d5071e60f341cf71cede883883b7aae9aa31a694768d2883bcaae856b7a60af23da3b2ae8ae9aa6f42143555d37437ab295aa48568979577643dcc68dd35a6a8f6a72c8816e51cdd0dd0dd3dc72ad62aed0b021ee688d5684b598264c354f90f31ce30c68a0eb386186a9f238c2bcc155c75af21a22f27f8c330ead830ce51a227e41ccd1d619a6f46ab721f639cc106885b907335871871873ccc10798c120e7f9861a27d83053f1ee1c65dad6cc83dcd10af35438ccd0af2b664ce508392f334eb0e51aa2963947b9a2deaf2b28684cb0eb17741c788f33343ac684af0af39c6198137420e19a8f85d9fe3dda13442eed08d0a8e5acd55759d 0x5223)
(k 9 15 0xcd02bcc30d08ad3c4c899668a0e3ec33465855c8b2ea2ea9f9a22bcf313f0be9633450739c2c67f87f95e4fc739c614e38c374fb0cb39c2ba374e70ff34461a0e5d8be8aeaf21fe334619da19a2ba579ba17d3750715d1a12fae086eae25e4e730419a304ff14f32c2ee61c539fe33a56d4727e798ae8e70e758c56cb1986838ce86099a32c6e8b8a9e979d61862ca499774fc1da9fa3e27e458af3cc2ce9f9fe1a233a23a2ba579ba27e599ce2ba375071650c39262bd670ceaba8f866af27986e8d13ecc11c60ed14f3755727e09730cff0c31393746595e1fe8f82ca9795e7d87f9c6728728b99ba12f0fb2bcdd06ea5e619ce1af55cbf9c632a9f91f0c31da5ac7d8cb1ea39c719fe1ea2ba374e70dd5ad072ec39c2d4659c6344474d51a507d14ac084295e6e86a8ad2f21673745e4ad34425eb1b0e3ec30258d2f53c9716b16b13e12f3751d1f45ac3e9fe07d354910dd2943ecaf2ec163355071821fece8dd574f7056c2cd873fc6745fa8e4fcbc9e60a7334ae8c1186142674dd41c3fc645771ce9c8619631da2c6bca5e3ec60c5e4579634bd4f3acb7 0x5223)))
(k 9 16 0x2ca9f819e56cff5d429e639ce3accb02a6aba3e6d8ff1d61652fa618ab9965fce730428c3fcc75ac2ca55ce71963fc334e30658c38c332466aca30ea79d6978758a78ed1ba38cab99e29e6386e85c98252c305570609ba5785754f3ace7056ceb30433476ade0a338c574eb1ceb19fe9c8ba8eb1752e69f9870c18569aadb816a53d91354c3afeb18ae8e713f23ebab262c62c63fd87326b58b296b1734fc3027bb0e30629ec39d614f3ad934bc3fc1af5e4335913fca7ac619a4bc5754f3ac196728b18b32ee5c8b199e19e608b39631af574a796b37422cb18bc9466a9ee9c86186389b2c61c6578579866e8499822e68f8be871b022d6518b9aba7baae0e71771ce33c8f9e6608244e722c39c1ba8f9e638caf12f0c31e638c64cb997f39d571652aea78838a39e63fd5b157182b598e25e0f9079374e7116ab8719732bc36cc12ec0bfab67f8b58d51b6838599c6374c761c1aa5d86e98e33c7685cd0717355cdb1fe25e55ce309b1fe38d6b11d16b165674cd046b3a564c13cd3f04b891594ac8c119ece8bf93f595832ee5c428c65ad65ccd52341f24cafa2ca5fc2f26aaae2aea78598639aa3041f4db5ad1d19d0abaee688d520e1aa6784a99d3055d0d117f306a785cd575641f45fc6494f17f29e50b02b5833a3e8fb1663061c4a126d5d374f71772e62feae8b295d41c51cc38c3a0e33a9f8c39791dabfab60c7a0eada720fb2ee8e8cd0992f260a5e1835c4ae97953ceb694b7 0x5223))))))
(br 174
(br 156
(br 172
(k 9 17 0xcbb1aa79671952aebf9750b917753c2bd5f1774dda10bbb9218aec8cd3cc7d89b9d63fc3ccef304266bbb7a0f330459cbd3dc765750ef1861de314af1971e666b9e2ee1ceb39a626e15e62d570e719e1ce698ef1eebb855cc51debfb6619e15e738d30579ce5fcc1067aae5fccd42d9d065d9d5bc18a3743bcc16743bcf71b333a758d9b7abf8ab84ed8b33a65d6f684ba842d7f5f5cd0ba98d5ac17765cc9a6e62c314b997755cc1b3ad28a786cc5a9a619d39cc559c26e5785b85baee73873a9e0c731432cd359c3053b684314b38674186b39ce4ecc56845a82bda1355f905cd770e759c39d373144dc2bcf12d41ee31ca11d321a1ee2bc79aced98953541ee508224af274dd09b9770d359cc519718a4eb3a34a33ab387d8758bb9ce62967075aeecea6e26e59cbf9a51deb9982ec85b839d6331416e629bb0f71deb9860b3abb82fa73ac65cd7f0bf98a4ec6e839cc532d4f7258514f1772ca57c5956b62c1dec9ae61de1debb9970c50af216608f715734d8b67469453cc52bec18c5862a9ebd81ceb39735ec53c5ed672e6c987b9670b3a76cb97333ac185d86e8bd9e6608d59d62ae698f762da107795e2f41327598a2163bccd5fc15e3342bcc55fcc5857af612315e15e838f773d7314f34d9504c839c791325c89b30439c4c9a61821b43c95e07599e608e783c98a738a7860aee6991a0cb304304698af0c531ce70ef0a79a631ce71b65c93a1672ec7983054f34c5dcef06985b92e2ee7784c9825c87795e7b8c735415e1673053316731c53c579a6738ff2d42bc9b82744495e15e60ace1772bcb39425fcdd615c1 0x5223)
(k 9 16 0xdb39c7b8838838ef05796e38c33a778b73cc2bc698ed33d575dccd0e70ab8629de9b8cf1873bd9d0ef17ab996512328457aee668abb2a2c641d8b30c304634c5abe65457c39ced65c57c839a60c117758d3756ceb1770cd1d636c71b3a33a658c4aca7f8608d31bd58c5e45f4bcad23742445c8cfaf260aae0d31793ac60972af8db8971890cd5e4326bcafaab830469aeebd8699d60bcb125dcbeaae3ac57b3e061af2ab8bb9a61a675b2e19a5cc698d5b2eaf82ecdb1612e65e4be861b2e6686d9d61e65cccb95eb79de177694342698355770c11aab38bf2dcb90b99772e4ef09b123182bc86e85e8fabb86a8dd59dbd09b16212e5c8cb0919aa69b2a7b857cdb0cbade7582ceb1996738b39c617b1deb78bdb0e0eb5e55f334ff4ec2ee26e7599e19e5b85189b9d62dcff0d31b62dc33cb93dc28465cd790e31260cf70ef314b39960af972bc864cd35dc64d851630b75ecbb8bd8c1ac6c287b9635fc1a6d98db1dac9b8e16312264d892ee1331a158cbf71cc10b498619e6985e8b93dc724eb0dd1d6768d98b72bc1862fc910629d62dcb90bf3dc70cd31632bc6845b91660b56738768c396e0d995e5b8619b6245890e7122382bb871972335a10e689136d9b1771c12dc6db2aab81a6609da18230a2ae64c97182699ce1a639cdb0d32fc0c139da11b657854832cc16846d84b9a62bceb0c99de33429cd32dc1d6519fe17232e34ac196e3bc3746db123125dc2f5a134c1692dcd5654f74ed4f 0x5223))
(br 131
(k 9 16 0x2ae5f96f2fe62434c77879af61573dc51860cef0ef314614c58c2b4a67d7b2bc2f65798b16e12ac996734c17955cd51821796959d335590d307b99617955cd315e778779b61770af5ecb08abaf2699ce8e84ccef0b30c14cce70ca9960af3bd9d5bcff0c297f33a62dc119b19b6143cc30250b36ce86e9855f57b01f583324326bb9831a633ac597a23a674cb0cb116314314af17b18a608c59a673b4a3066055f3ad470c39e21873cc27433a7995e778244d534caf9633341a266cbdb0a6a8cdb422ae5cda506aaf66e95e23e2545e4af1855d4c99a61de34ccd0639aa3365bd0b1cf3342bc669a63262dec196b6959d56409d15e23cc39610a95e4cd3bc58c578334af3bc1522dc7d16357c5998e0fab79773bcaf8baaf6152b197630e799a21766d8b19ce7f84a8cd15e17615e68842961334ef02f2779871f44a877b0a638bb3545dc354649de2ccd315f0d558c2ccbc859979354d30952d4e70d79891933bc5b97316b61cd501f4c93bc61d8936c354bc8bd166699ee8e8a38b785fcc1992a38698ce992bb9873bc23a6557f07d19ab78cab0ed282fcb719b306166335472ee5e85dccd30c69856ca114767467587166648b08cab3a6eaf62c63025fc335796acc3abe75a9229239c36c738f347430e789fe1773ac3ac2bd774ccc39632dc5dc30c579a23dc30c608bb39c6e830d770cd2dca38e73ad7b0ab9863341fe2bd330c35ecb19ce36c6e8b297b17b2bceb3126285d81aab9b8233ebc8c547419a55cc36045ac0fa66866af23157b30e7f86d9472ee30e619d633a5e45bd77326326ab8ce899b0ab586a8c10c7314ba99d5cd593bc3565bc18261aae0c139d631ba5d86198e1755cc525631ab54ceb57d37 0x5223)
(br 121
(br 157
(k 9 14 0x17e3347788b0cf9ce28e5f836d792fa62419abc94277982036c911721b62fc4b99a8fade1b67f94628e1debb865cef1ba1c639c5dcd51babdb3a085335870e76243bd57073af62f617965cc399a5659d16f2ce61d890e71deab98257829cc38cb1654dca3b3a39c61c2fd471cebd832e7fb0e5b9d60af3745a8d51a21a25c88e8578972e4c10429a2ce9572fc123344bf6246d84b9961aa1b6345893042ae5782c5892fcdd26c312608b49231822e4d10e31d66485e4c13121f4db0ab95e15e648c11811236245ec9b2fcdd2a408548c609a23247583e91f13e2fcdd2dcf705e523182bb84b86759f30ebc84389759c778b719d2bc47a8e2ae59c2bd471827384d82e57723c5ecab8abb1609b2d63491d172305772fc305673dc2f2669951c560425c684c12443545e4c12e45cd793426085ed4761c2b26086099ab48b38cf99335e694975dc64c64c9730ead8388cd076b0e619bace86e8b39590cd5e4c169c604d298519d34a35e4baee2ce5dd95584604304db0912dd8947cd3 0x5223)
(k 9 14 0xcf19a19e3351d12a48ccdab21426795eab8acade33a1ba69867a3a0ef1872bd570cf1de6999a23a7baee1af2de7b9d61d62de32cb10850856046049504a96eac82a45b9d63bc7d3240975dcf70f75bc6381f44296625c63b0e68818e3ad9d61c584af334ff1890739522ee1ce2f25c8af564d355c33661825db32e4304af1930c315e608284bcaae1a62bd9d19e66aee0ce99abbb02778778bb8c1068b0e38c53af6ce868977196c48db860aee61cbd865b12bf85782bc67b3a54ace7fa96073a66cb819e66aae61cbb9a66255315917330e3565257f3ac99826d7f55c5dc0bb9ce608cd4743dd9d21a3dc325655fc23d9f2de758668eb3fd972a456c33cad99a0cf31d59032650aae5bcb9ab2608a586754b305773bc52c1aa34433cc10d12dd570c15943dd49474525770ff605894dc296cb85f8ce95ebd8c387d3bc55c33c62d1f6746956115e524d30639aa1ce2bcc1057982bb8334d50c13bc26ce75ec3341ee2bcb91ba7396e33a19f23e605792e423e66b1659c2dcc58dd19a59caf34d590ba8a12fc5fce70609ce2fccb0c918232caf0bf8bfb02bd9772dc2dc304e70c70a932caf0af0cb3043b57533d9714931631639ccf15e699d61d638c688ca8759365885fccb19d605ad18133a32a5ec32c3357b604b12a456c678c13bc4cc778146668d167438d755ed773fd47 0x5223))
(br 106
(k 9 14 0x15718e16e26e1a6ab97e0b955c42ccd33ce31ba36c57c9d89d9b68f8a5afeaf96717f53c1362fe62ab234d471332dc2e616e5dab238c136ac8a799e69aae2fe0c6afeaf967565630a592e2ea998a78c119e17a36d611475d4d317f2c2b18565372965d97215f2dc64c5e4b09a6a384b8c153c51c69a9615e15ea58a5859a8e63afe2c62cc5d8af1a6a48638cf1765dc64c971930955a433d7734c2e2e6982aba3a0971892f260aae2bcb184d8a3aee1b61b62e4971a530aa3ac269a76738cea92bf8c312e15e5fcc998e0cf55cd312318e28e69aea1862fc3157517511a57982292584524bc8fa73417eab8a481f54956c5faee2d69b85fd5951d9d33431c2b6ab8d31962bd470c752418e34d570d3524cf1371575dc9747423abc89198514915e595790c118e1965198abf86cc858db5e434c34cb9186628e99c11a63157755d4f08b08f8a3af2ad864d7748cd30c32f225c5dcb58ceaae699822ee2f65dcc285c8cd3056131257a76778071a8edeafe1612dd9505a467b2a5bb122eeab84b85dd57304b0972a7855d4717f2aea48608305470c15d45249ba46182ab95e778a39a62ae33aa48a49975fc55cb929e5bab21821593056b0970bd34c77ac228e61c5ec5faee11ecf91f04fb2634c6252355c9b0b91a5654778718bda46ab95e9d8778a393630a9d8a789b0d33123bd3b1855249713b2d651c4ecb708f17e17aa79a66082dd490ab9a63bc55c9b51ccf474f7 0x5223)
(br 101
(k 9 16 0x51d7b2c61fe1cd30a5c8cd97b2bc69a8eac8c2981474ce8c530a5ec67cbdb2e35665c64da52f6bfa8e197604cf838d9f3027fab630aaf8a495f5bceb0e723a5243065f4d2a8e5bcaf8a49ce75a6617f51cafaa60fa30a5ecc53062f6524a78d79debf8f70bda7654c306a7a9614b39cbeac68f81d6d38f74ed6f058c6757b39c5ecf74ec39d0b59c59cc9864ccf0eb3fc6d8698638eb172c987fa96694e73141d634d9334a5b8a59af306306b789d8cd23a16e162459d6c98758cd6748f9dea3ac213b3dc6189d96329e304a59fe29653c4ed674742dea4aeac481da38cbb0b758c639fe18e778d317316f4ec5c91d3dc999530c71ee0f728d3b0ef34d475ac1c648c7395351c618778e7186a5830cdd52418a6d8b71861a691869a1618673a9e0d339cc4830ce730464c0972e4c5312699de1613bcaf0bd9361c6579ee9d833c609ee0857046256119308d314618bfb9a6086299e738b095b0a3ac21a6ad98a33cef47557 0x5223)
(k 9 15 0xdd28e42c6787b99d48c1ce638f72e434ca4aee0db246d986d97234d4f1370d353c374e719d29ebb986176326678699ee1a673a3a1de07d3bc850bb9473bd9d3341ba7b8618ce9a67385f834d972bc3dd4f38c176bb86dab6334ef4ec18e39d4f0e73ac1ce3dd4f14f2bc2bc7785e8e7694eb0ef0d339d1d51c1892bc58c7b87bb0ecaa9e1873bccd073ac630e638689ee7f8bf96b2ee61cbe83bd930d318ad7b120bb315854745dc5dcbeb261c55ed831776745ccc3b2a17f51da53ad490bb0ef16939c6e85dcef3357b0e723eb18c18a38bda9ed59633ac2ce47c3b4c9aee738d7aae51cd30d297a17a698b50d32e4162ce8759de13e326e8b4a6485c8ca8fa689ee9dac21590ef1eeb2a6e0f7675471731b63ec2c4bb94734c7f81bac48b2ab234c9b23a16536cb93dd3b0759ce1d63bc60cff52c39c39c3bcaf675470c28b99d67386ccc516e6d85baee59ca79ce3bcd34ec19d23e1cea7b12a58eb1a51a55dca78ff51de5059d4b18a6d8d353c3bc62a8e29e5b9ce1fe51d1f0d115e30c6285b9d62f63bcd28a39a6738779a536d3b2e43fc11a9d8eb3145b8d29b634c8584dcb59771795f53b28e15ea79de668624b9873a76628a7af642c28e36d4f34c1a6739ee18a51c4dd7b3ad1d5841da3dc758ef1ce9b88e8314eb2e42f4739fe565475d419aac86d8624ce9a60b734c6d9722bd3b0b71891725f53b2ee61836caf1332be2dcb90c51a12bcbb0e69792ea5c9a62f22dcaf86eaf661842dc313b34cba8bf675590bb1b6382b982eea796131439ad09b13125d4b0b16698be8b092a61a3a7384f9591592765789d94f1592766d9721732dc678a313616123cd3474f7069a8e0a319a26c37abc986cb8d29a15ccc997f04695e3359d56421636c5e4c36cc625a70c4942cd8bcaeea786689b08f19d284c498618a32e2eec9af2624d34ecef55cc1 0x5223))))))
(br 178
(br 165
(k 9 16 0x3bcaf07785c9ce69a9e1593bcc30ef3342b2474fb072abe314ff29ec78db2fa62c7f95911d64ce708d073a9e698d28cd314eb031eddb1a19ad28d28e8b1aceab25f4c99de608ac8304e711d34d4f16738c39cff0d2a9e758a79de658a982ecc139c53c564e730c18636d4f32c35439c57cc33047299e32661cc58c588ea9e5dc53cd50c9a9eac84754f136659ce6982eec79ce05799e39cd353ce306799a5f4ad99d17930c3046797717930d590bcab2c08bb86199a069af2669b6a79deab81a28e98233a61ccd13f0cf55c1b633c68a3a1fe66867b16ce836c12a609a28eb1254831e739871f69f8cf0c599e2bd5734c5f434cd10918cd5dcf51773fc2b40af6f4334c12b579564ef3cc39c2b2738bd89bb162f6b38b3abe7f86283fd3732e57cabb4630abb9de618304669fe3cc698b198e18a30c668674c318e7f9de3166db0e0f32ae678af87a98f5dcc09ce06995a3ad770beaee669de2fa1b63ac57cc108f3bc3bcf333438c182335872ce1c6bbb8256871833d5f23cbd3fd7917d16f0c198a9bab219ec586197d58c2e42b4c305cb16564c13fcfb4e416958c8e8cf050a3a608a790d64ce714f1ca408669e609924cc38609f6758669de065a3a738bb1ca060a3a739f6196758e30cd0e353c32ceb3bd8f0b904a9828e8f319a1e67a854858d5f5e4c39d61a217a759f63943ace3061861b0e668619d677afa0af8439527d857986152a79d63143ac3054f3bc2a4f3324182bd830a8e9821829f9ce0cb1826194f3ac718619ca1ca5f453cad0c129ec685e5770a761ccd0ad19a5dcc38c5604ef3fd2f 0x5223)
(br 156
(k 9 15 0x18d19d1d613b634b93021d6bb8609feb083fd6116b4ecbd0458ca87fb0e53ac22d4cd2c61bd1870f51cac08c3ac6e68728b18c4b7a5d87f98e0f537a839a6bc861cc3674ad1793ac0b938c41cd69ea37a36cff0f50b76f4d29d6bc8c4861ac63ac3d4deaf20b738c7f82b4ff3945e4eb605cd179186ce97a031c69ad665dcd1ad3ba6f587604cc8332bbb5a73434cccb02332b18b199932661dbd5e42f6bb987674cd56c60430c2b439cc35e5bd18b0e71c6395795f42d4c58c30679c636d7933430c31462dc10779a616e618b59c630e79af20b730c71b3a6681e630cef17938ccd33abeaee1a618a7b9ca539a63bd6b0ef30cad6f416e728bc8d31bd5acf72f432c30ce35f465407d674b72fa2e57939c2e42e4bd2fa1de619b61c625e7985a456cb7182bc8c3060b32be8b495b5acef0a70c35e4db3353b061cb585dd9d5e4bd694568698658bb18e1aa30c678b734c62c619b656834c7b8e71c6bc867ad630cbd6f431e2dcd324618f5e4799161791a6778459e6b585e4ef15b3166d883a460893bcb730ccd1791e61a632c34ccf1c63025e47999ae696a7aaae31a3021cd605792f4604bc99a10733469b2a1760cd5e4315953ac1873359531c7b859ccf1576545e4b3abe698838314eb33c20e679a63dd8b3d41b655ce71b33dd3b07d9791d6af90b0f51b91076249d97a1b12f4b910730c182cb9d6e6862ccbb9a0db3ad793356354c19d5fc9b973316668e6b1a11a2c262cb99970895bccd16f0b79772f655cc11a6778b19372de7fb461734dc65d631a35bcbd9676fcc30bd9fe1ce4fdcd0e31e6ca96a1a60cd4fd0b0d33cc5ecff0d318e3fd8d0e532619a35e7297619a608669a618ec69de0ad3bc6345e9a67bad61612e430c2dce08c99de638d32b433c2fe64cb98c33bcad07799e468b39a66084fcb396f674c53ed59 0x5223)
(br 159
(br 167
(k 8 12 0x346344e51a2869222e4434af38c434eb0ef3345acbb98f1a556cd198734c31a5c8cd1dec98c69b10669a6b081b6c1ad619a5acd36941a636c73b4ac986996b23ac49821ce2163dc3dc8f96734cb70c4b5e47c609b61ce15e71a1a182326304d34742dc304db33423e6d85b85bb0233c6da1631e65c2bd890cf42c42c6999a7182bce31b61b6699de56aae23e1872e4bd08f9a6ab97f0ab9a638cc1a1a10d3056b06784b9b68585b84b9a6718ef0e32c6312699eedb877ade0f721ad286d9ce21a634d31a53143dc73b1218a77b261c612e2fc38ca716e2bc29cdb42c22cef334d5 0x5223)
(br 125
(k 5 7 0xff4bc758ad1951d1634c14ec314eb58415e9d9e61de34c5acc68bd3045ac6350b0c9982d297b58559 0x5223)
(br 104
(k 9 15 0xcd08517b2c2214584cd674ff0b76343150d0d31c602dd9d3cccd0f355d231921491ea798e71c6c787a8669e638c334ef1612e56b061ce333a5bb4a19a77ac21c63bd2f066a927995f3fd7705a4b932a868f519315ade855d91334c6ac616e63439ac68c6a1a16e634b09676542f5a52e42345eb3a0c6ac218f584585a52ecb717b3cc2c2c696717a609fe31a20ed283550d654af10710a0ef2dd610e515b3bcad0ef3042b40ba244b70972b4558d3674654ceac217f674c13cccd56437a7f88fb220564853dc698f08acad2728ac9824684686995211a5d8bd99717ac9b7ace864c56d690bb15ecc864d87199326b5b12de9e519d564ad0bd9893dc718369a61a6564e719d2c232ac49ca868bf8d18d18d1993744c116e5ac435955858d03bcb755c3fc2dcef4bc16e779820870bf2dc7f1162c2698bd92e65438c12ea48bd9065b85b94911e698699b62925fb3a7999a9d8314b38a912e31ce70c796b1732b66da0e69864c9313b3062765dcc8b2616eb9976306578978ad334699de2de17e1fe638db0c12dc731590b7304bd92e13b624a90c8ad62b63590d34c2925659d1911c1664ad334f30779760ad334f338d1d 0x5223)
(k 9 17 0x1612e434c798ab9b63ad3b0b09d6ca838c728d32f5810838eb2f4c69ea0931c6648ab9a68e8123334e31233bd771813fc1b68395747434c38d574ec5dc605073ac1b6ab8ab99a19d334e50cd3ac474669a619d1a5434694a499a9d83bc718db335570668db55cf516f30664cbd96934aac9aa1ce3d434d1d1d63343acdb1733fc3bc6d8e71d6c1a0e31e314668584e30c1976629fe97b2a5383cdbd1ea1eac08ff15725e41c2ee6a8ab95a79879ac26689d8719ea5e86394919e38c69871b0e8e839c7a97a1723fdc105099e34d1d0f31c138ccd02f6624f73542e4e31ce9d82dce31ce7f8f50c11c68e8cd1a6d781ce83a3a334c568cb506f4ad0d3434605c134a2f559048cd7af62925b9761de2dc5c89b2acd53dc122568869673dc3dcb934c17e6a8c11662dcf31bd1721ee3e8584b99913dcbd36c17e3bcd50bb1ca34a5e96e0bb3545b9a631a5c9c69d834a26cb731c608ef0c938c2f4628c136cff0bb18a34c3022edbd1bd704bd95a0d30d31ee6a834d9d38da52f43558d3d441c2ae5d85c8c497a34cf707d1fe639b630410d3045a9a67983bcbb38d1d042cdb67471832241813649977674b72e65d9de17641c779aa2921365fd590ef604b198e1c636c63ac2216354b50b720e584d30d30d33d447419e799fe4ecef1c6458bf8838bbb3aab8c89aa34a1a6838cc99d35549072a1a09134a7798a1de1fed2b3ab0834d61304a73356b 0x5223))))
(br 157
(k 9 15 0x1de29e156354f905d97e9189196e7b8b196f0d10bb1de2dcd51b67b9822ce2d2a78a79de6983bcc10e31b60bb12eb19ce3bcd51d6bf815a779ee1ee698c09a333abd8346ad97b2ddab0ad9d65eda517f29ec983e45b9ee5ec2be5b8c13ad8d0354af182778609ee14f304af9d6b7ac230e0ef5dcacaf62fe75857ade35e47cac9810dba4664c4bb0e152b7847cd354cf73cc2ee304b733ac399914f6342fab0b0275853d872bc61c73b2614f312b48a79d616e3ad8705b96953cc13dc39439469d932ee5d84c85b96130ceb1850cb3acf75ec0fb324eb1aa2be72ade2b62b6c48c3abeb1a5e0bb38c2fc669e625e3ccaf17b216728d31b617d30434a6095e0acaf2609a619d5645e4b497f2dc304db2fa4b8c597f1aa3042fcafb465d86d9f234a64cbe8654d196eceaee7383445691629e18a8e99d0ad1bd64d7934c5a4bb95e5f407d25c5d8af674346ce8c9af2569ca2f25f45aca78c32f25698212e34c1935e4c895a17925cd516b10b0f6bcb3ab4822c9314e0ad5e4c997f36c30c698bb5acf90c319d39425c664c3346458354d3af269ab608367430c6991e1865086998a6099a77864d4f2f262c2ec4bc778c4a9ec985e4f30db196c98869a6d296f30464c5ecf31c634a69aee17a5ac6d8624db2b4f909b3020c0af2302c3b5e2fa6d93e1af302c495e5bd233dd57 0x5223)
(br 155
(k 8 16 0x2c63ac31c302838669825d4eb1766287586d8579070bb30c2ed771d677ade20e5d5630695753acb7564bd820e75ac61d65dabe1771e62ee2d6aca0eb783cca91de7b83342cc668bb99530ceb4bc2ec6545799a2f230ceb41c3d4d55ec20e8e89199a3d43dd8b08399abb8bd8cd17b20e778bb88eb4a5b834a5ba5e629d6c382ed0719ab1a921595d46197b30e58d5b07ba5e0eb3666252f1aab185b8314b73346a86a85b9a53acbba5ec38b58d55bd4f066a9e18122c53ccd30e2a47298130d5b0604c356cbb0b715a7c8c13bc12e778c11766d82b5231c636c48cc10172569526d9f27b87c8ac91d304e709197619e3046a82ecef2be669861767384b8af98e1863bcbb36d070bc9673441cc22c9b0a130c6099a04599aca8a916a7a87a8cd60433c77ab20c16258b3cd57 0x5223)
(k 9 16 0xc73263fc72825cb742c624e358c3bd8710b0ef0c39de669862c630cc99ce0af35e5dc77987334639c6ab860864860cbd2dd870585872f58118d58c18f2f46296ec98d8823c1f48518ad8b0e16eb0862982669d60cb0975a4474c10ab33cb70e7182344679520ab5e464cfb3bc1a51a5264bd2dc6083e81f4c1b4a5b992759ee12f62cac86bcf75dc5dcff11f0cd57c1ca5dcff0bbab67797719a778af8ce7798634d0715f2ee7397611f34c9708eabe5dcaf0919a25645acf516b474f75ec19a2eead8c597732a16130ccd4bd7b3ac33416b3bd070b59de1dead8e347461491a9e63832a47a3a1de64d770ef57c8f85ba9e6987f8549935dc1a683a3a1aaa79ee15f29e5b8474c91ca2be53ccd0a92be5e82c266a9e5b847853ccd30664cb73152f0d30a12ee2a65dd9d33428434a8e8fa6f4669922a6caa0e75b0e0f71ca0ef3cccd0baafa7aaee083aee5e86199a75832587186186344f30d11e630cef0f336d1d030cef33cbb8334688c33bd071d6ac833cd553d6f0b59931751936245d5ad354bd11f0cf0ba9ea6a9ee3fcad16b33415f2ecb7869b267a86885d97a73830cc917a758698eb3350758d49 0x5223))))))
(br 186
(br 172
(br 118
(k 8 13 0xb718527e73953077baabb87782dce751d930bd2ee718bb850cb339c18a284e72ee9f8cf2ec2b4628d12a639cc706393e2dc9b84dcb7062a6e67aee0f55dd5f05ecbf19ebb8628639822fd9b51c50d530e699d4e4a185f55f32650cc10a7304388851225e96e21a50c608a39964e84b8a19825086089911e0771395fcc104d8aa4fc9112e5b8a18c1284c539ceb057ceb18ecd850ceb18a3ed7714354c7794a1421822de6393f3bcbd95f063a6628c628718ef27c2dc71b4ae885ec4fda52dc304c50c13bcafaee16e2c638d3f075a8e6584fcc717d3053939cff 0x5223)
(br 153
(k 8 14 0x2e662ce70ad9a2a48ad8e70e7305cd0c142c29268aee1a218a19675875ad257a722a6c0875b26629ce34c31c5d885ade6a8e52759d057db31a618e142579aa0b71d639a5c9ce30a659823949d6346743bc689bd1a6cd85bd9d354216ce8689de38c6a8f51c43d58d0af9774e5dd031c7fb3a7798a2721c57d2b465cad8355a55e4525431490e75e4c50eb0eb50c6984fcd31d67195f06a8e7694b773418f50caf9ce1ceda8daaeebe87354336ac687f8af0cb3ac27e579771fe5b8478718eb27c1ea73a7e1ce5f44fcb72bd4305d9c62dc63d3934d9d2f43ac5e4c58c16d432c284639aa097354b73023058503dcb735451ccb1a617a68981182ce8638d799f3dc31c60a6e1ee18e778639ce1ce60a7ec98355793162f2d2865b0a50c2dc55cbd19616939cd515a1ce60b3a5d8354ef5bd1d 0x5223)
(k 9 15 0xcd89714683873aae1ce1eabb99b3dc41c5b8f72ec474c988699d55c674f505b9ee3fc718b19ce5ea7e1eea98868c54dc5f45ecce8c53fd4909f9ce27226e50ce68a12e471a1a2ee2be4dce72921cea190b5f4354a19572924ddbd1b526e50d1d2d416a1a61422dc7195e6a82d5d939428416e5a85d9327398a0bb38c2ecb72de64cd14346f4b099b39a16a5250b5f419e39cc505535415e3ac1ce75b26628629a6394354c92742864fd0d32668b3aca8db8cda3e34a48d5711f1eecb833cdba46bf83ad8d57cc987ba86cd85e8c9b36ce8cba1a37a694ce9aa67cc79a655c34cf71d68e83442dcc99a68e83548eb4adeaf631eb7a8e3260ce98d3dc75afe63d43216a98ab8728b19ce3ad5f0b7182cb85c84e9aa1421a25795a304ef0bd21a1533ad9d3153718f1930e3734734b72f430642ccd96f2bc264eb675495e42b43263dcdb1a65e87793f286ce8ce8689aa5b823ecb97943421a9fb0a1392ddcd17939a326c287b90b2dd8d2e431cc689f8d32f45e4b938c1823dcdb0e52dc5dce33fc4fc605850ff1e23042dcc70ef3dc4fcd367456ca19c616e34471a6e8ead61e657c2b53f0af1ce3269f86985bd5f4dcbd304a981ceec9cd2ee17f2f45dcaf674f70e757c39cd29931a5326cea7ea1831416e2fce7264eb15e2941ce6297d2e418a34d0d2d41ca5795a19e19d2bc5a8cf0a17346995a39cc14e43446484fcbba8634cbd524fb 0x5223)))
(br 164
(k 9 14 0x18a2dc6f4db0c534c658e50c0b3a16e7d9533240fb6b4deaee25e1f6b0b0219630e2954354c60cbb97958cbd0c51434bc302a399628e698c99b330256cb196e2ee58d971bd32abd9da1813b4c3877ac26557d04bcc55e458cad9aa162315870f71ce5a86d8cb1632a66a8cf1531475e454d8706913ede9a656834d2313f39c62469a86cf98141c30ea99d635a61dad50c41d5b17958c34c3dd895ad93097af262c62cab9632eea19c6c79890d15dcbc9872b65acc096e20e1b634c22ccf5ac5b83dd8b16b5e4e30e717728671aae0e35dc5ddad1ce625636f4bd01a283ad61eebb8cf50c266cc98706e5953443dccf5acc0b5e2ae2d668b16166adafa1ce15a302629de58c2a6c985baae12ebb8264e70993cc314ef604d305b9ce1894bcc70c73bca90b197a16e62862aa675875ade1ce3bc3127797709939d572eced3d41de196c48c516e1d62dd770cb5eced0bb3443cd330eb1cac383b4cb05ba0ec4ac607696e6285bced2fa7797b5841965082f42eced2847b99e0bb3446d8b799ebe8654d119e3dcb70b70b731ce50bb9ee394e35acff 0x5223)
(br 156
(k 8 20 0x27e2867b9ca15e36cfb179050db32d47da1a4cc4347d0a9af25e9ce30239a5e9c6322be84cd770ed4fc2eeadac62c62f24cc4fced6055f041d8f5841ceb0aee1ce2be63cbb97a3b56350c18139ced20e0e7434435810e73b4bbabe1792f4d310750d533ac61c625cd302674ed26633ec3883875a5ebcab6654c584cd5b0cf675770bb9de0ed3ad5f5bcb480c730276ab65dcef1eeb5834d5b079ab676ace1336f416eadb5a12f3ac739dab18e68c487399f5e55f33aa187b8998738db2ed5f0bc9eea183ad5f31c31c7598a17915657d072ce5dc57d8734c1d69786797716734c50ceb39ced0f70769d6628c716734d9d54cf50b098e36c32eb199e31219e1da38cbd0c70c72dce560436c2d4ed1c67a86246055f3b4b396b32c5dd9d56cff 0x5223)
(k 9 17 0x68dd51851eae38b1b1e33a5dcc59950c89976f56304cd8f2d6cea3aab87a87aad619d4cc38cb5474b1ab60c9b3a5f486b2a0cb38c67c2ceb9b2aed8ca97d3c4ff0f11336942f27895a0d364c6e5a56745ddad065b3a179765936545dccaafa7a8ce85b98533a30a6ab4a0c91aad2b2a0f71a6c89850d32a56b0d361c2f46385e9a635433c6a8e30d534ddb5e40f7355790639d6182738ce9de998d31912d5930bc94e2d4355950d5196b5835579614f1475470d995f3d40cf51cd347441c9795f3ad530e71bd0b96556319f31a28ede87a95f58c2f47a9d6bc87582ee9997932a5ad636f591015ea398a325951471a617a5acca9a232abc834a5fd7751d333d59d50c5ecc6836d9519563cc6a86176be95326e147076a8e62b1617b63c2f5471cebb832c659da435a51a62de77a8eca95f2b617a58c3b477b2a9b953062dd117233a33c53aee5e876b2a13a10a25cbd0c91f43050d17732ace85b98a5787685d8b165433d9305ec9d314be9727385b8a394e65a8675863caf85b9da15f1a65998b0649dace87698a17d17a3b4b761c16e5e8728bd34c7687698abca8e09d3bcafa6e18a1da658bcabea99d6c08ca9771de0c56942f476b02a397b13f17627ec0abe1772dc2e69f98157c604ef2f69b9fe19d55c19636c678979c60cb1ccef2ec3041de5daee578ab883b1e5dcaf9a619e3041767d99264ceb0eb1b617677adea181c65eb021deca8604ef61c5e4a18ca9de0933bd8764d4747561 0x5223))))
(br 190
(br 156
(k 9 14 0x2dc2dd6b18612e769de41c29c29ce31863b4cf072abe18e182738cf1c6858624bc9ce0e75e55f1c60e533d0b30c2f2116678b742c8399ab182dce70a916e718ca9962d63b45a4c30ce986609de1ce6e87798936c61cbc9ee9d80c73acc320e7cdc96acb185ab32d785aad27397757c30a9983fcbd3b458c659fe5dd5f20e55cc31854cd772e658c3ec618f759cafb7e1691f47d186224dd0c13b41ca768af19d304bd0e50aa4e8c28c12d4e72dc266d78ca8b9a662ee76b3a1ca2be5bc5ece7304fb3bc58c675771075bc4cc4cccd0e6b2a5a8c1186aba16ac87f9592ae0ff58c6d8172609fe1fec09ce1673fccb99a12f1ceb49d6548564e718f30262cbc9d635a1da3ad811a10cb5a4564c139c2cec0b1219a33d773fd5f0af96f0b919ab09fe1730ed186abaf2186ceaee1ca0c3304e714219a3b4728b4876b92664bb982ceab277a961862c61e6ca99a0c333476ab22662e45fd3b18602bd336755959c2bc6456705caf2bf8e6b1eb185c85cac6182acabe7385e476aae5843c59d1575cc57aee668af96f0cd18619a36cc11773b5574ec55ce68cd8c3674c78e6afe33abbab27786e8b096317719e36d5733430c675335642f457cdd18f0bd57ccd18f39ceb41c32c73833ab38cea66ac98b32a2b2bb95e30e5bc608ab9b632d3b0e70cf5dcb78ce977564eb3dd43 0x5223)
(br 164
(br 176
(k 7 11 0xe51ba38c768264af3ecbb16eac87d95e604694cd3957b0af8b768d7b286d58af8b73ed7b25e7d995694a19ca2f6c99d60fb3bc3bce515f23ea1a96177654334e555c5643743757b604c98bd9de50c475573dc3bc5b9770ff65411e778c5abe50ceb17b0618cd754e4a8657c3458947587 0x5223)
(k 9 16 0x50d5915955dab32a474394ab96b2b6c084ccabad6de883abecc8b7ab61764756b14352c3ad7b16b19956593036c9d5648eaae2de2865ad7b2ae7b85ad952b2728ab96b16b39483b021ea32a3dd6b16b4745ad8111d56c1a283879b26ac8ac876b021eaca91d55c3026552f2ae564e57b4990c9b020ed67d5f15f4743dc9796f1bd1a370485b0267c5ec7b9994756b14313370559041d5f286c38af97723aa58cf872aee1de3cd1d5bc52c4cd070ef2f652d43564382ac8ad9433d43dcc3a3ac98f084cc5d9fe2f68eb7a382cc8775991336f4f5099b7a2decc99ab5c021af6043b55923aab87f87f9ca14b1075ecff2aede8838bcaae17955cc30af2662ae618f750d590838bcaaed58ab897ad67b9990b52b65e5bd3d431c2d4f72f23451d714ad050d4b5dcc998102eecc9a1334654f75ec4ed9319561c3dcc3a3a19a34272b02b586951d0ef382374d099a20eac8859a16056f0448f3334738cf1ba19a19a3bd870a32747b8679ca23a578798ef30d771c10e519a6eab2ab85fccd30218741cbb883977342669591331a53cd810bca3aabb5619a2ee604b70cd1bf564c09decc81debb99a5644bd810ef55ce556d9d03956f0f75ed6b0cb57c1cab7a762d61da1ee5e8b59ca7f8b59bac087b98716b0cb1a2bd8adb022d639463b0e1e6a59fe55dbd16b1811bd3165daae5bc1b6778e71ba4e811e5aaae50c2d4588ad3c439c6e93a16267cc76641bd5e5572bc3bc718db15b31d8706e8c5aae61cbfad65dc604bbade2ae679ee7a82bc41d872845481e8778dd19e368af8d2ad630ead8568c9ad656dbd31cd105d8a95acf70e31ee39cb547589 0x5223))
(br 172
(k 9 16 0xc11cea5832c32d9b1cea59933bc1d6a39633265b90b14b13b68d7b06bcbbabe1822fec984ecc16bcb49772dce70dd1865dce309d96e7b831d9b2d216e2b4cf13319b674bc982061982a5aee7785e4ef42d571470bc98228e7b89b9d62761a539d4764c23a39d8f4ccbd96e13327452c66d5719b2ae998abaee39cc10e70c3334af0af18655c52ce71bd474c73bc5bd0b3cc2ec2bcb196e2be4d860861af2192998284c3334304d13bc1a54ccb70a72661773dcd10d119d4cccd3bcafa8e838083a666685dcef52c3328391f2ae5d8e486e89b64cf7704ad14b1d53323cac9b82326bc8d18f2af2d28c98b3af63ca64d33296735ed18f39a33263d33356664abb8266839ade9cea58a59635e419e3dc5dcef1cee085abcac98bc883af63dc3b5576961530452c4cc3357b1a352c55dab34a20ec9b823827b87794b19337aabaf2e281a29988394b1ee6e8c794b30599107296cf85dd331eec98d58694f73742666e9ca177724334ed2f2694c111d186ccaae0e519aca83d4f715e2ec6694b3445dcb39f62ce15e39c2bd776bc77a66b4b3a083af66acbb0bb67c41d930778fb5ecaf1d62f23723c2d28bc9a539cc11793942bc39ce5655571571a55dcf70c79ce2ee7b861a0e47d6358543 0x5223)
(br 176
(k 8 14 0xbd9791b361cb199f32a6045e439d571793dc55c728e742c1ce3025bac63dd892f606acc9b2ace99f356669a50db19ac9af2ab8619d62f27b9de0c355d5f4ec19aab8669873ac27632a7596e16eab85bb0ed284ecbbaae276c98bb91d1a5655873bd470608e73fc3027582544e8b5304e74746043ecaf19d304658eb3bcb1a9615e1caab9870669962ae2e4cf23e41c7b8e71ce979570971ce8f85dd933dc52c6accfaf23ecaf0cf23e669077956318712f23e64c838e71ee15723e39c83986334c9976b1b2a32609f23e3bd933dc5ecc995711f1eeb192e1de1772e45dc97b2a59cf70b932aab8ca8b939cbb11f0b4aae5dcc99de66a7614e5dc3bd3b0c98fa62ccf839cc3254b909799ab1862c64d775e46bcbcac62ee57cb19f6f2864d7765420e5eb0e7582ec6695e0c139d4b0af296cf88394b6ac41d8d3260c31761de66b62356caaae20e097304c98bb39c39d5758c41c77877aae3ad8747543 0x5223)
(k 9 13 0xc10738bf9852a4fb0eb5e52f17925e2eebf9de12f4ec344b5987266ceab612f0d11e6304659fe3d54b2c6c486252f182af87986bd8b3dc6759510b5e419a18623ace95a19a64cc15e43057f3bc654196cab3a7381e630cef1c639d7752c31673a66ab8c293b1a5654c091d0cb5dd7b3ac9d9773cc4cceb334c096e0f315e266d5b2e3dca91991ee1a26685b9cad2863b0e29c4593333429cc9133394654669a277b3a33a6147745dd793bc5e4bd9773024edc111d3021e6bbb2e2ae41d5f2b42ae778eb16b0cd674ff079af25ad3b1332d68e982a38d99791791a330e1de3dd794ec30c47c838ef1773ddc116a7a95a1c92766ccc39ea15e3dc3d47b94a6f5776243bc5e4eb030d573bc6e8db1473ac5e4f71ce9d98209d0af37595099aee6545dc5dd9555c55d8b334266bb85dccd0cd192caa8e758568550c313336c9d1a23323dda50a595722c9999910761c3bc2a4ad2bccd3d59d0e307b9b639cc158d43 0x5223)))))
(br 142
(br 164
(br 210
(k 9 14 0x5adb106998a4c848863877ade5ac5d8f7264d5083869aae215b10fb1871eed886e9c61ea314d35ac13f38c41c798bf96e6e8839a6b5b3a15f324ad87a8e35ac2be738979d625e7197a2ae3acb598a4cb0220e16a18e3dcdd0c534c66ad6ca8e28d530220eb78428990f6932cc8d55ac392764996141c113f6647bad6c198b0d56141ee38c66ad63ed81675590bd0bd2a469885041cbd15b55cd318e17a7193219334c38d5b19e5a820e6991a2de19eab95b2f59d1430c71ce978979d66283bc7585390ace99a0d35ac19a83abe61c53d930d310761d5b05d857cc715e50a0e142678cd55c2b2334ef1eeb79aabc8b5836ca528c6a8bd41c718dd61c18764d7914f5bc61d6b22c53c1ba2f5bd5acafa7e17319316e33d7955c20e7794f27eb59a60d355c34d5f2bc3542ae57cad9a67a8bc95f39c7196a27e2be4bd7b2de2f61075ec8b1a61fe9f88393f5bd6b0e70e75e46543445baf2294ef05b9de36d6b55cbb1932de5cc38c1f45083ea7e6a8b30f317a07d1f65496e0c7214a11aa6e841cf52d56b3dd89 0x5223)
(k 9 15 0xbb9a26245dd6116161c31581033d575e45e453815a699a23ed595dc5e4c49870688dd624a907b9ba34d815ac34434d6b0c517abcab6de8ad87dab23020c9604f71a664d6b0e319336c55cc51a2bc831c3dd891d6b78584d15ddd51543dc324db0c49810a96bcf7374374b586e8bb18e33d6f17b16b604c93ec302648639bac38638c49872b27b9aa1ee1aa638db19ebc90a28637a30ec0ab613f0c341c1a69f9e6375815ac2f2618d10d3af21865e4ad93f5acbb9deab8b784fca75acbc8b797930d590ef19318760cb597750c698838892d6bdac26685b85b8ed9b62e6c98ff58c1bd3da2dcdd1a65489f97637ac9ad62ae334cc81a231466b7aabb263666f5635e44bc8386589f9761ba6383d46ea0e6989f8d33356b107312b1833a6bcf7374374f30bb0c535e5a8dd39c1af1ce5a97923cce8dd18a69834277b3a66aaec08c9869ae64dc838eb1ee33cb9b2635e4bac61772ae4dd632ec3bcb18b99a6668754374cd6dc6cceab26c382c661cc5754154c90c92144e86296a1de66b02b0b2a05d08392f3ac99324568af9071e62b442caf989584dd064ad617b3021ee3ed930fb34c5dad66e959061a0eb1b7a0dd1a6b583acb713f30e2de75a5eea98a1a631c31c9917624452c41d630ef5bc553542ec584659d62c26d85accb20e69818a23c990b73eceb1b6648738ef20e3dc2c63dd952fe4b877ade52c654738f72ecd527585 0x5223))
(br 172
(k 9 17 0x17f14f2d6388bfaf26a8bf8afa6e39ab5a0e296608e6a7e5dc2e2e6abe5fcb39ce13f17153dcd2ee6789f9de2c6838b583057f2d6e6bca1c557d7950c1fea58bd94b14364ce73024dd61039d331eeab84b8af19a0b74ccb785baaecb85686193337a628b79aa634669de9b851cbcaae69834d5752c1e6778d10c0b82b58cd8d118b2fed193316b5a50b0ab82b4f3334608c09772dd3365d3f0bb2f21336bd991336dc4cdab15767c1ce998eb1a6c98b89772d69f8bb96720ec6864ce727ea5a86ce8de8b4a9e4cc3c4c983ac648619ba838f3605370b4b3a59c31a7a879b02b58788b5b26a7a7e1f619353cd51e6a5b0a0f74fc5cc608738b753c34c73b16132bc81deb996e5acbcb3aab8c097b2d665863ccea7e16962cb98d79b55c463cc59772d6ce8a7a160d333d7955c73462c9bad62ee9994f2f27b9aa18f674c081724ca66c28638b51ee1575acc14dca59e60c116f3453716f16f31c302c286a8db1ba3cc608cd1a6ce98b4fc604b999d3dd6b1732f6a387b813269b262bc66a8ebca0e1573262f2bd96b7145e4598dd0bcaf68386997933c29eb8855b829f9aa13f5c4ab8134e7704c10abaf2ec8c780d539c2dcf34fd331f6bb899b162eec18839575cc41c77ad65e59d50da5 0x5223)
(br 176
(k 9 16 0x13706ccbb39cc50f734c5e4c98c98f719a1935e4d34ecef0e742c0cd55cc38f71a6db84ecb70e71de698cb64cb7a9e0bb1073adb31ee29e69aa61d634c6cd9319361c5cd6f04e8c93ac2f27799a37441c41cef19a374d36054712f2ae0c79ceb1b6e1a62e62ae679076ac5cd9f1d6668a786997955c55cbb1d6c98579b715764d870cf1e61767787795e1075cceb5bd431433ac7b8a39a628e6087dad228e50d8715328e1d6a192e1a628ec38a19f66cd930e71d634d4b061aae1ab55cbb14731c304eb1470eb50d87173302286c39a628634d4b0fb3dc3d75415e17a324eb50c609372a62f2ab83054361c354a1875b0ea38a1a9642860889276187225432961a6488b589d96e3fc8d050cab94b2bc8918268864d430d12f2ab83bcf9604326a1af652c326a187c9dec38858449de5eca5ab60ef4ec3bd475a48b14716f1071de2bd8750c3bd57055db351d690eb52ca73359d0c785785b9ee0bd92e7b9a69d864c9739d4f0e731e1ce978d50e732c2f63fceb15f0ff31e609ce46831e60abec48739a6a581dec39d614f63ccf17b2962cec98bd9932ec4bceb39c1deb986e8cf1b634cb1b1e31e578b18bb39d0750d8d0a7a762dea39870e70e734c53ccb52c2de5393b07d8ef64cc38c7ac65bd4f0f30d539c75a962a851c778f74ec738609930779ee0f71ce5ed9334d3b0972bd4f06983ecc1314314d539d4b0b1a9e29e51d9314f52ccb147064a8e698e70e752d8127457c17b52ce70d31ee5bd3b08f32d4f63585 0x5223)
(k 9 16 0xc7a5e5ac4bcb583554f2d6af883aa6c8821a978f553c4bd3b0d54fc5ac998b5a761a6a7abe0fb57cc4a96e0825e0ef4bcd56454f1d91732d664cd551c2a5576542ee63c9796b53c714147314a7b8a9787148519aab864d472762d6a78deaae6ab2abc8bf8dd3165e420ebc92f31431c31cb51ba15ec889d84ed7955c2bd4f296ec85ad0714f21aab92f4fc8517f0c5aae51ca5b8225e0ff4bce73ec39c2ae7398a3dc6ea9e608bc8ab96b4fc6449dab612f1f43dc73a1a182c58c58b592f1f59118a0f217755cb95e54f0b52d616a648fa1a65c8c17045982ae5acb72e67ba1a0f707534cb95e45e4c551c5fd4b3540d535ea7b220d5644a7a7e32aab94b625a509985b93b5ad3f10d0c11eab58cb17b0e758c7b873b2697a9e1d617f3bc7b9aa0ef3543dcd30c09ee64ccb5ac1a6b58a741c5bcc151c4bcc48c10e73554b6140578bb5e4ef17936c1aa578c13cc304e717934c34ab59793dd5707a9e630e30e778c098e2e63cc69a0eb589d9772e668c3dc56cef2163cd6b0bb96e1ee6d90b1c72ee2bcf30698c55dce74cd574fca982ee57a5e065aaec78ff18e9989793329c15e9795730cd1a961963fc1de838b734c3fca30ff31c6082dc5fc6a97a32460b4a7b87b8162668cf3bc334eb0d538c41c668d534c8b5e42ae4582e67799a9f86695e0cd3bd871d60ef5ac5e55734c6094e0d33bc0f6bf8e70bf048b4abf9ee6a819a6a9de1733bccb0ef36c3bcd30cb39d5716b3053351d9d 0x5223))))
(br 194
(br 156
(k 9 15 0x7d96b1330dd2cead8d509d2e4611ad10d56cb50dcb1e5ac34cf734d3b1ce2dc3ad8f3745ac2bd8f0ef3d4d510d2d65c8c21811eac78e702e4d363d0d2d41bade85a94a3d58953c3ec2bc64c5b9ce31e6aa1aca83acaf0d30d30b9354f70d31ee728eb4ec2e44356909d58ce70ff1a63dc638cf1d62c673b0235e61c27412e4e98e2d5ad3d434c182998eb63cbb83dcd507a9ee6787a98e30269ad6c6841cd313b1a66a8b71a6de98a2ec354c73d4ef0c718134cb199e0a793a7a8609fe312b193b36c1a69d9ca08d1cace9d6ad8608af075b1e3fcbb97214f14f59cb918958ce71732943ac3bce56043541de698c7923354624db2741b64eb3a1de34c6d95a7aa96bc8a789dbca60411a5c85dcc79cac085c9810d330c9db2ad689d8cb034cb13958103ad8f604e706987398aa7b2a8681cabbb0218acab3a1863029d852a9e6eac239a16739c7b8509de6a89f83c4e715e2ee59cd37559d0c333a2d6e68d08e0b3a4c9823945a8d999d182de86a8a7b921c91de4c8a13043146185ccbb967315330993059d0b59aa675cd0d52ce67462b7a4e83546f4a78c33c43fc674af18611a42c619f6728c213327434c618b39774cce52645a86e4c087dac63c5bd7341de34dcd0d33c434c23cef2f67a874cef3558d2b44fc2dc9bb2a2ce53cc704c8c739cfb07da9e698a797713275809129cd30d32d4e718e0d353caf0558a734cf735430c4fc23c6a8ad53cd30739a63fcb50b91025b89902dd4f39c678c742ce54341427b86987b8eb7354f1cd4cc6344ec57b9a18a2c65b9ce7d87354f1ce41cc337559 0x5223)
(br 164
(k 8 12 0x30eb096e7287398a1226a82eca59aa1867886a98aac83955b15935581186604eb5eca58bdb0eb083ad811aab7834c2466a9ee30272a763fd6b27419227e7387a94f14f58c2fee49226a83d4b51790f530cca9aa13264a0e05b922181244eb3142c6d89aab093ad682b2838f334c3c4db0c53546f45a90734c58cd51bd33d7904e9aa16341cd323c25e6f4ef314f507f94f4bce51792d615e998788604b7394ff0c0ad661d3b674ad0c519635497853857a9e16e7dab22b258434d4f0f75ac16e4bcaf3ec32c47cbb2953b0cb25e29e1462ed2f3ec5ece71e641cc305d061c892dc5ecaf96632a62ac2758598ad0b3354f5374394cd872986177302ce87884fd7734d6b0d319b64d593cc5ec2c6658bb18731d6b0f32dd7f07f9961e67ab120649d64e8a50529967285296ab08604eb14a3d42be758a50cf3d53f0eb1eacc8bc89fad65edbd0b718e3cc584c961c0ef52cb79862f62dcff15f3ace54bced 0x5223)
(br 172
(k 9 16 0x3bd6b4ec16a2bc2d4bb39c6d96b09dad67ba1a0a13dcdd08fad611f5acbc9de2d64cc2ed3b3267bb1a0d28ef1a53d53f5ac99b3a09f97647c354354bb1869dad66080f75ec3dcd35ac5ad633269d87ba8e52ccb10d39217664d8d18d1bad2839ce48f76357b0ed2d6d29a32c664d3f14f42d3f26e34cd28b5abec68d2876b920ed695b95ecc13022c61da276b1976372bd87397b64c0b36e53f33a6346eb4a0eb674648af861b3a434e5077a760912d4e73b42bc8583c9f639c4dcc3375812dc2f2c98c99aaa58dc8698eb28e3dc394ed60439cb3ac61933b46058d53ca5996b08568699da1a66e8bba8e28e3bc9f834c5ad3f3b5a518142c16e39d3f28ebd87b9671ce0ed34d470b74dd931cc302b397f28e2febd85ec69a8ec986a8e74cc3bd370dd0d52d41ea699da15e99a7e4b87699333a7889f8e70ed1791da13a50b3a1dac99dea59e607a9a61ea6aa7e1793acbd85acd330668cc9a7e538c30c115a0d56749d0971826e86059d34c326738b396b34c1a64e85d9a515e6ab3a0d33d4ad0f515e6ea7e9983557913313f0bb09d355333bcd2b3a2662c6d995f2b4186af861933314dd4dd07 0x5223)
(k 9 15 0x33c3d4d533a25e3fcf30ff1eac484bcb59fe18b57cf532a2d6b1a7e2963d44fc9796b6055b12f1a32d661d5b4ec33abc8ce85ed9d41c97b2a099b3a8396b16b16b34cad19d0f75ac2745aa0eca86757919d2d62346eb2a6a9ea37e6b4182cea0e2f2978c0ad67f8ce8ce98729cbf8608779a63dd6b0ad2d53b51c4ec6583dccb3741deb58b58cb2767b87a93b1dec98e73541ea434d56241ce6194b1ee11f3dc638679f6c98ca860b267585b8cb0b73fc30c6558939c5ec659ee3ad634bd4f0db18152c23e30e57a967287b8b398152ccb0658c152ce70af0b930273861996326296434ceaf218a2bc86b0e196196c09daa38196a3b02ad9d614a6245c9811a6b186754b2c62963acb19ce2be3bc578a39cec0a6e2f630e65424c978f360424cb718b2ee1dac099539ceb0af0af3946d85ecc52c6739fe9f8b184b9633043bce50af98634a769d63026983ad811932d6698afadea385286d8e51ba324699f65ac1b634c913b43b43b4798ef3241d63cced0af3ecd36053f0b50db3ecbc8b5b1a5c80d367db30e542d8118958c51d930c5216b7b2a9d89f9630ef52c12e6d8c35bcc10a5394294f71a69d81bab496f4ec2dd936541b62dced0fb0b7294216529b62c652cc332a728244d53dc1da2bc9118669a3e12f16730452c62b921a62f65b86288d305a52443ad9339c3b442ca50859ca1dacaa3e31ab385298a6584ec5b98a1ce65839c5b9a677465b1a1f614b30425c52cd314b2bd8d39c34cc68cb3ac8d0af2b4b90f71d658c0eb1ce4e98a47c7288fb1a18a769961930e542cbd875abe4e8b58d29ca2f6afb1a0c331cb18739a676857ce515e1ca75a1a5b8578619ce32c34a57cb73ac2c4fb3758153d61 0x5223))))
(br 198
(br 172
(br 176
(k 9 15 0x27e3ac3ad2313f28c57b9e196a58a78c791f52cd316f20e53c6bc5b873a0e2bd3f42c47c1cec7a961d647c334af1ce9fa861814fca584fd3b2ec2dc768ea97a374eb1d53343ecd18d1ade52c698c0a7ee8abe31e2de619b30c113b32ca5073a9669853db326e5b85fcb79d634c31c3accb1cea58768fb2d668d3f57c58c172738b74fc63a161073ac699672c6334c98c98b599a9f8bc98352d431540838e735e3edc5375e91c578439266d3f0bd392918cdb263921c93ec724d120edf85b9c953daf7941cee28e3857dc731e27e8fb4e6ac1eea78fb1dad7bcaec9b55ec1b639c77a762de61861a961de29e61861a3e1867390734c3bc1ab57d4b30cc70ef14a276a182953b5ecf709b98234c31ce309f9aa15a609de0a1a7e58ca59821a6839ce16f3bc35e9daf67b95e29e1b55ec39cb713b1bf1f65babe50cbd05ea762be5b94a29e4fc9b9da0af9f6da9d516f7347547698f724296daaf2286ce982758e226e27e37ed786e9070bb39c75873a7eafaf60c34ecc799d5ac304bd8609cea585e876abe3346eb02ee852877865b6a42ca189f96e1125ad9d20e6686892a10733436a66982368d506a839d3b3047586a95e394950bc9ce3446a8528bc9827289a604216b7b3a4687b94b068cb75ad3f2de1bf6bc38d3f1ee41d7b0838f727ebdb2629e5e4c087b8af96e29e73af65ac839a63367844fc7bae25e4b5a865e835eb8a9e62c2dd5f1d914334439ced0e73ed7b0cd5ac41d81375a5 0x5223)
(k 9 16 0x8f94f1ee2f62f6738f72dc6742eea5af27782ed3b0b4a7657a160af26eb18bca9653c52cc757c26e33a9f9ea63c8f8698bd8d33dc34cef4ec29ee687f8bd6743542ecef0d51793bcd30ef30d3b0bb1ee4fc4fcbdb4a8f982b583bc3bc7bad69d94b29e65813e75a7e17a14f2ce429ca1aa698b397673869a3e3554f18258c18273b1609199a9fb2e14b39d7f0cf11f29c5b8b89de18b52cbf9ceaf8998c5a7e57d83066a7eb5b9a0f162cb5839d7f58c0e72ee3f8c9ae2ec8bb434f70c997f3dcb398f2ee060a9e57ceb37a34abb9ce35658c6f58f1ee678dea3ebc899839c7dafe5ac9982bdbf1f615e999af5dcf70c7852cfb19a579935dcef0bca963dd1f0cfad62fe75847ccd62c4cc4ccc799abb84cceb26c39c5696b0bd1a27b8b316e3ba3babb976132758678b7334f517f04cd69296df99b1336944ccfb5dcb395e9fb3aa183ac5dcd353c5ed952d63ec50cf70489a67683b499ace60c3fc334ef0c139c2bc2fcf70eb4dc7fa66bb8a18ed32e68c85afe099b9e779975bd9d0db9a339ca58c757c85afe26ece89197f65c57d8b03ad5f53c3c6afb2e216bfb0205b9ba48c679ee2de5d8b79821ee639331a618f354c599b18142d3f5adcd13f0e75ec374bdafe0c71a66e839cb73055f0d30c157c39d7b59c5a4bdb4adaa7208595f62d3f057db562d3913f5fc62cb18c5ae2a185fd3f177186a18638bb1ee27e69ad602bd777754316b0d315e66b1e5bc3bad7ace99b3a31e2ee54cb798f4cd790ce8ceb465b8c0b1618f57d7918f0d519a186b7977674ef4dd07 0x5223))
(br 156
(k 9 20 0x41d431811fe4ecfb073a965dd330f5276b589d87f9eac383d53325e41c7b96b0839eac3aa63122ce2a657d8b3d4c08d999a1972ee5ac66bb26050d0d99a50dd625b51b31ce59cbb8bb9ee2dcd0b56605e51ad3ba6846cc3667b9874ec73a861ceb38e4b16c886cd892d663c32c6d8c11e2528778a52b41ee9d98f21a13a7397219631c758d336654832cf716e34c8930e5e87b94a1aa4e8234eb0453dc639721a636c6787b96e177724ef08f31cad3d466c38c758d32f5810510779822e46d47a8ad2a445335c153c0cd4354f6545dc61c839ea19a41ceb099aee7383dc1ee6056b31e67b261eebb836d3b31e39cc11d6266266bb8d5839dab78ca19d6af8578ef0eb2ee5acbd06a9ee38c304bb9a62ee759874ec3acc998763c34c9d875abe5ac34c75b1e1722a5953d41ea5489d1aa21a1a64e972304e75a54f0738fb0cf3dc39c6785dcf53dc609a619e71a9eb3850c63c2bccd3022ee7a9de0ef63cd35a431ea7873aee0cf624ff59c1fed58d78758e778cd59ea63c6ad8157d4b0654e753c29e718ed60418b2f4b932a31e20eb999a35629e698d5abec09d61a61823ac529ee9d829c639d626631c7584689d132699ce0bbb1e698cf18e32a66a0e3121aa53d430b5a9e699ee7aaa6bc8af85e4eb0c71a67685e4eb2e42c4dd15327e66b0215f3ac13f3ad5f10734c7bb022beb98af62c19aa1b2a2de0b7304eb15e1950ad2e54316e7b82f6af9ce3dcd30718f71deb585b8c119a1b6af8ce9de1ce5acd33b43045c9f69fa760d32bc9f89f9d61a616e758c79b332a60caf0d33ddab1672866581af2dcc13ac3bc75a7e27e3acaf0bcb4e59c5b9a614332c3045b9aa3742d65c99534c5acef3dd3b0af8d316e758af90b3342d2669de1a6334ed0639f66e8d29eec081ee488d32f44e8b11821cd2f460972374e753d61 0x5223)
(br 176
(k 9 17 0x20e18157c698ef52c3ec30eaf90710734d8b0fb63c57d9f4fc2dd9508392f2f441d731ce06ea0e3dd731ce32d9550c3443357b17b5aca593716762434d5318f20e1c69791f16b3dc1935c4b905cb26ca9cea1ac60c18c330431ccb3bc59c5cd81173312b58b3ac61a216e66af60c4b02ce9de9f859ccb2e618218266b166045acb757c34a3bcbda7e166afa6e7f88f90b09706a95e2de654910d11b6654a516f2e4f71ce3960ed5edaf1791631eeca96b5a52f0538b7186b482d2659ee7785bb263b46987b9b639d1f50c302758d32deaf859c5399a2d61730686d8529a25ac3bccd0cd3b5e5077ae63b45cc2e56f3ecd1ba26085c85cad66a8694d32160af3558965429c2feca9813b46dc3dda519533ad3ad610233ab5b465ba7e9d839c9da7e27ec785bd3b17a9189db260ff62416e3fd6927e64ce70e73ac1d65e816eb19fe60b1e1b339c34abf9af1a55a4b3b1e0bd36c3ecb38a1b5ec79b3246c495ef285acc78609b6b49d127e64d1f11f3ec779a232c0b750cbd3ac1fe47c6253b304659b637415a7785b9d657a86619d636c3accf15f3fc65867a161967789f8c9ac63acb73940eb4ec5b8db50c50c658db1bac4850d3b3bcf70c9a3e6394a13f62c6951f32634a27e3ac8d2d2fe8b8b6a1a60ef25ddd2b4b91430d33129d8a1a3e0dd14a2e463cb58b93553f30ed2847c3dc69a765b8b913b355931a532665850c50cf71d69dadeca87185b9fe21a14ea19d60b750cb39960c7a8677850d8f14e8595e09325e75856ade1de2dd3f0ef15a69a7621634c304ed0b493f694db0cb3e51f33418631c659ca21657c6997a1f26d4b90e31963bc5c99a2be1c6858ef1a63dcad07349d3946950d0cf1af31c778c79832bc4fcd32b4394624c7073972698eb2f4122d28ef3343acc984ca7e768bdabe5b8254b10f232cdd6054f 0x5223)
(k 9 15 0x31e5bc7b82d683a7e4bd5f039d5f54d3b034d3f13b3dcbc98231c0d33dc5ba7615e678db5fc77b1e32c7387b97f1de7a8b5b266a8e08305c15ad890e70c13ac2bc39ceb67c1ba58cb764cc386e88f9961966085b9aa7b8b18b72d657cd985bb263027798e97a9e0c332e674eb1fe2be3bc31ede9b51936058953c2f22fea79ce1ea53cef3554b13b1821ee2762767784ec54b827b91f53c1ee9daf25683053b2ee1825ad6313b2d66a8778f72c656859c5b8f753c1b6a78b59772dd1f0624e553c6d8eb3041f61ca1e4f72b43458903bce55e43dcd13053b2945dcb584cd6329e1ce6ab222eece922f290d6245698b2ee33623eb5977764b1875a76122715911775e4ceb7a0eb33c83816e61cdb53d1f11f58c47ccb1772c6b9836d1f0b716f2b4295773bd3b1772a64ed9d33420ec38bb9c936638ac39a236661d6b26604999a4283446bcbd32d890cf0db19633cf70bbb927795a39c39cd986db5e6a8d99c92dd4f1231ee15a3354f3b216b67cbb87bb661163dcd51dc62c3dd4f30ee2af22a61b648d9f2ee5ad9d3d453c5bc2746692f7657902550d764d565543 0x5223))))
(k 9 16 0x25e47d430af06d9ee394a50d9a5edaa9e3fc13365cbd8eb51c3ad3f019e62a8e334eb50c16ea1aaece8286739572e44fccd28e12f39cab84bcaf6dcb79931573354f3545dc7b83dcab9932dd4f03dcc3b4a6042dccd53c62a5e1d62ae698aba16a987f8eb0739fe2e65dda504b9ce3fcbb6953b1733ac6242ed732bc3accd2dc3143ccaf1d6334d3066a9e19a57866ac60bb63c3cccd1922945ba7685a7e19a0f74ec2dccd0a33fc2dc668cb3ada551c5dc2ee7b92f5bc27ebb8d319e36c7199a0c339c1b6529ee1af3dc6dce72bc38ccd58c5dc5c55730e36e23ec392e1b6b781ee529b639c69b2615e34c6d99aa785793f14f0bb4fce70cf5bc5bccb0cf334eb50d6115736a0e758c75466aaec8839cc0b6a0b7394668c3bb219ac795ea78abb3a29e1af14a25e5c8cd55c29eabad65bccf1571ee1da739635dc75866835485aae15ec7a9e29e5dc53d6339d6910b073a765d8cf05c8b4a9e739a633439ceb0d33dd535e40b715e32ca539453ca196a16e29e2dcaf1866a830ce518e29e2c4af42c09138d0b13f3cc5b8eb3342c427e489aa2ae669a61da13f4ec2dcaf39c4fc53ce73ac6698ab0a720b393f34c4fd0b0f71ce4fca3af6798a38f3066b3a5b87389fa164caae2760f751d7f13b19aab8c9a9e4dc64c3dd7b2de10b5fcce976316698bf96f65c3cccd4fcd51631d63dcab96f32651c5bc528af4fd6116b03fa6e26e578c599e3dc5a54f6cc302b18cead25bc34d731692d65bb2e0af16a67855d6953cb785fce70e531c604d319a3cc334579c69fa1614f39c7f9735ed390d30d34fc3544c9ee3ac29475ac26740a1674cf17b15e8f99a0cf15764c29d3f3544c8b4b3ae48b0866b3adb855d710ce9aab487659b5ec9717b2ae33c2aece9ee15e1aaab8b49ce9f85ccf72d28f9760bd97f39c2d4698e31e66a8cd4fc354f716933d3950d59 0x5223))))))))))
(br 123
(br 156
(br 145
(br 105
(k 8 13 0x53893334302172b7a4a5e8274cd55d590ab8bab2e624b958c5bc2f55916f58c33ac0aae654bb82dec597a55d5d1af099182bb810a5c97ab7af2758aca4a5ac4fd6116f181585571575dcb191e32a674b08b0ad62aeb497750c18d0992fc914946b4b959cc3855c9b17a2e5790bbac21772e57905b0b928d8b0c48b15e5570d09ad2ae5caceaea7626a52c0cd23d6f316a99570c48a19755956f18958c5bc5bcbd56417ab796555d25163075adea98c68bd55d790c595929cabad63122f2ab859d4310755c286668bd5d5652d62dea99160c6aca565772c627eb38b28bcb1aab8254d515718754cb197719d564634ceaca5e8dd0bd2e56f264f5 0x5223)
(k 9 16 0x1d62ae718dd18e2ca55ccf0c10a73346386699ea98ac8b3a765dc7f859c59cd5564cf1571325d57f1254fcb7052d633d4ae8bc965072ac65caae0dd3d58106a9eabb81cab2aba7f8608e50b90b713660aba07d574dd0bc98526c59c2ba4daf2ab9aa9db122ba0304db5bc66aba9d8669615ac5744fccd5dc1eaca867b021753d5770ceb2a5ac5d5772ba66aa62de5fc35466aeea58b999130a2ca2caca985185574575731855dc1eacfad6e085757f0db04c91e75ade33eb5b5e0bd0cd5fc2f56f4945bc3ad7f2e6ae866aeece8728d53ed593bc2f4bf97715d59c3745ea960928a72bab797a758bc8316aeade58c3ecaeace5dd592bc2c6be8b78cd95e5dd5955c15d2b2608bd36c55c67c312abace5855d3753b0b1af233cf54d42fe30466aca19aca9570d5afe6557905397316b1754956509b24aab99a161195594ab99a394654929aa374af5dc674ca8a9aea2a62a6095655573542aeca9b6bc83545a4bd2de2de668ba8d55dd250de95a2de5fcb7b1a55dc12d2664cd1aacaaca2ca61c67ad67a8bc96b062c5dce3494cd1c12de678668e5655653fc19ab797d32a2de1aa3343556f1b6928fb2d65e45bd97594c385b89f09f2ec57ace1992fa92892ade1aabc82d2479761691aa38d2527c1824f8c69aabcb3e2ee5bcbc86f4c6af25f44957767caf55d3b0b38578579822e57f3ec0b3634c10c15a4cfad60b297a1de6099e17255c2e57f0ceafe5e9b60e0b3a654655995fc6756719d14abb8665775d4cd1993552556543 0x5223))
(br 134
(br 154
(k 7 17 0xe73362dc55a9e4ec4f9530916146594a34cbb87f9662b267858d4f2f22a666c605795bc2a62a4cb29e13632ccf5dceb0be9531fe55c2aebea9e6d8cf0bb96355cb08b1a9e14b0cf53d815e4eb30433c0fa429d624453c29579304b119d09d1f434a2754f60413b58da516f2d659c4ec65ac629e528c16f429eb1860ac227633cb1aaec0afa37a3025098533a1b44c89d564dd 0x5223)
(br 161
(k 8 12 0x5dd6b17716f4ec29ccd29eab87faea0b10cf5dcb585e93b3fc6d8a79cebe8b98c882e4a9182f28728f29b633ca55f58958c65439d630c11962e6668998cd0cd655570e758d770cd1632f458ccb3fc39c10e275c12f455c64cbf98939da50e76b466c2f45c9ce3357d0354e77659553d6903fcb314f3044ecd52441ba3fc9db1a0cb634c1067a9ebe94a0ad33c4ecd5196ca82cc6585dd3b29cb9957654c396b0cf16e29c579a135a6554f335610b914e2d6e685e8d52654f0b93ed8d0dcaee928b5a7a0fa29c334658cf0e758ce5169355950e72ee32a59afa2fe19e09f3357f2ce0cf335774942bcfb67559 0x5223)
(k 9 14 0x2ee1562ba73ac606f5753b1fe6587f862d572ee2faa78aeaa658ceb33c2fa2f4739d663854c5a54f2c6c286f4c0a9ebe87f8b48d2ae9ba14f2a655d95075aa65ad8d0a990e2cc5cd635a45cc5ad5709f1569d840996ae8ae89da9e1d6abafa296296bbaea6684bc9fac60e75dcababa06daf2ab86e8d50bcaae6daba9d85acbf28d9f5acb196936c1af1bcdb17eab8c70bb8abad2574b5b262d6b199e1cac08b49770db58c5e4b1aae73a9e1820b1afac09ba2f424ce709715d1635f4dd0cb29460a7605586f1ceb199633cb9032c9d9baae85e8c118e33d4f3fca96242fa9d81335cccd5dc39cff0b91733353b1571aa1aa9db2aae8739771722f4668439aa2ccb5ab22d61ba39c2accd274e889d8d50e36ac655811cebca9e0cb1574eccaaba2d61ba1ba36d692746bdd10295af55cd5af2a7b121fe1774fd5d2d62ee584575730d52ee5756b4ec4ccbc873afa2eec09951792d65f40e56ace3326bba76ab86255d0bd5dcb485e45f56164cc197739c4bc4cd776043944ecdd1aab5838d7732a0e76cc6bd895f438c6dad61726a8bea5eaba9ed296e053d5966c53d7715954cbd1621a15dcc10739532d6b18b1ade2c6ab981039da158cb5aee32a5745dcb5af21a530ab486d96b5e4bd06dad25e4e7302a78c28bab2e18553db3166275592e42dea99630cb26629d7716b2f20b7634a996b2f45ad8153c27cb78ab94e53d593342c69f8b193630a26d4f1591a553c615612442e69f94f1fc2e42d6a7af207f3346089f9b305b25451972ae89f8cd2deb08cb96b5658d0bbb4a2eeae8c4ad65646bcc5af214f304db55c1955e5571a15dc4fd632e613e2f4ac8db5bceb4ecd3 0x5223)))
(br 131
(k 8 14 0xa954c9d8b1a5e5e8c1173336ab9432a67a8a2a82574172aeab258ccf13313b16e538ab8978bb99e276574b75cc9985da86133565533bccd0b709d3bc5054315327a5481eaa1b1630e172c4953286b1855caeb3654d591411de2e62c6c4a7e54d3b2f42a62e57917951458ca2866d5928a7584d8509de2dcb95742e6ac9632762e452a4a6082ae50ae619b50c50c6318326c54ca916e5399a6d8136b2a8a56427c9985f4bba66578cf50c61c4cc9dafa2a6bb85f8bb95eac8a2ade5853518d5045bcbb89d8cf59c2bd7f0c3a7634abb9632dc66aba09f55c61cb29ea1671f55d624dd16f2b2514b297a595595bc5653f2ce58c29d5736c4fcb196724c2eeb19672dc2dea28a0aee24aac8b396f58c66d5733c3742ca60a8a1baac8b91653342e4ac8cd5dcf30bd05eaee2fc2f56f3acb18b78b951421c2ce5c8b795a1325e9b630e2b2b7956282679ea0db29ccd54cd3 0x5223)
(br 102
(k 8 15 0x13e03d9627f87faee27e5589f16b2c6529c61d653cf3052c93594cf04b9733ac3accb1063ccb71770c19773acbc96e4d83cc5653b6645649d97a30e276b394f36c634ab8bd0bd7056b055d5962c27ec596730e5e53b16b58c4ed4f574282a78b70891824fc67ad619e3169f8caa9e6d95269834cb599e53c34cb58b756417955d951735645656b29e6d8c898106096955d7929e5cd3b055cac95d2dd731c62e6b5aee7785dd630bbac6ba96b052aeeab819eabaf2c6827660cb597717755dc1054a76eab1a37a5e89d8528fa9522f57767458c53dd50a955d955a43069f875afe4ecb1858d7716336c5dcc596629c54b3a759fe3363fcb197733c306ca93b0eb2aebb8b993b2ee3f96e5ac6bc16ebb8ff5a41b659afe2ae5fceb18b0f32eabb8bbae667b661b62ee5a4235992f21e8b4aea60aca3ba1730db5fdc30cf5dc5dcf3057aee59cbf94ace85fd996543322d2ce8cf5dd7556543 0x5223)
(br 106
(k 8 12 0x24c6d95953c2f42f55950c60c2f4aeaee2eeac8c1ac65b9832f46d95d2d630aac8b70bd2b2bb8678d28165a52f4ae96e36d6316311a6097214f6146141763c8f492a6158d0c289d185245bd2f56904899e1a62ad6b1b6b28614891570bd18d61569244b72b27a84d86db5a2dc2c2b596530a18718249ad213a304db0912ee4fc53ca32ae304b72f45cb0e499570a1a9eb584e9852dd690c15e43d4a1aca091275616345a416953cbd6155903e96926c5b9591a51a6304b95753b 0x5223)
(k 9 19 0x35a6da862a46b4d32b413a11a54a9e1a6b2832c8d0cf595570a19b62ae53cd30971a65495ac68b5867aee37ab29594f4b906dac63fcab8ae9621965f439c0fabe99e34cb153c2d25682556934d3b04d9b633ca53c42dcc1865a6613a3fd4316626627653c58cff0ef1fe53c851431fe2a56f32ceb04d8af50c7f96308532c6bcbc9973161ce3592a3d86d07b5d439c3697526c12e4d8b92145d442996bba860428cb5dd435cceb0ba9de498ac9662b25d41decd8a799b2e62fd77058c975dd433acb5946678594baa8653c2c6558559fe548c70b598e61c5c8b19872a44896e71855cb293b50c9a8cd8be97550c50da50b34d55916309714618925c7f07f2bcc3a8629e564ef1594d4f50b194f624be94a14a1692954f0694ec53c5a4a0ac67a8448b32e43bc66d355649d00eb5e54326a624696f457450d9d2ea2ead2ab209daf2a189d94f2bac4972428a78ae9653fc25c75a7631229ecd8c483ad43595af3d450c1bd892ca5c84b95616325c55989294a936c36cb18cdb020f566d4f09d29e5bc39c9156453c9f8cf5ac33c59cc49b65942d2a7ad616636c67ac617e10a5d4cf2deac97214631623d3f0a33e4ab8b78d295d62c2a4db5a42debc9d69d9a65e85642ac59a6a50ce705c9ce658ef05e85d4bd3fc4eca532c53cb70a19fe1ceac8a185d45647150c50ca518c518cb94317ab18c0ae6bb877b36679d61a12ca4884dab21ce1ceac8ac95d17a9d9d617a2456b0a79ce5c9a62c62d2a78cd8bea8627ca505296550cff0c6ace2949f85296555c39d4f4ec1a67389f2ca0b2b1a5e46957d2a5432e455ccd8c297d53cb38b29c13324d477afe0b48eb5fca7a8634c5fd3539c26a568b3957274274a527d5936cc1 0x5223))))))
(br 162
(br 140
(br 121
(k 9 14 0xc58498852d42d49d2da2c46d811e8e96a6582dcb696a678bc8b30af196ae85749b08faba4a85751f32c598b49332b4db04aaba0c712aae93217f31c4aa9e2ce999ce17e2dab78d2a9e2dea18d296f0b95751f15d59c136ae8ad5e4d33042d462cce87d574368c10ae982599a10b52ba6781d64a99d57433a428ad2cd7704aaee54c2e4d3274c909717d33a4882d2ce92246873922ac9652a659c19e4888fad2b78674cf0cb5a54b2b4166569691362fa528baada368b68a9849a9612eb397d0b3a3eb795a2d22d252d9d14b2debc96d234c109b11f11f26c234b93055d19d0528d0adace8bc9bd0a56742b2488a32ccad04d92eaeaee3e456459d752f233a16e4daba3422ceccada6090a6885681c5690d8ad2aeb3a5f4c08be9811242fa308ae8b31f2c093225ca19812de5757d14f47c2e65757d2cc23e3096f296df84a95d1665b857853caf5bc2cd5d30219d2ca2bd5d296604ff59cc108f96e26c47c528b10812b4cb1432bc2c45699e2d6574b30b492a66447d810af5742dc1c4af59c574b33047905ad496747256d0c16843fc1a2b2b3a1a2ab97f1a55ad9932a0d1192b6b22322654304d15642ae5fc2dcb38b39824e85b57f32599068857992bfb2a09b23430426c438b36c4990ff17e1fe5b8409364e854d991776c4c90c12bd9d57412a12a5f9322d657447c9f3045ac6591612a64833aaeaee51cb78a4b0e15eb39663e581214dd 0x5223)
(br 161
(k 9 17 0x2924f9ad1f266858c66aea2ea47cbfab259cb2866b064b83357d58c3896734a5d43d4cd5dc59d831495adb118319a5acbb0911ca1f21772249f2d61a65899a08b2cc5d87d99e3448d11f19a2bca516b14e34c124dd0813249d6742eac6995306564b58345593741bac6975594374669492ae192375590dd5959d2143443442ec5c9cabe846b1a2a634c9d09710a10a5d9ba518c687aaea13a13a588c91a2ce97d17d33a2d2a9852aee2141f22c4b72d623ea98508b13fd7533433411a266529531620a73fd6b3359d0e51c41c49d1772ca429ba65827464b3a1a636c728d1634166488b917632c64afa19d05dcb732c795645bd7d1c96442debeb6236216eb28c9184dd26419ece83447139c0cf5bc5ccdb0bb39d7d1b45f436d3309f6741cace9530e5294a70b987514a2bc9f0850ea11f5a49111ace9a2668324eb19a1ce6993a0a990a2ca4a9a21ce9987fad613e39c13e26cdb10ecd85f4599a27f85bad654dc31670d12dc71374c10b599b17753ccf0cd27ca986894f05b9a22ca6b4be97533a294c104f9533445d5ad33569066b365bc52cb79822ea5a4b393ed08ba88513e524d6a7e6d8b5822ccc81a4cd3459d5a42145a4cd6540da66824ab2c898d0b106899a4f9771775bc5dafa2fa2fb008cc8c132a2deb5b3ab29ba0711771735acb333c2d28f86695e5945accf27e6d833d652ee5b9ca2d22d2bb8bea9e34e2eabb85cafab19530db04b9b66085796610e65b6e14e3ecbb39cad 0x5223)
(k 9 15 0x2cc53ce519e34c4fc3e4851771fe598fb2f20934fc7faceb98598e51a233c5a4db14f2de698728db0dd2fc6794f24d650cd1b65084e84cd9d3343356d0f91de50834458ce336660c99b5e13aa9836ccd2857f1af33ab78bb8b79fe1ca679660e758c1ca335636545dd531535051f06787c95666c50afe1a6a78728ef0ef28419a5097e5cc67cd35dc5dc50ade0e558c9997307c91e718d36bc1a6d78bbae659ad6658718a30c097f3e475865a8e4986e93e08f32ce706117632c16a65aa62ce53cd333c344518d329e1a328d77061cbc93e2f2574cf3ac1a26682d4a133d7754c34c518935ac11e658d351c1a6bc94f1731a6ae8bb39cc10a31ca13f28cdd0bf38c2c42551d13f3e4a79a6068b1623e53db32d6698d7868af2b186985fd8b2f251b462f21a25e46994634cbc99d575cb07319634db32d6b983d9b31b32d42fd6b38d770a31810674a3575735dc574d333c1bad9860af22babb85789b34434ad9a9e7383457730e18b6056b0a30b919a69aba1a638d7906e9465acbc8d35cd472dd57 0x5223)))
(br 142
(br 119
(k 7 11 0x589570cf4bc2e6758ad1731c60cf5e4b59762ae3eceb4bc53cb58a516b2ea4e996648bc81967c907215b11572b4ba9722d25aca787194e12f22c53aae1775cc9796b2dc29c11650ae6838b58bfa6653ccb3345f89232c518bf92e55c6757504e9961f6b993b5a4524bf8b5ae62d6979750d315d28d574fc1565085cd5d1cc574831536744ec2ad735e407d6957330e4983357934d0715307daa6564aeae61465cd5733cd5 0x4223)
(br 105
(k 8 13 0x332ce9791731775241b6b28499736040e2478bf4ecc11651493556f04993b18b5253f2dca7ad616647ccb09fa9253c5dd7931618b302d29795bcd2965081565771533168f88faf62cac397916b5bd9d08f96f62cc89795d4f30f915d13f2ba3759906e99d1f25bb025d43347caf22c85a82d43cc996bc5b97e16b62c16ec5b4a5ed3f1a533a5e56f17753c6b0c59823e42d4a799e22c4cb9a6d41f260a7ad28304a730ece8bb98d2e2604b5ab2574c096562c3c460a9ee08c09710f95acbab2e1f23ad7923c5ccc59792a62dc4fcdb0f3095305771a530e53cdd47d5715318151c30262d3f5ac62c5ad812e25e447c67ae6ab8a49572ca5cca9b0e0993e5770798609b6b796318b18b604c3847b3e292b7ad62e662c678db55c2aeb7981049aaec5a8e1666748f8cb5dda50c5ad60deab8378db2a68f8408ab1632dd770bf51c2d4cf6cc55cb79772b22dcb59475ed07 0x5223)
(k 9 15 0x7992f3341f2659ce3045c4c88b48fa382568ae9715244a8c396b1f69e8d2b3a20ebc9aa0ab2843ec3ec713046a84cc518c1284c70a51825d84299a0c1176b58f32cc2ec668d5182b19ba0204ad3c45c9ce1666085689985d87125428571304b187992f2cc16b304408f9214304bb32cdd0b39e6718b58b31332827992f0a741c3e5791826691a0db166668292b19335fcd509719a2ee6a96b5d453c2cd6b1c65cd2f12f6041d6b985aac6ab83556b2aeae83ac3ad8112f25cc90c908112f2cc30eb598e3026490a6e8b18979772d62f2a4b6e6a858cdd0eb2ea5ac214dd32459cab949354bb1691760389ba4a8c96043ec9993e3e43ecb5966608375630b1ad63ac932662f27985d5412d65999a342334e0979182aeaf617916a1d62baab9920db11650499b3a6690a09d0eb214c91724c8644ceab258c6756566455cc72ae4c9592c616b674d88ce9d95fd655241322cd652d61992655909b184812e2428b88e26e8598f91b65ac7355d30409d36c66ad22f2a48a49cd5745ace68609bab88b495d2ae4cc9f0b5aba53c5cd5722cd5694b7 0x5223)))
(br 131
(br 105
(k 9 16 0x438ab1652a66ccb59e62de5e4c595d51c1ea62cb509b2c45bcb933c3447885bd6b15d54c5585599d5dd8708f9e651d7b058b3a2cd810933661e6b58b790e33e5585bd6b33c5bcbd9812e6162ce8ae966a3916f586058723e1a71bc61cae8ea6d816566cdb5bc870b7aa655856932274589d634e4d8ae9a513a5e4b90594b912ab790e798ae99e2b25a4a09791a2166aea8e28e12a3bcab1e62ba67aeeea8c38b5ade0eb3166dade2de6956b5943365e5655745bc3ad7316b61c57577674850dd1652d642b020bb8e0adeb59532ac16a55a8e18b3365956f1766d8bb99e7a8a9a3edf85f8bb16a0c14f45cc8d0b8a7a4289d18d604b905949319616aa4ad658c9b3e43027982b49e96f3ccae97215a11e5dc8f9725582e4b2ade6d82babc9812c65c99e1472ac67d6b05d96a504cf05a99ebb8a08b79326d9eab38b181a2b18b95dd1f09115d2e56718b17b3cd3f0a095d5dccf1730b1604aea8e10a32cc08176c5a7e604f55acb705898b2e6a3851cb15ac3161673d4b291e27e3fad62d6ac8b7aa611ea39562d617223cab179102568b5962292998478810568bf21465ad65a85acb1344f302d6479ea408408c6ad6598598c59562ae4d916116ae99e1631ea62cb39875ac1ea688b551c29d7719e10222c162bb9672ca68a3e5b855d651655bcc3843aa60cda7e47cb30b49022444b8b72b425c870cd90e539a215a15a11e4fca76d416529d8b2da5cd9b2ceb58204ad14ebc95d36ccd 0x5223)
(br 119
(k 8 14 0x50ca98a30911765c8a52ba2b4cf0cf3057b30e2e69d96f2ae51c25e5b8bd852ae69d94e2eeae8528bf30e32d531732a627d331430b74cd6b3345b42bd5d045926b5851d7f2a69985cd3b2ee6ccac8cf8f130eb58a08b7ad6a98b9aba55851d7f16b24c9b3542ac574abb0e055972a9ade12661ca9ad610a1226a84f8a707d50c1f4a133573173304db17f19119161c5ad6d23c19a65ae618723cb984694615a36c5ccbb14a2ee578439463eb3a17655cbd86d9535bc2dcd79735dc4bca98af28c36d8750c5ac2ae428f528c51caf0972e69d85cc8524c2b42144b825d532b4cd097294db5e4d1 0x5223)
(br 154
(k 7 11 0xbe96d2d4b58b5962574cf0b506749d09b5b4ae9326d9822dabcace4b9a50cb23eb78469e2528469ea13e5795d3447586042bd3359c2ed771535bc176c38f218e0bf5bc9d5ac30eab96b2a659cc105fb362fe59cc10cdafe59cbba66142d1953574dd 0x5222)
(br 161
(k 8 13 0x2fa2b4b55b4912dc539e628c5784f87991a13e294eb15e8f92f2ce5dcc396b2dccd09d9d65acbb023e5b85b9a527c539e62ecd13042145f45f459c8b5e45cd6b0b51762ae528af344f133c27c688cd1820cd3ccaf177047cd13cc4d99a5ac10a68897ad65d8594951a26096e2d62eccf3740cf55cb39261332bd592d629c4bc32a5ad3b2ce22c9313b27c5accf1650d12d2bb85aac60b6b584bd6361c4ed672dc2e625c70d67344baab25d9aa19b55c55d8b0bb0bb55c5953f5cc2e6c5ad617634eb1ace0479761fd9f16e33419a2d25db3e26c9f61c27c6553f30e4b86a8d3aca1d6a996b5bcdb 0x5223)
(k 9 15 0x2155d1d62ee594b585dcb289987d33aae90a58ceb334344594594ae8a73345ccb195d344850b59735945ad7f304db09d1332fe5c4b98508d1594345632142ee5ccc398b5741e56518b58c991b11332842158b0c593a4c8214f32e61b10f9604854cc24d2f6756b15d1a2302b59826e808b4bd651652f29d9472b2575730b89791a2978db58c12ab1aee06d8e632c5d88b5cc32d635ac51cc397f17f5dd333542cc798789960b993e758ce85f9a27981e6599a22acc133413a528eb15d2bc2ac7999a15e28c3344e9e658cbf09f1565d827caf304dd0578de266558266574af2f22fd472d6798bb3540f35642ba9997951cb59633546382ad3313e2cc4ccb595d13a292599e6668ce9472ee28c799633749b0aeaee3342158b1794ec2ec2f25a85d9a2418bbaba5ac2acb59774ccd5026d7916627eb9963334609d61e61e628cd130e19d3ccb9aba27e15d51d7f4cc674b39af5ac5ac28d2f58cdd2dd7b0eb1961962fc5d85248b33424cc119d3e4dd0930f31472bc498b59762d6659f2658b514e196568b919e19e558bf0932ec8b35459c3cc49866a7619a6597e091294cf16b2ecd112f4cd3f5ccd517332c2665cccd27c24ccf13330e2e2b3867ad6574dd097b0e1bab596731c2e66a8798935acf9079b162ee4ec2fe79ad633d7f0cf5dcb590e2d67ab3a1e651d790999962ed673441f25c52f13b344b5ac617f2d69f94716b58c58d6730e6d96e0cd11f3cc2bcc1374374a304c91f374b39962f232c16206b5fcb713e668bc8cf18e529e659cd10c1196266574cd3ac31c488429722ce528344a53041827999a6d8bc93b19e4bcb5ac63f855c355870bf19eb584faba7989d86aa8e1e63756b68c5dc575470cb5ad3315712e1e6b58cd0cd182ae9b630e15d36da72765ad6326d6d 0x5223)))))
(br 161
(k 9 16 0x132c88d2afe5bc2944297619d13a6e8bb324374294cb3946985dc7399634cb509705d9369f8dd354374395772d22cca48b53343426d8beaee0bb4ed632da5a5870c10c134c6a82dc4b9a60f316e6998218727cd51ca14a2cc5a99abb81262cce53341e6458b716a698529b6b4af213228c664b48b498232aac8bb9695e48d1630a50a50f15d43ba5d5636c57d5dc9f8389755a47d0244b71822ee9d91ac685bb625e458d7d30e4b8a317633a684594ac99d6fc9d979304704a58bb1c116ed899530e0deb42bd9955e4394bc8f15f5690b1b7a734cd8b48a56753f09b30e1fe2d252c9b14adf8a991612e1763c49b5f4214b72ccad0cdab24bc2c65b9a1179564c104b8b15d434c9f0b32941feb28b996e54cac9e6bb8bb8ac9e632a6da7e03cc52b3adf8ceb625e4c10a9af21652a6ca8a9b62ce9875d40db21c102df8692ccbc987704ad5a4cd0b30594b7214ff19f2bc36c7f85997b2dcc12fa2d2184a505b8893042045b8428810fe4f95a16e5885694a1824699a6e9a227e5bc5bd7d16f1c1322b2aee35e1a234d770b7304196458b73742b57d07b5c9215915c416e2fa6585b9a6568569b60db6b4c15a40d15f460ad2182668738d35dd790b89ba27e66c698c1ade61cdb5b54f 0x5223)
(k 9 18 0x13536634c3456319516ec182dcd103d983654e51de1a269aee0d359d410bb9dea996d04dac6024da558c58c7309728cb98b198b4fcb760c59c52cef2e627e4d9b61a5191345631465cd770334b6a6277aa60b1b065b83049f9b67783225bac6bb8568569b614e668b709f5dcd32da54d753541bad99872e60574810dd345b334c362c58bb0dab4af18ae87295d2edb35cc2d42f6669a21a2355a558d770b99a261ca7b360b6af21b605399ac593e69a6226abbaa6ab82ce6e9fe3346f5b31692821693446aaf20d13fd650af0b2977374ff5759d1a12eeab82ae2055d15d2ca5a55d2eece97f5ec2bacea822eea79ba1826d8122ce85959d21416c5dcb33341feceababd9751a50c12f666aae6896e0ad0c1334305790c1574564b334433455da12b26a82babd94f1a517b305573446d96e4d86e8d50cb0a326cdb0db0db3545c86d982d286082ba6096926c5c9b6bc8b29920cd27c648dd2dc15d674dd22d6d0c38ad36c2a6538608af574a79ba15a15d234304ad6846e9a204bb366e9929a8ba8608ad1b35d4b697204493e13e2c45b9795d45e44f88f12e569a22ea458bb96a668335570ae8cd55cc127e1572057726c354688c39822f65a45753f0c155c2c4acaee4d8dd0609364e8b29530bf1622dc564b495a06930446af268859c9d2f2a099ace9a679830425577354688cd17308558c60d4f3741fe2f2c185b96616e2ea62daf2d2b9aca0f36845baae1e65a45b8a353c61c2e6598cb1763225ccb73445c45c4b496ea786a8d15e5630bb8b33cc2e2366b2a6216ebb9aa166b485b8951a2b18658c70d12cce726d7b0a79730dd55c6696e16e5a4cb072830466af66eaca5995365c1762dc9f1872d23042dcdd31d6d1652965ccab8a31691f6345533bd2f 0x5223)))))
(br 153
(br 131
(k 9 15 0x54c55c316a3ace62cc097a2acf50871eaa982dcbf5dcd32c619d17717a54cf134c344c15641de7a84c4bf34c579961672ae1ea635532c61a55b42acf519526d593c4182c99a55d43d42da79aae12e5e89897f32c126609722b251caf5a4d505cc578b735469ab2ae86981825a55951c3cc55aee579ba09f55c524b485cc3253f2dd5d60c37465832cbf2dc2dcd30c91824faee1965645d465ada2da1965e8b6993305691770cd9de648c5a6a5b55d19d1351525b55d0b6aba5a4c1374336c585baee5ccd351c13a304ef15d0bf0bf3256d1965485f9874d40bd61cb695d3bcd354ceb075a7e28609f565490be96d66d573cc5643cd492ac2bc33aac8ab0ab5745756d524524b75dc0bd4fcb70bf0b76045dc6aaba0b7355755242ac8715d2b255c2fd773cd6b0b48b4a8630277afa0b9495a51711772a4a4b2a30216e698cb0cd9822e666c6fcd1674305771aab48d2864567604ab5b434c0ab67c439a65fd7719b17f5dceb05dd9d5ec21c5248f34ca18698cea92b69aa1573ac66d59058996b68d33bd7519d0bd15e32c5599b5b45a417f674bf694354ab2dc4fc354bf34c5fcce9810b589f336ceada77abaa3879875afe2ce658ab07597f1ec2fea3866cbf55cc393e778d354ccd 0x5223)
(br 146
(br 174
(k 9 14 0x6d8e75647f96b4dc0af5648e88e9ce608cd8609ce1b64f9d62dc3056b55c36cabafe15938c658a59a23557705c9aa1fe6887199a19a32caf23a1e666873b26cf8c0afe19a7f92e1a617b5dccd0af19aac86d8e73fcb31770bf14b2fa1ded795e2ea66ab21b634c23cba96d17e7385b4e719ac0a3a1b67f9822ee60cc597f17eab83dada2da2157f1e632c5b99a19a34cb51a51a52dc699721de5fc55c63ada34c658b7304eb51c55c6ac36d575b42ac6d9775cc51d811892d62dd630778d50cd38c6997a1562ce6bcdb1a6b98699770731366daae1b64645dcb70a3b16699ce8e8cd866b063cc19ac196e2fe62c62cc0b36a38a38b75dceb0db1ce0a365c39cb70db624bd3fd3f0a10d30a111e6d855b022fe23cff022c9717ed596e5e8d58c09670f315659d7723c604a10db17d51daf32c684d18db55c2c43acc593718b34c62c8735e5a8a105b97a34cc585b8af3549d02fd7d2da17e9a8b71a662c8f1426085f4b493a0db1a64e97d2e56739d4f 0x5223)
(k 9 13 0x14f1e2b8817d3acc15c4b596317755d810a3a7e27e3667596a33636c67d813ace7304635770bf31a336c099a332182c095719ab385ccff58c66c3ac608d318518273b023066043d5773347a8a119659d850639fe9f8658e7304344659a55dcf153d6d0bd182758cd51c304669b639c32c66aee1775b56714358ca5aea0971663accb0489752f4e314b3265b4d103acbd604d31aa0c99ce3bca5a8e55c52d770d30c717a33a32d3505993e699ce3bd813041deb88ce87f8a12f44f9d61475c4b30d33042ae5e99d5dc51c2e6755474740db55ca197a1822ccd12e2cd877a6e0b950cc5aeeba99aac8bb8759ce2eeb58c0981695572dc7a823cf332d7733618216ac98699e20cb464604d31b32dc9d39c336d78c99ce17a869b608f30216e7197a1b67a85b9ce7fa9e1aa18229e7398314f5dd930bbab2038aee73a9e1c62f4304db3fc970ab9c616e6583d54f36c2da624db2f43d4d32a453c36cff3c41d6bb8db1770972f436d733fc7996b335430334af17729e659e617f2f4799572eecd8bfb062ee604ab93e18d0cb5f42d46095ea18c598934ce752d69 0x5223))
(br 161
(k 8 13 0x6755939429e548c1073a9ec98a394f14f2dc2bcab93e6687a8ab99a6acceafeb48b195917753c1eab486895e1ca2ee65a9e0b31d6ac8ac972609ce282668acad62d22d2a7853cc10c159c13ece99aac9b6c683e8f50e71a64e85c8c999f27eac95a2d62ee5acb73357503fca7ae20cd55d6d63472866cbfa8e152ca971312aba620d793e5fd472da758ff2c6ba8688a38bb9e62dccd1aa1b60af654b6a8e18228c669fe1bf2bcb75cc2c653cbbb1a5d45d45fd73312b68758a59fece97a2fe58cbb85f4cab5e16d1b95dc972e6bfa8e6583784fb3616e5f46483ccc92bc5fc9f5dc66cca86bcaf5dd4714b1473366694f36d575a50d 0x5223)
(br 121
(k 9 15 0x14b0a39822da6682a4a399a355770d55056904b8dd3345b4c11d6ae95905fd1d17f33abbad20af59cc29025ac2045bafe33aa5aeeae8d28ae9d60a95a5310608eb5743346957f2eab4adaa38cf83ad755fc32447866ad6bbaa60815dd590d2ad2a799602f2be8ca97d624d2a3a5b56953c4fcc98f156454c9faea18209b94260860a7e3551d1932faa7a3a5dc5e4c9ab22ce9f860ada2b24b9720c9942609d61773ac60b3aae9ce0648b5574eb5241520bf324609d634a8e8989590699528ea9634a2f2b685c5a54fccd5d432467429e86b4a549931930dd6951d14f2f229ed2afa192152d2ada17727ca788eafe23abea960b596ecb8cd9535b42fc2eed1a7e2feb88d5694cd5a41b632ca90be9b6334659363aa2e2669a67886e82fc9d17f3245c8b515931660864ada758b48eb0e72e41ce1bc36caf3042dcdd6cc34ac58a5b263426945cb6666c625af5dd4f0cdada27c694b496e6682fd8b35e17d316608c5ad23163557753c36c5bafe16e465670c15b43ac698d55e51d575571472ee29654d7f0c153c15ea785653f06098eaba3a0b6a9e63972738659c61d605faba7598521aa98b104a9d6bb9920b497538c658a7ada5488d13629e5b4b72f66684d8b39592aecf8ab9472fc3362eeb5aae9f8624c121aa79a610d119574eb1fe4c4ac8d284fcbf1c44e8758a78be9d626cbf0b734d5d0af324a919d2b214b6ec649a55a4a485baba5b4cd157086b0a296dd8c913ab48a7afa2a653cdd8a9992b6851cabada5acb3a6a142ac8758758b72da53c3245b95e868ff574c137581 0x5223)
(br 171
(k 9 17 0xb68d32fc32ceb67c2ba6e8e33260d34c4b6871866866a6269b165f8c8aee32e26a5e4bf3ac9f11d2623344f85e49f3acef0668a505f9d6649351c64fafea988e87795e31c718b69d60d51de518608d52bc9305c4bb95e6cd7f14b24c5b41ec19ad98b49268eafe066a32d7aee5f9731731772fc6f32c0bf3ac9a8ef3047184d9aa4f823d8b0b11aa4d8eb0f508f33e668988d51824d8eb27cd351c3164c51d15e2320eb2a45aada39608f2e416a15a624a91af27569475b353c14259d1d2622e4bf32c2f4538b52ba2e4d516d16d32c2ba2a45dd6d53c23cd34742ba2345f4a926a5f86996d4fc2325093e2b25b48e831d595744d57d23ceb031c4fab28c95e609ce1d62ba3356d2c6136a785d42b4479a66685695213f3c56d04db261aad28b68b6afa1966e87c8a52e459cbd2a435431c4e89b2b459c5297a788ce86984d9de568a399666ad217229c578cb1d6ae8ae89f96b1bc39c788b9abab68b689b0e719f51c8f1472bc65c9f0a78de1ce1bc8f0e72bc4fb1254826c9f2da53cd33051d36c2c60d362d1d4fc1791316956953c5796b2fed982fceb15d624ca8aeb1ad597d32221a6ada51a3396c39931cb26a694c4b162d269432d5d0b919a69b66a78ae8668d5abac58146c58d372da511931215d75cacb4a5b478c738f61d716d1a6ac9d629e51b96d1873b269faee1363022d6ba95d18b322bba7ed38d396b36c1775b475a7e3bc334758988d29d65fafe316302ac83bd735a42a4c08ef5b4ae8bc98b2fc5d45cd6d2ba0cd2d4bf5fd1d51cb7 0x5223)
(k 9 15 0x5a437469b025b416d475730cd6755d4fc474475732ba5b44758151c4743bc698bf335530cd2fe3262324d57f54c6bc16ea0afeae9590a9afe19a5fca1166a4869d7f2a6a585b8db0cd54ca5ace2f63bc5ccbf8c1b0ab49531af5742d25495d0a13056d054adab38bb84d8e34742fc5a4b68a95fceb4354706755d5dc30a668e55dc6991e23a334bf1dea98cfab219a15d5dd7f5242ea575412b2b382fd192f65d4d28c0ada33a1ba5f8599a65cd1d0558d323cf551d6b29e658b688e834c66abab99491ea9f8674a48b7334bf15d19d2e6b49de11e59c5f86695d3bc51c7785c8ef1ea5ed6b4fc1968e8b91ea3357716b0db2d6524aea7e2d25ec334ef2d6182aea8e4d8d28cd13f57451cbb8cd26c77ada1873bc2ba738aeae658d3f2925baea0f129653d1d02dce74755d6245a42543343666751d695470cb0bf1965cd1d574196b48b4abaa79492dc05ea3a5ccb751c4faf614b36c32c6da9e33a5b5470cb13e36cb9aba28e5756b26c5b43263c466a8e60cb5ad21475a49faba54cef5fcd5 0x5223))))))
(br 159
(br 174
(br 117
(k 8 13 0x1a62c65fcbb96e1772dcef02ee5ba4636ccdae62ee304e746416ebb93b13b16e16ed18a38db0db2dd8b34c276699c605ba321426756d5dc5dc5fdc166d230bba461cb5dcb75cd570678549b6d2828cdb65c66cc098b34c2a42a5715b451c4fa462c667842a8e5f8db1732dc55cc585eb065cc65cb722c55c55c9f1812da5e8c09572dc675651835cd7533409f48c4ecb734c1a48c9471726789d96536c4ec698c1a320a136c2dcd365c34d4747451c36cef2322dcb988cac610634c5bb2e66813666b0616e60d731ce1ceb897728eb6982928ca97714960c2e627cdb16e324a928436c5b972066952679362e62a4b365c276c298110d2c2675770b95ccd304f8b516e1425f99a10e374b11712e4674c90bb8e76acc193b0a16042ee86ae61732659d3056d3cc66cb998b1733cca38d297313b2cac196e33a55cd197327617a17e20cc92e6c19de0bf60cb18c193b5cc5cd8b5b507 0x5223)
(br 127
(k 7 8 0x8c96d604b699d2f46246daca3129d8b98e70db2e4c119a8c8518e32c616eb9adab08c497365c6c5892da4285186898ea485acb74ecf31a2594850b690a66981176688b70b7334334e34ec16a5a4cd6258960c5b573189594db16e5e87197339d25 0x5223)
(br 142
(k 9 16 0x1730678e716e3169d98269864cc136c3365ccdb28c2762d22da274464952e4254a336c66982b5833cb11b65a59f58cb7136b98478a128cdb0b72cc6385998b34c36c638d339c7197a2ae33c1a6a39ce2dc63464c26d3b2ca479670bd2ca598ba9426d98228e36c34d97232142778b196e66a4a1a61a63bc58d891932c65cc23cd32a41633065fc9b09d96eb9b4a2c6c484dada6085b4a918234cc9175334db41c1ce30a39a615891891891bc9536c2e68688fb0a6998224a10d5ccd30d332e5b99a09b3045c86096ab69e63063427982ad6b58c2845c8c136c31c2c65596a5cc2d636d8d2ae60836d8b5a56d0ab97336c7995965c39c558b8b5e276d1855c51aee1826956b5cc2d631c9d95618e6d89558c7196e13e524ab8b497a3124a8348b698506962d3b16d21455cbd18b5248f16b2d2b9831260a761a43424dae62e612aab90a39d0d0d39b64ec5d4abaee8f9a61a66bc64d1f34660cb98e318d18e558c29c117347ca33bcd5 0x5223)
(k 9 15 0x518c11832c6c48b70f31762dc312c08b4ada609ba39c157604c1394182b68918b762448c38aae060b42b6a4a58cd118d2d258cab864d852e67799703eaee5ac246c59855a46156362434a5ccc10c15a42acb55b4d50b50b53ccab86356d16d5a4c0a4a3165acb99632b2609a62ae2ae276b49e660c918b48cbaeeb98c68bb9975a4b3092b1a31d6317524a33a2f4b70f319736cc12a4674c59aab584296e3048384f9821166a93a14e6497355c62ca7a4a0c10a75cd3b19b53c33ab988fac2bb89d96b13b66c355691575dd8b69426cba85baae1b692b2e698bb8bbb1a2b2ab86d92367c3049296160447c5dd9d183524cba7608b1369dae653cef1611615dc55d9d1575ac55d75034d572fc5657519d3025d56b30448ca38b71b692a320a1694694695570db5a436d7349427d070b51692c44d9aa2e62e6559471b614e918f33042dc79b4a5cc58aae16227c5ccabaeecf8ce8bd0bd5dd6919f2e631cb49aa0f338cb532431a31d6b17320c18eb99e608f6343f86a8c120e2dc79ae62d4d31731e6b485d5250b9b3e7996948c871831415ac5d45fa4616a5bac6b699a16e2ae6a8699973cc31c14263ae618e8f8b50c96042f5690cf0d53246d8f355d6d0ab84f9b639cc109d11f2ae30abf9820db3050726439cb684c8c134cf30a316a5a43055735465cc58305571ceb69855d5590ac9ce32428c699933065b85b99e14239c694cdaae47cf30f336d4f07296e24a304594bd2e66d85b8d31b62e65186996a2e6b69aa1a7584e758c5cc699251255a462c6996d1733bd610254c15a5890d31b617e2dc6dac21b69283bd7341c7f05b9ca13e21a6a9822c6549461aa3cc34c7998241cb518d16162c5858109d34ac486246259b16c34c9d0869a63cda5305574ecb9 0x5223))))
(br 120
(k 9 14 0x2d61a679ab2d29953122b2c08b89aaab92f1e60b555d951a5382b5829d57675691711893cd410d51592d45ecb486d8d34756b0ff52433ab491d2cea084756b58c0ac9ce8e9e61b65ac6988f9e66aa9ec28b394f17b58c3d45ec1b6a7957694cd0d314f0db62c59b0a32ab1830473a9ed286d8c59a6aba3a069a3aab85ad572ee7a8c5a76cead29286a8d30ac94965492897ad6568a18b5ab22d6b49412f450448d490d5564d155d772d649458d4134c5a4355593021576748faee778b58b5ab22923445aaee1ea92a8666831256b2a19aa0a6219e2c6929fe17a12536c5049299e5482cc6a9ce38d7b16b163504929a617355cac9de8eaea1811aab49a525e6756b32a2d2bb8928d55c4f51952d6ac851d690c08d35dc1e6c0ad6ab8a3b0a5c42f6b58f35651d0ac97150cff4f4286b586a9a547d993542766ab3a2f62fc639e6b582ad6b17333464a0ea49474ecd33d48397f2ea322c08b8ac6302b594359c346a399516350569091aea41c2fe4d8f32865a88387f8e72eea18f32ea6886086689db4a3d4d50bd5dc34acea3ab5ab223e60423e5c4d53023056b163624276479932d61b630279942928738f35fc36c73a86a7839d951236243057709b5c419aca8db29c59c5dc2fd3b68cd10ce999354355a5079b4a36d1d312b58a39a123a36c1b68ead616a4742d45fb4ab88918c5a8e5ac33c4faee6686649f1761a65f8719521a66d8bb9a29da4a08eb4ab58d28d35dd4f55d6d 0x5223)
(br 114
(k 9 16 0x5dc5dcff2b258c3467f9415ec5dd4f0b919ab582758d2c61ce505a54ec4ecef0b90c69b65a53b2c61815ccff6243aca78504cd5acbba3232636c1b626d930db276d28549d65b81d66396e1d667b022b24f4605950d15d453c9d85dd63694a90caac24f59328c5dc9d8d113b5ac8c9761a22dca785b94e66aae068a46b286254f27ab58b58b59a2177634b5a9eb48d294f09d99d634635655ad5907f8cd5ad7509916a34a6894f0cdb1a8c8a793b1fec48ef584c113b19a0db246b29591575a4434435311413357526c50452425cb52d6d297b584b4a7623e4ed6316516a5053116b2d2694baab21462acb1a9e5b866931276779aa16139c4c5732960ff585812925ac4c45caae32a6045caca302524ab8b59955842dd653340c0b2ab09412d65ba7614119a8c88c9a235eb585a9411a2d282a48c9762dc5ccb29812cd7b58d2f0694ff0eb19acaac21c936eca85ad951953fd891956b41893fc65577306316b596ed28b58ca9fece8db5a4655590ce99506896b674b36dc2ec598db96e418bd96e7f8eb2c61952c6689662626089897629e67b6233a33ad89896f433c2cc759490ff20cb58992dda514f36d650b5ac62ee758b09fe2d25ad4f2623125dd3d1571aa67469c2dd7f33660c3ed7739d5908697216e668eb0cd48c0b31b4419a22d420ca73fc16e759592646dacac68ac85b8eb5dc2b2bbac62b29886549794e668acad619e16e38cd10a7334ff5d543 0x5223)
(br 102
(br 180
(k 9 16 0xf31632ee38cad1aa5846844ed9b0f31a155d7706085e8f56754320e4bc276b6ac2df8798a195a20e2c656b461e6286565bf305650499e6ba9a233a2ca3065951f50c65c36d9b1235dc6753b55c9789790d58423aab8a19191e65c57518b4bc4656114741c24cd52d44bc2da43a7647c51c8faea1750ff674bba86b28918db34aab8ab897aea25eb0ac62ea2ea839ea68b2a322322c68d518d30447d750344bf1591a12eaab9a6c8b3a19d34c2dd570d34658b0d319219e5dcf528e1a65d460b4a59573064459849992695650b747d590ceaca1e68faee33a7a8b2ac6a18b98c123213b6359d5856b02dc6797734c6daae5fc634b68c69715947aa862ee2ca635431652eebf86d96531ab59820a7304b89aa2765dd6153c4bcbf96b2ea11f0b5b1a5e96e11f5b4f35842e6978868bd674b89aaa082ccff2c60d353c58d673161a262d614ec34c5b848ce31a62ec48ccf0cf36c3ac6d86d93a4f8d214a5ac7755c2d6ab8d317e52c6db3660c798ff14f1a6b5b4a1a11b6d299d2ce62d3b0bb12f3bc4ecd313b29e5b8c18ff2766d8a797e4e853d8110d5cca590e10e50c5ad4f5943fc595232765ac5acdb306b18b1981143594b324c5c4c198b2ee2f6322cb94359433e5dda1274276d0869ad63fc17758d731a65b8a198b36da514b3161a6b09752ca598438bf1a62ae5dda517729636c52cd3274594b3674504c19775b4bd0b598322c50c459c1594e18b3a821523457518346413ee185988b2c42d6b89aa2962d6abb36336ba8765432e22e2e0aca296bbb1a1a1504bb9835b45c466d6b0a1b2ab28ab94b5dd9d3d525 0x5223)
(br 204
(k 9 14 0x568d525e50d6531a1aab6848d572ca2c69799b306ba8b286aaea1aabf85baae50d5917f16d5d45945956d50c2caba8918c72e66aa9217714348c9d96e5c497aae1cd1492e655d6d5d4192798b8aae38cad1592ca15658d490a15c4d52d59506949f2ee2ae46ab209f0f52c65b8db18441c0b348d773cc8d5944eda516234a7990a36c2eeb2973292438ab9ea2b2ba8dfac6b68b284ed592ae568b2aea17b594aba922ea2eab9adaca9a234ace9713cc6d9633e43d4d2aee1aab992f55c3cc558d32e6a389d9772c631aa18bd8d3aae2e6bbb3a2ac978b6868aee2765dcb1aae60aca0f60b7156838c896d36cbaaca33a4683057b19d34d1d0ce94e5c42443e95609b2ac5398e1652acb5355590ee8a76745dd6d08ca3a5dcad1775d42762764897718ece834d9d2b470c41d7b2ad650b69c62eab9a5e2ae5ec638458b198e558b696a4bcd55256b05acf359447c5947a963355751754bd411751a50db2e62857558c5c42e69792305fb424bd3b55c2e24bd575acbb82ee5f8d31b6ab88751d6d0ff16e4ecbb83d55734c4dc5b8871427789baf61d60f348c5ccb75dc3acca8bb9c636cff50c65c65d7316b19136d4358c36e71d7315736d6d59525 0x5223)
(br 186
(k 8 14 0x11d56455d9b25e3442c25a8dca921192d491aaebb8dc8305592ee68854b22605650a1a464bc7f94e0a49226a8675490c89222a54359431c4bcbb922b08bb8bb8b715234c5dd4348c97aae524f31c6b09490d347cab1732929785245590d34d8105bb023e51905248c8c2568c0b9ab885dd490ad292b29525a83e4b29b615acd8a19fe5dc33683a8e1c6978b28b28cdaf6ac8b9ada799a2ca8152345950798d32a59155c654bbaca07cadaabb0211962c3459d0bd5b55918316d1cd19ec9b7235eca86799560433d8b0b683b9955edb91e16059d5241cd695491a56746757b0caa92a1ae2b58246bbaae0caaeea1aca32e5b5810ef3021de316b6a8e66c55d772cab08ca8e68cab3a6d4a90a95dcb18c117b584d29815c52516b2c258c47c9796e23e1b6b69e62c20b33d4d7ac60d33d454ace2f6b28a5b3a92828e8e97a5b45ad4916b5dcb896335541 0x5223)
(k 9 16 0x2ca1570699c65a95a6742d5616540ce9ba38c698ce9e6a4a3a20e2c67c8b08f93cc67cb9a5eb6883aca2da594c15ac17755d651655845ac799615b54f05e8c1694694b58a396b2f42cea3b5a29ec18b5ac6b6834cb6ac286816455ca96f48685f90d3056505f8d355d714941931aa5dc36d4353c15634d4f0ad24a354ceb225c4495815ac36c1a648da14ec5c448cd29f258d6b1252e6978b58b51a2654695255dd575b420e35e24636d5777c36cab0bba864959d644344a78e08db1630e33fc70cdb0932dca94957114f19d244b89aa1c317e92849571382a7982092aae9194f1fe20eb5b02b28c59632da2ae594c082dc5ccff594c094e31666cc09734bd951732ca25e294918b71feca96a16336c50cff344286cda9e2fc558db1fc698b71722d42e54f0b93440b74356d6553b0ef1725599f27623e43ada2daca82ace31a6a785585e9c67f88fac620e435811a517350c3e51916ec58928a736d6b5843d45ad571810eb304bd0d54341662fe6d86dad6608428c11225b85289f16e4ed073442b45c4d52d5591652c614f2c65b97327613b2dd1f5841974dd4f16558432e5b56558cce8b6886ac208f585c90a939236d6333a9da4a2da0e3434ce8b35852f5058d 0x5223))))
(br 96
(br 180
(k 8 12 0x24c5e9a64ec2765c89b35452ce7062d57474b185d8ceadeac86e8d34ec23a3fcdd1de33d815ac2764349e9720e76fd6d0b693d2e5590bd1ce4ecb29fe6886994719b50c5b4a1aee286c497f1312b251d750b34bc4ed6b3ec6996e5943751d11d66c2f4694b75dc50c5b9ce1d639cff1b60d30d32a5572d69d85dcc4ada276d6886b4a0152d1a62d2b125fcc2a3a30a5fc69589594f353c16521ac09830b71febb9d6b58ff0692b41fe569ce5ac6dac62cd3d0c69b64e8678b19aa8697217a5dc778b194f3066d94a0eb5dc5dce75b416e5b4d50b191e59cb69a634a6d8d2b3a9d8354bb1b61cec094f0db3364ecb29a61b6a58b347525 0x5223)
(k 9 17 0x4c43ec16555cb50b5584584b697110d2dab2a4a67858ccf1e6a79d61593ec1575ccc1ada464598b74946b4b6a9e738ab96d1615b5573acb093b1c4b89651472ca5f8b2a1a92848cb09472b2d1891875a8e4352520e5a8434b2a9e798b09473ec27a5c886a3ab59a60831d6b289b0835b416e3fc3fcb310e34a5b49e96526d6b26455c8f8bf29e11d5ad0d29c7d9ba1aa5945b4475653ac2f4b6ab21a6738434ac9721a15b4798db4756b10d1d62c6b695910d4c4fb0b686654b474db069a3a7382e6abada5dcb88508b333a4348eaca75a4a2b22e455c58d735b4d15d404296eb2959276758ac93b3540a13fc474b71614ecdd09d9722e25651d3541995649d8ac9fe6e8d28b91a55645651d3545947f93b36c9916123a1f25c96ab58678b9ac62cab6848c36d6b1a569c342d2aeeb68b1aca2da6053b55c1d65dcc0acaa5834d3b1721d6c08b5ac63fc434b8adab0a4a3022c65c8b58919d6b68b88eb5649883bc6d8588b293e698b95853b13b1593aca53ec0fb5856d2ca2ca60c5b53b2d65c8ab8e717b2da9d8ab93623e4ed6b5642ae4ecdb294584b6859d432eaac9fe688a18c98ef0db32658d890db2ae698b5a860d1ad660da52c65b8a19feb2828c6d8d2b46b589d8b596e6985e98564cbf85ea86ac8ab8dcad6073a4ac18c9aee24a9d836c6ab425c4c0ad6d2ada09719b214cf0ff39c50ccd9b60b747d6b0d317b66c1b68f869a1a3eda54ed6153d8d 0x5223))
(br 180
(br 78
(k 8 13 0x14f324584ba831a349522eca5a4a14e53ca08cb8ef28618b2c6a5b0623a29589494bd0f9286624778b72b42b477943324db0c91721d65891d3245ada524aab8b0925604b924c8f829cb739c23c11e929e62dc56a7604a8a34ed250db41c474494b59412e4b72f41b68385d8bd28223a5056b1522e4b7046a765ad1d2825e84793e39c3169d9412dd2509313e1525b95a7a9a62c4638929762d64585d9252dc52cb594e33aa09ea0a73d5590b753c30a9784b96f1592ed9d35a0d224453cf52b2c6a761762964d84bcb896ed2997097976bd8d294b0f52ae4ed310690793d44b91e69853d313bd1d3540b5b16ab96e276978389893cc33ab594141c5644ed6b29e3ecad0a532ab08b1959354dd 0x5223)
(k 9 14 0x5b8931663cc1fe4ecf33440bb8b8a46928b73d4eb1632867399e0953aca196d3241ce3d4ad1e611a1a25b87aa325d8b6992192172738f525c2f458497992c09c628e5acb291f1ce24a41cf515716e41c48d6f0de9ea20e9e8519812f46051d34ab887a88eb028c8c21261ea5685c91d3cd4b07a8872dc8c92308c9eab5976698738db3065e93b4946544ed252dc1a67aad60db4ec3d49dad6838b993b1ce9799d3cc5b85a95a23abf8caaea23ab586985e8ce9baa087596a3450751c1b6324344648db3fc4942b5953d42b46dc644bd495630fb4c5435946041eaa18738b9344ad0d13cc2ca2f4eb0db17a8e836d833d4bba4aa589d9772ca6243d4694b51ba21a14e8e992ca82dcf50b92ceca93b3444744759f0db0b71a67ab161a52dc34d1d5dc464c598958c62c34da54ed6b1231230b91eab59a62d64ecd10919d66788e9652d618b6959b36cbba4aab84ec4ec3d56b2dcd32c62d67185b9b618b2dcb58db3364eca30ad1651ea2d6e2886b12c685950d654b6a8630a34a1ce43a1a1896545c56530a8e843ada23e649e61651c67a87a9b61266784ecd30eb33c31266da52ca5b4db2f4276b68469ea2b4869a292a9e548172b18435954c52f0b72e216b4bcbd474d5 0x5223))
(k 9 18 0x157274d31ce38c7a892941056ae2b29b65c823a2e4d316d23a6d8e35ac2c6a192f59451cb28758ff2e2678ab96538c594b89b692824a4bceb58c58d1d504bd04bcf514a12f3d56d23ab58fb324594195435653fc3fc25eb19ceb68b69ea6887f96d1432da2dcc90ff16d16e5c45645656d464eb33c2843cd7b0f51fe2dcd13121a2b68b695933c3447fa867387585b52f28e5acf50979ea2d6ab88e943594c9056972689c624626223a4d8b91473d4851432ee3cd4b0b79252b5ad1b11525e8a5b1a5acf50f521cac8eb0ad2e46451d5c42ae7591d19b282286bb9ea8c8594b91364c4ab34c52cab8438c91572c65b8b6a8e23ab8a621a32da8eab22d607734c7c8868c6559712e4d509309358c598a491d1231fcb891914b4bce31071e610d38c5cd1d2dc475190e30e358438cf35b4c916d28e17e16e2ca97b2e12551d6d12f24a8c9d6678a3855d47312b69650678aba462aea39ea568739255d42e56111d1713d56b16b17a18b1b12d6bb92355cf510d18b2fc538bb91e2eeba9d61ea4396e28e8385f8869361755c4b93ccd3604b5 0x5223)))))))
(br 165
(br 146
(br 102
(k 8 14 0x77aea634d282ea679831773cdb3067865b3a3cd7729415eee8f32ea634c1a461ea6d829452881674af0cf2f5771774742f54f302d0ad22ce5cc1962f452ad2bb96105dda55a54f12f14a2fe6dac6a085794f1de27c2ea35ebda463bcd0aee0d34743bd810ef5dc6745fd8115ebda8eae8bb862c5ea8619e54a5e0a93ac2f6759e60a12a46999e53c930cf28609bb2e54a3a58ca79b6075adec581e6579af50cb39975dcb1a4605d99e48d7730236cef5942321826997a14a77819e698ef6d42447857f08e97a609776842f58119b2eed2aea3aa3aa488689821d633cbb8ab9a6c08c09c11a2d2b3a1734dcbb84f8cf1a6ab94f0f0aeabf851c67aae246639de0b36043cd795ed5d18b1432c6bb8b3067b160af674baafe918d09a50cdafe65cb998b674a79b629e79ad214762c2bc67867aae067aeeba84695e27d7f50c51c5dd432ded285fd432eecb819ebba862eeb983d4cf1b6bf9de1ea6957b66559 0x5223)
(k 9 17 0x1ea6d86d8d325e738cb2e412f39ccb02e47ab36a187ab126d86d9a65e8c48674af56460d630d2ab2bb857a9e25e34d1d3540d31b6b297233c0479ea55cdb18e19e3ccd30cf25e2ce6d9965cad22ca1d6b18bb9ea1d6362624db4745944b9ea47425d4f36c33c4bccb3ac3366d9c619e316919a6b4848cd31c60baaca7599ec097a0a51632e56901b4db5a4f5344a90cf0c295e0af39d7d5640f324cb90e35f42fa578d339c6955914aa786982f4beaee659d617733c53cac82bd435f4e73d426c758e315933c3ccd30a95f426cd54742cc4bca51473ac7992305791d3cc30a584eb4bc2d2979ce658b295911d1965493533c3aca380ae67a4651cf504c97aac8aca9e69b021c625e2d24bccb119286679d60b933c2e56f34c5644d8464cf097a86659d625e718b7867a8e699ea1ce2e434c2cd7d3d4d15d4b509b18e3bc3bceb16a38c53ccb0ef29e4745c9a60d319636ceb0db53c3ad1d2a4136428cb0db474578758cb2e4cf0a3a3a53c34c5a49195e34a5e46996aac9aa11956453cac97268aba31a57455d7d13514ac08a08bb9814f4344498c485dcb55f45299e1a22fa678d348c31258d7f29e6dad27a82d2a7af631c6d8b49aa33c0a133d89196548d3474f10d502f4b297714339d750e75ecaf06d8a19ce5786a8e711acead20e709b17b1c4d52bd5d56433c21a5c9b62d2529811431a61b6579cea78978a19ce0ba93e9184fa8e6989794a28e15967473afe15966d57159594b1873a9e6d823581181594ac8bc8c68c0926b285e8b511a5dd6905eb02ac84688f15225420cb95743d09ab025dc13e4687d943112284bd564710b50ac9361f6c08ac94232cbd5d42fa3684d5812ea5e86059d31a4694a679d629e159354599360cb3ac66cc19b65eca915915924c5d43ad7314f306c68b2ad26d8678db32d191571575bc2b2ab847a8e6785659b53cd3474c1 0x5223))
(br 151
(k 9 17 0x6486e9823556933a14f69571053cdd5a4ce949624b0826d691810f35a54f2c20e353c53cc133ab4871a9eb49771d6bc9732de54b2e0d15a43ec47d4f2e655cb1952585890c58fb11f53cbcad2a18ef5f45c4b18c08ef58458cf10c0a9e23e5ccc096a1965386ccc098b29e678529ba354fb0cea62a0ad2c2833cfb0e32d450c7799a0c11aa8e8c98eb18138c58ccb53d6907799a33c718d55e458c38c33a718cf62cb1a32232a787fb02232d28a798123ac4850d4f23a604668c09d6bd8ef58423eb0847d4f2eeb4819a8cae6625635058d0cf1892c61a2504bcad254824c728eb4c45a44db162aebbaf61310d15dd690b09a25e4d1ac6a187282ee7194e0ab949302499d6294b52826685dd4132c2d4a08fb33c2ee668524b53acc905299a68a322ee4c4ef5d45a46e8584569ba3accd0bb196728374a91ca738a799e31a1822cc5a54f19e5c8cd0b53d4634eb06ead218d19e7d98219e39cb519a8e9261ba33453cb18f51992ea29eb48678dd6251d14f316c095214f5dcb18f550c77afa1752d4a196919a3bc334758ba875ad28e95264868873ad238c304e518b23a2d2196bd99a30e5058d1ca6e868cbc96a504eb3fd65 0x5223)
(br 121
(k 9 14 0xb33ad871ce34c584dd2ae31d871ce34ca71772b25e4c3981282668be9610bbaca668bea3a3027f89aab25a8c38c2a825e4ac9e21fe0b92741f4b51fe2e62ce788b3982988614c110d2d559159335790af05a99abb8594b92a6758b7a3a23a4c57f1652323449a9fec38668bb99e2bc5c8eb2623fd415d430a7884342bcdd604c1069b0266a9e18b3fcac8538ab97f62c7f87f96f2cac085787f94ebbaf22f262cc49930c488698b55cb2b4a8e8474ab952060b2e64cc4952b2afa0a91a673989614564305193125f58153c0bfb3a30aba9a52a469a3a23a5954f505690cf2fe0dd4644d4b52bc1f46089ab02564678464c11525ca9e13e2bcbd8d791a16a33cd33340dd27d571d55dc0c1192bb95edf85eca90c90c92e43045aab262d195fc284608609726786482b257942608479961063024797218253a9e14f2a46999a758638a49c60c91826e95e2fe658638cf6240af374a916a33c59cc11493445cc625652e42d4cb46433c65a6a7f8678db09914e608668c123433c6a8db6242cc6da320cf53cd34755d 0x5223)
(br 161
(k 8 14 0x564634182c6acaa78b7860a9e758bf9790bcb1a10e658c15f5690bcad221d6553c53cf514f4c59b0ab8cdafeac860a624f8c686351f564988eb69c3d432d63098ac63d4ba98d0fe5c91f56436ceb5fc5649f0354e55dc3445aafe578578db1961b3634be8db1aa32d691e23054f39c3343444c82f2b4afe8f8538995bc33426d6953c13e23c5fc9b344b784da9e60860ace6d8668b513271805aad2acafe59c14a548c119a2d5773442d2b18b29755dd4118d2c2594be868ccd97f2eec697d5a54f32cff05a8759cab285682b55939466b1a19b2b4bbaea1fe2caa78b28fb5dcc133c072aee6cd7555cb08635870d330ec58beab25dcb516919a2ca19e47c5dd7f0ad2bd8d0c15f55905956938c13271b1a7f9a22d22ee7f8609d60ad5a4ce9574c4060b3abf9975d43545dce51a21aa5a8ce9972ae5dcc1635595e523 0x5223)
(k 9 19 0x69a8e17f15e9886993e1a6bba463166d8919593442624f84dccd3446784d8cf2d5a3066aee31a59581072a465dc34ccf5646ccbb815291aea3c589177312cea62bc85a8e70bead2336c69b6a7864cc398928e53d1d19356469464d4f3347582cd8b1722bcfb2ba6d85ccdb58c7f8cd02e58d2d26d8d353c4745395d29e6e8c18678c2aa6c08b7b3a0f95bca7aca2bceb4643ac7f88f9cebd82bd8d0a70bd5647d9d62b223e5ecd13345e54f3bc23c5e4d31d61d60933accd1a216a474d327c14a2e5532ee12612669a9e344cf15d2f213e69a8e29e7385755923a0930cf34d9b53cdb0478a10a15e45fca73ac09f5fd5926c13e538b54c46bc26d7f5dd2355cc10738db19ed18a98e708311d54ccf11d36d5d0d18634be92667b362d211e6997739d4f1671725dc5dc6d99a3d42a633d6f07f931302cd8cbac62b2c19535fda30bb97b071afe6147396a4b8ff08fb9a434ce96708fa3a3fd853045fc5c8af2cc39c5fcff28e7585a99eae854d1f1775fc6694711d6cc5dcf51773ac5ccff0af2ee3fd670bf96747466a621195fc7f8c4aceb1a82ba847c2cc8fac68c9590c18ff2fa51d5d312c08699830e51a68f96753c53d7b1593bd6132c28e5785797748ca785dd572fe1572feaca3e53c4745a447d5736c55cb1a4619e2ae6da9e5dd8926c5a4a99472ee2ea9195716f10e2624882d445aae4d8ac85aaee2ae5399a4f8574aba3a4c455d5912358c36c59d311ea19aac891ac62b248d535d51f0a391655c11d22cb92d4cf0a71ce1ceab8c999e1cebba9e698a995715d0c71235ed750bfaf2c68608cd58454d5756426c614bfaeabb94f3bcd5 0x5223)))))
(br 174
(br 102
(br 157
(k 9 15 0x2c42d2689822bc1fc6096e182b68344c15ec5b4d51230c12ee13a91af61623045f9d61a2b4b3a0dd5ec798c085385b97ec69822465ecd50919aa3cc2fcc167c1aa9196a1aa305695ac176b98b9aee1790ab354609870dd5cc5dd9d694b70bb96730ec68c3b3a1162fc7989b326b485f9d6b68608b69aa3021e43cd496742fc799920c0a46cea6e2ce61ca38b705f9e6d3af234eb1af68386999d13633a5785ed9d1533bd0705e8b1674cb1d9123674b717713706993e235793444346994e60827cb6b322da61d691875e429cbc90d3041f42dc8b674cb9aaab83050d23e29e13e798bbae610648c1fcf31af0f26959d5ec344d29822f659d631a517b2e45a9560db47ca7ada5b8b1858d2318421a4484f9ba48c790dd6042744b89f14eb48c134c1e4246459411772de55c5bb5e47883af22f648c1965bad28f848cbf304ef5842a45785f9a60bf3ac5e89f3acab91a0e3235691691d65485f94f26c3cc719230e35a57b05c91a2f45589f08513660891962698478919422d2ce86daf27788a0b1176778b48ef2464585ccef36c5ec779c612e48c459a616e34d0d04bb4a34cf31e45ec3545597e0bf6bcb716f5b5630d33421e62dc6d8c393e75836ceb64c2dd7765d25 0x5223)
(br 163
(k 9 15 0x1232dc698b3584ba8c12da18b5b5070eb1a1316918b39a62f659a4a2fe17b3065fd0d5b46946957f232d786997b2cc5ec6ed6d59ccb0b72f61aa41c61cf32d2b6822d072241aa63ab22b25b45ed774945fda51de4657733e5ec1668c9fe2feac8d28c70bbb4abd8468b73ac2c5690bbb3e43ada658246b68ff5ec5ac5dd075a424a2dd2331c5b45b831d750cf5dc2ee5497e22d253acbd6742c2674ba8b332c19d5a56d1a62da116ceaf68385a4c3ada2a4699e63044642d4d30c73bc5b4284ce98b166d59933ac2ccbcaf61824645acef4dc1de918d318216e3cceb166c3a4ac08bb8bdada0598fe2d47596eb08d7869966658778b717934c48d7b3543acbd8bd8eb6945d4ceada83a9217769448c69a321de46469ac20cc9815b5231e66bca109f1362bc26c71aea1d15d4d31231a65f8f31a216e302684c39695b48b6745ec61c64879b4a66d6d43461c32433c4fb4a69869b665ec8c8b762c2f668cc58b10cf6ccbb9a61722842bc6793611a5f9e638c5a5535e557 0x5223)
(k 9 14 0x16d5a458ccf11f2ce17a59c1d64eae617a47cb3584156b085997ab196e16736ca985996d17758cb716116158cff0788b9b425d57723a10eb69635accb0cb2ca47c674ba9520eb0b565d772dc33ab08d091d33a1667face0ab3fd735ec47c5ccce91f21d6d3cc2fc344b323e2fe0e55ed7716ab58c197753c1bab58b0ade16e5b96e59ac21ba1bab0956bb8758dd1612cd7f059ad6ce87f87596e36d7532c12313691aea5e434cbf5dc6d891ad65baae0cf1632ae5baee36cb582eac384db3abb82ad6d17761d6b0bfadab1a466a85cd772c61b630eb1b062c616e2ac698b31572fcbaaee9181fcb70b704596e6ab0e30e2daba9b615726ccf0bbada166bd8d32ad6b41c31c5ddb105dcb32345dca10bf1ba2cc9b5ec34c2fc54af65b45ac7f91ab785b57f5cc474e89771923661a6bbaf2ab82a4cf53cf35243fc918142759e63541e654a4acb83ac2eaac9b6928182aca4627d5746420e6d883aa61aa2e69296148c26d6b3bd37 0x5223)))
(br 142
(br 120
(k 7 14 0xe71a69285aa822ce14224ab3a8e5ed752d658cb3b0a5cc28e5a56d16b3bcc497b5fccb16b1a61dea389b35434662ca31a6ab834cd50d550460aa60e74954f09295733c798b317b1662aec49829b8ab8f30b54945b426c8912e6a8624db09b5b45f8548db32c53c4d91f16b2fcd33053b 0x5223)
(k 9 14 0x1672ae53c2d25ba76166a38bd9d63bccb08f19616e758b320e698b085999616e8384ecb749454cb98a314277847cb334cdb0db0bf34c22428eab99e25c1855d4a13accb0db5ac28454cef58c9d9470a32f2778389755b42c62aca3624db14116e51cd341c0eb1469d9b634c30a6da9e3166141b6abaf21d62f269b02a3a4a5482dc838b334c2d2929c62e658c1123e9c63ac5999616e1d6a38d333cb50eb1a60d79d69d95729e1d6a3ac21c6b58758b48b09d64e85d4a90a93ac7d0fa5b57f2c259c55d4929e1d69d90a2da0fa7196a658705531854ed532a451d831790a95249dae61874eca396e16e16e2a53b5ec5249dada28e698b541cc915916951c838a38c98cf18c5a44ec9738c224679460309125eac65b84d9a61de3122dc9513b4942f69289d8559731f4a99de1de4a84ed632dc69a0e2e60faa384a8b58b74942c4928c9704bca76b48b18b1b625fc3c96926c518f35ec2dcb4b121475a464c5a54720c64cc387354c142839695cc224a33bc17e3688712a0f24d9a6c293a6a86a8624ab9b62ae7395216659c324eb0eb142678614bd36d192f617f5ecab8a9865b06b682dc2f56d6ac6ac8c9966d84d84daae6a82856d60417e8c8a91662eac99ce2ae3ec336c591e604598cb0b3095166c59ce69a8e16e2fc27c47cf314f23e2fcb719251c2fd6b34c5ac23c51d0d3ac5e9961522ae51cd316e73823c649a60bf34c17e69b32b584a85fad218c34cb993e5b8146869632dc5a4b5b0a0bd2dd6d05fad64db126a8a78abb2e1d655d6d1252ae698658ab936cc8ab96b1e6b49611571570d1aaed78b194637854b3e1852da79ad22d65a4fb624db4ecc1 0x5223))
(br 127
(k 9 18 0x1b609b1ca28cbf05d9366885b58936c2ec5196e9d9470c1b020dd605470b71ce3ac6da7627a5049d9350b75ece50e71d6276718719465aac20bf9c636d690b723208695623e5fac61a5156bd96338ca907d16347ca337459d7319e19eba8524c2aee5bc32e6bd6b58c5d5732ce2925049aafe5982e6b6a765d4a7982292292c189d9461ba718a48b69854ed636241fc60851cc146438c7596eb099606d5245247d28e4ec4645b93a13247c5ed3b19219d4d44d4d085995ebd8bd9191731fc9932c2645fb123022f6a496d27628e5249d99229253cb719d10a28ccf11f2d233c5197b624a4947276b58a0b3e33ab483b2bd892bf8b48b8af60fed2b122fe5cceb32ca93741967193b2d4464b91730cb8c93741fcb3246bd8b9b3e0fe9d8bb83496d67cbd8da27623569085292638b99231672ca5cccb059a828f8918919372f2c4a765a9a20a916a8f8db18e166658cf3c4624c08565654dc15e518b38a318947d7b0b6952b48b689908d2dcd105490d5eccb065a1a75828d892da6da7616617b59ccb17b4ed47304f3017eb184d946679d61d613a5999626a12e3acb49526d82a4cb38c36c32c32cdb53c73832cdb1cea38b18cb1460b6a1a659d69d98201f4a933c2a4b332c6087398e13a6d9e21721729d8b79672f62d64ed735b41a14ed6d4d42d29da9e10ea383165ca469b85c93b2dab184f4b92cc26c65cbe9a52d4639690b35ed5934525 0x5223)
(br 117
(br 114
(k 6 10 0xa785cd772461c6b28b155c5c851d572925057512353ce755c9195328e21a9db022ae5c846899564c10b72ae2ae5ec16ea3afe86833d19584cb 0x5223)
(br 96
(k 9 17 0x1472c626a28e55d9b162c593b1475e4a789e95328e246196a38cf5dc36c73ac62a651c79a9e0f332c6da7628e4ecb72e4232a984655348c7383bd9d17b41c33cbda4a1de5b819e92b662ae7797b34d471471231e639c4dd650c95dd7b12565c51cbb9531533ecef4f4336be9471922dd4f0cb1a627c34cef0bcaf6648778b1af65b85e57b1dea78a795765d3b1af30e53c2a4136ab98727c6bcb195e2f27784689533ca78d61af58ca9842aae192c38b515327632c55ce72744954f1251964691e28e12551daf2a659a6ac0813b34d790bca6e62d1955c0e74dc48cbb99b4d434d3b55ca3b3a0994657f08333c518af132468234448a133c5b97a39c2f419e5eb365945b8e734c55ca799b28e246b298e2ea1365e9731ce2eab29b60d351cb31931471a6ab97b1475bc62cb7a6a1a69d93e92877843aa6166a38b28cdaa66d8b98aba6a4f827d475ec5dcb741c09d31c6b0739652a6639421574d49f09b97f16e4296679ab202fca11ce6585a92521a17a7d8638cb2859b0f32c25fd691252fe30279b0ea397316f08511a4782de5fca12f2918d9b4a0ef5dc34d9b61d471930c72855355c5cc5ccfb1ce1f6c09570c98b7192ab91e0db494a14f421a929932aea78a38ce8b10af32d77017ecd93e92869ac23cc6dade1572de478a11572fc7d9de2ae5854f4ed6d 0x5223)
(k 9 16 0xa10b92dcdb0599ce928a384fa7627660c831775ccef0c0b069a831cef17ea9a0e13554c5baae3cc2ae2aea4aee27ca9a326485b841cab96e2c609f55d593024ec66d4f494bd34c1733bc7d2a6125153564a12f42f4b932c0b72766056109196eab8f3324b10a394f2dc9a853cb74642fc6585b9a628d5705b85889916e5f8584c0a7669a1a06917f564c093b2fc6b0cb1f45085f89aade599e61a64ec34d8b18b2dc62d7b0af0bb27c7d0b7285073742469285085f96e678929a62fe53c55c953242bcf30c941c171284bd166658479192e4b50bf0c597f33a5f85f9622bc599e6276132a9854c5f53b434508b33cccb13517e18e4f8db17728e2f6bf93b2dc10eceada838b2827d472c653c1796054734c3369e94f0a31a65dd4733c5b43e8b936d250d30bf4eca9854cef16f1bc2dabf8fe6da0e34a58c54c92947284cb2f448c2fc525755dcb293b0b68852fc578b307d03eadea494729e5085fa76798a38a3aee07b2bcf301bd472e6bbb0618727c2fc4fb3a9d8bb94713e17e27c51a76cd85f8ceada3bc50aa6838154a11770fe3e88396954ccb324a9 0x5223)))
(br 92
(k 9 15 0x5ac6aa82282838b71193045ac2dc918c0ad639d7b0e716ed286a92565d3d1690495196059f092b0219b6057f5ec5a4bf97509d08d305256ac275a520e33d8b18b6bc5fcc117f68c30269860b4abcaae1820992d4cb873965304d30e71e6354648918b2ad6b1af624a20e5ac798b3305a51072ae77a7a2e65a44f4ef232a98798d516b2ae07998e738cf1b68c9829bab21aa2ce21cc10495a56ac182d2aae2feb4a8e2d6b1883a82b683045a4e723e33d610e31b60bf1a6608b539d250c10c16048f9e61ce36d5753c28c16ab09962d26a9571690d52d436ca94941525a8548b54940bd34c9d16ab092e0d31a136d250cb1b63f8558db0fe0fe69ad624a5ac6985f8feb4836d893cc1b6a988691f0b72bcd50db27ca309b1e61326996a1462f2354f30e721a684d306bd89434db55cc10f30fe16b1aa1a679ad21a235479af66086d8e50b7354a30e30bc91a624d50991aa6996a0b76242dd9534233e1af305895e4d18608d35843056d55d2305b9821e6548778a0952182b681fcc1152c49b61631365b4b516e3bcd541d3b 0x5223)
(br 87
(k 9 14 0xd799b1af0c166d230c11ba798799ce06aa46ab86a97533abba92060b3691ace24616e798c999b41c5cc918f31669289ab3a20e1aa9297719d3cd6f1731af2dc5cce70b51827999b55d3d1830b71e6d5877b6666dab33a664cda46ab8d595769455ccead2b6835448c559362f2bb9dec9873b2662ccdaae32c146ab838b266086e8c916a79a321ba30a6a8c2a1a2cc66cdfaf259c6958b1693666ad7f5ed470e70e728e06e93eaba466085bd2335428ec997341d370354cf0c39465243758151c494e70c1146156928d5196bbb2618232c6a8304db1aa39d2560c196354494b72aebb8dd38c19f324bfaf619e67d892ae548a337433cd516d0e719e435812b260873ad279a9e19605ba46bdafe26e9282dd8353c5ed0758c374312bca4628c32c3746586d9924e8a30c09961967196ab087d86e96d2dc434bb1b609b19f1366da46ab86e9571b6518b09966082dcb4b2a16eb68518c98c99b628c64d5926c304b71c6ab9aa09536c584264bf1812da564c104698213e5b9462da2dd690c113aab9ba16903e9523d9ba2c4c90c99892d44e8c1123182469aa798548b68f1152688cb0db05a8fa09b2d56d48c0fa5a96e0b526d5935428c5d8ab89f36c738564ef16d2b22462c54726c5b9aa32cc149413e9b9631460bf5dcbd96d13e4d8a39773bd230ef14713e4dab218726c5a96e6a82ec6a9a23bcc907d1162745a85b8d5344cb18927c609364dd232e658c304f35ec5844d57b136cf83ccc15a413a7999355c3cc5b858c20d9d1e6bd892079a465b5891b462491aae5482dc9f28cdd41d3b 0x5223)
(k 8 13 0x47c21a559ba23e658d3060b3e5a4db05f98247cb70b512335ebd89191e67c5cc564b698258c5b4bda468f85fad26a8c983126aaf25b52317910d304d355c123354b116a32c2d416a8f8b697e918b6ad20f60e24b952688508c094f1575b50d0d517b16964c5657317b5dcd31962f2564d147cc102750d2fc2da29ec0a1a28455c9f304dd3cc1e25b4d51ce32c2d2ab9a61965f96913e13eac9aa1a6354bd0bd36c68b3e0bf0bf564d50d536cc11472ae078a46bd9692ae6a8479a216955cd33bc25c62d6909732c25cdb0b492e6983545a4db23c35869b16434c153d2506913e12a16e3bc9d0951e22144597e5b5572b2312cf853ad223ebd98224613e5b96a58cd50778b71b65b45fa4623e5197a2d255c5e8b51826584f85d8fa26e3cc4f87d62c2eca137507 0x5223)))))))
(br 120
(k 9 16 0x6086092f53c334528a493ebb8be861cdb50ca9ad21930d55b4569870db634668a9af2538b50db53d310d31531432a66889e96d2fa14328cd119abb99e04d57716a679464f8294d10cd56416d354a730e989e616a344344cb0d134d470d30d313667ad6054d6d1e66897e1a235428c9f2ec2ce689969da0e26a1925e468ada07295aba8c38e30d31b638ca75b434c36ca763431c718cf2d5311810bd5d434c6789a8aca866886995a2866ab1a09f344624cf5f46343556713e698b39a238d870cc98d2eaa19475e431a68ad61aa5382ecd109f38cb55b4f50bcad22f22d45bcbc8699895a4d16341b634d795b53b05dc9b14934ca194e09f5b461c9b2865a85f54319d09b11a479435b4d1335230a50af5a40a32d4cf05899e274beae25e4ba839d8d18d5dc2d53d06d8e7162a1afab49ea2ee36c14a2c4cf05f54333d770b14d438c69a8e7aada1791a55dc3445f84d982d085f89f2ee5bd990d12956d0d11b61ceb6afa1a6c081de15a6993e688718b59a65887a869b2a5b4d50bf1c6528608d536d694ec4ec6885bc5fa765dc50c34d8b51d9919d2862ee0a566427cd11b6cdadab4834d9b1235dcb5813e68a761a2bb827d9b1435dd995b497b1a28ec08408bba8627613ea39775b57914714750d7517733a1b617e679775b57133525009923c929a6c09825645285dd252f253ccf0494db2945ac9d8b5034a36b825c5256846854f3041de6a8bc8a3a4a53ccf13b34cb8aeeb68b68a91363d2665790b697534c5ab0e19d654ba8750db2846694e53d310db1a32ee9e89294f39c196a7a5e1b6b5819e54a9e798b6aa6066866aa653a626985d8db1965ac0c92a45eadaa781826da9e15265b122da62c382c696d2f2a79a61ce5aa761462d5475a51d 0x5223)
(br 114
(k 9 16 0x9797225e32c28d47276578a992f3ac28c3ad7948c53cdb06597216e19e4da6225ea78464b512f53c435793ac3ac53cdb0eb48d6f13c1b6988a1a7615ebb820d432e675875a461632e65b8cf18926cc717a33c31c990993052309195a2465b9c632a5ac9d82dd632faa7996c08c48d1ab25e4b2832c6daca5e4172b297d13126d630cd9b6a78be886aca5e4eb6c44bc4f4b90b729ebb8be9790db25eb29d615e32d3b026cc1595312b2d285284c8b994a658294c71ba3129196e13632c7386e96e608bd041a9e67b02c98c21d64bc9d828d7948c274cb13b29e6d81469884da4616e16e4c9d66385b97e1d653cc105b9166782e56b13231aa7996c089a8b095967437a50c50d0d58c605bb1bd12326c434eb5e43ac98959675651874f4276b5839c9d2c64dd4f10d14a2b2539315e45949d860ab25e4d109dac2376b2916c6b2613a5649d8ac9652f413ab09592cac68ac82dceb262b29ba4f418216e2bd315944f581181177295611315d50d694850b717e32c4bcaf19e36c50c0a51825bad236d4f0a54f4b90bd147292bc832d7729c32cb512f26a6544bd65336a79d61a5624bc86e8cb6045e5694ec33c5d4a7868d752d4cb2f214e608db4c4a90d50b0a5e196378bf294778345230bc96548c48d954ec4ecc38326a1a7691aee57856491a862c69e8d289b1de604b4a765c86592f18d33a5f4ca8c3a1a4c860af21ce36c5b94e7585f8d519e2543545bb0e4bc18948d791794eca991617713a5b9530b74ec6d8e72f253a625d848cbca760a4ad6be8b5aca2321aa5dc9b0a4ad65b8678db10654aea3e875898a5e09b30ea196e25e9d861cb297950cdb29c08332c5ba5e1269d85baee25e6785b9b6a7865850c41aee4ec58d2f2dc2ecb10a51492dd23344cd 0x5223)
(br 102
(br 186
(k 9 16 0x54c2feca91f48c97891aee284988cf5c448d956f4b761cb68cf32abb92f0c59955b5531231c6be96a35e48c54ccaaee24616a6999e3020fabb92367458c91a3e2eec5ad61f216e3cd7734420eb58c3aa6bca9216e33c3bcbd87196b5b41362b57934c34d8722c13126d7b079b0eb68658b718717e5e497936758bd9c613633e3ad791872ee988c38cf62cd32d4584c58665a504fab277ae62febd9231771527180d33049f0e34bd9918b2f4bc90d5b5250418bf5b45b5791533d4699a2a388c85a8aca4a1de6d86d98254c799d641c5ed234dc6cc6cd53177067d9b36c759232ee4f89196e538cd9770a754d8719908317734ccf01773ac8f48d7f2dc3f8698d2ab22ee7593e36619e5b858ccf5c45c457a8e1a55c42dc67952bb848d711c62e26993e0f338c678feca8324354758f548c9f0d351c27cf30d52ee5bb0e2a651d792d427c5b4db17717727ca984f96d36c5b0b6aa6bc84f9ea58cd10609a604d9ea6999e1d633d7709b0cf66c38d77162a386797702dd95594eb33e2ca136cd9992eeac8bb99b5b52349543 0x5223)
(br 180
(k 9 15 0x32c579e60b964ceb19f1d6b18b68ef38c34c5c430465d2f1b66cd651a55dc36d8d53c54c2dd652464bcbbb0e3722da2ee4bd8d2e6d9860acabca620759955e4be96d22c5f43cc83ada5a861cbbb3a182d285b4f31b634d7916d3d4d151c35458d250bf2f21aa0a538d2f49448d6f29eb68c386aaf2304246cf82b9b65dc5b91e17e17ebb8fe2f261c61c685790c162d2527c5b4b584fa4a5e56f09308f2dd4f34c19b302c996f2ee9294f2d63226746045fada1a138d7768c24a24ad996d177704e1b262fc71af21775e468aa624a15abc9a677a7628e5f4a99770a91f21b648c1b68386da1a5c46a93e2dca765454c1a148c9f27636c5b94ec39872f213ec589b15eb68bc99530e2dd3b0d32f2bb85856d0f32c2bbb4a13e2ee5b9ea58cd10f30d31d6418584b70cf30e79b161e68387195e30e30eca971354b50f330e16e699b33364ec2dcdb0cd8691ea2bc8333d4f09d9262ca6d834c67cdb66c565651933465fc66d9f48c9f09daca5b827ca50a52de918d296ebb813e26c58b367a862cf55943ad772f258ccf49543 0x5223)
(br 204
(k 9 20 0x153635872f212f3ac718719b648c7996309f16e48c2b45f9a6c38c396e13e6959d09f24a6086d8b71fc0d13049f16e6948f6bc5e4929972bc15abc925182778ce9255bc1d6bca5e9d8778cea76a989d8d19255dc494cdb162e25dcc5b2a34e5dc69af2a1aca2f215a5ac62c838548a13ac919774945a85b8699161aa5a85ab0e20e3364bceb1a614291891aee928b61a7644354d3b4a70c38c699c3494c3af21b634c5a979325471872ee28e33e58cc10c161c34c9198715ece9a22ee67c6798714734d790d52d436c2bcb2a4609b0bf93667ba233e33d9b51c2dc4f8a55dd2550c35429525052a4acd85dd2538666c699de0bb9c664c79a5e578689251de0d5494689825f892892a465e56f4ed6d0d51431ea58c9d93734414e568569a2355950db0af33e1d626cdb34a4f8ce862d6d744304758db6943464e96ea38bd96719b5b4c5852ade9d82b59b18b51ccf04e9a551c67aee1b69ba4a2763bc5b84d99eb5ab21532b25dd9d0539bab58bc8d565447438d7719e2d6ce9795f4246b5829cc95dc089744d12d6d18d3af21777443cd2f11954cad0c3aee4bcd55b549 0x5223)
(k 9 17 0xb28a3ada0549bacea9238c17ece9ba2da4288e8d3aa656a922daa387ca5e10a6782b549149675712ca45854c54ccaa9258425ed99615948b5e45846c5651952ca6997d051d872d6e29495b434c48c48d4920e33c7cada5696a17d5241a75945e56d4c42f2b6a92a98a4ad6246bb8cf89f1de9d8a48989c69785dd4914948c9796e5383ac294e34bc34d6b0e34ec5f42a45baca16e4bd6d3cc336758d333d4f0930bd14a28e4ec9f2ee718cf17110648c5c4bd8b9b4a336b6a8e2f6bb89ba5e16d34297a9e1632dc24cef0b72464f8b29529d9d60eb27c0b75b4b09d69d8a3a461525b4b899e53cd349434a336c9865ac62da71a5e5ac20cbb96b1b334cb71b61b34bc2fa97aca5ac2a4db0b3b2a605230ef565370b51a22346cc2b460891b0e538126569a65aa62a98a78d783ad252a591125182c0832abc9530d16bcef1812f65e4d30ca97934c594979632dda55842f668868af25aca78568d52d55912507197e61ca985f9a6e78eb97753c34d6f09317961c494529a166d2f0d10f55bd235b53b12514e1ec61c7791f24c61c36cd354cbb83f8295a71164786a95e918ac8db18b1612b2cf8af0c134d9b1bb1d62ca5c4f526267c2d55948c654bc8b6a4a61d3b1232b2bb93e1712b2bb869aca35e9d85e8bf94a22c8fa465b85a8ac9713d4b18cd8b1ae214abba4a5e4cf50d8d 0x5223))))
(br 96
(br 192
(k 8 15 0x7c8d312a929720a734d1d15e23a26a578b914e5d88e84ca762764756b11d1874ecb504d90d4ed790b9136a782e54f39c2945785497d53ccf3cc4ecef0a911a5b45eaea5e45e97d26a26ab684a9074f42f49e97d6c454c9d935434b509e93534c4ed7929c27c4d4a389d96e5f8ef04285e9422549911e6484f8cea763bca761c4bc66d0d10d5dcb6a9e11e2c6978284659262eab99ce26a62c62da50c59369b8b68bf16d2944dd7508d48ca11af316b18508b28b6a8e46af22da2c6a78ac91d4dc4d454a7a4799e2da33d0d1352461ce11d254714ec1363bc6b51c33ca384296e2764f97e28eba849935434d3494eb0e72761774ec2768e93e2fe5b94f1372764d853d3b2bca716d3aa1e6d289d05eaeea793214e2dc53c9b5acdd 0x5223)
(br 180
(k 8 13 0x1530b74c49db0e1a24eda313b0d10c94743453b61c5f48683758d47458d6d53ca917d29e50c342c398b4ed2516b2762b26885b85baeebe98b16e978e71b617a9da9e2ee4bc16e9d9aa27650c659ce3164f4db4945e4434595310dd4745f56d0dd4ed4f0979d61d62544699e2d66da4a172689522f219e36c9793b0e708d19e3557750c4ed6b4942e4d12eda5052afa10d6951d1a5312b68a193d17753c3552f27639ca714f5ac29436d6d09eac634ab697234653d5916317d5e4b698d4ecd117725e1a62c6b69794ec2b2ce89db1a2b22e57d1a52ee6356d50c3ac474cd9b65290d4944f43ad7d17d564988d293d2fa8e8578f31d6b696ac989898b1471774c45b53b5e44f4bcad62765b4d1057aee5ac678d2a76a7833d592fa14333d772d64bc3ad234956f 0x5223)
(k 9 18 0x26e28630e9a8c596d2a45b5793ac5e49b8c5a6a344beab20a94dd1d0a94c45b4ac84d58b135564b69d647429d3172449439cbd0564bbb3a4e86f426c50ab2928b514e25ebc97a1228684945e90d51cbb92f5b4eb0b1a1a5b4b909916a98834c6657351cb5a3ad2824a62cbd1595f4869793ac434b90979d668cbcada1a68e8bca622b2b5ade1963446a85b52529e698688eb18734c9f0bb9ba29e6885e9a60c63553b2dc2f2698b68a79a6929ce16e4bd6b14f2e2276d1892b365ac67cbfac62d6b99b60af39ca9873a765ac3ac4ecd116d0db475252d62ee2eecd8db2d62dc97a9e388cd9532d65dc4ecb725e8685acbc84ec9f494a79b652b26092b366d93b12539c4944bcb70e750c36d3b68c3ac98ae625e18e36ce712f2ee53c6d99eb186894f1712c25dd25092a7624a6d8a79ceb196b2e6658b68b91795648e93116d1315e492a761592f29dad66984d423d4f39c4d4bc93733ca9873a7619eb582d45b5253ac9d85394f4c4344bc96b29eac84a925474710eb196344494b98992f25aca79b65284e869b761a61a667a4a5e4a78d336c978cf99b5ada50ecacadc8a79a72764bdaf2e64dd0d64c8504754f39c474dd1462f227a5c8b1ada2daa785c525474db04d5712ca928a716d53c54d793ac5c4c3854cdb1cebca621323445b54f11d2e25b5251315e59318711d5f44957112f2764956d052a76688b899b2eea7b920ceaca29eb8a3a1ce53c6d96b27a4ed6d0db2945c44ed871715e531694a905c8ef36c4ecd3086972474b58b59366a89d84f9a609d374b719623a4ecd51ce5385384bd3b2d654d6d13b56421a6da62bc8122868bf4ec4d8ac8db1af4ecb93441a56846853b5b44ed7905ca7a4757d077a76b089b993595252ec2b2276919aa0d34ecd10af3741a6a799e32c13b48d251a34bc4942d59b13748ca999e2465dc9d891aa6bc8326cd99ea79d62624ec4ecd119b53cdb5bd8d 0x5223)))
(br 180
(br 84
(k 9 14 0x23a648ceaf211d3d4b50d2aeeb69752fabc8698d296a2f2b6b2a1a62d587069a3ab5a8e2fa689251952da1922a6bca629782dc6da3a2e4b18b5897b625a8b59472ee4bd8707596333c718679a617a5acdb4943d4bb9a29e8324b50bd5e454d8724a26ccf95336ceb1362bc1a2c4b3e918caa8e2dc739ea2ea6c42ea7ab2a1a637464b0e1923467a875b0e196ca96a5e42e6678f54957706345b9ea5a8c6af298834492aee1a2494cf58d430e70db0bf37469ad631631262d950bd192ce877b46192c3864af253834d8912f324b519d2da02ed0727cf5624d116b1b637464836c6e94e1ce5a8c965438c6e8b561c36c69af21072e4488af2de6895a0af38c5b85b8b934c2dc6597a35e59467c4f9726d84f87116e3d46d86d94a2ee4bd63345254ec28c34ccf05e9c63ac51838cb72b42dc2dd1d32d771430ad3260e2d2b6619634269aee738274594b68e26e8d12f2324f32d61a53743cc5b8c995a6d82b58b3825e4d34ec28c3165b89d1b623ad2a7634a2dd7719e928b69970a3324bc833d791ed3259319327439d630c8ac6c481968e98d189434b68e2495a54bd4f 0x5223)
(k 9 15 0x3123821aabc85ca4ad28a18ca9a68682c2a19b62f4584dd1433257d12f14e1a692a7a1b617a698929962b45acdd0eb3259d1433122d69e9250dd0ef324624db5f41a67786985397a24a65853992a19196742dc738738a724a658db16b12f29ca7869a4a6ab1a192172374a70c953c324a78db2f453cbc9aa1b629e6e8a79aab585f85c8b734c25e6a9961a61a69d89d91d3549797a17a6da4ad28e60bf374434cb0cb2f429e759920434c96551d0b76343e5250951ba2f53d13b53cd360428e778eb0caa8653cb59b62ee51c979961ba8c85ad3b0399aa2e42e4c929c0b91bd3b13b48d250db11d4ed4f34d6f0d509d9a613b3556b25e39c8b12314336c738b727a4bc67cc585fb4661d3b29c50c3557725e1a612334cbb95916e6a8ef0d51726da7692976057a8679833d433ac3ad191a6048ca396e7585b992278e71a6c084a97116527aa18bbafa65cc48978d35b44751903acf917a6585b99e0cb2bce31922da1f22f53b1074f4d3604694b292f31228639cc4afa495771a227c6a95331229e7c8354af18b2f52f5b432a5f58b1361616544d95e14f2bd6d4340b739ccb0739ea1365e9a632434ccf16d3551d64c610d305b99e39c26c5b9874bc38d6b1771ce69a7a09b4bcb78658d56242f28e856b1669832468a5e5ba7646448c5b89f12333c5d43d833c8f6cc2552311f61d7717711f62d5306a98b67cb786f4ed432ecb5 0x5223))
(k 9 17 0x1792b4a189b85b4a996525ebc8c394e39666c48c4fa6a26abb8c0aca286b8a4a758b59873424dd1d2f429d3103e91d097ada474993ac5ac3ac99294264568a721a1328ea62648c8856a8617924aa397a2eeb286da6e064a8e2dd874c415a4bc2b5772fa6485b9432f241cbd524f516d1251071f4f5344434ac8a48cd93525e1c65e547435311493d42443ad592f44c45ad990d35e49ba3a0cb19298848d7725e4c427cd313132c688e73d428e73a3a2da17a2f24f9a6214508bc91e24a5fb66464b899e0cf58c68c5f97a28ebf9960cb5b45ea5e1ce54c0fa9799616e699ea0b71f43d48e91e2621f4cb324eb2a462c6a9771e619e15234d710cf2f46385c9920cf5c4434f332c5b5191194bceb5bc54c67c2867a856a6269a4617207ca46bba626a86999e19e35e26abf8bf6cce71314bc39ca9864a460c94dd2f0a92861432a4a49356cc5b92f11d464cf3acbb07c8f50f92e4cb092a762e48389da464c44d82f82924d93e2f5231ce2dc48c5d4b75dc839ea69815234d1d39c52834ce72e431a12a2ea4796d5242b5471254f4a79a67a99e16d1232dccf092a8e29e5b9a610634c25ea4b5e28e9899616d2a48c93509d17e14e9288e92a264478919472e4d30478bf33cb716d1a324a8e86cd35434cb3e40b8a4a5489516d2fccf13624a0fad790d32c32d350cb0cf30e25436651d872dcb897e6997a04793132c32cb712a8e847afa4f423ca7ada1a65c992758868cd88326ec98bb9921774d49eb5e35e0b74bca398e34c32c9785f9a65e8c93ac3d42f46493e2da2f57f17e2bd2316309f1472dc979d653cf912305795a4349eb5e2fc9794f4c4e3604b5 0x5223))))))))))))
(br 120
(br 159
(br 131
(br 105
(k 9 15 0x1764cd630a2926adb4212659d590ad9671335ed5966c6fc14eab8bdab2326b1862ab67a8174c516d3045e9d619d4cc56d410af3454563c0b7a929885e9493356b15b63c59c6442359b1aab5ab2558629811bf5b456d8f26216d10eb58eb31e15a1265893631e57a8a09b354738af5642d6458d1334f31570d10d164d590c5ab2ae9631631635245ad594c41955256b0af5143455921c16b2b2539aa344549752da5c4ac9aa2d65648d1452664995a1a230a5693215a1572b4a71874f4c916315b2c6c79710875acbd3d42da689590b32b2ae8a71571632f56b3350b0bd30239c59ca089124c674538e70e74f42ce85ada14159c6885da4a31c494a724c2cc648bd21cf51bf2baac8494494e73d49b02f54124ceb08b14e66abe0b115621d450c931e21d6d0669561663347314930243a6232a2da5d53113121c32a66a8ac5839d9f0c917a438439661662b4498598a921c5eb167a8ae9751c1336b39730d15ec3355716d4944c4345452ba2baacb265784689914106f22cbd16d0cd654b10af3cc66cb998b14e494933ad47 0x5223)
(br 104
(k 8 13 0x51458d690b3a86ac862aba10aaf9ce16d2f6ad9fe1feae8aea8a2da50d5915e738564ff0ff5b4a28af173574ef2ac15e558a48af9892ccff03fd6d2acaf9266387a850cb19872bc59cb198e15e558bf5b41566399a0ab3342fc59a76aea160bf156cf8a490e11a2a4a1a8a0b48735fc1cd872fc2ceb6af60a55b589189166aea76276312a495d0c55b4ff3cc2ac10b31c4fada7a94510e3062ac4688717a668af0afad25642f55d1695d433a5b55b08d58cacb721ea0f55b4bd93e13e5e8b6b1213b5b4b4926d183e89316d3d4c73fcbb 0x5223)
(k 9 23 0x2e617e2d4978ae95e3a85792f12f2ec59b7e28e4bd2515f2e617c9293e13e5b53b0b52da5882d53d05e96aba875ae2266ac84f89d9de166af8ab93b42d5d0ae9832c67f95907f8ab3bd6b16b2b2336ba94509b4f57b1811494c4b1b122ba1feb1abe639d20ac8b69627f92f27626d6b24a574ef10e2ac2849f2ec1762bab99433fca71252ba578b310b2fc1022ccc514550cb69e60a118a5b4af9fe3cc5583f93e0e68598e0ae91a5984692f2942cc8f0c72c44bc9b1592da57c9f17308d17a7f8b110e2e64f8baabe2be979761de14a6295f13e5b4bf0b315f2ba2eaa49fe2662bec183d8c590ab9a8e539d66682b657d9d32ab498916707aa8e4c47f9675a45a55f2c6c287a875a4ab883d4c99675045059d053b2a0b558d412b458ca397a494654ed5d417f5d4ce9da15a3b59556434eaf9730c11a75d42d525694b48438ff34e2b2798799332b459c9299324c9f1752d218f5a4c4a662d292b7a1e6564b98929595a44ed635ed6d0a389b346c582ac59b065ccff0eb65434e75ada0a13ad630b316d2d2c185d8b315eb99634ec5b4c28b39632da469952d215ebfab2ae9ce19a2ac159244ab4ec2665f9362862ac4995e28a0999767a8afa620f52cc4d899976b18af63c59c176af95b28a7a826c629eab68ab95f4c45149e8c7adab192615e17b2bcb351c2ec598508b6b26538b396d16d5a4bda66ac9ce2ba62426c26cb317b17150caf5142eab39572d69884585798a15e4d89d8cd2fd6d08596d5742fd33564f303993342c59842c931e629255c5ac85ab21832ec59abe39a622be1333d43d49342d6303995942caf9633341593cc598932c68595e1262b22bab18b31a74cc69caf926858af9632d2978af8b184bd9324c47ccd42c4bcab5ac9b31cd5 0x5223)))
(br 133
(br 174
(k 8 17 0x8f869aae0a16042c55716b3022d6ce8abaea5fd1f3343145e89992355c9d93618a57848c1f5756746757f1ab3826158316634d1f0c4b9a34d574742aed088fad61572bc2bca15656d08f8bd1428eac62ae12355caf53c31c34d5751455c1dc5a4bb9712f455caf6745d4ac97f0c75ad1f16b33a55ca13349d9aa2ae18b30a0993059d56455ccd2c6578ce9594ed3902d5bb17764cbfab21a62b271aae2b2b18c9957062d7164caf19b605450578916853b1c105e96b5c5b11cd1cd55da10c12d623e326ab9b6c48cb8bfb9ac0839c7f0bd1ce99b0a8e9d2157474a7834cbf4ec65caf0e360c47447c5799a53c2fd3b204284ab91f5ac5dc47c2fd7719d2bd4529e19d2bd3b3242fe6859b0af16ac299505dc9db364d8639972ae578bf9373359d057b3a37abf9855a465cbb98313b68c37abb863b06ce8b5993615a5564f3 0x5223)
(br 162
(k 8 14 0x7394929e59d7115968450462d6b14956439d5b0f559d7517129e56591175685a15dd8717556cb7839581282b3815ab7a66ac86783d4ab94931c524bf2b56b12f2d6b4b3a0c92e2b39752c65a5ad1c115767418ec0ad62d6ca850d596445ad69040b3a2d2549915d4182a1833d430e719e64cd514f3a58f1675d4b58d78c7b2e36ab3aaeb8a3a16929c63c1aacaab232ab896a1b11af524c7ae22e2d09a5171654b4831ce30c710e698d38b533d815ad3d16b29e59dc531e395811816b4f331e61c979772d66059d0e56543559116b56463cab83056314353c53cc8aaee6ae207d14e728b1b5a5c5753341a1704bb98f3cc06ab22a7b8261d431a12eeab8ab98130eb5879879ad6a48c38324b58668c72845f8b596ad2991354322a18c794f55c2fd6b2b450cc3831d8755cc15c56d 0x5223)
(br 158
(k 7 10 0x354799390a195a304ab8abb26688b68638adb7a28630eab82ccc75ad6935418eb48c59772f5390de98131c2beb899e979ea2ae50c33c6a96a1e655d95157286346ac9a21de2ccd53d45398f16955c31c53b0217a1c6c097eb5a3a16b6142d56d0b51850bd6756b5a409b31d6b60531 0x5223)
(k 9 15 0x15a1a60a75c4d50b1a82564ea971292568a0833d6b52458d5b2be55c23d692ce5e9ea15b33a548504b5abe16a5ad5b2ce5e866ca095a14e31d6b14116a5ea921672c6a087497a286342adb0ed6a6219d5641aa5e9712d44c43d498ad2c381e6acb2a688679691ca2fc1cace96731c394a70a70f331cd105399eb8ad62c6a099a16b5a434c2f5a35d418eb597b2ee19eba863adea49670b486794a5e848d7f1e657a9e19e2d65fcc992f2ea988a795eb18b5846a6608714e2945a85394f2bdbd2b55914f2660ad5042b54f2b29c817a6386399e6aad618e33d2f3d5850648bd6943442f467ad236c2bce70bd05397a4cccd0cd5c4334d155c61c68aea1b64c43027785399e668c75acc10ef06d9de34473877b0ea18c498f2925c5570772ae344bf8b3b2aba95a19116a5c54317f61c34455d890bb15e36c6fce750d6919d0c756cb89875ac344c397f0bd55dc90b5b062d6b18639a62b6c983356b4cc28424d9318f4cc334d3276ab8778e718f36c45a86d2857cabb0e6542fc679a130ab586559352419e5d8a715e68aea6a8578b397e38c2d215e5a941314609ce16a15ea799e17e68859d5931c55c5c46999e2e24ccbf0b8aae639ad1a2669e6b6813263c45a8657cad9aa1a253cf3694182d09811a265436d8755c38c17a70434d713545ecc16956b5b42be688a197f61c3559505c59556d6b1a32d6b19575d4614798bd8f356caf9630e95ad41053aae2d656c34d4f053b3a5b5571666a8624624e753cb59573cd6904ccc11853559d193068a66ce88fad615a266ce8d116ab8b7a1712d6ceb025b43a4674f328655c50c2fd3316a5ad711930ea2da2aece98211a4c9a2d28326739a25ad755651d 0x5223))))
(br 143
(k 9 15 0xaca8a5a4b68cd8b6956a789d8bd9362826285dada574a1afe0a08d13d458cac95d26c14cd32866aaea13653c3155d19334c515433a431c15ec48a7864d7f5b4c715d08f504654a734cd51733261934758916909b09f2b46aaea624564b8989574d31472e632691891b122e6b5adaab86396b2ae4c4a78304568a62de5c4ae863aea478aeaae699d21575d4a296d15919a0d519ab6a9e2da2b51d29c53ce750cdb1473122b2cd96b2ee1a62b248c66ad66082e65fd1d1752ee6693b5742765584c9a6ad8ba8919835755902bcdb51c67853aeeab96b35428eae8aeb064c44756b0c9262c08c39412d6bb864d5d2d69d85fd5d564326aea8a748b68bbab210eb5a8677821c31243843a9eb39165dc29e4593609b0cd34cbbaae0a095d34d3b0d31dabb8ee0a92da3f8b321c55c21c8b33c9f10e4ecdb1da33c4755d13b0e60e66698a14a3357b08709d19a5ed5726c2ce6d87f19ab6833557027ced5dc504aea763b9a65f8688c52f650c3156d1a60c55045b54f175344ac8c496d57491069ab60d363d4f19556456469aba4d9ce1a2304ae823a514a9286688ae95926cb30c49a25f85999211a1a24d95d2da6684d88e88708b26ca9286678d289b31e1624884d93a1a215a2289d0bb93aae99a324d325c33c16a51d572d2c38c49930c990eb68bd99b55d4f1450db5a4744d2ada10ea7a820db246c4869559276326a7867b12628b999334c48c64c5099e132698c999a182334564d5694304db0b518a354c95b55d2bcf3 0x5223)
(br 142
(br 121
(k 8 12 0x1c629e6d853ca11622fccf0a515a23cd1071ada16d39cd1234142608599ce2bc1ce55cd12fc55d331265f8ad9662ae579aa3341663445b0abadac988b33c9b0c70751a263c498689667384ecb69a25faba59ab653cab87f89315eb385a58963c2ae4d88f17eb685a9752ba5099e285674ec2b56d2fc5985f9a22d66385f8c12bc214578a133cdb2a433c182558af15a2c4e9056ce955c5793b2fc18ead95729e266ac96b4c42bc8f34c2bcb68b68aba9e67853ccf56416aac8d319e152578b339d43 0x5223)
(br 119
(k 8 16 0xdb64c36c5b4d323c36ca11a52b22b26498915915951422c42ada56857cd12ae61d7550c26634aab8855b457cb5ad255c718d357c578afb022ae9d8aba8e15e55d5d23c33c33ab68ab8ab952254a7ad2574c90718e7126af94f2ba638fa045b4ab6868aeaa1836d5d285250bd19e19e2aeaf94324c32698a8e08751d6b0934ec15939d9319d60c5b53b0c75ac674aeae623c1ceaca865581cc910a715a698a786f2764b83986f2764e8c195e2b615eab94f21414f0de4b97a15e5f9421562fc5e84995e262539366d9aa0e35a4b98b4aea514b896b063ad6ad8b98eb55d2f1750db5c451c63ad6185504a297556c19ec097528aab82f4ab17e31c5cccf0c90a79365e9b630a60cb997615e12a649a6ae8ab8c71a61a61ce5d9854cc6155d1713226154f564e9 0x5223)
(k 9 17 0xaf99e5fc2662b66996d2fc334a716d0e957c2a54731c2d4cf55c5c433cc19770cf51cc108f3246385cc5a8b9850ac65499e28e63b2e11e0a763d5715d51c9d9a618e27d7b49418331d7b183346afa5e159157494cf1b6a18a78d118e3264c4a79a612a2ba598a717b2da574574a10b6bd64ecbdafe3125b4bd97f64c34c67893176ab93615d2d2598ab9a6af9aa2ba5485dabe1a2698d1af653c9d85daceab834d5764cbf9821c623429ebd863957574af9360aeb2653c530c115aab9a67485c430abf97b5a436d5d2ae4d8688ab8db29e574a10db28e176abb16176b3ada12631e69cb328eaf8578bb020d5d3a4c115a17b64cb334d250b18d50933457b1a357d2f02f4811252664994f0bd05795a354d11826d9755c4c4870da51250d117a1a260b4ac78b50d15d56d056856ace3042ada3344664515911a55b45c463d772cecea660c9adad28d2b22a785aaeaaca86738b68ae9a231c2ec2cccf18e2341b633d892d64d9d20a92e6678db15d3442e658c7b0db19e47b2e18ebd8344ae97639c10a6086095a2bc5d9b615670cb999e26658cc75b411e3a42bcd12ec1ece71332c663abe92839cbb0ad93663868b129784945ccab33c564b313d1915146956d2ea738645452ce29eb69591255d4db50cff 0x5223)))
(br 146
(br 117
(k 8 11 0x15b34a614b1a822b69e85dca0ac6ba9572766f418aadb2acc97105298a2a4cdaae39c3157727418ead85c59b55c14e27d575dccd6742d413e7a9573253d5a466cbb848ca93045a99e34d3d17131455ccd6042847a94e306c08204c539c63a9e19d5043cc9f0b51a7304e756cb185f83199e2e2382664bb97133c34cbf27c18250863971314e755d6d13b1732ae4eda50b9aee4ecef071aee5cc9db2e15734cc18678ff65d810d2840b065fcc098a738508668c123433d770a162c2bc6688d6742e6508bbaae0773359d2764f85c45cd7733c5dcc931420421ca11822d4e75b55d 0x5223)
(k 9 19 0x14f15e1ea53cabada678b698e3122b6694b4ada1c634a5a4d355caf8b49476042cc2bca398a28e6989b09b36d5d0ed1362da156408b89b61b6ae95ea782d22be56cb31624e8d167434c2d234d5f62cca9773029e85c46155f504c08a1aea5a4ad05098e18e3426a8db2ec2ecb10bb2d468ada7a9ce2ba0c724c31c2e6ae90e50ada19d5b4b38ce95d5a451d812bc067b1eb695d2845b439d8f073af6b88c0aba57a9e1662bcae834aadad21ab624334c0b0e2b651cd35745dcc39c32ba2d56d2f65fa76798c08204e75b42daaf95d0bbaba51c5a55f2bc36c5c4b10c9176bbaae24614721d6d6042bc50a9e668246bb9835a4b6831c50d695b45b49b16d2bc2ec4793d5d4c08db1a660c91863ad6ce8a12da2daa1b3e5dd5f19519b2dab88b6aea14ac08648cf5dd570b6a865c54f3d45cccf873af6197575810bb96d57c39d5d5a4664665911775a45b58116d575574ecef13d0ef3341666698a1562bc798b33241812d2af850ab6574cd2ec2b6598314b38b35ccc70b32bc4f42354109f5a4bb09d97627659aba688bb8b68b6ab6c785d8b33d42da7aac627a1e648c2ed5f5b4aeb0216d57c31d5b0b6a86b18bbaba2ed7333c2be588ad16d07b5a4654b69560f6ae98a0c51eca19662ba15650d6d304286b69671662dab88a1ad2574d139c2e6574b18f3286cf86556b1e62e6b198e34a574c4a6613d33a574a92be28262c60d675b42ec63b12312a18b694339d6936cff 0x5223))
(k 8 12 0x15d1c62da5743cc579c6a7813e71ada668142ab98215e1dc2c4a13cc4f4e93acc70a79426745b55d55c654ae8aeabe9c8e93ac6a8a78a4957043b3e26c3554f3356d05aada2daa78b6973574eb0b3a9e5645742feaeaae53cb3ada579e667831c9e85d95d3056b0b595d305750ce867abaaf8c498e9c8678b3aeaa182ccc918a18a668b58b6a9e678a49a218e6249d86795eae9e67f8668a12762d22eaba9932bd590c72fe5dcb4aea5399a4eca78698c75acd50a72ee14eb5852429d695b5870c394eba825cf553d430758cd15d264b99d6334b494ebb8ceab21eab5850857ab2ca93b4e4614c38b8959302a79753a4ef 0x5223))))))
(br 156
(br 131
(br 105
(k 8 14 0x15b18aca8bc9ea44c60aee30cabaeebbade62d532be44cad040830d5b314ab95f3d49d07a8c32b56302ae63ce7204ad08112a4d4b15143d4a2a7a1862de55c6195a09d15ace8c7b0a0952b58d19d15a30d674cd591451572e659d5912a11a156898739d630cc55741855a4ba8b3913574186b1b161135757715317557ceb2446345dd8518d05f13ace98618b6755d3260bf2ba61aceac8b482b2b7b1a31ab3a66186c384cd5916f54d852ea3162cec2a821532c6c28a9aeabc9ea5e82be92aea2bebc8b198b2662ea5e4ad94522c62ca763c4cc6197a2ee57d5d05e8a9a66c699519d574574a7564cd 0x5223)
(br 103
(k 8 12 0x2b6bc9693d4ac854cac9eabf8aeae615eb397942cc4943143081334af076aea5e428d7d2f430c45b0a18921657dab2e6ae85e8f50be9365a4bcabe17557cbe8ccaee1dac7a8635a2545cd5d30a8597613615d2850b05e9ea6298eb18515796157733457cff2b25e8514619422ba615635cc65857ca2959334284bd0b197a529ea14519a565731fe21657cac93518a7a98e0ff4d4858a99352ea7a89a89a982ac8beac62ea1eab18ff6242e6b1a865185f4a0a164d45742465cd5d42d5928657ade16a2f45e45f4ae8be85d95f5e5990812ba57aee668618ed1950cd575990ae94e3345e8c32bd59061afa102bc8d58bb99b3044d4b5575451990578c36657d042ccd5f4bd58d57 0x5223)
(k 9 14 0x30a56cae8c309d22659c274c32faac82b2bd986167614ba9ea5d8a9af25755b2d22baaf8a995d5d45757d0bd17557460ab2758275950eb2b23055d05e49d6557d55c2f6ac84d55d2d2564654bfafaab95e17a3b4564564bd5f45e55d06197a54c4cd590af5758558c5f4ae83155d6744d47989a96227d571572b2af80e26198226c7f8af0c544c2beacac65e98e1ea3fc3fca085ecbd17d3149715f575631592fa5744f8ac97aab85ccb38b3b1e5dcf528a2b22e6ab96744cb1a662be58c9d85985996718a5e8b38b198a61ab206d56730535514ed16f16f16f54cb30bd0b32d460aee1627785a82f55d2cd7b15915d1f55f15d32a1dea286157b0ef1a5574b19752f55915d57ca1056d955d456d852b22d21daba97a2b21865797f15957d5d05eab230aaeafa629d665832d5d177157514ad93636aac855cac99617a22cc32c62c663abe16629c2f4bb50c18e30d5715d2ea564cb3142f2508b32b229c27c9b0ce98b0bf5fd5d1a32baac8a9861b56574574c12c6bc8d195d2a6ba8bfafaaf82ccc7ac62ae30c8f0fe0b790e598a718614ebeabea182bebe9952b22a6bab320c357d5d314eb15b0bbabaa2875abe54c57557040af248cb10af26629cbd1232fa1feae98631a65433a60a662e633a5e97f575593bccd 0x5223)))
(br 119
(k 9 15 0xbd8c9ade2de6193316b1732fe6755d55c30cac8acaea2b2704564564c1674bcaba1ca0bb5ad77654cd0b797730c574304a717718256cc355c5bc6598f30e2b630461aae16229c61aee668ae8ae9790bb98660aae57a8a17955caf95b15f0c756d75066af25a54502f4c756d850c317655c4b8af5dc61425dab2eaac9ea1eade8cd2ae19b55cc3b1a15b2f2ababa1822de6598f30ebe89b8a75eca31872ae18d55cbe99a4b8c68d0aba182bc8b4afa1ea32d854cc55c2f2ab9ab15761d7715728661d690e35ecaf53c55cbb8ab9822ae5e49714f2ba15d186abad22b26095e9d855ccd0eb0cd5cc33467aae081334cb0eb30c57aee1772b4254614ad5a42d654d792be5a4cd3d433cae9fe2be0cd3ac608caafaab834c5784ab3a5f557182b48b99775753b0cb18a3ac5f4cf18218d2b4ae8c38c15f5690812ba668578be942c2a9e9285bcc5018a30d9554d6f18756caf9ea296196ad857aba7f852cc305e9960bd5a4c31851a6629ea1252d6ba830d4b5f4ad8adaba668ba85e8a9986b48bcabe2f2284ce97315eae9d6bb815ebcaba56d3b0b7b3a5ecb982ac53ade5ec334c75ac5bc2e67594b29c57cc718d4dc31d6b2f619a30a6996b5dcc317f2e626ec284dd752be5fc34d776755d56523 0x5223)
(br 127
(k 8 14 0x598cb1d216617a619ca0cb30c32d5d39c2f6312c28c4aeaad8ada9e0e729ebd8bb8e752d690e75645ec5ece7276ae9365dca58af08b1d6b19962fc598d588d1da918a72ce658e51ce5d85e8728cd2b2ce8f51ce6185d866a666d831e57ac63ac6c4bca9667819691b3e33e388e70713d4564658f526cc757c1b6af866ade0cf5d433d7d0beb5e2fa75866aeed6ac614e33c5787597732c2d25e5770be99e2fa61acea58bdab291a8629629e14f286b19676f42c5955f432c5eab62eac29450cb32aac82d4e71822bc2ce5a8e6962658bd0cf19628a564b3982274274438b32c59d57535 0x5223)
(br 115
(k 9 14 0xc52ba305770c51796555706557955c6557d157574afa762fa59d892d25fcc69832f637abeaba65426adeb0aa785e4de98d15f5d4b495a1aa50856985274102bc9692ea5a9ea0b492ea78bb18e2aebb8ae8acabe1a6a7a760395452fabc85dd45575570575770cf5f460aae2bab18cab0a1025f46d8c15a54f06297f2e61573159d574728bb9692f6a78509932c6c2ab2578af95916953cad86994f15f4cd7718558c2049a8bc97aab9ea858598c317a28a608c68a2aba4f45658532c25c575572961265f4c714529e52cab89eab6145684beaba0e553c63ab2bd9360bb8c6ad2196bea660cb25c574c158d4f0b48bb92e304cb0972f45a4af55c2ae5e4c116656cbf98e8586657f199654b48204ac97a0caac6de8a7ab229ea5afac28bc97d2ceba8ca85ddbd14f382ca90214f615591595fc53cca9575f55d3142b2ab8b395d2bc514ab8c2a82282bb97963c2ba3148d1853043049d0b4b0a564a295a31a11eae9792f54f34d13 0x5223)
(k 9 19 0x4db126d96b0609e63acaf9961a63acaf9ea18f29c17d58c356c2aded3a1618f5f4ae86983356f6ac614aeac61a66acb195e85b2e31c564be97918d2ba2e6ac8b4b1e28a58cc7862b2abc8c799b5f4eb0b495d0d35e553336624db1593cc2fa186b786195d5cd450cd33a32ac6829c955f4193674beae60a75cc315692fac58ca98d5fd5d5642bc2bc538c32baa2af23125f45f4618cd6543357958c63420cd78af196b18625632f497097304514608e528d7d0bd34c1cabe99531a34ccd17f2fa1b333469af2aea9e85aae0f535612e0bd25cc117d58c29429ccd03b92e619ca1820cd654e517958ca318d19a4f40fa728cd5f47345f59d31a9a85297a2de53cbfaba57829caf186334d355d0b0d298d5e450ccaafa4d42fa6ccc5574304aea9e75aee17d196a78ac9c6b38634ac8beac691861866af233a3355d42ca7abe678624f31d60acabe7583ccaf9d627cc531c36c918c52be578578579d67186285ccac977314c2815eca8abb3a614ae8bd315791a52beba9d66785e8a799e16f53caf06758d5bd590af0b58c9aba67ab219a33d7955c574a98af9853d42bc728675731935fd5d1935d467585564c742d370c72ae0bf334eb0a79633acab9962ae1ca204539961ca15f5dcc29632d2578a530c5f856d632be12e7a8beaae2e655d4531c5045283d4a51795dd5b1635ac18eb1abe53c5a414ab187298629e58caf0a57557d0a298258d7955ccf42c19e2ea58caf98e16958d8702f4c30af33c644c75f4c385e96319a61d7955d0b38d2f 0x5223)))))
(br 153
(br 131
(br 105
(k 9 15 0xc31cea2ace19142cb5aae16b62c59c6690e55d470ac8be33a28c26cad1d43d45e8738bd505671492ae2f4cd5dc3ac7a860a8a2d22b2c693a2925643d545136568c298d15931a8997a2b2156a38f333451cdf828ac88a09912acf559c928438bb956668608c919a44adac791e409352b234e6396b2ee216a98669e612e29cb598612a29c1a24d4c33d4344bd1532622a65e9964386696b0cd17c8986556b3364387a8b5a2621cae843adaa388985e9ea3350b0b119a55cf31fc21658cbb9ea1ea5b44c4cb16b0f554cbd0cb5148715d1492ac2ad4744c3cc5745e96d54ceb0f504e9ea538224f52b45dd5717a618de28a15aac8a2b1e2da2da7aa8e15d186d38b69122d62ac7999aa48898c355c8f5bc26a3256f19d1915a4bc96d16f2d266b1e2d25e587066d5733e7a8b990e7385bc875ac1a708b19ab7a92b595904989b5ad5b16f1875ac5bc8918716b674b6b22a981bd911592da73aae6181aab78b69622de334bd21d473bc3ac6185b5572625149309d0912b430d5d5242b44c49d32c21c6199a16350431a98843843ada26c5bceb0b5b1a66b22a986c48719aa38634b693554cc32f4bf 0x5223)
(br 177
(k 7 10 0x21dab69c6ad771d663c638628645432cce70a9996a992e216639aa2a675afe39c6f16d17306f32d0b14910b292d38caad62daa986290b286bb986b785245085257b2f42f454996618a992617d5b430d8915916d54cbe98f2ae629ce695492b20e75b54116b514284b3aba5f454ccd42cbf05d85ec9730cd10bb1921a26184597d39ca918a149334618c79cea18a494131cff 0x5223)
(br 96
(k 8 12 0x15d39c4f8eb196b69132622ee66aae09f30cb68ceae61735b4186cc8e75f41fe63c8d146c6a862f21ce3bd8d1b3066aba2550b674c2a6e2dab4ab21675eca18acb0a0e75f450ceb19ab493518acc99b1ce2faab8cdb020cb55d730be9ce2fc334cb5a56d05ece73fc758cd0cd3bc55c738cb5b55d51c5746343bd5d3ac67432c5e4b798642d8d26a26a18677b0aac8c28738c7b3a335694c4354738bf96f30c39c5f99b3ac27c27c5fad266adaa985c45743bdcd604ce8d528413e618c70c318e7f8a396b0c342cef5cc18d4d4ceace26ab98bbaf6173284ef1675b4cb3165e4b496d5dc1d6c7aa631e6755b2e62ba186adb3e51c44c21c9f17e30d6739d45 0x5223)
(br 78
(k 7 14 0x7785a45a57d19d5043ad5d0be95aac9ce3a4c515d2fa11339c39ca99d633aac957314bf056925314c31eacfa265259511360444ca495d1f439c1fcf517ebb82f4f518a3bd590f52b24389b09f2de3bcc30a10b34d43bcac98a758614ce97e2d277a626582f43bd5d03fcef575491741deaea4a2b4cd050d592a6c685dc89b1a564caad25243bc658c7a621deac8dea8e19d3154118716b2b2cea92c2851c1bd0b2f68984a99d18a5ed59574d5 0x5223)
(k 9 17 0x5acb696928a7f97624c798428859764f87f9661a21496fd6d1d217a126b69aa11e1c45b4995f4354cd30c3b43b55319a292be9450f318627d6d14516b19a5f4b6a927f98e13e3bc2b4a116d49428492aae2aebe81fc9a9020ad0fe4098a2a41026287a9524f8628ad3bccb075aa615a618ff13e638b6877ab63266754916b57424450ab26a83fd5d31a15d564ef0a95f417d30d5950c67430c5bd9154c6757d0c350c54d675b4d115317a30a524c694509f3bc5acc79495b4d505589f3d437eb68a9a8a61811edf97d13e61aee2ee898b697d16d524ff3458719c56c6a85ad492e2668668d55b41713554519a63d67066afa63427d6d55c1dece9850ef63553039ce924a0eebe8deada628a49592ba5b4c90429922c41fc7798a0a96345257d17d5b4ad32c3d4a4846ab21531864fada1862855d355990739660e75743fcbf8ef56c1aa4face2fe1ce77aae618c097d2a65c4b689baba59c27d5731c5fc5b473aae51c3545485cd6d15b0a959d4531a5f4ad10b1d610c2d8c73349f0e72a62162a46693e27855d6d18f56c5145157f59c30c89aba378a389f216152738fe65b563c81967ab1e44c619ce0bb63cff56cb583fd5b5bc5b41ceb68688619969a86aa16a2ace50c5ec6257d0335c15bc3459f1131fe3358f0bf32d6b0ff1892de508e92f2ada9213e3ac18ab38bdad2738c7889ad2574d51672ba66a8e10b19f31e2fd45286b38c7ab60cb63c59c63d6d2fd5315b4dc1963ac9f1662ce62cbd97ea3b562ba2bab398f15b0cf9815bd6b16d1963558f524345430b697e17e2da75b1e26a5b56f54c3acae96d1131fe2fce7098ada6a8628ff3454766427c7587597e2a63fd5b03d4ff674b3866b1e2d6b9953514a18b58d116b3346a8f316b16b3346a98654d4961c8b 0x5223)))))
(br 127
(k 7 11 0x514564a128e564bd17b5245e9b630263b1260473863a92c491616b31d9d0428ae97adfafe29218ebf989284e90c79824b8ac9666d8609861712f451c564a7304eb2ee17734433aa296d304e750c2eeb4850d6d2d2af8e7aba56c2d2688c715b2c66d863ccd2e25085c4cd6045b4574b49b6169304c30ad956628c739d4f49424c604ac949284f3 0x5223)
(br 119
(k 9 12 0x5b4a79aa28a29e4e9962ae50ca505f56955c5a58725c30ca7b0a2ae196be94f2d2ab9811432aeb69861435b450d4f03156953c6bc4dab2ab99a2de50d453040872756f1532be609870b78c3ad2a18b4afea7a62066b3a605692be31430ce75a4c08b4afa61439c30ca15754f14f19b54c55c50c574cd0a11862954f305a118f0c130eaf83d5536cc698c130cc7aae18a30c73a9eb482954f6156d03d8b69b628ea7b3629e0cd9875b55751c51d5d27c69ca194b2fe60c30650a9e618c69792e218a16955cc15b455d5d54ceb49410ea38988b4abe4dca38af8b48c2a62a78988cb51d7f0db18e186b5ab66a898999142262698bc96d2e21626999930e2f84e8479a666ad26a853c6989d5a431eb4ab656aae0c8ad21d36cd575a5791991a6b6aa615d3ad47065b0aa7a4a0db5bc5c4c294516b1b6aeab617f2c4ab85893a284274ae97a758ac84e97a988648bd0c92ec61cc3294e915f0db55ca38ab852ab2c98b685e9995653150d1d 0x5223)
(k 9 18 0xc10aba3a798cd15744c71834ccb1e60304cd34d131c6aba8e0cb0bc92534c629350699350a12a46d982b6aaea39d618217f354aba1611336c9f1c63cc314eb069aae304312749570c11a632cf336c44d8302845b4f5494db1e675892aa6a7875abe1820b6a3aab95216d2f2314c11d22da55c54d7106593eaea4a758495571d211d2bab58bf13e899a61964942264f95f2daab9c61d679a8e638b3865a3a14523ab395d23c196bd89a91ea785245dd5d29e898af86d8d32e25e54f4758905b59359c33e4f8a919f304c78bf17d0c1234312609522ba69a9e2ba56537474f319d2da31ec68a796d196b48b1afa2d23043050b13163c34d770b3a9ec4ad235e5dc1a6c7b66216cbab2c68be97e2faaf8354beab25c45e4bead2d285a56313108f32cb39a62ce5f4c098d30463cb48b4982ccada0ad31438a355a518f6646954f5b45f4bf1692dac6b2a1520d35b49931214e6a842cbb9964f95f0b69965f8e90d7b021b35654f2be2fcb6982aea263123041963058f17e2c63054f5a42ba5dc32c60ad2a7a162ee4c4b4abe0c7942e7860b562d2b19995b40c1234b8823c4a8ad53d69095575d534d1d55c59c4c5631571592da1662ed675dc59d6347423ceb17d31a17d2da9886588f3ac32cac97d1a6bba3aaf81a62f6d58e56345dcbd97d695592e22e208f3057d514196c68274cb5f453ad22d23056d53d4302ad5b15b22c22c9d18130a5b4b492e2fa5c431d813054f14f2fc22cb695b0d329eb4abe0c15b5770c117d30a53d5f0af9826995715f0c151c704344c153c53d855b4634a196916d55c6995f5c40c151c8d15728e6985a97d28eafaba8e8658cc87f5b4a18ab9471692b6a79a63560951a22cd6934d5f26a7a8ae845ada0d355c34d4f047aae14ea7a6a50cc118f2da0e0aba5f5711815b4b4a9e2ae53cbf314eb494e7 0x5223))))
(br 162
(br 131
(br 105
(k 9 16 0x2f2264853042922d6589aa30410a6086a962538609521621166a8354bf59c991b468830cc10d525422c618a75b4304b69322da30ca90950bc982b69621ce5b423cb79866884396b1665e44c8b59791866085395935a524d50a490e2ccd16748d073054b1e17b66cc3a3e4d8b59221e624ca395e0af6fc3d4c78b69221265799d59c2f2ce932a082da675412d6488b78b19ce85a16498ab63c24d6b2a63165b5473d43cca9936458ab95308f5ac5ac24c892444c447a2615747c9b03b8cb3cc558cf8b5aae61c931cc564a384988142c7395e5380964095e322498ab34431a5c45495916f1bcf50b7ad6a48779ce0bc96b61cef0bf67cb3926177564b385492657986568bb9530ab0952926a8459822a432c4c962b5854d872862b25c45dca9b0e6a8bd8b1196b58b58b1264214b59521575acc105bd6b4c455caf10b61cad29c2e217eb39265dcac8ab8f5292b59869e815623e598bb10e4a8c300f495264af11f17629c6949517b2bc91354254d10e70d547c2548d19659cc157411267846ab20cf5c5470b89470ad20458af20ab17133cf519f30e5bd490b7a9258843996b59160cb22d5d028c9111a2bc569532acd10ab8559eab581e4f5292568af30ccd 0x5223)
(br 99
(k 8 14 0x1d6be830e28cba9635f4a93fc3d44d95730c186b39634bc3fc3d8b11aa2c697854986b585bcff17d55c5fd6b1572e667867ace1531532ce528ff1675f459ca9ad66885396333ca917f2c60cf66d5717f5ac3558726d6d0a0b0e0c368cb9ade4bcab85bc1eaa4b0e304ab986126c9861ae6b582ac49b0e3ac61dab0c35bc2acc3b26186294c154cef2e6564a98304a156cb599e5ec30d670a5186c3828c304c333cc3aae13618250ac632c55c65432cbf0a4aeacdad633655c608d78bf58cbaab22ba5ad730b9ad6c38b398731a11659d6d24cd542c1a2b68b6ad632a1e636261ace216ab866d75182b585ad930e930d875f41a24a85796d2d4c384a982ae8b98b395254c2a62696a13e3ac5b49b304304c33b535 0x5223)
(br 104
(k 8 13 0x2da1ea6784594930c30ccb0cf1462ce658c30bb8fa62cbe8fa599733269a95e146a18bb855852aee54c304cf28c5cc51986778be87f26a2a6778e70c133c0cf1ec4f946578578579de2ceb69962ee0fa4ec1f57719a2ee5695e16717d50cb68e25e4c130d571472ee4bc19628c25cc330427d7555c196b98668b98e71de3e9561ce2a51328613e15a7396631a0fa9a8a72ee6195ebd830c9716619e5182cc6592e2f66186194615a578cf2a42bc28c4b84995e5bcc317d1162f25799ea1ac611a4bc11a58c9908d27cff15608d3d4579862c633a33a54a825f42c67f8c699ec78569872ea18246aee163684235795ac5dcb5867af259c7f5b461c9783d5632ae59ccf15ea185f45dc4f8c3126ce8fa2ea668c113b23430cad3bc5b45d4b984fb0e10e61b3a15e4c8619da17b3048d4d4bb 0x5223)
(k 9 15 0x22c6085dada07395a5d839cbb6ac30c3b4bb30427c58aeabd8bd9412da5745b4ed1462f608b47c9b11f2a4858598a930c9758c0c1574e704d9da4f828c9f30c39d6355c5781632a49aa6211a2ba9a9665a8ba8b32c42f65996d3045744d8ae9de13d2d4a9284eb05bca39d6458528ad916574ef1795eced0eb22c2f2bd8b99573bcc316b2f26b56d17930cef13642c26d6d574136758538ab98677827d57196b6ae2608778b307a90b0ef55ca330c3bc26ca49fe294ef0ef50cc30ab9868597613e2f62cc8d05e4c130cef0f350c3cc9b3ad87055a861872f650d4926c858538a9a925acef2e2ba83fca394e5745643055d30caf032c578b33048d0eb26d633342c4aea6a5b459d4315d6745495e15d2bce91491ea5a8e2362428428cd2bace8a195d1672bad8842b3a578524a515e7491614650c779350a3292b68b6952ba82d62d5352daba85d57322c4d45995e2d6a182bce91526197608b10e5744a8ff1760a35ccc3284574af06193122c574af0ae95e549966082e6bb8b331e5a8524ed2ecb58c311f2e65c4c796b22c504ae8ba96a30c2fc142334b52042d49528c12a2846f186578be8c697d69c5bd6b31e5f4a114a5acc783792a2fcb50e96448b42c2e6ae83b5ad5d43045f952b6ac610b0ed2a5750b55ac58cc305496a3b42c4791862860952d50b58ca304a8a528c66827ca330cc104a8a929c27d7908594232c4a96a0cb1425498657aae678196b1824d6330c7792e12651c58cb30b35242ccb6aba2ba4f8c894325429ca38c3126778b895d14914e6fc575795645645657963c3bc4a879aba2cd475ecaf1871415b423430e49ada16a24d0b63c63d43026ccf22c6584d8bf2cd6b04daba30c12aaea1650d592ecd5 0x5223))))
(br 143
(br 121
(k 8 13 0x16612aae89f18728e59ce90ad92e26a3425a4c990e25caf0b69752fc354af5dc2bca75bc14eba8bf0768d12f2ba8b69352fc9716d1da2ba8e84b9361a26698213515226cbf61c2ee6483044692a6a85394f2ba59c5f4a3326678c99b62ba36c53cae9026695eab84c4b695a1772b2bb96929c2ceb4a8253cad2ba33caf09715d30e53cc109715d5657704c8b11a24b9222bc2c4cf474286bb8bb8ac95d18f54c204649595dd9d67c5a425d5d0bf56d8718f1535e5750e4aa629e54caeaee19e7395b0a9aee4b8ad8a761d930b99824c4ad83881d4ed325770648c11a22f8cf5e42bc53829cc90ed25d7715327c3b4cf64d5726c15d3049f0972ac1124f84488d304304ab344588af06d1752f26895a19e18f2b4970cf51c8b334d3 0x5223)
(k 9 16 0xada6a63856d352ec678ae82c6ca8ed4d465ca09525b57532c58c4d865952978538bc8a312e52ccf50c2cc26cd528617b09726cd515d09b0d126a2a57525ccb065ad297833c2cc2ad793445f455a9e4ba86b182344d87f0c150ccb0cb1aa5da962d215b16664c9b059936bf860a5ebd8a795d0344769963eaea9a864d755b4c71632b25b44d4e909d9662f250d932b450ccb14330453c575933542cea085245495abc8d10d55b432ced5d4d339c182244579a605f48b64d6333c15a0e563d7930eba9aa2de3e8b15f44c96715a504394cd0b396a2c59519e27c4caea29c5f55d64ccb05195a30e6a8518418d0946a782bcc12d45399e0b533cbb0a79822baad8cf0bb95a7a829ccf2bc669a62ee65415e28d4f33c34d5d14f27ccb55c294609690a3059d4f1752d57d58ccf0cd2fc28c0e525d4f58ccb4bc0ab25c578bb58c2d5570b8851afaab8e704b97158cb69692de658b78bb828d7d33d572bd4f30ea1a161694bc334578e50cd5d464ca59aa2ee69af20cd394654d50609466783049f19333cd355c55c518d51a65a5870c79833a45e52f16950c8b0b48d364cbd9870872862d2a985e5832a6baa961962ad6f1432ea28660ab20ad0c75d4d556c15e34d471534bc498518bb18267aae688a58b98b6996b495b504304588c915b28e2e6bb85cd7754c32c5f4e51932e6608d333d570bb1462962f251b060cd32660aa6bfaba778304b78af3bc2baa5859d9318eb7856ca5182c38bc89934ce91671462da42c9a98e1aa5d8a08a08a73bd4b06aab6305870cd15a304d35d428e669931360bcb4e66c85b0e28e578e5171193684c12941ca2f260b262bc334d333c0cd34d792da9885e5732fa04d9cabeb2634d5b55c1da33ab4873af22e2a7a962d2b7864d4f2d2c3833d930cf3055750cdb 0x5223))
(br 133
(k 9 16 0xf5032ce55dd6b15e34c34e4b82a4cb5f42e265cb38b8b224b8b3adac78af2d6b18508af0cb946718a716315e6bd7d05a9cad79715e42f272aee0b51c42f2729d208f5bc5e5af3057d30cc330d3d08d63429d1d14a529ca618955f45c4cd0e91aa1aa5389f5e4186658a31aa5ab2a0e92ec658b504798e6184799728c3265194e14e69ad616f19d73d9b1772e670dab0c314e60829d9b34c784579ab69415e658e90953057d5740a766ce50a1106b18196d8ac609b32ce50c33a46a92e14e04aac6be8cd25cc11913ae356bb8609775f46ad9b04bafa2c68e84b99ad795e14e69a9eab99e0a0996131504ad1820a78cf25d631a67482b412a2b59331d9f02b49f31d7b3cd670b885c4cb1824b8b897d15e3058f53d4315d0a734c34d4f04ab1e6a8be853d7d44c1b6a795e11e53d5d3042d44d86348e97d53caf0af326304304d329c3a46a8c1574cf0c71752c667865a9e2ba5e4d3182adaae7385d94f0a32ea057996a78a7b0ea1861c875ac5acc716b18e61ade18650c5ecc130e2ea17618e608af09f61cc36bc394304a730ec98294e50c32b4c397505694a5782ecbd98629cc10a7a8619a32c679c64b8394cf0cf354668c114a30ca35dc31c5181d2618d528c2b4c761cba830ca33055b55cef033cba83e8ad294c716f5dd6b2d20679ea32c6cd731135bc6198eb382e66747298e1422b4529c6b3b0e0c32bc17330caf32c4b820497171284578be828d7d2541864b9675c4f533c3d433c65b461eab38b897d5cc2b466af263ac61de2fa6383425e57d0e52d44c98e2bc394a764c19aca85385298609758c2d4bb6bc2d5935f420cb9ad6678728e30f30a538c3225cce530cc395e0e530c30ca33bc30430ce509764c335752c61ca58d7333d7755d2f 0x5223)
(br 137
(k 8 13 0x23aa3aea0e723abaace65838d4709f36c31c2bcd10ed30c659ceab838d570c119275a5e1d62a42e653c525933ccba96b31c2a46083f93e2c5471865ac3ad5331d570eb2c62ce58d7519f19f3046957f29e0cb3ad8f056936beaae7387996b3fd6d0a93065ac182798e90599e6b3854aea1a12765f4c134e63c6ccc78bf3ad5739c32c2f26097e157304e7176131354304e719657825ce731c29e64853ce718358ccb0e72fc2f2b185bd9555ca798e75a5e0a959c4c439c68ad253c2a5634bc7483b8971ce12e518978e92ec39c4bc9b31d7f19b14629228c59b0e2fc31ca75acff5ec5ac3a45d4b996f32c3d4b9ad60cb5acbf031cc127c6a84f9621b65389895eaba8e15a169167304adb3e2cec7aea2baa7830c5691e1af51c5393b31e14e5893e2bc31e29cc153d5739cd3 0x5223)
(k 9 13 0x619d660875a5e1d62eaab875ac6658db0eb2c64bc3045e4c32c6ab9ce1e631caf2bcb1aae3a41a2bcaea2fe6a8df8799b553cc139c2a4738b48ab8abac67598e0a958c608ca9d6658ab8c714e5bc5e569068952b39e6978738978f3344748688609632a4b586859d5d4cb0c72ea3cc9796b26cff5ec5d4326748cb39c5e42f27392e08f186739820c919abc9d614e19a6199eab85ecb49ce2e22f2bb87399eab96b53cd30eb1c629c1a6a78eb0c30af53c16a75af212e68aae6785ecaf0cf326bc8c101a2b1afa678b1982978bcaee1822f2678b1860ae25d4bb979345570af054ae215ebe99e35e36c36c58c975f4c153ce71670cb5dc196b388b33c52ca30cb1cebd85ecd10deade18233cd159caf0b399e19618273b4219639d7758c68cac873af2759fea186896b0852ea674698d78224528face8bb91e568c38c39b630c5784b9a6bcaae2de61c5a4af0a309719e6998755c0fa689712f2ba9aa1535d4ab8759572ee5a4b9b0e978295710758a530d530a55acac8b59571c164d4f0bb96264cbc8bb9aa1b15e4955746044a9792baad9d22ee2e21865dc67af2ab83ad5317130d872d619e3ac1a668aeeac85f5571772bd4f50cef 0x5223)))))
(br 171
(br 174
(br 142
(k 8 13 0x15e146678db0ef34c3045b4db44c31c6986991330444ccb15e1a6bc9ce326779b35fcaf8588c765c6855b05eb424956d0c11d256cd30c715e2a6928991a628d793ac62419e758548d339dbb0f30bd34c8f8e20db0db3046187488f34c5d9ce1d65793a0cf3acc952c36c798d09ce10b0e762477b42326624f333c0db6257956c33c36cef2f657ceb4dc36c32c2f2699d63ccbf0c10c136c1d2609a633213e608d332c1b66095b30c1d2699761765f9ce12e16d32c5e4d55a40953a5793ac34d5b3bd3b 0x5223)
(br 137
(k 8 14 0xdec4a4618213eb68c509f1626986087598a16d34a4f9a61d6af97e12331c6a95ea386d8624db0628de27cc716f3cd2308598ec98a99d69b83acc0996196bb834c971d656c990cb62425c6387598a35e2fe5b57732d750449a62bc2b6b6ad26a8698caab6748b689e8704a1316b68b6af2a38659b6382be85785a92a15e4c89d0af18e25c619423265dc65da113d6bc9f17e0952d46294eac98273862cbf979314d7a4651cac8c4ad619abe8d7b2aa485bd491471475dcb599ab683465da9219a69abe54c39c42cad98615e5f8cf94615e13eaf97635e65a7618a0de638cd03798e6a8b897f3124f8579ce1d6afa6e16d31c658d30d095e34d8b4f507 0x5223)
(br 117
(k 8 14 0xcb2da3045b54f31c1795b5751a62ea4d479b3a30233aaf8ac98a19ab6982678a78778675b1315771775e41ce62b161222a46c4bcaee5c4af091664c51a6305e50bf18e30c66c66c69a8e3664d4baaee6789a84a98a34cba9cec08408c113218a28ec0952147314a10c56941b3664c099e27c2a66794731c7396a1a551d791a10c5674c95b43145d45dd473bc51cc709f28e5f99a928a989e9771592faa48bb9810c94946057d4d43245bd3554cc304f9af09f5fd9b2de13ebb8b795e798af9ab061abe5d8d309f56ce70619762be1767797b5e42ed6d07797ead85d95e9d84b86593e29c64ca304e97e798314f32bc39cd351d07 0x5223)
(k 9 16 0x33db33cc738b68d9aee2da6096942c1e6c486bcbfb125dcbe9226843cd79069b26216cdb020f31aad796718aca8d986cd891aa304cf19534263ada9180a16850b5cc7987182fabba3e39cf325c4f49bb261aab484f97703e8cb3142854f16a29e6a8509828599e13e36c57c314f33543546d81aa5099628c6099e31c326304cf17933a63a6e8585a8bd38d230d31931ce5cd7710b66c42c9f08d10b1355cc9f33ca389a8cdaf627a4f94918b2f6a39e61356746486997a0e26886898233a524bd9aa91a0eac8c58c91420d30e239d25216325350cd885b125ad071ceb38929351232bce30919c6a4834a9a9672fa4dc56c5f4cf18277a1639c5c448d810e75dc6057d4954f09ba460b51aa13e508d342ccf0bd8d0a6e858e73042f4354a10a10712f44f4bc99d1c32848d3040c14f4a49aa4e82ed3559c14260b321322344e8b397a6997d41d5930c30427cef19e1debb8f30f30649e691834d1f19e35577091ab21aa30d6b16d57c664c384d9aa2bc3cd751792ea69aee83a9219b1aaa48c1146778e31e65ec69aee2ee41c6d8e31e634d7932a1de2f2839251e6c08698699e6c5847d070c128c718db0b111a7984f8a71a55dc578b134d6d51c48c79818ecea1613ed28674bb57d074dc3cc678db1de42d4f3340af176b481c6a7ad24b826c9704f92269ab61e6608c339c30c674b49122a608f26cd315e2fa2da68cce979684b49af30cc10cb1aa1aabb85d8db15e6092e56cef2461de342698db0af38cbf09f19f30c48c56c2f864864b3e48c9f04f9826acc391e6197628c61c354518cd274608bb2fc42c67c27c5ec6f1acc328e1e6c9861976326658a30d548caf41d3b 0x5223))))
(br 180
(br 158
(k 8 14 0x1d63cc1aa9d8c139c678e30d510b34c758304eb2d42d4e30eb36d870a930e3944bc8397a3953161cc6abe5dc9d9673545f441d8717a3627295a2fa1d69782f49896357c395816c441d3b2ce60812654a0e1aa57c36ce71de9d8e368cc318b18f0cb5f4f518b68cc39a218e0a361c609de30e718779a61de5f85d8c318e83834cf533d6b0608578d334430d995b4304304d34741a2578b51627a85f434d6b13b366c79ea0d34ed810c10c32bd7719b2be5f4182e0aee0a93d58f5b42bc6184e8af23c3259d0db61c61c2a59d34d1d3bc33c33267ada39c12a324f534d070c90a196d324d0aee15211e60b3613a12a5a8b19523057d3ad25 0x5223)
(br 167
(k 8 15 0x859c63ac28cef18e30212f2959719a0ef19e6698142c1de66b0e564c106d8e72b43042bdb115a3bcc4b6a728978e70da94632c36a6798239d0b312b1afa19b25e25e33c73b12548304e719e698cda3e31247d431de6792f0e532c6a89d066a8632c30d2f2bc36c57b0e27650c4bd9b28c2bc625976ac33d631a6858758d319b2eea186989d31e738be9773bd2563466c73833c738c730417e39d3b31263dab0ad366624c78c734c31d877042b6738c104b98258c6986795e1a673a8631cd10e2a8618e39c8f9822b442cd52f56d0d31b15e40f539c92b1a42c634ef7042161aa7a8c3afae092575431a778bc9a6382c4b8a1ab3546bcbc95e0a73d4d318258c92b4a0d57542f25795261cb184a8679525e4d32e2ca8d58ef5b51d 0x5223)
(br 161
(k 8 11 0x5e4bb8bb99e19a8f8618e2af2838335070cd33da31a339c58c674f542cef4ec7587798633a7a8e75e41867a85dcf53bd875f4262c3819abb866ab2ce9a22a6685795d46ccdc9a50baa46645a1664ee97d3723459d0c89a2e28d98d3704af9b32fa66d07083b82bb94723ec389d8e71072ee51ccd19ed1ada0568b53d45b4c339c2a65b42946696d5dc5b57d33ceb0548c32e2758af840aee2da9d9ce57833ccd15319d5dcf50eb5f43542bc67aee39c382ee9c518d6e5532fa19a304528619eacdada0af1a6af9b916d33ad0860afa12ecd8578bb5dd3b3bd25 0x5223)
(k 9 13 0x698c1346698ef30c41c77ad63125a98715f19d34c32cef47434cc699d654304b186659d5e4caada0cf5f47781ce5ab1ad18be9a231e38aaf97d2ee5d45dc61b3abc85f433aafa3a7386282558f1526997d1ce7582eebcb1a1a15dcc7b3a1eabe852b0277a4aa584951d2f20a918a928bc98624aba9d61c55e414e30d991ca61d9d34a5d4475954c52f0e0afe0ef5dd7903aca73bc6984098a1a2beaea07f334332d9af20e3654366ca95e304b5054d79334d105dcd1335a30db1de19a798eb1c6c3ada1ce3acaf9790a73bc5e4d32da8ea8e0af0bf38c7582bccb41c182b6865afa2dad19ce5a85f4ad2b21ca658db182056ab667579196304ef0cc9de2fa39ca9049b1a5e423d6b2f41b4778355872f454ada838bb9a132a1ca5e4b1afa1d642d872d69798610763431a83b0e1ea2fa15e8399abc80ef2b5b35f4c4b2a2f219632a7795e2c65f8322bc95e34ce71071ce3bda302bcc341d875b4d105fd6d0af57c11e6d9a6738e998664c31eb69a668c8f05d839caf38daf1a330d7f0cc93a33238caf199322d58c79a63059d0608af18f34d6d2fa6284993a30461b9e6aceb1762bc718549860cd27cc166415a2a458bd212ee98c134c664668f49c56342c4d31c15b5915e4ef073b1a69417eafb3a2bebe8634cd0c3176ce8bcafa7786186195e39c314eb1961a33bc58d5f0932fcbb5b5074953b 0x5223))))
(br 158
(k 9 15 0xcc864a0e1b11d285ac60e74ec3cc778e719ebb95eca82c4274c916aca9d61b142d1309793212a1de1d6648978e72d5991a531a1d664b429282d4eb050cb533c73ac6d889282d52530cd88b19ce33258ccf30e839ea0eb19d1e6cca5e2be42cc718d0d1064a4a75987664ef1772b63326085ed99654e70928a916acc8c12c66782d485ac61432d4eb0e90e750cc104a99e12a60b3a1e639c33ceb17e2be4fb16d8a3abe8698b197e0cf5ad310e30c98e32ce69ad62d66899504d4713046a8739a23d4c7a4ad09870468305433446ac34442982e0860860ad65eb4217720e4c830cd149591107525a50b518238c50867b260d341c41cd51dec38609a230ee6861e013b42d5950c319e2ee6085798719e304ef16756c15e679c62761eab3866d6730c15261b16838ad8bf3ad256656d05a862cc11d2da83058b262e2861861982ceb461d2ca8988cb1c635458ca168c20ed195a394284c130c33c44cc11d9654b51a218e3bc30469a0e1422d4cf5ad8d0cf0ce99220e5e98623a2d60b58e25e942394c330431c304e70509825accf2d42266096b34432468b2a0bba265f4c10c1764ce9dad2ab234220eb58b5ab620e76883b0e069b0e346509671ca6186656d2d4c115b1073b434d8718730438c698e74c4ad02d68389f1ce699321312bc41cf50e74747594e1872644c4ad05e93568cc12fa0d3275950d35ac729862f61825ecc93b59d0ef26241c18e838cf5ac2fa15e9d9de2ce698c3a162d67298615e18e8396a74834d1d2c634230c23d1330444d931a12fa304c39633ac34c6196b17d58d070d30cb1d4c986196b4d4728e34c419e7a8c3a62b3b6215e34c678cc8d356cbb8678274c3304ef13b0cb2ee39c5acd330d070cf0cf5dce312f0c32d44bcbb94713e608609ce16a28e5dcc133c2a451cbb97d3055b0c116d1a6478609d230c5b4a12fceb49581 0x5223)
(br 182
(br 186
(k 8 17 0x32219a684e69b55e476875b0e2f271866979344182508d12a61105eb4a0e72a42f4e319ac88839a22f25ac9291f685fd0ca97944c5e4af1953ac39ced06598b0a747d950cf18eb58af87748534d791a266848d7931616a989c619e3bc2a65dc739d6628e88cd5e413e758e762c334af23a92b32a38c48ef3346d8d31d639cb38e35e43bc838e768c182508758e72d4c38e32a433419aaf833d2363cd0af2cc8679da1cb24619e51ca99773bc33ce7665250bba4a38c42c42d07334d150c4c418e989e63bc7384c4c744c2d4c39d619e7682d6c399b13e9897707999e2c68fa46069a3eca8a189b336768d130e26247d6b2f28399a26219e919c6a4817a2d4a14c4b38738cf31e17333c778bf322a99770609da1f49f494494494654e32d4689872bd35 0x5223)
(br 204
(k 9 16 0x1b305db1ece8b59823223346a8b395f305791891aaca82fd9d10a2d44c84095a304ed083976224ed33441cd11ce1071b43268396ac48919b9071992bb867b124289886da3e1863269891f2f20c361cbeb3a8395a067af261c29c619de668778d116b31e33ca716ac99aaa49250bc8f31a22ce2bec39868382eec39862f26d9de16a33a918d533c3cc7787982ecef30c67a0ed186757916a7386786795e04094ec78529770a9674b88b88a963c6099e7583ad5319b2e6bb849b1e1827384997d33cef495430db19627c5d8bf17f2bcaf8bc8d517734466c75c5f98f5dc5f4c10a52ee18633669982d082957713663c26cc164d25060a4ad18928c11a6b59de0ef3ac5f8759961860fe24cbf28c2d4618930c31466895e07b3343ac9f07799a618619a22ee658c7b121826a8769ce5d832c75b1e3bd5b41d3b058b1a0c926441cc37b45ac6284c9863b5890b199e39cb50db14e276768a515e1da758c30e72d4c10c302a6a199d18a918beaee2ee54d8f3accf0c91826d8448698af2a4649c619262c30ccf18a838608628b56ec2d44f8c163c7a9ce92a6a15b0a10c71de66b0e6a8991871da344b58c38d196b344cd0b52d61d6c39421b33765086799abc88e96b5f4c10668b5654688d50cf1a6b589193161c2d661d3123e4cbda19a19633c69a0e20e578db0af38c34ce70d31773bd1d0a704f99277877982182738698538c794232cc12b6678538a131c2a6608d32fc39c7786099e2fc234af314eb49547 0x5223)
(br 192
(k 8 13 0xb5869875a0e39d3b0eb0ef61c24a758569c669a8e1ce2bc24a9d9a661ca78b5869b0e0c13ad2551ca90759821a6928d09b32bc48d875c41a55e4c10cf5ac27651d6b2f26989db0e182b894f2f45e415ab8a46a78e2ad619ace8c319d3b4d319315e3b45ab1231e36ac4ac62466746744fa0e13138d8961d490c7a4a24a5a848d4f1ce0e7494eb0c78853aced18d30c19e838f321630c7396a6081866099e24a738e30cda4a0e7494af3adcf08389d982b585e8c11864c9a30c10c123430cc54942f46ecc7982324ed34c0cf42cc10eb49473ac618218f64c59cc119b494d361d35 0x5223)
(k 9 17 0x1866545a8a90ef19e1a6d18699da312b18c8af25e836caf1a606595e718c11a61a6304eb18f58c1e46096342ccf0c11a1494b98a78d5a4acd82bed0a4a698bbb0e778b383b4918a530ccd05e99a59ccf41c2bc24aafb561d6685cf1ab19b2bd8f067a4a38cb39a62beb19cea18d59c11c173c34c5fb222eeaf828664ca52bc758d3262336609de1761866684d825cc3354738bf2f45483042fedc95e57cc33444c45799683a761a22165e8659621e4136988eb0858eb12331ca553c18e8598660873891b1247d630bd32a5788f8ef61c0d12f4d313b1d60d159cc33045789db0e838dd8f50eb0ce9d660833ceb294618589eab8857b7207590a608911863d45788d14208d304a568433d63495350ed0a1354c79633822f4be85391f3354f30433c2bce7494336778b188e9827390b64c57cc78bd17918f494cf0db3bceb10b1ce66caf8d1b1e21630c7999a8386992517d61c63c678c314a3ccc15dc1e65dcadb0e1793ac6a8bca0e1713ad251255dc5dd872bc334316838b89d69297734c0e75f466af20a71a266b46226b583cd7761c2e22e24f8a93ac578bb99a92982a38608e3147705310778e29cebc883b220ed305a10aca0e20e84579107684176738cb1a32d6779825e82bc699070af4947f1257245ad9d0c329e49420e39c6d17abc9820c335441cbf61dc14ec3ac1f531052a16428c9b3a15e34c30cb5b3a61d0716b066ae28385e59d4c43bc838f361cd5525a5 0x5223))))
(br 164
(k 8 13 0x58ce91dab88509ed60431461814ad2963734bd6241da1896656b1870c95ac76b02988ac98130c1da61cbd107274eb674604e31b65290b3a4294ad34a618c0ab23342b6d2a262b21d2a78ad02954f1da67430cad604e578430cce8e9312d58c08335813cc758c098941d871772f20c31f5952d60c556c83827ccd5dc18639d073d4ad1872f2564c0b3a33e61c61d13302c4b32be8294e92f214e9888986bcb58c7b4661d894c4a11a21a229c20e689a534ccb8778918eb20e0eb262bc9de53bba23e14e8385a99ea183aca7314cd0a10ef3345e4798db1ceeaa620af2b4e31772460c748c4fa0e6694e13a334eb08399a68b3a1073d4c085a89199a18a6bcf515b35e1cebba263ac6bccea0e24641c6751f31653b2a0c712328cf512f20e89ad6be8628508fa47d771a619ea187598a62ccd0cd58c3ad810335432f683ab22f619aa198918a528738978759ce6299706297e41c73b1234d133b575 0x5223)
(br 154
(k 8 15 0x1cd24a0c093a92b3a07d64424a48b9a1c62a639d8105eba2bbb3a768648c516a0c918a92839d251c6ce9cd1f44946281926d8e7123315256749d65467430e6c4b598973438d9d2f53108d1b56045e8c0afa2c631a58c6757d6042c6be8b19da274ceb2a6183bc718f32faa78a7b021c6bb94a17a31ac08604604ed5dd9d0cf1c61c65e8c0b3a5287058118158d7d1af09b8e72741a6274a918a76b3a1d2c686187790766c1f4e75f5953ac27434ac497a13a6ac63cd309d6944959916b24a332618d36059d02865799e34c24a29cb10e72a4cb10730c8d0839a231ca5065907624bd13ac69eab886957101d6d78af33d4f07103893e679d2394a530c4c8186da982688748c12d41a66188f869a0eb588f8c753cbd0264f57649d6344ec142608e530c4e8c685e9a63324e8e52eab5846b2ace86d8ce86398209f324eb0cb274664b38a113a6185e8c55d5073b559 0x5223)
(k 9 16 0x11d2a418e7597a34c7184f8ce9aa6247385ea3a38d7918928e1aa334a312f38c51d7f3346a8e319e25e17a67b1e39c675a118d6246248e8e750c3048e84bccd2f4e6a8ebc8eab2a1c6334e529c3ac678a18c48bca8e19ea1a3a738e517931239c32e50dcd284b397a18a3322f4eb3342a4a19c65a8778d30d31c6bd8628d323accad60738cf216a7b020c118b262d18b8a868e8d58e553c13a5c4a10d31a25c4578cf64c33c608a1ac66ac42ce52e2be88e99abc85e4c13b5a51a50c9b4abc96b2fa0d12d68eb32ce8d299929eca86d8e31ce3bc0cf5e438da357c3045e55f39c48c3047199e47c32e5ed4f39cd31dea590b13120e2628f85e8a72d61ca6194b3bc85aa606990b39cc10c30ef13e668778bd32c32c5d9a20d142c6195e8381fd070c33bc6997e9d815e919c6176838ce9793ac16f68cc329e107764e59935e4b59de19e1de33c0e6778af93e61a0e468bc8bc9230c13ad5f26c15e33c53c31d6b304950c7982b882f24798268868b560b519ec98c119d2ce5e463a4672a169b8bf90717116a6797b05eaee0ad6ac608d35c472a9e34641cd1073a0e33ced0ef1a63ac42c6aa4612333c69a3e1d65dce70e71772be63cd312333d075e54363439c68dcd36a08fb9abf9372e662c23a98b462e2ce94e07799aa19b50c5a6e50dcd344634635eb0bd38c35e68c2a6d9b1667cc79a12f5d50c110b20e6899a0ad634e5050d1d0e354cbd0991a2ea8e5675790609ce31c67862dcd1a6a383ad475e410739d5f4dc3ad433b40c748c2ed074dd6b5d559 0x5223)))))))
(br 146
(k 9 16 0x574578c098ea7815e6299e12f33d1d06399619e63caf53cf304f58127ca78a3afe5bc5f4ba94f1472d2c78ae8628d351c51d35604cf18118117330251c6d95eaea6e19e0af5dcc78314af605691692f663a5e7582fea3aba5f4c198f2de1d613a2d2669852ea1d6c0996123334a104e9966181f4c914717f48ccd1560ccb3eb4891aba6195ebb8bc9751bd15f65c30c324675232bc6f57d0d15d57715331d690618cf5a466b027a8b48bb8be8c3a46c08af5754f3bc59c31e6dad25f42ba62cb50be8c5aba5e5bd314eb0ae9892d25f54f30c2eaad819ede98a5ec65aba5a43566f55d063caf6f56953d77135062a8e15e2cd3514734c2cd5b0d35a4eb16926a3acc36041676f4ad1995f42bc6782b4d367cbe89e98d1a2ce8db31e6358b2faaf8bea9e0951a2beaeeb48678b50932fab4b0216a0812b5bd2fabc85dc811a2ba9ea05ab56afafa34d6917b2fad08be9776640b5182b4abec685a89515ac4831c6a84eabe305691a6c28ad86083057d2b4c2ad2c0856cb3b0a06ab0ab48c2b1230ac6abea08698d118557d7506cd5f26c51c305a1234c48a395f34d5d474e7 0x5223)
(br 151
(k 7 13 0x7fab653c262beb3a1fe1bd1feada821ce3bd5f2c6c2829e47589615711416343fc1969894f39c39c53c53ce70619ce53b0a152cea3a07f9a28f877af26742d41c6de8c12c630d4f1a25e4e75f5691692be738c19de61d311ea60439d630738c498e15267b4661d1d1e62be7180a968c57d994c4b53ad75 0x5223)
(br 143
(k 8 15 0x2be1ce4d9675046cd5d4742ced990e0c99b3504db2ba578cd30217b574142ae9ceac88eac631e30ac195b15f58c57c91afe366b397b3fc077ab2bcb1a282c287786da3a334b1aba19e57424657836caf2855919a19a18e2ad671791792f499063abe5eca716a61d311310d336d8b18f58d753546247391d33a6f4c6a825f42cea0aea989790c49b6ae9632b216a504ae83155d15f61c574be9deba860c9198e32d7b179051ac6ae941624ff06386399617926cdb16339d890e734d4f3a42bca785e48e96936c30436c65ad27f836d8d53ca70db61c3d4ac91d39d43 0x5223)
(br 121
(k 8 14 0x5ecaf2e62ba069b26a49465a54f0624a153c302ae95e5cd8719f29eb382d4c50fe53c9aafe312b782f2ae97d53c53ccd14f4c4355590b104fa6a34c57a9ec091d33c574a78d09525c4c4ace8e8574a79434757d11d29e5f57f0c528634d591790af23aa7b1e17d15ea7aee2ea18e32d7f1690c51692d5972bd4739c344574cb0a795d2ee59ccf1a20b54744e8ad32d890ae99e3126157b068af6ce91a2ce33a6257d14114e345750af1675d4c0865af62f2c4aba628b48b494e2d2b38675672de5dd7550c29c6056716733c22cd130e9a9fe0cf312ae87397f31232eba98a4d537 0x5223)
(k 9 17 0x5fcb54c4475850bd1a2ce8988cb95f23a7387595ea3850407f505852ba898d9a6273ace32e262af8758346afa3a73afe0d344c73ace5bcc70b4af6574574a0ace131142bb93617d5fc67585142246b385a85f4b568d3157c59cc08a116a2ceaea6a0cf19aae8b1959302334b39da504c53fc17f3ad770cd1d6a39de0d315d57c65cbdafe024ca3a8259c6895d5d55f4745d45fcb38db18511d5d5475045fd791755640b351d7f23aae95e18e36d4f39c2d22ba66aee09914eba86197961531175149574c68bb975675590c694ea79de6a8758a3a2659c47434d5d11d2f2b3ab2634ae97d0d318ebd93553ce70b9a8e2ba5dca79ce578a799e11d39d371593bc39c6146148b142302b39fe4d457ca783155d14961c56caeaf27f8bb9debe8c093163437a574e7060aba614ff18d13757571475891492e256457d412f25759d1771ce31c3fca39370ff31d7b0cf15e1222263f8b5176738718b331d5f1590c715b39d810c0aba2ba30ce76f4ce8738c096ac298a1873fd3507f28e53c30d873bd7f0c518557cbb83f8c718abf8674c2abe8e88e85e873a3aa097904757f39d5d51c3246d9790e718161cbc96a5043055d3fc3147fa6e04da8234d1d33c0c75e4993bd753a419d1d55e4ac9debb8674a72f267cac8c68d130e29c635790a70c334c344618bab0e57b3abb8ac8618eb5f4356d1898afeba832d415dce757c2bc5ec3fa82b382f24384c55939c39ca763463c739695f54f17118d5a424c1a32d55f29ebe82bd4f564e71d63bccf063ccd3ac5a429d772be5bcc315933c2f2c799d045b3a61ace2ee14f5c56717756459c15e68b3ab48b3aea65833ab899e33a538c68beaee0c13459d564634504cf59c59c505775d51d0af0cb5dc564c10c33ace73fd43 0x5223))))))))))
(br 117
(br 156
(br 151
(k 9 17 0x3025f422c7293f18218657aca186654a7ad219d56ca5aea19abc85fcc19932ee5d4bcab62b69f8ca85eaf22c25e5a355c1bab49612b63954f1611795955b2ae53c6f4c0afa2ea5e5412f43025dcbeb461812d5954f4254728c1a9e6e85f5af3165e4ed58c326a78d196909ba2668c618e35e55717713f654c29692ca30d5b65cb70578d9ac64fcbd0bcb7a37ac78b71ba16e66aca15e2b69fb3a2823b42822c27697a09756ca599ad99975d455ca78b18bd2ae52da55f4c51650af316315572b61ca0b7306beac61d2578be98aa78a795b2c6a085b98d0f30bd2ae4dcb70c19165f99abc8be98b0cab3a6155b2f232ab48bc8bc99d56c56cc359415ec597952c58cb497953d1118f1911d2314ce8315753b42ca4dccd5e55b0d1aca5e45e569515075ec36a1c57358133aba8fb31a5942d466575322635a329e31a304634cf0bf2ea2ea638b71cd5946659d335790c5aca634cf96f0c5b32b18635415a43b58117b31abc8d18a9b3a17f60ccea82163335795d5070c18bc9bf58c7294f7942aeb193b30616355ced29e30ccd038daf18a768c1a9e3ed81346beabe19a394608baa820bdab6584ab98657c8b0609864c94f1f60c12f422ccd5e4ef 0x5223)
(br 131
(br 105
(k 8 14 0xbdb365f8578b719a1612bc6dd530bd15d17a57a66dfaee2b60cd2f261aae173654c097715764d533bc3344d4bd15d1c12eeac85e97716a335111531ba2a65e86e8bd2f2cda6a618a28c59954442ba4695315d375350a1a22bb84cab2798615531ba18255cb9aba08f30ccd1593365e819acd94eb286e8bd504db5bc5e42bd9d1451ce24cb11bb1ea514548e9182798ac9632b65b82dc549e62de2a656d2536c5899a999932de1ad605b12c62825bcbc9b62bc2b2a992639c56cb72f46144997705f9b6a08b195b2dcdd63c0cab3653aca504594ac9e61a73cc9316e14e5bcad89363c18a5759530258ce74fc664bd8738c31d430c4386d8c329c14e6dade11649b161723d4bb96e2ee2ba5b8c333462cba830ccd5e430d3d2bab18618d194eac89a82d5bf19a2dd796055f 0x5223)
(br 102
(k 9 16 0x2ee58c4dd5323cbf89f8589653cc4fcb32f279b361e6df82cd3f19b55c9f13f60c2b2584b295b27c5fb1e18f16679aee17f27c2ee5488b2fc6298608a2b65480f2a293f2b2469662b69b85945e5451af5748d58cff18f14558cae84b97f56c5cd3f26e0febb96ebd8d99750c130c332c59611cd18a54d753b42a45646b5752a676b3a2e60a96ac6ac9b14e5bd531735d4b1af23661fe618538db19956cce97b18f33a36d575e5650c31bf5ccc19790c358d7d17516630c6ac5d57754c4fcce83758b22cbaae63421522857958d5d57c142b986d9462dea985196e27c2dc8b13b0a336c36d530db5e45b95f29c64cb98b98a736c4ecaf96e1b6a9aba2e656c22450841af223cc104484f8f24689115b2a45889b96f2be5e45f8aeab650b3216e459862b654c55c9f17d30d333bc2ee2ae186b1b222c22d43b575266d78538c35948309f2de2f2b285d5911455e4b2b1e4b858d8f2c22deb282edaf5dc63c4ccd7aeeabafa1864cc67c5958f27c3f93f5cc5f4634d898f5842c6beb226645f5ad0a517d3b59d0c35942a676aea2c637e6b5ab1776645bc1fec5b56356cf84d99f3058d0d699d6ad651635d57957d43 0x5223)
(br 110
(k 8 15 0xa18695651f4594f513513554c58d5f6042de9aa8a1160ff58d7b17d4d422d432be17d2865ed6f17b18abf8ac88b57c5dc67d572be4f8f213527c5b85157b284af8b7a8660b4628614ac69852bea082f55928615f5642b25bb162c2a1b1a5dcb997b2de182ccab26453505bb32a285b8564bd50cafafa15f26c1e4b70fa17a305356042fa50d572b62faaf8a1ac65485fc665592c657d7d2c2629da0af5ccb18c798556c19d1e4b78c098518f5ccc1565351631595dc5cd355f42eeac95b2a64d42fe61836ab2be98a05149f66410acc8c1674c69695dcb182b2c7aee16e31e73ac65a57d50d330b1ab22c62c6ac8608594ce8e9305592dc3eb4a163564182d29632dca1058d772fa2dd4517b1f4a90304ce973565a531422c584af1772a433a5497d5bc2dec597b19933abb97d30535061b165cc62d6357d5d 0x5223)
(br 109
(k 8 13 0x5f458cb90a28bf96f2be9e98627a92982286564c508519b16e19b55d3515915325461abe6089d85c8e707393248b4a19b244695591b41b5c11574d42449d8ceab2af98aae8a0877a6e125282ba85045e55b58da51debf85faae26a50cb1ade2b21a535a3223f9424ec1fcb72fab1abe2ba50c284a331ca116626d5d5642dc59869069285250c324430ca50ef14abc9822c60fe1bc5642cd832dd5d1de163166a086754160d5f14129c172d2a4a50d3f2f44fc5fc5fd8331eb18bf93f5cc5e55b0b1afa5d4ad9610e72c65ccab93b574c50ab95323c58c1bcc55fdb318d16f2e6ac83c8c15e4565750aea7a16ebaac6175564b1afaaf8b98d5af20afaf25cc7917ab782f56f5d4305574d45ccb093f2de5f41e4af97d5d45d42ed7d18f5bd6350ced 0x5223)
(k 9 13 0x6d5e4b9aae5842e55f2b2615852449a8de902102ac859982468a96745ccbdab65ecaf9022f25cc5e55f4d456d6305fd632446095f2dc2a460afa27e5ccce97f5655d15d09157c182ae8af93f244b317b2ee5cc22d5f4d42cc2ccae922368ba95b2be32aae96315d584be9022be2be5dc755632b6ba8adb2a2fe5cca1afa33a5ccbf85caf2ae95276854cbf2be2faba8029922bf9763f8be86955b244bf58c2ea574c2ac650d3f17d17955cae812440b4263c4cc61ab22e69a8b7244af0c7aca4d42f2b1aea564694b29356045655d15b2b2575850a19576f4bf8bfab2be8da5e85a8618a296abe8ab85aa7a3e84f8af15f59427ec195f2dc27d575744cc2b67f95924c24d8313e13ea984f8b52dc12aac95f2c66197a638af8c091630257d630b194a5a83bd596142a677aba2ba5491a2ba9e8bd85748d27c5188310e77ab2294bd0b9b5e6755f30415d4d44d58f2fe17f5757b0c157c8d0468b9a6a5a8b795f135584c10c15fced1750b758c1fd5f159304bd2cc2f65bcb995f17b2beb18b196a33a2fead8ceabeba97a2ea768fa30257cac8ac8adb7a3b48d1522d22a6ba97a152be84097d1734d4afaba15b5742eabf85c98157ced2d426a2eaaf843aba768c289aaba15d2cd59234c1314cb 0x5223)))))
(br 155
(br 119
(k 8 14 0x67c146b79732eeac9530a10af3140c715ee098ab98b7862aee57cbdb3aae86055f16f564a99f6175604caaf22e61772141b4a10fb15723c564a1234cf03489f863982ce8d66054f20c6d848aea19e19ec7ab26093f284578604cf1f4bd17318e2bc54c1424a88d0ba9425e99e2bc5b9821792e65e9b67482f4be95d0a114630254aea2ba2dc51982678ba8beae6654db31459430d6f1770abb2ab295d30213617abaab2ce8ab8549261265198a0932a45e8c116ebc8182c78baab229e4999e3fc5ccdb0c130ca133525 0x5223)
(br 175
(k 8 13 0xdb1ba578bd0c330224cc70db1865985288d2fc11a5883d942294cf17715360419abaaf20cd5cd5d17f5f4c1067aba16239d7d2b2605572f25cd5d15d5fcc899d177142ba97d0bf18e575571730a15d45dd7d19d30d592645642bcbeb1e36654c49b022c6ab8ac9a317f33e618baaa61a35f4315770b95e4baac6604e723c604356c58b30d5966bb9815cc31cb99262ae35655d5968c2faa7a663026196e2ca2b21596359d1a35945958130c17268cc35f4634ed0ed5d463cc69750dd2fa5d5810b9302b28ac96e7d82fcb2b161c162d73033c9162c668579b15dc2f4bb8c35659d57431c605575e523 0x5223)
(br 189
(k 7 10 0x3d458d3f2ca366c796e18657aee2aea7afa27e64d771932dc27e6283d97e17e61b4e2ba35655d7f6cc172b085f8b756c44d5763ce70e70a938c6e8618ad8c5aca4985b97711a5e846942669fe18f55c67415ed99790cd6755759418aca97757523 0x5223)
(br 98
(k 9 15 0x3e57d0f936ca08be8bcac62b2b98b0afe73b4e0cf5cc1bf33d732fe2feab8c0a9ebe8c0ab6cd8604b18f513f2f464cb995e6783f9612ba1251fd5915d674564c119b3b4ad9cebb8332b98b99ce56d590798db092aee6fccf5654b15953cab8beac2c78c797f59455c79831eac8feac9652465dd3f29e5b9531772a618e9191e29e618654aca4654ca715e0b9b2a5e5572c656cba866853a9e578c117566d251f619a434b51da18558cc356466c336acae62ee578beaaeae8c782459d19a3055912355c67460aba1e6adaca30a33a769650ed5755333c10629cbf87999e2bc5f4ac91e3481e42dd7518f2ee57ab258c7f0af0ac9332babb8bfaae56dbd67429ebe8dd0b30d237a48aba11a5c9822ae54cae8abafa2ba5f4664b5182ac8bb83fa9658cadaea769cecb83325cd592dca585bab60b30b3304b19ce0aeab2608358358feb196ebf8ab8bf96331cc78296c7aca2fea997710d564b085657d58c55c1fd63574e723c0a733eab95d0abb1e5dcbe95d0c30931ad7f0812e48f06f1266080c6358935fcb739c9195e0ed356b995d3263265ccaf2fe32a604be8bfaee2ee5fd971955cc575851652dd630595cf23cb1825d635fc25d9354c5ccb09632ca3cc584b296323d4b0609e62c65bab6161654bf8a9af224672c5e58f5f45e46acc7afeb28564c15755733db3 0x5223)
(k 8 15 0x1730cf5645845f55d53c5f4c7aae31ead8ac9651ce3fd630ae8b9993564ad93f17958ccf0b1a666e899986bb8594c11ce2bc38cc31530af39cc707b0f33fc53ca309323ccd06355729ebc8bc8bcb1a615530ceb4254c7699557453c66ca7ade5757d1570bd08b3352533a0cd172605252ba6089f8c13cd651652baba85750d2eaad99e1813162fe63d7914f5f5572ea5ccbb96319d13f5cc5dd952ae2ee738bf8bba7eb2aba0cf5dcb2ab618616330d2331e1ca19a608d58bab266793f0cf1c6578c35dc2d45797533c6384799a9283cccf1feae8b31233ec2bcc32b6b285e84349337e638c339d592dd97 0x5223)))))
(br 159
(br 115
(k 8 16 0x1ca0a12ecdd04c9ba5f86397a1666082c45ea1a2ccd30c196531c1e6869a65483067a84c9ba14e69af658c306638d32ccb718515905aab2c28bb9593b46059d2ca1592d25d50d1dacaaf617766d5d31453c69cc198e2e6ab8b98b9b42b0975434c29222b65a9321852658315d304c50c52225482c2c7886b062b62c2c79022c253c932b2674c518229e6e9e61592ba56d8308d1e4c508d1fcc183b8c756c608dd3cc1bac1863cc1a1a629260c7494b0869cc718a5859513b574ac9772cc2846eac65b82ae42a1a2ae6284d84d8af10d24cc51827982e50d2dc2b65b96669b4a2ea2b6645831bb5dc29cd33022b65985b9775cc644644c0ae6b1abe31a5fcb08b48c565463c6357b14f5dd590ceab2654a7b060cf3ec53862a4a65565092b962c2ca8ed19d16eac9635d543 0x5223)
(br 99
(k 7 12 0x3cc55d230d316f48c2f6629e63025ed5706088f34cab99727d9b0bd96e15b654162ad96e53c2dd5d65c2c4c560c1575ecc1ab219b5657517558c2ae2e64f9dac08c19735755f2c260b2e5ecafb020f35ed852fe5cc5ed5b19518a2ba5bb061825fc575830ff68cb98cb983614adac6b285ccbd9832b6ca8f529e58d41 0x5223)
(br 91
(k 9 14 0xae96148c575595fc34ca1b1e31eb98b998f56c2b6d28ff27648d630b9b4a19550c60aca182b18a09652e6adb0615960cb998157c53c38d612e60dfb4ab9ac648c2e6b183b5cb68d5f05cd813b4b19a629e2b25852328214e53da51635cc3027694157c790c58dd6949186e97e18b18c594b13026986eabe1222d4ae98ad8aee2ee5d424c5ed8f1c6bd8d1afe5dc56cd34ed61060d11276d2aba2f62fe5ecadb5e34cd2aca19e3146d87197e50c5d4d358c5d458c9daee6055f17510e57c60cafaba2b27a8bdac691b4e32a634af9811731a357c9f15f2c433cca8bb1250d3654c68698c50ed33c7131e3c83b59531ad88caac6bb8e087258b2b25fccab4a2e65dd5f57434abb86559d3d4604bfac663cadacaab82be5748527c564ae9822ca57c2babbae66787c9692ca2ee5957335e57cc518331e2ca9d97717762c3b55f0ed2cccd0ceb2a2ae5a4b1a4a918564c095f3166549d93e13ebb85a58f276594578c7b16302af847aee46831ec0a4a53c539f229e276ae9620b1574b334d97 0x5223)
(k 9 15 0x2762ba2ca669fe15918256cb515b16330256d65494564ed1595743b4f19232e61daa1abe67863c1ed632fc575230d33cce32823ccb986096a50c2c6c799b2e62c652a4a678d886999e0811f46997350c9f0c119b33c66cb33fc50c7f867ac21a65ecbf3b40aeabeb18ae8b095d2b2629e61632ca92a863b4cf047a823b4d3058cd323c574f32fc87057cbf3742fccd15f31430ab182d29296552d4316357c24aa18f35cccf19d770b98438db19ebf9de63c336b793b18b29ec797334c2ca91a860f623ca1abe2be315830a127638c21c48d43114778baabe2ccff3346284794334c18b52d43336146b999ebb8584b2a8634c2b27f850cff5857b1a31c62eea1abe1a61622ba5e95948c34cbf96f2864385e9fe2c253c9319b2ca6d95f3bc57c63c23d5f1115dcd315f38c5dd4319b594cf69c17363c5cc23d9b5dc564b2a46678ac9812ca5d4aeabe1431466e848d4329e57cae99a2ca5dc48ca1abe66ccf3fd9729c1c69d8c7a4636c7983d8db246b18334931b657cef0d3b025fc9182c2c09a6cd9731a519b34cb9869a86bb8538c59735755f065d235fc67492b1e5dd6533d57 0x5223))))
(br 119
(k 9 16 0x1595f44ecb299b1591222763eb3aab8cd9531574ed5d057afaa78548ae99e2dd7731428669825d9714e31d6f18f18f13b5ec675811432144ed7934d570ff2a6ba85f81f4cf09b32c435dcbd0b9b36678b9aa631e4f87a9862e66d824d3b18f54c63cdb5e5571591752045e8519fe14363ca995933c564c35bc5645a58f53c30c1fc5e8a199733d755dc2caab97729e2eeb996e6685743156953c13eab89116e9d8cd8ff196bb85f54f17a26a342ce89a97a5f433cb755c9eb0230a2fe468c285f5575fcb9aba1b62dea9a7a0da32e468cb5dc13e28455c9b1c41b62664faaec78a716e2a66382e650c8333d772ea5eab21b627c36c452f229e7f82d96e2ee2eeb790e2ee17a6789f1fe36c5ccb763ccd3045e41f45086d9755e4a78a19862ba50cbc9a65e85084ecaf94214232d775742ee5fd5d23c63d4f0bb986a18679f60bd6042344a972bc98219e17f2a6ae91e17a2b63e9951772fe17a17a5cd771f4afabace8be94f32aa18c08bd0fa65579395110cd0dbba2a19752f25a4b095d0ae94e1862badbab231cc099f57c2b253a9618152c3343ed5f2e6acb2e32e6accfaa612e54c52ca763c5642f460953494315951535e44ec5889dac217aa99591530c517aacb2e4b8575590d34ec588b90db2f417a3d85d59728c32ac791e668669812b230267979304a708f2ca32632c3d97a2b24c8c096217a21cc31535e4c75bc33431a304bd18abc8234264ba97a2a42f4c532c1e42a4228bd304cd49438c2e4628f26641c4c1043982668588a18bc9465e93d0a3334d3143296564a99ca618bf9852f219633430ce519d34cba88a1ca2f2b799f6c55d5dd23 0x5223)
(br 127
(br 175
(k 9 15 0x15d17a304678cd15d2f2604659620cf2f4658c094219666aeebe9792ea122d68c698b50432d770cb30c6cc38d7718660d810bd0c12b6c0a660c36b4588cea821862cd775ecb70588c33045b8be95928450ccb9592bc31eac9962fa16638d7b2de9d83056960417d304af0cd2ea5e8c0996bb94e17a0d397f66d3305ba6661830c9996ec18bf99758d8114132cc703f89b36c588b517e0fe30c588ac96a3745f8bd1633065fcc72640b55ecc318131cb70264b55642eaac97a3565d4b9302659ce1ba33438ca199e32c58c38cb194316619a4882d4cd5ecb12dc2d25d4c0bc6594a70d1a9e4f4b298e1796dc6597513d29e5e4bf98e17f4cc539752f2d3b3617e32c58c658b52dc166538b7304286a799e3762ccb199a14e33c14229ccd2d45c87297a19e60af2bb85742b26eafa4c8639422c417d564dd159574bc9820a131cb517273a2217a284668cb16318b574744ae959302388d595d5e4b71792ba16e244669816b42446698b302b290e18d0bd2ba2559d3045dc9d959664ba8768fb6045958f2f2538b298131d23 0x5223)
(br 183
(k 8 12 0x2cc6e82f4dd29c2cc5399a32c19a799bb18f16665aee0dd19631c710cd5e456cb30d0a762eea7865ab6515972a415e33c59aca066966bb8db057aee678bb96117758ccb1dc1ca4445e9861652cc30d6333430cdb1a71a75945e5770b2b2ec799e4b8304baac23765857717953c32eb4865d8b32a918608dd0c133472aeeb294ea19bf2463b41d4c132c322ac9612ba6e8a599e296be8444444e530c2c46197733c6d92e06b5632ba658cf65c32c6db36438be94512358466c658cea46ac8c2a96538798b197a19b1dc5c9962ba58d1131d35 0x5223)
(k 9 16 0x58d5d2762d248cd29452822b29d9330b192e28230cb298f2c6d293356cb715b1960e72b6ddab22eab298f09291a374152d398622263c5e5652ba2f4658dd2dc1f65b98e37e1425d89339d631452c22c62dcc7ab29daf60e8b1a6941cadbb8663c2f2ce9a512363d7b1255d5650fb32e1333565e49db4e65c3345eaca4b8e758c74465c5bac637ec787286097a704ceaca19637429cc317d24a609ceaca8619619e33e658b356c999450c8872b4aac96919134a39c39daf0c12fc91ac61af58c5d49984b8e71e4b1b4aad96e33a37668c504a2b2265cc2ac609f1362cccb0c330658da706696632c5f9e612e6bc694d7b2e17eb196eadaf606156316e63cce97a39c614cb56405ca226057935eb1a9619619532c32d2567432d8f0cb2dc30ce7060af2196ae8b74455b4d4694728c111119e63d7f3460b54445eb5e34665afa2d273ac60c119e335635e412e19ed78e763ca5aea19d334334578bd0cd395b7065b6eba8db866a4a6082f4664cd5e54b0c30cd18212e5ea4ab1aca1962ea768694dbb4639ca597b1a358cc30b91753043045e99e33a66a4a18d374668664dd1cacea66ac87286699f5d4bd8c10e758d6150d7718130663cad85fcc1b4a14133c66af263c4ecc198f09d8bd585a716965c970975dc2f45f8c31b673b561772f29a84b8bc98f5fd7b1971835ec2ba565110c339c9d831d5d60da518363cb717d2c263cbca86728c197b2860cb29c5f535065ad2a1aee16966d97099b1e16cbc8b495d3ecb719b2f20f35ed7d17b60cc70bc986186bd8bd9262f29994339cc107da222f463c60d9714131e60c2c461afad392e2fa172285110b760c6598e19760cc78304b75f4e758d4f 0x5223)))
(br 115
(br 171
(br 188
(k 7 12 0x2c6af9362ba17265d7d18157cb71631825498e18e5f8608868ed17a5b87aabe6d829c508bd50c2f45c9361da2a6af9526783d4204b96342e460aba3b426c214b916a8684c8ad96e24a4d97a698548cc9da2f45f42d23cb2a5b96924a366be80f5952a5bd17d32ad284c8cab025aa1a37a1b32bcb95740d234ac0a4a368c08b9304c5 0x5223)
(k 9 18 0x3747698d060a86be99d1692ca1334944c8c15f4c50b72fa31a136be85fb2ad5858b322fa6549295e1991e42d49295e62829d771a5604d343426acf86055b0c5584635436bc67c9a8a1b5ebe856d8165c1b35f4b295d3157f0bb9b36bd7b17d2ee6055f1591612ee39ec0b1a5a44956528a169435951cd1cd32aa192517f6d450d611b52c262afa32a32a565256758f0c0a1a5f4244ac9813b45081b57d5f4b48c7b02868be9da0af1a6488ac96aae98a1992ec578c5374374629522ba302868ed2e41320de428db2bc06f2e4c090a5645649934cbd0ac96a0b5434a71522f443450d7d2e4e50a90d623c1ac47a4a18f495430ed2ba62982d288a33668c6458f2b61a6195434c526ab0862961674434ce8c565caf8cb8ca99763c6cc89b4a50c5755f5fc26a15e69a1a1a34355f14f2fe33a99a8615d26a654e0a9e57c6789995e1325f98a1963045fc68d3331463c9293b1b32dca71530c1494cf23d770c9847b664d45bac2644047a1a4998abf95f10d2be63d970cbb1e31e6ad7f1976ed430ed0c14959d5f45b0a1afe27a27a7289e98216ead8c513d6758103b5af2866746acc55f59510d34a50c6299d0e55f40cb434b5053dab434c56556128a0cb14e698dd10d1a6628ce8494bd31453c5f4dea4a14e5ea1a0da508998c3374af04f88d4d413e33ca114e5e982ac85f4e505b8d3494bd0494af564b50ceb025f412292b7a6282d42d4a78a914e15ec798a86b2a24a60ad23885a8a92862846542d52518629c2d4a94f4ce8549da3322a44c9ba33a634ac8ceaca5e8c53d42ca6e8bd1431429e8678dd196266509435f416a5fd3d0e51433b57d23c5f4c517d0cf15e32a5f48f6ccad8d3a9e3022b2ca8acb2258418a5489b0b098a498bb5f42644d97d2fced43563 0x5223))
(k 9 17 0x394ae82bc6985798ac7ad236a64463d8558c2bc69463caf31432e62ac62c6a1afe32632a574c2b561693145e95d34d7702bd592ba2c4dd0be95d394b90bd8d3434bd0b1a862c6ae9420aca1a6f58519534a26aae8bd24458c286b495d2c6deafa2b22b2be8da628d28dd3145eac21955657b1612f6c68de8a19cabe979062863d0d495a5072b4abe869b1ab482bc2bd7b152d29351a61a6bcabaef8d23020629bab497761434ab4b1a0bd5657d2c21833262847d8638db315a557418a9a8478c56145f55d58c6045e84697d2e579304302644bb892892af6d298d564286695632eebe8608c09a658d610b1a6a5f4c6af2152304698beac6ae9da26a374b48e0860af2aea8a0aeb5e5a5971350b4b2ec295d31463cc88c510d61434cf518f58d7b17b0c72dc31cae96319167da75e45a43158106e98ac28c18c1b5eae84c985302126798bf96e868284b710d3142dcbd182bcb4aad8394638bf0bf2d45eab23142fa5e86857d3149104285382f9325a84c97a2855932c5d43b5592fa30ca08408ed574574578ac9912f2155750ba9361fcae9ca4c8ba95d2f2429720931365cb020fa2fa0ea2c65657d2e4ce9ca0b13958105d422438afa4ed592d458d8103aaea2b2be93b091604b93b4604605752ba3426057d19d1ab5f4b09693024886acccafa1833b450aea33aaeab26291e37e5dcd18e3b0616ad9849ab64ec2b6a79771e730663d595ec37e5e57b2b6c082ccbcaee53c574bc8aea765c9811431a630c3143892615d214b3565ab2dc60460434c9e9ea5f4b50cb1a68689f07131c5f4b35641b4409ea31a36aba95d2441f411ebe8cf6045d4f52a4ed0604c72cc564b717e6e87296206658d5644357d2ba6e8b52844f4b28bcafa322564c09792cab18684e69da644bcaea574b917517f2b6c095d0a167c2e4c0ac62baa78ba850b1a4f42ccb70d19ca5757d5643b4234b95e4c14455f 0x5223))
(br 167
(k 9 15 0xd586bdab2a69a9930635594d54b0b4a96a18a1abe1ea6985bcbfab21a62d2b18b4afec78cd98f5e466d7d1930cb18a2bd9719311139457a6a29629664ce550c3d45e9a6bb83145849317d58d810d331e31e2fac0ac65e8629ea2ee65ca1963445a725c584ae87a9791a534ec096f34c32c578d35dccdade6294b5dcae9592a61263d4d30db98b0c570d6963d970c9b4e2c2c79772a62eea5a6a14b326bb8b0b1ea18c5953286af94e1970d364cf32fac99a531670cac8dbad234aadb1e31634ac98d35dc10d695691773143d462af232e1ec49b1616224c38c69aee564af1b6d5824c585410db3e4334b163d6318b06058d15ed59c631aa196357cb70b78604d366d5919734a18acdafa2c206d5632c4a1bc666d7d1bd31a5f5690a1962bcb1e1ca35630d350c8a6ac9852d9331416ed293534c35ee58be9a52f2608ca9a52f2728d350d7755c2d27999b2a62fa6944d4565a566c72cbd84797f66d5f0afba26958315f1da15f66c6b5834d5790c30d0b5aafac618258d53604336578d30b7306b195f3d43045742a6b195d5e53513519e4d857430d6360cb71631e6bd8ae85e8b1ababc8d189f5f55f44434a33cbd8679a62fa79b362c434cc355cc7 0x5223)
(br 146
(k 8 15 0xc162cbe99518b63c5785e5232dc1529198f58c3662eeb1851b1e5bb4a11615322d795e4b998119b5f4bb9822a65cc91afe0379266088311648d8f1771735fcc795e15363c32aa9af232a918574be9593059b65c48c655531af1af5f46bd7f2e6d9ac617f1af20c518635dc5ccc30ac982cd8b09b31612eeb1b1ed298a0c32a6584c69955cc35eb099131abb85dd731af62d5d18f2c25dcb1b022c635e644b999d2c6bbafa9a8be88b18f116b28ca818daf5dc366bbaca332be8b797763caf0b98975dc2a4234af654634674cd2faccaf21652fac78c7ab235e32d7730434a35ebeaee6542febbaf25941915dd7d63d6350c322ac86bc54da736630c434694c766d595cc2dec5ac20d2b365bd5932ab48c5aca05e8e243456d6566d810366c6b16a99a1076952caaf20d28cd37ac599531ab48314bd31a6756516519154cc0af21656f466cb2b166556f63cd3 0x5223)
(k 9 17 0x1a662db318230dcb1536bc69d97322d985ab5ec08e8b3eaf8e8869a9667d8f1b305b99a69886982bb8af8afb1617229c628950a7305770728955dcc35f42eebeb4a3025dc605536740c1664cd38269465cbd0cd0d799a3e8bd18ade99d594a283342f57927a2f20955e486b0221abbb1a1650cd5dd79302beb662fae4830d81674a2b620b73342c4549a610d334b90468cda1a578be9736645bcd331432e5bd0d3946742dc694c54341cabbafa15331e4599abc86cd8d04690631623cd316e2a4cd1350f965c54d4305b95e26a41b663025cc4a8d9af2698b48419632e6a18b9a6a34dc919b106ada1a04099a56c24c5b871102284551532d25ca1a6285b9434f4b518d12326abe8d30954f45f4c5041a86314314d3334c365448c698444d326a64cd997d5dc2bec59732fe5f5a512334a628ce9bb1735dcb095b1350bea1a1a65fabec5862d5f65c332af8b996e6ed7f17f0e31a6afb4a2d82a42dd771352c4e518b2b25e8be95937a628ac9822e662c64d7734c316e89772faaf8e20c11c6162d9abe54c5f43785c89b4441a65c96ebb8be891abecf9455e55d1730d0afa575971811815cd5f1592c2574c51230d3069ae64fab21955858f74466caf8a1afa618a18af986bc851434d8d5e4af8bcaba58450cafafe2b2b78ce8afa1a31581065d955e56354c6cc5f47187194e1c630c9f57c4d8b0a6a11e18f29ce52f232d430a71431e6be8973141caa18a31a63ccb75dced 0x5223))))))))))
(br 153
(br 131
(br 102
(k 8 13 0x17e0fe57411aab97ea38ff1862eaa985145cd490dfae69f85749f2d2a38a498626e61d77694b70ab8c597351c8d16217e2dc2ae524bf3cc5248f5dc618bc8ae9751863ccbf0f318647aa66982f456d4915b514b482f59b13eae9fe0a71ec2f48d0c99826059b55cb993e2dc29c66d692c54714928a618b88c699d5a42fc31eac93e36643aea2b209f7757560414a438ba8bab0e4f8c35145e4a38c9575533bc18f5dd8d06bcb9b064f9775d45242dd77186b18c18b789f5dc2a45f4bd30d6950c574bb8bba922ba55c2eeba8d330ea4863c9f1629f9e613e524ac8a4a8a14e5dd433fc55cbb888a92618ba8ba93f18f3056919b302336ac85b89f27eb497a2865e419b69575675492e20c1b4ace8ba8c166c32cc517709f66d8b575470ef31e1965f8c30ef17e5e85d4bf1a33049f15d1a61a6a298d3020c097e4f98213ebab362de63c2f57517558d9154d6d 0x5223)
(br 162
(k 8 14 0x51c166d7aee63d350c798254cef0a99826745fcc7a8e5bcbbada17f30e58cb73361dea996d31c0cb5bcc10bbb0254c54d8d12e1863cd6f1532a49d18f0b790a6097737e2dd6d0b716aae9a60c7ab6186b7860ae64c88514a5fa8ed28bb2a428edd85d93e608608bf176c7ada12669ae664cad93f30e5fc5cc4d93a34a56432635ab6c796ece8548bb1632ee5b854d3516e6185789334c39c5796d2c660b160c316e24cd30af4d4e90e9147674a10618c131eac87f8e716f30d6350cdd 0x5223)
(br 174
(k 8 17 0x62ca493e32a618caa82bf8c197f2c6306c5a7e09d3742bccb5dc674548ab84c8a939c731951725a8548bfa8e6598a05dcb537a66cca8bbb4e738c2973564c5244173324bfb3627c0cdaae4f99260d4718330c32c304c954cef18b079b16a3864aee27e18a579ce2ee51cb717730c5dc778bcadea99a618a31611658c6398a5a9790629a6ce8324214dd62c428bd27e2ec27caf18e2dcdd18617a69b3a27e1ce5a98a141674a986e8bb98aa39960d351d792a415e67463b3633e336a9af22a666c8f177336628c1ae660ada31666c5dc5e45e5776bc5bcba97966c13e39dab5f470434c67cc15e58119b2f2ce8cc8c5b025e56d51c18b5bd9b0c51de5bd6d0c31ce27cd2aee1255ddaf0bb8deb3630d8b5f5571775cd35 0x5223)
(k 9 15 0x33aad85b4e755ccb0b6996a985b5410bb996ab873ab61965b45faa66285b4c500be2e90e22465aa639cbd1772dcd319b2ee13ea98285492a613e9897a3365dca9ada2eebe99214934c55d350a389f18624a2e4e755cad8bfaa6b683cd770c71a6cd82fd350cb2a45e8d339c4f8bc8b698a34c62c644c59da604b6a6aa98314a18d99a6738a4aee2da7f8b696f54d630c51775b55b5d4b505bd575c463c5bd535b45b5630b718b2f29a8bea862a6b6ab228e1574c4ad9521523bd5306595266ca9ada2ee2c45b5535bc5dc314e72ed750d98ef5641dec28d9aea5f5470c297519b6755954c63c63cb7aa6336a3ada2b25b41e35f4a9839c8f18acdada5cd574d5813041473025dcd32f46285e97732c5d439c7d54cbb89f1962b613e658fa6488d15b11234d532ee51ca1b2231e2eaa99831865dccb2f56d1770c916d32d475f41772f4a99a60b309f63d5332d8d0b689f943694c68e22da4285b54108532a694c0a8e50c51d7709f54d9d3740b7aa66997a314a18c79472ee17551c51d5718f54db317761c5d55b05f96f54cbb8c7aae92ada1922ea5b5475f4b505faa6326a385b81c4c5185375470c5504494beaae18a6755b694214c78f32825dc5ccb7a8e0bd3025f8c2adea99a6065b3a6055316e33a61983032d9d615472fa778654b7073afa628d31572ea64a864e8738ce98d54c33aa997d3bc63c5bd5313e18f39c63c63c9f126325532a454d8519d2a61969897ab68674a919d5bc66c6285ab3237663d9d2f2b686eb26326ba8778b6952bea8e2c65645b54717d0a95b4c999d2eabb8be97560d4330569 0x5223))))
(br 161
(k 9 18 0x1b62a58f0ab9495b43cd6961c2eac796d11d58c5a5870b486698d2eaac8baa9234ab6b96bb8ba9693ccd306dd6d1b75a57711d2ee5b5635cc61d831752d219132ebb872d973066acd19915658d16319d5a4ba8cd5b55f0af1af30429c4f8628419721822e4cb6bc2a4ca85b58f2e48f55c30454a7e0474a96accb57c1af305590bd1755d4b89792da2ead797d63c5dd3f305570b19792da16e8e97d3045aabe2f2a7b1a14955c0c12bd7d1791935dd8d564564abaea2ea31a5f4ce9755655f3942dcac9832da31ea7a8a0b56942445dcd1afa674ba96d57c5f45b55f0afafa494c99bf5dcaf17d0e49a518264d7d2da6357753c2a54707985b98a2226eaee31aaf86e9bd2dac1a7eb49ce2ae19aaf8b98674c699aaf96e0b719aba855ccd0cd474db63c53cafb06032457cbd474a91ca30427c5899abaa8e2de55cc33bc0a5ae257cc10c7a9615f444cd0c15dd5912522236e0c357ccd304305775b58d1970cd32eaf8474bd1595cd470ac9922962f4cd5dca48549ceba8524ccafa5e45e56f2c633a5e45657d282c69753945dc2b2648cd63c304335635cc5cc578c35bd450b68b7066aee565255cc30c2dcc50af9473045b97a2eeb9b3a16d2fa30cc1bc616edf86656d51c29c394e30bd18232a5f49d3741c63b88f0b32dc4b8a733434ab6992bba222da18abe8dd14f2f4e75a4ff 0x5223)
(br 136
(br 127
(k 8 13 0x18b1735dc58d4913f56456460c72b62bb84aafe5e55d1c95a45a4aeae261d4f0c919a28e2baa794e5743254f1c6b49631ec1e6aea922d229e27e66866982ae91e0beaeeaeab6b4ae25f4b18b18c11ceae98753c574b48baaeeac85ccb113e33abba7e5bb2e3022a43362a57f5745cc799710f3574cd0bb99a152aea9219a73c2c663c5bd9b3043058130ebfa9eb685d4a929634eae8aea8e18218e69c4e8c10c758c6ad79574362ae8aeaf272a9e9a8db26c5997f15e19a538a386094e1e353cc0aba4d5a731cb10c719c4fc2c4a723c375313026396d1c614731db30cf94e6697d03f8a93346d8af0a72fc7542a4cd31d9b1ec0cebf8668c117626c59b4ebb85dce50ae962234c119a18553c912dc1822fc6e8f61ba0a62ec538b3305a711e18e53cb739d5f 0x5223)
(br 115
(k 9 14 0x31c2cc2cc254c71a6ae8c31572fced2a45d4ae9770a953c634be84a96e2ba5493531c17523c599da166ae9a65a831c57d8516e5b46192209fb0a5b4ed2fa634575812a45a97223227e53ccb8d385faae53d195745f453d5d57cdd1752fa634ae82d5530b332cd3b02196b698d4c427d8b18b23cbe857d5d5e431e4f8c098f2ba478478a157d6d05497d08d5e56d2fd570b699652c27d575dc5d45c46055f2d2ce8548855b41bb57d8515f65c67c6ec50abeb6834cb55e55d51c5cc634615592ea2ee69c69cceab2aea322ea6345740e65996331e5b863cb769d8557d3f0d79631815dc704c5ae216ec2aba23257d7915d23257d690ae963464af85b9636041c12748f2f29a8b4952be8605932d2b6a9e608608be83757d62cbc95e1754d45b97e0d2aeeae96918b0b726a2a48f5f45758517d5e54f0cb0c12bc574575a52fd471732ee232b48ae8c198f5a45a4ae8bf5dcb705bb4abaa7e33a1963e8c28b711e166ce97d56431aacaf20ed6153157ce5 0x5223)
(k 9 16 0x1862dc2b25b8ac9353cc33679ada2daa9b020d3b02c297d2da0cd605b157c5f4464b6b3610d5fc3356d57c615535a40f615cab9a736c1425babe1622dcf31ab1573cc36da70bf9976ad5f27c3cc6fd7f19760c11ec1b4e12e5b986382306d886c5ab5e46acb1b0aa9aba0659da2757516d33464cbfaba30e64dbf0acb762da3a2afafe1bf19ab6b561ab37eafb2e296c98608cd1696fd731ec1990a96446758157d750c8aea182ccada17f57ca78d5ada15257c5bb066555d185195306ae96d5a4b117f15957ca796d07132a1525093e26a26aa785fd8130a2b2ba8acb6653d5f10d0cd5744345a59d2a45784d982b68f6cd84d56f13553c5bd6d16d5fd5315d26219abc8c097957c336aea6a19a19ab88cc9690cd6045e55d18e60ada31e5b4af8a993e2da12e4faee60ccb15f19b0c1196b693ebf8d288d054aea5e8dd14f1bb61439579574564cd065845992548548bf88b2beba99a152578872f23255d2ea2a44958110d15266982b68578c12ea2f272862cc11caaba6a3d8ae8a919a1825d4ae8608a919ab4ada2ba19a0cd62cbc9a6bbb4a0dd604aea6a798b69b3157366af855c9f162d58d2b1660c13527cbc96d55c3764fabe2bedfb0e15d3946ccd31574d43056d5dcb72fd470bb83355f55c9f157185292bb9e6066b1657d571911ed4715915924c51c7b1811811ed5f0d33cc2b25cd5d1bb34e55c615591731bb61466a62af860426d971ed470d33cc9f0668d351c33a6057509f5755f2c4c716918d5dc57cc2ab21735dc3355f574614c09711772baac9a613618b5cc5cccd5dc5f8f615969c798ae898ba2122c0abe18557cbf8c09695cc564aeb16a38304bf19217e17ed299a19a3257317357c2cc319a6bb93e0cbae6ae8cb9695dc65d810b19815745742baddb02c2abe173574bba9228e232bb95d0cea626055f5d4b12dd3f 0x5223)))
(br 146
(br 174
(k 9 18 0x18e4dc3165b94f3fc60cbba7e1dea997a29e18529ec998b2da11d31c5f8d895ebf8779965e8bb97f2dd470c1066cc156466d6d1ed4713e11a27cff18617e137564ef54c5fcc196e5e82dcbd5dc2daa38b6aee65b3a27e32623a0bf1ec77b36bf8f3196a382fe63a8e3bc9f93e28e5fcb718617a16e669fe16e1963cc5ba8ec186686696e30c628cb5dd810b71de16e7f8c186c4b75dc5fcdb4fd7305b4c919332e4f98b2fe182bea8e0bf18e3242fc5fcc727d4766c5fc2ea5ccef69c2fd4705ca8e23a608d7aa64f825c549de23c2e45e94e2ea182638609922e49f18d16d5fcbf66cdb09f0ef69c5b43bd792fea998627e53c2fabfa8e5b809f5b54717d2dcbf186bbaae1b614f2753513f29e69848ada1666582748f0c09692754f0b74fc2d45b95e05b93a5f8a39fe2ae6f4af0c593a9f85f49d53c810cc93a09f94f2f5bd604a10acb325b4bc97d0ccbb24e93213a3cc4782747b11e408da1992d25a8a38d8aee2daac815eabb1656d7d13f60dbd17d13f3fda71693026c46f57d53c9131409d2ee479791669a88d09d0a79b69b8284bc98eab93f46426ea796e27e19b53ca991e5e44fcb334c52c6d8ab97e2bc2345fa8e3fc2dab88d3b069f869c955dc658bb8c0ae213abe96d53cc5304e7 0x5223)
(k 9 16 0x16f53d71018a62d4f39ca58aba8e60b020c09ce322a9aae52c62c27c3259116a62d57182a3aea0ef17e1ec7985f96e2a66598551c1b951cc193e9f8abaee0ff18f17153ce7604b1853ce7062b1e9fab605f85f8b939c62b0218accaaea38c88e754cb50c79ce54cb18ab87797954c55ca3b42ba82857153c51c51ccb0cda9e63cad8aba8e73b0260855c9f063cff66d4f0c084d8c717ecdaaea386057130cbb817aba9dea999ab681967691d2fa2d41966097a2fa6745f4b515e26a2f5bd314304cd0ff58c39c6f48e8ed19a0c73059d51c182b8a9e6984649a9ce14f3043bd4732c35e73855c5b982a3860a9e69817e738ff16e4d4c10bd26ade98a32a2e2ce99a4eb0218a31c2e2a397e5bc315370c93fc31cb881ecbd2e277854cef17a9b8b88bd3fc2e25dd372dccd1971372965dce71532ae778ff1535bc16f1ec3349f3bc664c50cd2dcb6a8e60aeaac818e658c33bc066b2ac88ba85499a08d2a4c10c12f462adaa980a727cb916a316a591e698538db15e628cb16e18a5eb1e2fce755c7f80ae0a91a6ab87a9e64fb362daa998e2dcc78b88bd31e7f86097d0a5b1e5f4c58c994b3149d2da18a5e9ce06293a2f46096d39c13a739872dd7753c2f47f95716e336738ce9e60b73fc2dd570b73cc0b955cd318b604629cec7819a5f85b9ce2da64aaebb9834fd69 0x5223))
(br 121
(k 8 13 0x39ca38ae8b71790b133618273afa6387395e1ceb6a9e1825b46688c96d5141fe1929b947604a4aba2b65753f5fc5c42bcff0cb51c53d930af4fc53ce75a43fc3754706295213a6ea7e0b68f951d6916d54c3029f96f564c115913f28eb496d3342b69fa8a2de4fc3fca38a398a1fe4fcc12bc334a4a6e39d5d6740c15b50d1592da2d51d0869829a84c8705591c15b4c15f418e9f853d7d31e4fce703151d69430454ada18abe97eb489b8b49952fa5f8b498e18eb699a2da34ecda9e2fcc705f5b32fd3700de60afe9b96e27c31caf062b5e18aa78af19b0a127c578cf97e13ed7982738b697f4fd5d55c55c19a61cb71a65b53f16d1a555c1b68c9494dcbf13f13f56ca98a9afe1974fccdaae638668c70bb97e65a8e18e36c669fe1772a631cc7a6e35e34c6585f98aab93f39d75 0x5223)
(br 116
(k 8 13 0xcb26a57a8e2dc16eae8c753c51ca295b0c7196a99de27e4dc31c196ae9dea38ff060a3aaf8ac95b2ba4fc1828eabe5b8a9831d5f51c604a396e86aea2de1829b8658c1060a8e698c516eba886abe16eaeb3a31a2be2c6a296e2757729e177274ff0e560c5dcb51221b63fc5b8cea8e29e604c757d5d173302524a795f4dcb714f2be2ba2baafa8e29e6195315f26cc70ad9492dcae9fecb82d41bd474b72f4a483054732d5d2ea62816eaea8a2baa38aeab6302af9debf85b8d985fdb34755d15d5dca98ba88eb025754719b0578b996eaea3a6d8574c130d57 0x5223)
(br 171
(br 96
(k 9 18 0x698c919a2843a2c3847b1e23a69d9716d5cc5a462c5b50d2feba8ba8c7ad2ce8b198b6357711916d57cd3aba5b85f9b61755cc5d4b9b162be336b68ddafa2da1dcc92f211d2eeb699d0735fcc596e2f25b43b9b65f86056d10d5d4ae8af97f31e61c66b765f4c59530cd66d6d26a5f93e0db2fcaf51c05a986ae8bf57c23a564172cbb026755f31e5ba6e15d54c54d6d16e15d2fac09592f25b4c33bc57c5b4b10b693757d1d04f9b6cd8ae8ccb36262588648ba8ccaba6056d0c52751d06993ebca8e05aa6eaf98633a5e4bf8ce96d284c989f54cc715f179464988704c69711caacb3a2be3028c8c55f42f2f29b51ba4c465caf8c9a32be8c5a3a18b47462d8f2fa5e59d5a45cd3515319d7045c84793118f674bc8ce942c68c0b7a36e382c0b321792dcbe85b97a64d695b457c52c4c5972da62c2a57976c14262d6d0a94c462b92172c08629532ed750d7a9e0a92bee08aca32508464dd08f34d8b18b05b23d6d05a95e316478de97e2faa78c0ada62831d592dace834d9f29e1722d55f15f5b579574e7 0x5223)
(k 9 16 0x13e18f5d45d45a58f14a2ea4999a19a5a45d4b49265749d1caa98334a993e57cbf83785493e8e8b6831e98952ba8bf93a2feae9de0f60b113e8e98e5783347b03dafe8e83947b5dca997ea38508c51750beaf9750b928457d312a64f85f5af14254c5b55f57427c9882f89f5a58f15d53c5b45097e1693148f2a45b45c48f16d2fc3155d07691eba8c0973322af96a26216a2a48f394e715d1ca54c152af8b51ca738394e72fcc302b227eaeb4e8e9b618115d05e93eb6ba22ea7c8c095d0c0b8ab69750cd6751d4fc3942f26651d574342aeb0223abaa6eaf8c88d28d8b82314694bab16b49491a3316316d2973574152648cd5b418b1ba5f8c508f335cb675770a798a1752f47685394f17e6e95213a69c34ebc99d57c6757515f2bc5f8b984eaee9faba1810c563dc516d264ae8b48c55d4604bc9692eaaf96a15215d62cb9394e705f95f2fec084d9711da17e57ce71623e462d775d4728be85fa1a33a39d6d5a44fc3665fafe34c738cb9ab366afaba2b21873aa664c917335631ebf97a2fe5e4cd5d4434d28ba9974c461c2f5755b45d4caae610a2d4668d9aeabc8c985d4cd5e42fcc3b761ba3666699363d9d5a42bed985fafe2fe4a98b5751d51cb7 0x5223))
(k 8 14 0xed23aa09812b2575af0bd2da9894b153182394a5b3a06f3146cd6d152c196d1a64f8b6ae60fe2fe8e8548de16d43410e6688e9525093eaf95318f0c15fc17a6383fa1a67d5f05cabe54ca12fc12c31c628f61524f95e08eb56af9931a660c57d730972fcb7064d731fccf8ac95d0a15b4a993e31e4d44c59f16252c65cc757ce751c54caf9bb16d31d6f0cead20b70c751d1d57c5a41b351d1d57d7f02a59d51c19a51d5f2e625c9316ec18ce850a8ea9831d535bcef 0x5223))))))))
(br 159
(br 162
(k 9 14 0xa19732ca5a4b717b074aca3ccb70ba96f3ccd31811922fc51c5b9a628e63aae16e5394361c2ae679831fea18abb8a2ae325b12dc1cea193216e3342c65b9433252f1e60b765c3e9435d45eca184ec7313d214d3304b50ef0c59a65cd570d33cd5d0ae9e6a08ae97b13a214ae9722a4db16a0b69432a450cb69726d9760b91526d97e2e61de6d97b0ed50c39d6d30461c5f8bb0bb56c498ae9e62ba182b2ae62bab1b4a5b8574bdb3a15d2dd8b1732c650952099594c7824d8f62c594c12e2b685c4ed14e1765ba866e8a38b714630e598b9a860f326c5ccb72862da2a461d4328eba96a15b2dc2dc46ada2f65b4a91572b2a19da2fe5b45b4b9b3a16e77aba668cd82ca4cb0e5742145ca826d8ad99504cab65bd8715b5046055d3cc5cc6d8a0a8e4982ccc139cd341c2eeb485dcb51f6ac87393b33629ebb838d7761c33abbabaab84ec6645cd815dcacaae2e65655d30463c61c5dcff1ce0a772d8f1b660d435d519 0x5223)
(br 114
(br 151
(k 6 12 0x50457c38cadaeaa4855d7517556cb193d6043bc6058119a7197f38c63d816342ee678c396e51a3216ebd862cbba325ecb30c68cd0ca98e76a32b18c38e750d611955a461d65 0x5223)
(k 9 17 0x1622beb28af849acad18a30acaea62c5957b1a318f62d692ea738b12ca57c4cb026996315f5cc2ca65476b3a58cd88c590d5d57715b34638c0912fc69b62bb8a32e6ae821ac3aca30eae886aea1622659d48c172768cd18b6141cec5b1a30e3b59d07310a2ea6688d2cc674d3aba176302af8294b51410d32d4790bf244374996945945899a86ac229e68c5a82dcb9b1e13b68d5f58463cb09775fc24cb18b3614302b0a7a346584ceab22c2264678a7a46b28246ab85dd572ca868b32dc29ccd5742c26055d0ae96e868ed08694e66aea608304ff1b614f55ccf0bb98f5849e853d775642d4bb9835a42c5492dc3041836954f2dd650b09592ea594d32e61955d5612de5ccacb1e182b299e16eaf9831fe36ca7018f0ed5ddcb34ca70fe60c6d86e9765b8cf18273a862ae16e33c4caca2ba0e330634d5d1765b85b98353c585412bc2ba5f8c095d2dc2c2589a69d83ed750c70c096e4caca1a62ea6396a0996046058d30aa7a467482c5612ca1a6375950dd60457c57d8505899aba8989810b760d652862ea34ab09572b21bab283d854aca0ca5899a0cd584ac85bacaa1b2a538b095b10d5d456c5eb0a0b73058d05396e16e63b0e594b505baea29c0d32d4e70609ce5bab21ce1222ccb758457c305592c25f9da1ce123604b196e2a431c66b2a1523bc33d4305b982d285f8a73356553c2cc608478b331c246bb851d8124657cc195937460c698c19631a657d650cc60cbb9631ec274538609665cc26d630a734ce7181197654594d3163302af9625b8638639b616269834cb13bc1a660da739c26c5199e0c298b57d231235dc5dd73073159694b1847a46c18539a618e2f46d9665bb7e0cf26c274bf05f99e2dca917330634ca704696e3fc6d9661660f6439626685f8d315f1a6538cb87b066b2e5896e3bd3b57511 0x5223))
(br 102
(br 174
(k 9 16 0x18b214d32e610a918b98b2a465dd9d14934e48ca38465490d1a923baee0a762cbd276b082dd3b0d1867b3661cd308cb369186982c4a757d8b10d246bb867ae6ab80a733cd30cf65d572e6595750ed091aae5cccf1a315748cb998329d7f3042c2524ba9570c50a92fc4db3a19e0fe2ee6790e3245d4bf2856d1772fe55c5cd752c2d283159d0855fc16e868b333a608c09572922e6b699d5d5973cc0b760dc11872ea5fc675731732ca62846ac227c56c4ed83316306b18df983276b996ed28798db34c5cc1832fc7b07b14e2d5736b4192c19733164fada38a2da6086985bae6ce853b065d55f41c28e4f8a399e0a13cc29c62cb760c31c65cf366c1e6ceaeeb9816eb8b4a684c099d1a60c0a8e46829c5b8f6c18c58c0a8e09b6758327cbbada2e25ccc085cd8b2dc5dc5dce31a6ceb2e5e80a766c9f48c6d891aee2ee66c91a8eab8b696f16d60c5b581062a0e3bd730a314ecb8b68ef5dc5dcb717758d3b0c10b9ae2c6813e29cff65ce09736641fecbb02079b2ebbb3ab2a4a09f61c1ed83195316b997711a58c51cab97718b21c51d0714e18b5dc694b98871625399e18b704b734c14263823c5a9fe598d31360ff1665494e01dd9b23ca90d32e6538799731a658c9b33c5cc5c88f17726c698c38d329c29c11ab98fa5996ecb85f8b710748c4f8db29c1acb734c705731732ccc182eec5b82d186787b0ce1164797317341c6386396ece8c5ac60b7434bab2e17768422d9d2aea4abe1b60a148caf93e0b90a72cca316323cff09f2be60c24629c6993e2cd772fc2cc316b882ed8b57c9f0f660c58cca962316bb96e0c5aee69855c9f48c5dcc5ae62c4cf46511 0x5223)
(br 186
(k 9 16 0xb497f0b296e4988f15f0d3126a38604b72ee918db55c2dc2ee91aae36c23a5b9265187f86db1e57cc1a0e14734a5b8bb9a6306af8bba328885dd230b763c6da8619e2c448cb88a1ad2564674a1aca18b214498a3ae6b096e2e62e67f99b3061a65cd47173306106284ff0b351d4941c61cd2852491162434d31972a45a4aca3288b2a548b734a62cbd8798d316e5ed5b1972b6628525974bc2ae91a8625eb68b98b09732dc7345847d444584a4a5e8c8a496d1694343cc62ac20bf3cc2dd2355c2fc5b5831fe2dc79a5e1571ea5b98f50c1732dd831e62862865b8f363c57cff41c1b517e549915ec29cb70d696e4bd190b728e3fc97b2e57d1161c57cbb9831463fc60d5b18310d56cb79e616e594cb95b1775ec6455f4443fc56cf315f60d070cca625b463c2a45ba22a4862ac2978638c583b8911626296e16e284a305fb162b250a2216e19ea4a868cb465a85f87999e069919286d68c55842a42fca31773cc83a92348838a9232232bb82fd772dc2dd430a3b5a48d6d1ec11e698b89772f616e69ac22c28c86756157c63cbb8b8ab2a1823c63a222dc2dd7b1772c255d1918319d5dcd6a86a486b46b50767441d8b2865dd6d27c31465cbda9232aa185dd1918aab9630a48a12fc585875b45b55f4bced05ddd35240a331459ac257c31d634bc79a820d6b3a4f8c0a5e5dc1ea5b94b2e6a0814262cc7b325dc8693e19d316cca5eab8c198f19766ca09770ef088aee316c799e31d4b08eb1e19ebb9231634bd575a433abd9970b4ab62e2bdb2a5dc63cb886b4d7ae26659519764448ca59911233fd7750c3fc3148699e0cf21c6da86246698a196e24636a5baf6b188697f19b56cc8b02b2827dad0408bba32d68d32cc32a58daf392305710b31a65e85b9ad0678b76b5a5069b5ab691962c05ab02d69262eeb8965314694bb8bbada13e698498b73150d58525 0x5223)
(br 180
(k 9 15 0x5b58f165444838afa862862862ca2a50767462ca18488a1952b2a22ca88683e47b21aca8b697ab088c94320e18b4bc50d576546543e4868bd5b561043433d4320c8392f6541f56544422257d5715f50c435610d68d6a5ee2ada2beb2b0e5a8594b71e60db3165baae1435940bf48cb1b1a0cf635772caab9821872dc9d9950bd5dd6116513631c34aa194e2fd1153c05498e2fcf31461e65bb3a17ab0a822c631ea58c78cf0c7a324bc9f55c18e598b2b3aad852cad90a2ee4bd570b314e8894a14b674978978cbb0eab897ada166ad99213a09120e608ab97e4f8839772cc2ae244a193e1826794e22865d8107aa9e50c83b1a32267497aae1c10bf675575dc5dc838db14320e2c66db1a2ee62aca2c633a2cd5b2ca8eae20bf1b6c794e14e4faae41c438ad93e7f99e28664aca2b6528b195b2dc4bc34ccf0cea3a5baae3b86d8bf0db29c2cc53b1641d110c70ad91a594b70c796ebb9ea0a5b2e4784784798b33d5711d2dc15720c8f19d474c7048cc725e594790f31a4c50ad92f31cb324ca90b71264ec52d9d19b31e4bd5722234a143635af31615731c5dcb767423cbf19d05bb3a4998ab88838a1ae21652b6b98bf2dcb3063a962f66755b05bacacb862897b2e126324ef55c63c63d775b40b72cd112aea1b3210a5dc50c7192355c5949315716e2ae62a76e09021774442ee8899e2225b86785faee31e5baae1363145b85b94e23a5988e93eb289186399766c14e678b763cc1926868868c59775b4599430b714125e66cc1b160d36dc8396616ebb8a099b0c15dcc1a1a31620cc197150da519b2b61a62dccbb1e2ae65d7116d5dca18bb8ef14e31d4b1775959d2f525 0x5223)
(br 204
(k 8 14 0x1710b75b4306afa0e1b65254332a444246c38b987fb468385cd95444a1aca0a48adb468885b9ea8892f61c4455718a346a1aca32aac96d2d413b41cce85dd9d25eabada13e4444455f2daac9da1e6a0818151c28469879b0ec784fae6ad8ada5e5dc4ecd386994363c61d951872465cc5faee34661cb18bf4bd575b42e6a08c72ee25e5dd571730b9ba6b685cd6d33ece879b5eadae21771b629d9718733ac897b2e620e19e36ca90cf1b663cc51a61360773157b2dd5b06099148c3146db0e5cd6d0304a727c5dc5dd4b2e66785cd7732431e539b61b62e68e8c52dd4359525 0x5223)
(k 9 17 0x2e22d456c97863cafac20a727d0725ec382be4fa0e33a9782e46097ab09da2aea7ada18a714584b72ae2c2ce92f20e44595041d111112b6d196a14e16e57c54a22222584bf982c3833d570c51a53056108319e8886296ea7aca2762fec78f50ceae23068685b91aad85188393ea38c792334e51c63d7155c18a46ac62ae9780deb2e474a970433cd32da47831c77a46246bd861d8f5b456c7796d3fca108f23a5b833c5b8d32f66096d434598678adb3661c5b84dca599e1665bb1e62aca0cf13ed283164693e2b6678b713e0da978ed6943148685f8a713e36af60da63d19244694b90cf1191a64f8b7305ad10d0c551c435655b4316d6851cd316ed28ef0915b42ccb92f56149455c63c839435b43fc868afb16b085c56503cae22e25990d316b0855d715659517125e2e25958708392f6542dc3fd0725ec3ac21614bc65cb098b5c42c2b8859abe1eab2b0e8896a23262c2dd0d0b899e1f25b848c6798236d650cf246bbaae2ca5c42dd610a717718f2ca5399e17a5b982a1a9e20e2be2ae428839822ae97ada2da55d810b311a31e48cd39950c11072f5bf11115f41d9b27c2dca1a5e046966da8caa86d6ac219b14357c50c31edfa0e55d7127c55c3fd435dd593b45b417a4ec62d732dc2dca3585411730c78f509f31c33d7716ea78d0891ae20d1ba26049f63c4657755d6d0ceb220a133a50c59bf214250cab858daf0db6acce91e1265b9522862e65b57b1636bca7982b8866d711712da4f8b71cd3825b454982c0aca2322e2d286d8b18d316e5fcb9a765942dc8cb2a10727c5bb025984f86999e2dd0d12f10717b4457162d614958d 0x5223)))))
(br 96
(br 174
(br 142
(k 7 11 0x2b25082eecb9e65b8c197305eb0a69d5f1832be5cdc10bd302b68628b75fd073066dae61ce698b9a763164ecb196ed28c960cc08d32c65cd6d17718339d1907faca51cc093b3065cd974942dc30234d252e61a6c2b2e57c8c8b9adaba82dcc914619b5cccf1b616e68c33c66ca717751d8b0db5cc6055b34c65cb98d2ab61776956d3cd57 0x5223)
(k 9 15 0x2ee2ca18e738ef2ee5fce724a3cce760cb298a1de2ca5b99ed28dd9a31575cc4458b0db19ece8c2aea2c683abe33639cab8ab96357c664b0a762c653d650cf1de0c6d2aee698bb862d110c1a22222bbb0ad88c5b3a5fc362bbaae5851918b15f5bcbf80de6db16c194f1192beb18b19995942cc58ccf0b70bf16e8896134d7779457c33d8b03158b60ce7073b06a785b8e75dc6345dd8532e60d3b051d8b36c316628d339cbb834d8b2ee67834ce74ed9b1251735d42cc5ba224ec2be599ce1a5315613fc2c6af9692ee0b75dc91aae19eb0a325c85dd8529e55c4ec83ae630aa398b1111924ed9b2ee699731c148c325833bc59469d3b24ab18dda9634c495735dc33c325771fecd8ba92560c2cc64a8e1a73361366784daee60d0d0a916e599e6cb85cc91aae0e766c2dc678df8a396e918b362cc18c5867b2e69d6319d15770573444704ce8d31732ccb198341d5f034c9f06b3257711133c33cc1b362e660c60d9b39c55cc182dd8b2ae91abe8cb02316316ab98519b1c160460cb181e6cdb76bbb0a30aa785f8b719b37e2dcd362d1119b2c660cc5aea3365bc16e69aee2aec58c19853161a6bb8cdaae16e31466cd35d45dcf369409f60cbf0b717e6982dd1148c60d7557d9d0db16e1812dcd30a12c667b2e30665d7f0b716634c2fe4f9b633c66c6797755c142c18c196658cab97f39d1956431467867ac255c2dc679e62ae2dcd305fcc1b3a604b9b5a4ec31cf32ae3d8a383fd7328e9286496116e9d8c0aea2761bab988f41c434f317f3462e2c39a134e62d5727c356ab9ad34e3a2af85bb062ae9d9620c948c18a92ae62844953b17313b142ce9e613b34c648b70f32e667aae1253fcbd5dc19d60c7d8a10a710e628e620c18e629a63cc5856339d6d 0x5223))
(br 180
(k 9 15 0x5dd6d073adac2850c8b0e75b49db1a2b22551d16d1c1474f91570b741ca1a7a0b726cbd0604a72dcc78c785b85bb1eab8ab91157ccf18e868989072c211d2dc9d8bb246ab94309d9a65b4474b6ade5a8246dd98f55c799070b55845cc4eda33066e8594c293664b0220e55ca184994718f48c7985ba766988e99245b0e0b718f584bf85dccd93a63cd2aaec68dd0c797f286b285958f2dc2dcc6aee868375116140f917f2dd8f4345fcc5286b6a9e0f933c5b4c397519e16d33c7fa863b865c8b0c799e6993b143374a71610afac65d4cf16148cbf98e2ea5fd470a1a22738a1a5e7d8c58b8b0218abb8a5067b1605bb026991e172a18b36341b6c68ab8e75c43ec6d8b333ac79832ee4e85949117160433cc0aee5e823c5e8c563c33c548bd192bb85eb06b6836d830cf172605772da9e83027c858d435dc604bbaca14a2cac097766ccf30686874c4db1623c6299e4eda32e621a31e62ab62b62aeb9ae25dc5cc604d3594315830b298a5dd6317f0d098f6dcb718e598678578c79667397718e29d4b47525 0x5223)
(br 192
(k 9 15 0x1776b46950d584c68748bd23aac8698698b75653d04bd571ce60da52e62ae91ada11d050b4a5e96e234704989a6314b6aca2da19d5b55b0c7adaab8c28f95845d5230b98b693d2766987ca46ab8498d321a2da91ac2538698b68ab9613745d58318f34c4c5112645d4b089948d651cd594bd165474868b2b0a23ab8886ac209532451cd32469e8a38c589da62698a118f43451cc198e3156d2d58716d1c51f25fc19e2dd0d5858f3065dcb8862d612fe3a55909dac23ccac96d61418a24663d5743434aabada18f5b43cc69b4a315610dd4456553c2f458c1ceaf96328e45858ccf28e2b2918b99cedf93b444bf8ce98d053b1e39d6d0cf18e375230a703b91a6e97a14e18f5dccf12331d0d584979f6185444bf95733a0e7614bd95f13b1a55dc48d5f435610b71a6284675710598479a688869b3a5fcb08bb9e6c2ab211a21a4f8d2b3a5fc6fd0704998a73873aae17297ada0508a70852ccbd2e25b84449f2c213eab8e734c52cad9525b53d18505ba1ab08afada2c2919d55d4ed051cb69ceb99632461832e6b68b9ac262824d6104397e29d3b14727c5b469561086ac2c79712dcb2862d610c5ae263d6d0992eab2a460b358462d8f2e25b4172b698a594e734c316b086b5735b4585231635dc5b4f19a355cb095b33652cd316d58c5b5231a32c6584a5aeac78ad8698abae6b68b6a46b88222cd9a648c1feb186298f66ca58d30baa1a4f4a5a46cb8dc98f5b56533d25 0x5223)
(k 9 15 0x4944956d50d710fb19d0c395e284738e4ae2a192f5b55f0ed0b895f2ee76848d8f2e218f5c5a52ee928d29771a5286b88bb61d6d55c2465c4284bb8e721a92ada1ce1ceb897750d4f125067a1a5c85a8b187fa8692a3a1a69d850ccf1a6bb8c3a62296085434b91435bcd293153c2463ecc38a1a4acc9a55b453c61ca5a3a5b5715942962ecb7ac616e294679732e2c58d298f18f2954f0d314a9d82349529e316af8f916f1669d8ab9735c4b29720fb63caf869cdd0cf1ce3e49d94e5e85eaca1653ed85067abe2ca5f87f8df9a72be4f8b13750d0855c56d5842dc698cf2de0bb95f444b72c616e5982ecb71b633d4317730a5bcd309f0dd2f5a33b418e5dc2cce7444b0853a864ecfb1612dea7ab221a0cf2156d1b44e84297a3e45b4b0a1ad28c785397a444b2ade1f2a5814e5e90d16d3e5612e247428eab95b17157d311315958718b2ee1ce19eaf85999d39a6994318aac839a31571564868a92e41724f84f9425dc9785c9ceb69da0af0ed21a3e4cf63c584ac97a1312c6afa222c631e51d615cc26286aca39cfb1a12c25bc68c21a5bd6d584a5b1e18f1725b56162cc18679615dc31eb6ac634ab885eaca19234228e5dc5db72ab85fac61a65fc296cc94333d6516f5c51d49575 0x5223))))
(br 90
(br 192
(k 9 17 0x2cc4d9831bf48c2e23fc3d8b1a5e4daf6306306ad94725e57cb70b73143462dd2f0b9abe12a5ba2216e928b98389076c4d2ada69ce29b11075fc58cb9aae4c85b50716eba82cd0715d2dab9ac215d15b1691cd6d60c56cb896d5cd253142dc0de598af06b2dc2c2598af04f2dc930b0a4a575472b2629e6738274638919764a8b903b9762baa39362da65c57c91ade2465d91e0c748c979473ec23a5b98a1e60ea979072cc57418e8895717b41c979363148c85dcc394656c498af9775cc79847a465bbaa0c760c48d611d23cc2f42dd3d059a7a5495d15d16e8c823c59abaafa222d218ab095d1615b42e65babe83b7e0ed20e1da5bb0a23aca88eaca2e665d5d0c516eb6a766483a4ba85896516557cbbaae5b8af8b6a329784f92f0b8a5e60d1912f57c346ab8afac22bed392f15f51cc196e639c61f218a435752da2da3e468c6c4799632fca39772e62ea9195f2dd570b72be3143e462a32b08464e31a32dc799634bc24432e4a8b69f256c979421222ae07b144af2e48d16d16e51cb2838d2f091942b897a548c79234645b4594ae8c7ada488488e21e61ec23c5d16d24cb908e8ba5498a92862ccb96e1da5ccaea322c6246df8b72e6afa226782ae4f98e0afa6243410a8694e11d316428712fc63c918c5b8a478634b69c62fc9919519e0cf62ca718b21a5faea21a74aae30e3168c8c58af2be86ac25b863cc52c23a455c5b58f2b20ed694b6ac2869e615b0b6ae22da8c95b33d8f0e90e9316b8823ccf63d230b714e9d85c455d5b63ce71572da5c465d5d51d250ae9e604c9da468bd2fc56ccf09d97ebb8468a72dc57c3cca398e0e22fca3ae233c5b8c394e11e8c89886791e14e5b8bf1667684c4af97e2dd5b27c2dc3a5872c43164c4b894e2cc5c95b39d1103256531e2c4f315f2dca3862d4709529c2be4a92656ce741cd3 0x5223)
(br 180
(k 9 14 0x4945d41c51d1a52b6928254f316e8685d8a95b416eb085ba4aae98a25e5e82baa395915d2dcc50c52cc315632fc444978a192518b2865b8ab9252867c8a1a32538928f9091b165b97e31e5c87985ba224944f4c6a865b423ca1a327a852cae8a93cc3d4ab91e0712bc7a94650c24d2f1732dcc533c316ab95d15f50c5c452d8f2ae286b2a4a17a97855cb096e4bcc738c0adac2629870a921aab9433cc8eb2adb95f1875d4232c7b16ab85891950c34ab6ac2574b70f319b1e62f4aea8e2be10ac792614724cb741c48c48d711712dc232549872b610756c5b97169433d6f0f352d8f49435a56cbd18717ac690d2ba889a60caac2ae8bd157177494b0a7a16e2ba83a3a20e6b4ae892a7ab88ab8caaba07d574b70b74f45d5ad1251252eabb9ad5b459434c5dd7355d1d0ff2762762dac1abe83b0e098a3a314b70b744423a5b8c528c7985ba0ead818326dbd09b294bd13b2ae3ed6d1254f461c336929363151d4bcc9 0x5223)
(k 9 15 0x1610b755c73862d611e6173464284af9521955ccaf96e8885dd6d18b2dd2533c2dc2dd63171564e918b0bd55c74973664c68dd95761cb8848b0a6545ca2228e48c738b74943a43a5873cc839a62da5fc584b70bb96533c5ccb7276928e90b741c18e798cf1a51232e6cc96e1732dc9db2aab82fe336c296d41c990d8a0e2dd610adb321725b571494e731418aca9591615b4564b08b09192b2d29851112cab88c21255c4c281f511654a903e98b18aab88e88541c3ec16e8c95f1f459a223a423288965173475250b8a4ab6b3220e4445b83065ba3217a445711a52e2b28cb85dd11465951f4254bb88c8af1363d88c93e5c8594952ae8eb626482ae5b8a48d79872dc4c56d4bc9195f05bac64c4ac8c53a4c70b6936079ab6509832dc5ccc18a0ada2b63b456d0d6944954b16d2a4306838991e62e658cb7574c50839721da5751157c30676a86738889071190ea2ba4583ea3a30eb695e15d23a4d96d08b464c71650bb17ab683fd195745b4c749431c45850cbd2da929522ca0a4a5e8c98e28618e9795271865c5d876b064785496d23a22423c2a42fe5e9764f88e8bd24c7d38c59474aba34a524cab32564b69b15742ec9d0594741911f4b68925e9361020775955d314b732455c57cc710e2ae4985f8b2a4a3a4a1a4615932a5b4c72b651cf316d12651d07062ca71e62ee549232bedb8869971262aead8a72be262a3b4a16257cb68bba32ae96e2ba3b415f29ced2ba8895b32a126264b939cd310d0f331469ccb96e34a47465d5d5c44455f1a72beb6886869a222ee5b9da18f5c49195f2eea18595970a95b468cc596e26250d5f18a9782845d8b73b46354b23a1252ae5dada0c5aaeb695217755cb99115751933d75 0x5223)))
(br 174
(br 78
(k 9 20 0x8309f57ca38b716616e7980f65b883a766bcb995f1625b88f20e2be4649f60c2dc9d97e39823d8311d2be27d0720c69423c838b73fc9d8d3abeb182dd970b1464314495194742fc5dcc1a3265c9f28c5dc2dcbb9190c0962af816ebf97718e778bbabe3d85b93e8882225b8bbb028c95f5d42ee8c85dd192dd610bb0b733aafaae9182dd973ccc902dd253142f430628e798f655c5cc599632c23ccb707341c1e68682fed88e65b94f264c569434e83abe738738e92ae18b58c6357341c2e6838b9a4a2beab88e95f4ec5cc2c64d96141ce731413e5491d0aba3a62b2e2e612560c7b1072e64951d246778504bd2b224a8e88e9d21f40e7674b9afe5844ec738fa6283d8b187d39c4f9725b9b613e39c33ac1ab227639c7d2ee18b2dc60d0718b09f41cd3b02302748b9aaeaf883874abe6282c4b765c5fc27c5d8fa132c097705b97e2ed5917755c16ec0ac28c9ba19d3cc519570e58ef61c56d5720e39cbb8c616241d5f14715f15f2e4b12b65b8444a39621625bb2e11d28e31a9da4a1b61462b6ab93e8886da0e2ee30e9d9572e679841cbd17220e629cecd8ac82e5115dc73a322e639c798bba461e616ebbb7e14e9d8cd987316a395b17328e1e6cd9a72ee4ec4ecd38b4aee51cb765c2e6888e91a741d5f604d3 0x5223)
(br 84
(k 9 14 0x5e9a616534cdd0d33244ec5955f0ed21abb9c623257c324589775b5230cf24623a5dcc092357d73076b3a1ba13218ece98a3256d19d362362bfb4a18e2ca14255cce8ee33a4d99ecb9e60a13b45b4604b694222cc50c58b6a3a21a7683e962ab8b918b2f4b75d413e3ccb4adabb8fa33232ed8aca10a4ecb28951428e8b29831a53062eece8c58c5b3acbb625b4bd19d06956d33c6d83cd7713e648fa0a16951d5c469c5c59b27651c594a385393b36d830cc9fe23a5b4c92d2192b8aee6285e85e862aca51ccd99ec0865ccf18b2dc2dcd308f0f61fec08bd31434a5e9b65ca4a19260c36c648b718b51c739a61411cec58314e758c58cb9a763060fa224bd2e230661cb898a8e89d93e276214b903ea924f4284dd18acab4a31651cca85cd8b5c4494bab0605fb066e8c706eb061bab98db2f42f4d30a31835ccc96742fe739bd1411a539da73156d05c85b9ba31d7334e68c69cc0ac61ce5cd8357d07067b3627c28c69aee15b33ca10cf17765c7d0fb14228ec081dc43aca10726c3cccf1763d848c7b1665b82dd2327c7d3240da1f4c907d19e438a71ce2dc6389d8b734cb10e71a62dc34cbf059ac66386986392aca82fc738b714b29cd36042845b99e768614cd8bd36c22c508b72c6678d32e511 0x5223)
(k 8 13 0x232888738a10b32dcdb0a133c1ec678679de3026984a93e12a27cb70b719e469d213738c6d9832c66d84d8bf33c0fa929c6d28b30db05ccdb284b70a322233a5b99e7788388395749438ca30631665b9a633a18b36c36d9d19d34d072ea1a62dc6384f87b33d1157c20e4958b1f614218e8385dda14959d5b4bd0afbba19d1f47188b28ecb8c709da2251cd306996e46855cd32f4b116d073adaba873873a761ced2ac21a128e7393215e33cbab2e3a4162918bb8b19ceb0865ccf1ce798bf9d25b86c5a52be15f61565073b4a5959d0e758428c23ada1e6124b9b3a5d45cd6139cab86394217372d3b1cd071230d351c5b858cb98f35dc9183fcceb2eb299e1833162ee62d471fed2860da51665b833ac197768460d475b4e7494c5 0x5223)))
(br 84
(k 9 15 0x6951d2da16d28e23ad298ace886a9e1ba0c714737434d5f67467457cdd6c413a2e98aa082b6a098f6758741c57cca93b04758f0d357da31955cc6558b2dc3165b8c69a5434b6a9eab8675414bc2ae315950b88e72dc6357753c28cfb50c15f31a5dc9797a7d864a9e8885b857a4631615e62d8f33c1834f4b736c838c705d18f0ad9262e6ab9b62b655d6d474246ab96533c2ca55ccf43460455d9d21a4e98a5b90718f66c63d1d25e30aa086d8ce96eb298319d19763cda8b1886b0232e8e98f59463d6d2142866d93a0a31a62dc55c5399e38d8f25e19e23a6dae214e2dd836941de296cb8ce9a550c55d6d33d772f44bcb28b2a7a18f1772952f336654b2b3a173296ce99514b694ada3a27631e4f8b1a5e18725eabaee60d6d32525013a39d0d2e4679f2282434434f9056d6533c66463d812ee5056d49441c868b4a4a4e98a15b5b45b45b47d4bc0abb323eadabb855d8f336654bb8ab9695b51d1995945b412f6656d4944951d26451cb68b6a5e7d99216e2628894318a38c284bb92f1c650cfb08394361ca70db1a60d341c284db58c71a8217b63c644c08a19914bcceaca2c62c6abae256c2964758f2821a556cc594b66c4757110d19758d650b194b33c64aeeb4874497aae51c74cb192f11d25ea3b7231ea097730656d6d494bd14314734269c60d5b5b45245b45b58f324654cf4bc55cbdb36068d6d18b50d8f32aab8caab617633cca8c796e292c1ac6738a482fcc90e334c464b699eabaee2da5254112f2821cec0abe28215f41c52d11286738ab8ab9e6cd8ab95f5dd713b575 0x5223)
(k 8 15 0x2ae17634a8e94b494d685ba8253c2dc5ccbb943306928538b094f4956160ca724a53cb703d94e60d430b73cc73024caf166928a752ce73142dca09610b187cb1a5ba4a1666381fe3d8b7494c296105ba1aba98a5c85b8838a729e6d852cc511d2dc1ec1ecdb1831665b9ce1cea1a4a2464bc5c52531cbd095073a4a3089e88391a20e4984a89e84d3e4b72142825b94320e30211233634ac097242891ade9297a17231e92a9624a24a1ccf33145047d96269852c5da2213e18e33a3ea5e30655d1d05bb7a2ae8eaee34a2aede9723365dc8eb2a9294f3242dc4f42c253d6f176c6b0e0a734c694b72f650d950851467d85b907504dd 0x5223))))))))
(br 162
(br 131
(br 102
(k 9 16 0x15729254d8729c2cc22461d7b1873bc22ca927c6d84096e16e69aba09d2845885896e1992ba274ff16e468d315261b3a0a518727cef1475ec2a6c78ff50c61cb70a507faf6294a90f516550cb196e34cb5061d8b2865aada1492842848b09f15329ca92da13e50cbd96d1f41ea285990b7524b55e45dc1f42a5cd50c13ebd93625e5b852579316b69daba85bcf30bf21c7f85e4c7ab651c9f13b28e4bc61d5d2dc17227d5d1872dc7d143136149274675753bc3bc5288d1dea993e2ae9d9471472c57907917e5b8598a157450c3bd532761667f89d96ec385956f2ae2dca99471626994e1632dc1fd4307b0ad8f24f8b6aa64bc9b1b1234ed09f11a4bc7f84fa8634c594ae95b2c634c4096e0f261c2dc988d6a865e57514734d6d2d48514716228e4f8a516e31e3fc0da5c44d8a927d7910e1de26ca194a2dca702a47794e5b49f1b62dd5d0598bd9730daaf6ab93e4684bd7b26c6d4a908d05f99b1712355727c54ada2765b9da2e617755c5e55b27c418a71870ff5cd430a75b4286b98b29572b6116b98872845bc8316d5dcef13b2dc23cd330cc1 0x5223)
(k 9 18 0x574990c09325c811ec796a7385b411e4296ac79260b563c7496e1ce2dc4c95215318f2748b09d5045a9622a60fe2fcf31ce2dc2a4933042dc54c2b6798ff19d2bab9b0e1873fd6305f4bf2fe79aae2f69789a8b11feb79d26385bc5942eeab9de24cc134c26ab7856cc104bd632b65b8aba6a5a98e749862ea346be8ed0a905aa6a2dced0ed2ba609662821772feae982ce8bd96d1534d451cb71522f65bcb11720ab9861863fd6f68c15722cbe8b7b262a64fada76982988214ba813eae88b23461982bd8ae952186779426585045d13213210a0ba2647913a132b19520b950c2fc5cadaba9da0bf2a44c94a17f5741632ae5bcc35f479141274e916f0ff2ae5b58716d5fc2fead82193a0ee529862fa13e1b5792ba2babf8aeade0dab2850c855b4990b1afe5ccc796f0a9adea18cd87397eb69da609b613a2c42deab839ca90d308b2a485674bf12f10a5d8565472dc2fc6949f17f574978af16d26a2a45b84c98634c4bcc9ade2ae61cb79822fa5bd5d7140d35bd5d2a658db11350c0ab62b630d6d2d21e616eb999319334d6513554d870c309d1812a4d30990c09592649d4d59516d0d32a5411730c3ae615eb7a6a054932468855b45cca39872ee5fda509d09d604d0af6aeb3a358bd95d1350bb2a4c58b995b2dcb6b8a2de2ddb104f8ff2fe65aba504c39522c431c5cca92bc5745a54718756cb71870af13aae97626a26a4e986ce8fa15d51cb28c7ab62bab1827c5baba1da276ae97631c3b466c9daba6086085b93a16f7047130d7b2841fe3cd5d030d631e42eed2aba177574a093a5b85796f0db16eae8c334c30c25456c5bd7330cc14d4e9060b0e2bc61cc78d329c1da6096e30e182769760a75dcc38748c12ec12abe8af07128469c8b5bcc350cdd 0x5223))
(br 151
(k 9 14 0x18319ab28de98f16562c5e57d1b361cb8aae28eb484294f3225e439cc10e319ec584e8dd3a45f49958c3065b965187062c976bc72d872dc73aae30e53c5f5795a439d532decb825c9316e61c738c8b062ea18e65d8719765432e5b8bf3b412666af21523b4bc8bc91a2f21dcb72ed571872f2b4819aabaf2187714604e90c73046e86099ab896953c3b4bcadebd82fccd1da18e55c23c509cea785786d2d416e6485b8cb302608609ba1ba1526098e4c86e8a785b916648a496a30e30eab94921453c10aa799216e5a95e0cd5e45a8c09da60b8a1ce2fc769a30a996f5e476b3616a2c666a821a755d875d56d17715e5f8af61c61cb759451ca1ade2caba99205b992b28e730430427c5d8c91871825baca6e818e2a460aca6e8b285bb321496c45959d332c38c3aea0b761d81181644c92642dccf2a62d2778a9a8615e3a57b057af6518b195716961cb732416979417e2dd87674853341812765ed692ca649f61432bcbd8c7176157324b717e4caf21322a658cab94a2c41632dc7715e6489d1531532faab96304a932b295216e668ab9433162d25c455c73952cb8255652dcc130c0af324214c726c66832c9b30461cb297b18b32234abcac630e1923357934622630d9755cb70d8b3261c30e664c9254ba93d2a438c5d457aca32c5bccf19a1962ca6798254d432d51d 0x5223)
(br 171
(k 9 14 0x6d8b7060860af25742fd875b472c6d9a615e2fc5746bcae97327dd11793e4b751c1526d89d2e4588b51ba5b8374b72fc2f6c78bd97e5b43b57f0a3afeae8b197b0996ad4f0ed5d4cb0cb1a753c29c8f34c13e2dc27ca93b435e4f8af5742dcbf08b1265e424c8f63c538b68cbae22b6bea9e609ce09d33a54c2eaa99820d318660a76061ab62e6538649c6bb98f2dcef0604beb621922dd5d1742dd790c90a93945e4b508d6746756d0af0b73955d1c4316b69790b70b75e4cd5d4254b694e2d46d0b52345e4c3019452af22842e94e6685b854afa336b68bc99aa785788f0a315930ca9942ae9826786c45482ddb11524c98630204699e50af20cf5e46e94e60854c6093e0b29825b8d89992f2be8609cabf830d7f0c35dc6ad530c166cbf0951ca67aba31650c264e50e518f1ba5dcb70a19ba4c9521ba57458d7d2c45f46c49d302574b69722f218134a4a89d0a73757d2da3625e55d3054f39d1917b1872dc5e4b79a62ea5bc2ba74af20b7574bcb4a5f8698c586991e10634ca5a867049e90a1c4bab2a17150cca8b196e5096a1265f42545a8e21a67496330c3cc12a5a96e324214e95e43242321924a9422fe2fe4a91e608254d33a55d33c1322142fca9654734b52ba04e9732855d17f50c479825e4e70bc9862c44e81f45e427c3793a74aba2865ccb709507d32c5b89d30cc90cb08b146136b99432dc2a45088930ccd3bd1d 0x5223)
(k 9 14 0x14624cb12145286393a1823bc304594a4b4ab186058751cb70ef181332274b18ae9827faf61b62a6bb8c716e18716a23abc98e1923022fe6598eaea8e28e67b2619328e69cc70b18c395d28457b265ba9e29658c6545b5415dc2a6c89cd33a2a6a0a8e0b52827f8cf1deb78b69da2fa16f54c30477a8e5ec5b8779872f265c304b73fd1d3a57502745e4c131c2ba6094e1965f45b8cd5dc464cc866864864b3a8c93a16e57831d1913b29c5b982bf8a596f5d45bcc116a32466aca574a585f86099d26c5984daeaadb0e7f8604c70c72bc6085bb0e382304a717b39c1ba608cb1353b4648e22ba30eb690a2da698649323042dce931c39cbc8ae9772de594b6b7a34ccf64d4f14130e57432c2dcc715e15d1f4bc8e933d932ea2fe61d6d51cf317d2c62eeb4865ade30e165324698a75dcef14f0af33c14e678da2742c625c5d56f13abe84eb3a6486096a12e29c39cb2a9e29eb79ba2b2186b194f3342e633c608cb0c12d466aee63c2ee648d298230c669790952d5590dd0bb96e648bb8a7186608bb8c12d45dccd0cd1bd2a416ab1aee2ee60b2e17733460b1eb286797919a0c1594b518619d304a75bd1d3fd43 0x5223))))
(br 96
(br 115
(k 9 16 0x2ba0af33e5fd5d3cc51d61047979166b0876afeaf85c88f14215e62a9e12614e18aa799631c2a46993e18a5784991eab8b29752f217523c59aba2be15f575710c7ae2575590a92bab28a1af20ed2a5752845e430246aca4f4adaee53ca387f0a1166548d32beae86e8afabab48bf8b2a5e57d8d6fc574698ae99d5eca185a94f4d433c97b1a5d59315b17537a1f657c59b024c4a907d8b32a57b06e99956439aac93d634b4a862ba30c2754f2f29aafa888ba9790c529eb4818a34d5d2c25d58b062a9eb49220c7aea658c55dc1a6316d08c5574b286297b5842eeaeaf22b663cbbad20f926a4e95d5d4b90deb3e28e2eaab99e2ba5eca1afe0bd4d58f062b86a78ba98f1da2359906984698a63d575a5590a10b315924c51cce91a09798e498979664e8369da628ab8cf8aea9e63d5914f59427d4734c316538bb91e5e4564ae98a5d459859b1e9ab02928508b31bf25e7d95d0a11693ecae9522ae14eb081935a4931669795d3ec13a254cc9261694bcb349417d49569047aaeae8abae231e2f6be95d58455c97aca5a98a0b519e29c4faae6983582ccc1ac263cfb2ae2c229cbf8c6aaed18d1aea5755f05a8cb68c284fb24a1594957507db1a30cff50d1d 0x5223)
(br 119
(k 9 15 0xab89183d99e63850a6e0d32c464c9f17a1791425e8ba9612aeae8bc92317750d7d33c55c54c529422f4b28c3a866694e13a2f4be81b634d59246bc8c0ac253d8d1111592f417ac097d2eec3aea0cb2ae508b08ceaea55c8f18aae9320ee29ca38ff25e11120c6995318d50ccf3ec5dc5a5432e659461c5f4c726eb092f0bb95d1dc192bbafa15d2fa4a89d0beade2748f31c31ca114e15b5dc56d2f14243a222ee2f21e87114a3e45f55b55c58461d432ae669860a1b1ab29612d21d1574c798d3322ba2745a4bd16963dbd18f33416548c6499abaaee0659115dcb986794e0cb5dc53b1e31c2debb8bb99e4bca998f55d692c25d4a50950bbb0a4e8c2afa31e6744e8c78ceb3614e26c65aee14229d650a727d750cf1b61b6ba94731ed297a2d26685d49d19acc8a39770cf28e27c5e5532eeab8a399d2bc6585d5794442eabb94f59455cbbae6aeab207b1750c7294cb0cb0bc8fb5d4d327d470d310ec7832c870a519661aee2d25952f0b7b2e2ba595871792baa3861aee918be861b26c98e25cc835dc5641b57d66c5942847d84294e41b1e3862d2c7b4231e4f9062a44d8a314e32d470cda6e196a398f15729ebb94a06d29cc505e93e17a538a519aba865d6f48ccf60525 0x5223)
(br 127
(k 9 14 0x1850c09bab29691654743cc65832cc569c51cad8c55fd5d05dd43594444ce829d8f50d59159286bc84dc594b568c5382f4c726e59453af261c76aea1e659497b02508b29731696746152f2c2169302b097f25e2f6674c0965366ba98a15b5d469c60caf17a21a65ac20b95856557c5d5351612ca2d25943f8b4ade33cbcaeea184d54f2de286af94f2f29a8a914e57c53cb4872af2a1aee286438a795f31c4d43cc3f94e2a4bdb0e88afa15d33a7996525e2ba302d2ac234e1dc5cd4717f2e663863aca29c29d615ec5a4ae8aea222f6b295219d59460423d112f22eeceaba2bab0861865ac24bd8d4645e456ca78b998b57429d79445350b998f6345a5651ca0bcb1e67463ce5332ac8578618776340eec699eb283b81fc6730c5a85e99eb48bc8bcb322d27294ebb8b290ea1b7e05494e595790ed50c29d870cf063d8d50ca726ea78b088697913aa18444a72ca286658a111ebb853b0e4dcc307717229c6595f11eae8548ed314cd 0x5223)
(br 103
(k 9 14 0x286c792517915d694b4a22222494bf9a76041612945b1771c46057917959467c548951ca18d50cbd63ca711108f336c9892849ac224ab28aea22d38498c35fc26ac09651112caae9e6638be8508c557465cb0850a22142314cb18e768518ae95231660465a6a14632cc54943169285497218128462aba2461ec1ec9f172bc8798928f66394e0f60c51ed733ed471250cd4445f4478929792223b8c9594494618ed22232e50ca989308f2d4444c359487092b02a38af88eaca6043025a8ed314c74bc604604ceaba0fb16ac0824aaeb025088e8d9aba63cb999d2bcc50929264bc09323d2515318697b2e3cd65193153044b3a3147b31e1265188f495351612ba18ab98ac96163c29d9d03ccb9abaac94231a24c093604baa4a8e8648f357565465370ae96528430d350833142be64d5d14318abe8ed1531232a62a66294376c11e508af63d250c78f346465cb2a4634c2ba4a98a2fa31ec6a86a7832c928f91c432c8f09f2e42be2f47caf231a388afaba509863382eea9a4a0a52d48f1da16ac78e918a24c18ac09720d327c528b523c23c5cce918a50c5657926d251592ba5d418ac0aca23250cb515d2b276942d18574e90389d2328a18652842865091e1429b850850aba5f4b2af211a5c9863b8be88f0be98a5a8be9da30c2e434c9508e9266285fc9f2ca1d2a78c526c4649a8c5295250618c565c13eae96546424c61abe0c24d9426382a4bd1431dac98798c50b295365ca12beae93d0d319d4645f0a118a2ee9a95f286be84a8ae94318a50a3a0e234c5748c94210a2a44749508e9261ec348da478b4a861da2f4a18a1aee10a2f51d5d450c8c94a0d2574768aea3a62a4a23230c2a4a30a120caf8989361ca0ee8c89b152a18bc98f0772a4d3093314cd29d57 0x5223)
(k 8 15 0x17f18f36c3747dad25e4b8961187181325651dc3745a9790cb49424cc321c186b2a6e9784dc6296a0874dd2551c538928932f24dc494bb2de24aa38a755c126ab93714ea795e2fe2bc07b64cb0a460cb93564d230c38c997f65d813cc5858327c24a918db0bfb02798be854aca5c51169d4f0cb8a71791355c4b297d48c5c44d4cbafa0c93cd6569d4f09f34ead95355c34e34e55cb289f48d4f17f60c69c4f9373cca9ade2ca302628c096911d18ab29361ba30224ab0969475194bc25e5d56512f6045f4ba85f4bfa1aa7a2225e5095757c574ab8ba9572d2988588af6cc2ba888a9aaecf833aaeb7e33a2f288b3654d5907d9876745fd5d4744d424c588cb1e62e65bc799231ec7f157157196cb8574cb17955d7b1252ae9a93e2ba26a314b50c98e92f57924a578919bf1425f55f6044952f51cc7 0x5223)))))
(br 114
(k 9 15 0x146bb94f1773bc59456465afa73833c73867898886b0a50cce9ceaf8ae9de65aea0c0abe7394f0a79cea1867a323bd610c799e2643b411e67aba0cf48cbba9e29e578ef0574bb97d1c4cf30c16133aae94f23ce732d5705fca192e61836cd32be26c605471fe638638af9a647863863a9e30cef0db14f24c6193715d282a395e07d2f4a085f4971466184b9572c4cf3a436c618f648c6d8c32bc69c8f0ae94f2c55f058abebf8a7ade0af51cafaae2862ee34eafaba2be5f5a517d4d457466aca2ea634e319a56c4aaba36656d7d0baaee574be9da0c996abb853962bcaae0af16aae8a70baaee76a8e678ae97931e14e6797f15d51c31a5a8768b35f42ea5f4ed29c33c2cd490cf62c1a6dfb3aae82b26996a16a67af2af858829cd316a166638cf5745e4c32bc2c45a850ca730c50ccb53ce70cd09715e718a914631c29c11ac399a14e678bb08331d5f0c718357c9b0db0a7aee678b998e2fa61a6a0b4a9e29cc30be9862f414ebb99a39d7950cff0264832f4538bc94a179162439a629e6585745e8fa17a5399e31a29ebe8beb0e30e53c56d775742fa28d7721c1065e89514abc823cc717d5dcab8de94e4e98677a2218b262505750c5aeab08232b1873b1653d61282c68de94f14f584584cd5f431a1af31c57a323bd6129219a30e4657567461c76b0a5f581062d7d30aa78fb0c5a2261ad20fa244548beb0229e668b95952f 0x5223)
(br 102
(k 9 17 0xb285fcc53cc1b611e6196544448d2509d24a314f353c30e4f97b12346462aae2fe17532c605252a41da6598aa38ba82feaea8e2fec38b2ac68895757c5e4c38be91d6645fcb094f63424c5d9830fe2a57509b1660b4a4a4d8929524e898859a3a24ac0b32262baaf61635a463492b0224a222b19815d5190b114a3b459459581494c54bcc719d24a08c8a14946755c428a30c53cc674ab8a710a2ae92a8615d4642caab897a4a14261a8611e5489b0aea32539474445742ca92a6e14224c9bab262cc0947494c51251462d4538888e891d2ee92952ab80e312628d2565ca94bc55c97828d3712555c4952f65c9b0a3051a92978518aea4aab8979590ed2babba228c824ab2aee2f22b20a96cd6549428ced55d430bb9112d411e5a97955c5394357d7514f146047aca63d25149584c516534e53d430a78b54455f58c2f2444a30b93cc2d45c8a318a0a34949b1710bc9529291e30d570a91710b163cb2a2228ca394e0c318f29d115dc05491e928ed0a75e423cc355d6f05393e26c47abe18f2ca92a9e6999e0a96740b52ba65952142152cea320639da504bb99629c29c8f3157515f0cb314b1987584186bd8c08c0a922eacea32978618a90a12bac386193a16aba8cc8ccb060ce23d870b55d45dd6357c14ebc85cb0e316664b19872be19656d7757430e2d47d19d29c285795d5194442b25a58d08894e14eb2979664444b2ac6146ba8ac888ad204fa22bc8b2a82cc8658ed2f230d631415d57750cff14129e2ae618c3a861416352f1790bcb323d49d2464bccd9536745dd7317763c74c6797f5d43154f5a4b08ab97519653cb9aba29e2d233ccbaeab28665a52ba5e42f431e284bb8cb295991a65759d1993665942a651c67b3233a5e8f609b675770a727d7556433c1655d4cf56457451d5927c2f42f4a1152918ac986199674ba96129581494ef 0x5223)
(br 174
(br 78
(k 8 15 0xa38ab91d0918f632c438589e6c08548cb0cb34c9f0bd91d2a41fcc55fc18a3cc7b0889e65887992530c26a889b62223cc748cb27d4f07f15e53d3717514f0d327d112aeaf98e19723ca383b4bfaeaaf94f0c18d33142b2478c71b6bf8ab97730651caf0478d33154f49426a26aa78638bb57cdd16a2be5ca2215e1522cc3f8cf8cba9e4798a15e699e673855ccb1751931968895717515729e69a4a5e8bb9570df9832bd232a615ea38c31f41f623dc117728e57de50918bb1f461af217528e3e95f67581444564362bba462b2a98bb9592ae61a4a648638af0a9a8e34c564565533249f3a44942f462aae222a78ac9d26d9de37e2f615e15265b3a7987996306e8c95dc31c5e57758ca39872fe30e5fd7b6fc0af5dc5899231c5a8b91d453cbb9871835fcad8d8af2bea2217d32c2fa7795f3a45f4f35d4ff 0x5223)
(k 9 16 0x18151c7b2bc618a79e61863cc8f0ac9a651c9f0f328ebf8d78c3a9e1a628e918c31e657aae2ae30288abe18a34c2325786bcc5a32ba84959917f5d4c50a711e314d355c2ea88abe58c23c1e657869a4ade96353ccf01c657a4a619471e62ee2ca605632ea3cccf4dc2becc865aea11157c5e55711e53cd3033ccb5d423cbaa4a11e494d307b08123caf31417f57ccb58ce7031563584604e90b93022c68c97b0bb306af857cc961d111b126a2f2af8c2a32196132be98a19671aea7f823c6983d95e1a6a79ce3bc2e4b1854c91aea34cb191e2bc58c779466785d4e719d18a5d4cf0bb99e7798713758c34a67833da551c778b1a9e6997a2c61472be2ae6999e0a131d4f17517767434cfb175284ef15f2fe38c5eca33fcbd0ab9a63fc57ce72d5110a10ff1611474945f492aea284cf0deafe07f51caf29e7398a30e18a6789295e5c8678ab98a51cd33cc33c7787798e06199e565351472ae14263abe2ea7788d2e4162a78ef28e6982be3887f936638d32d43cc7f8c31b6302524b995707d594102b2a4a6798a749221ce18a474302674cf0a127d470bf98a738919de17d314ff11d1491f4c95d4186628ab992578c19b32be69c73ac60a12ca0beafebaaae14e5799e15e33ccea8e17f5d4e717d1962fa2eea48dfb02bf862b3a7f869834ccf55c34e63b0e39d4f3cc1922aec58abaee3166985dcb2aae5785196558c4d45f557604cf067aee0d333c5797955c2bd8151c5f4a38578c55dc5d4c93bc2ca5784dcaf6046056353d250cf0cf34c28e6998e07f99631d7515e0e228e32ebf9572beba99e28e1f6779a61feb197a27a25432ea395f2ae1772bc30d81149302ba9de15e12eba8bfa8e61cff1f4c9444a9 0x5223))
(br 90
(br 192
(k 8 14 0x49415e2c69b8d3494495471475d463cbc85e8e26987c88ea3231e4a95e9282f49aa4a5f476aeaab85d5570bcaae578ab8ed34c495370d353cf308c8a955c55d5f1752be34d47444cf0870cc9751a679869a4a67858c8c8b29a64d52319e21a3b461d7d3cd4f0bc94f44465abe11d55c2bebe93d3a43a47b0a915734c9a8aba7a888a99e615e65a8e63833cbfaae1853b55f29e10d5e4a79e61751966295f58426cac91e31eab94704a95ebf94f09533cc519f038aae67858557095594255692b6c78565692caa79a62b29aa4a15e4d40a73b45caae6994f0ed0cb5f55f444e710d0c53cc57c629d213a15ede9992c627a64864b0e888af935065a1a5f4c51c6ba9fe0518e333c65aea196152638639ce0bd3246fcc72bd7b0c319230e34eb197531c444cf57c1c44c961054aca6b5251da2c615e929875f46b57531429259433d251615d51d1bd634524ed4652f 0x5223)
(k 9 17 0x2ae444314699e62aeaf8b18a718e1a68e953494475650929a65e93d092b32beaae0315992548ca4abb95f28e06655750d7d444cf15f15f55ca78579570b098aa79e6196a18bb8434ccafa628c79a61a631e57a9e9282a57d444e70b28e750c2fa64a222c6b09fe12566462824a57b4a1255ec2f5430f93157d30ade888b5a12532d8d18f18a0c539d250c5afaab9654752f0f315b1e617a17abc823c5098b28692a3a5f5570c58c597755cf30a1444659da0a732c564ed57ccf032cbd12556c2a4888cb3b456d1d33c15e989590d35bc1874c55709b5649f11115955d5f125474c751c46457c4c4af98e50c4751911d2a40fac58b91614749893e6488e97b2322bccb055d97125474a916516562cbb8bb9da8c85dd65292a199e19e2ca5a57d3152f08f0222ac9da1312fa27b46af847afe6589f0f32bc58c8ea5e12f2a44bcc503b4b4a1a6591157c9a98e14e23c51c9f086a223e55f34c24a8e849497971262628fa6342866597a0d34445c8c519650ced33ce709a9d214e284cf0e731464886831d0d1522e25e942172564509da658da897a622be50dcd0cb2be3327494325ed19872c2be8594c914732ce33fd75 0x5223))
(k 9 17 0x1111e61964443152353c4455f12555c57cba8a09e618aa79572861ba88850c5ea9e11e31a2f54f34c12a0b965c4a8a755c8f3152539c50c17d30ca78fb2f453cc9444157564c918a19b55cdb2a6057b7a54c619921231866598abba4a7782866e8c53cc32c374f3192ce81f6ce9795f464a22196ba9fe23a5f43bd110c31ba7d9792820bd5f45f4dd18a6154f06745f58123a17ade9ce6285e98e286314294ef325254bc1316354f0cf29e435b107f8a732c6787f9cea183754f057a9ebe8739655043fd9d0c919d5f4c33cc0851ce579f65e4a784744e8e261a5e0bd2c60f52f49d0fb1bd1f4c95f40ff25e7d97ac6a2217732415e34cbd30c6d8c502bcb90d32f462aae58ccf0c518d33c33ca753c06f57d1f4af197474c919e1c6324659632f462a5e2ca55ccd8c6a5e31aa998e9284c97d2823ec3242e4594cc9693157d49436c181494c398abe831cfb07f843a5e7dafa2fa929923e85cb1a0e731465a1a0b49653ecc901f52f5a5252828e87189b1a625e6789715313e63a220cf4447b0ff28c4bd433ec1b6c394e5e439c47463a8e4bd410bb99e51c77897a820bea5e678ef5a44dcb1af216531e48d5728e3bc97b029297a0315812ee494cf55caf8605251413cd471531773cd371572be638ff05dd492c6678c74bced5d4a9 0x5223))))))))))
(br 114
(br 153
(br 133
(k 8 14 0x34cae8bd1595242ba3165d4cd1770af62d591692e4d355c2ae2be16e55d591592922ba6153953caf36d370b19574fc1395bd730afa72578a4a7e2be4fd57564c70c11672aec78a19392eaaf8a19574fc4fc568568569a2a189f85ba7e2cd935d4ab9aa326176ab95d3042cc2faaf957304bba72578479430b72faba93915f17d22411ebe9673042f459d8d4fcb958c2b2578ae97d0b9305390609690c1574af0b95f55753c50c5dcc6b16644ceaea5a4b395d4fca793951459c1baae9930cb5a4564c155c5a4ac9772ba0c15f5574e455d5f44ce70bea725d4a18b78528b993614a57aaec99850af9ce272b78cb19d2ea5cc6bd7955cc10c69ce1aa2eac99432ae578a516e2ae66a7e1690be99abc9821435a4a515d4fc5e474b0aa785253f1ce10eb998f30e18250d4f514ef 0x5223)
(br 137
(k 9 15 0x11111e52465869aae6d85e55d15f5fc57d572ea31c4d455cbf36c1aa478a306aaea6385bd111962ba638a75acab9a6a38575471865dc53857abe1750b3524aea322d655cba95d57cdb0db31d371671470c9acec799629656498abe28e262af9820af16726257af2166d38bc91e32d5f52c2be64d594dc2ce5e55d2b2167575690bb859b0aaeaea1752ce578cb64d4703048f16764cbcaba15d23c5e5931195f56953d110b48acabea587c81965ea6254854abeba8c4b26262326ac9756942a5950c4860af2312b3b661baaf9775740c157465a32beaae0a2afab38beaba0d332e5798f564ad823d8f17ebb8196b38bb98323d5d0d315d23d852fa14e23d7953c34d574e4e717314f17d2fe51c53d5f5a423c5dc60b1211e28d472d60e351c63afeae95b0a52ea31ab497d17f17f5dc62cbcb12aea9615b30ade8448b3574ba826d5b5f42a4cd5245dc38c6d8bf1662ed5f15f26d59444574718574c315b2ba5fcc726c31c624ba98256c5fcdd4d438d5f3a42bc32aae8bbafa9a8ac98f2eebd8615692ea52cbe8638c1575891631ab574ad8c8985564bd047a9e5dce74e4ff 0x5223)
(br 119
(k 6 10 0x32c668cb1ceba98d15e6a85d53f0be95a355690e7304354b755c15e32d470cb54c73a8a0c116955c182ababeac9862f255d4f 0x4444)
(br 127
(k 9 16 0xe928613957c5f451d6950c4e56307499519a3059d16eae95e19d294ca98d0c728e0c74c4c497719aa5aea17ac297d19d17917716616e6eac657ca5afa1954d55b05499aba85f54f615391870638db57c6683355f2ed3f17b0a71ce31d5f061aee4da961c61c6bb854b2aa382ecada7e5b8618638c361436d7f18930a5b8bf89b18928c5bafaa786183057932e39d7d17d674b189d3225e4c31662be539971ce19158c6696ec6a86b48374bbafa34a152b7b0a19aba8c48548b7614ca97519ab185d8bb97e21c69ce70cd1772ecb756d491850b75d42dd7d0951ba6142745e8ce99a2f66148d06e9854dca79865bb4a0618c71829c8634c3334b7136cb8668c88b32f2c685db0a17723c2ec5996ebeabe2ee16e2eebe9a214b5f4c119a0d2aee5a57d30d4356453cd38638b151c62419c2fd8930d7718914f31263b2e11618930ade82cccd51c73af6468344618fa3041f49f9472cc2962cca79864889f8c1166669520c35dc598598d099937451c5dd5b675bd19d166488bb99d6553517d17d2cc2f4e313f2ec2c45999aaf8bb8adafa5a42ac5f4dd34aa78bbae657c5dc39d830c76242ed5f4fcb757511 0x5223)
(k 8 17 0xa398e4dc4e4bf05d95a0569aa2dd5913f514b90b72ba2ec14f5a58d2fa176ba869aba32cb91692f20c153d7d1692ba5f55915d5dcc355c0dd6954f0be98d1674fc60ab229eb4863cafac6ba9720ad4fc63d7729ea28625692ea2d2be82dcc99676342ec265a55f45dc675935d5590bb1670ab5dcb4b26a28564b49796342a57d0dd6954f2bd430ae9ba5a412260afa1b6182374ab2cec98c995d2cc31eab95f2ed190b317646836d7d17d2ec634b32cea18b498515d59cd313f0d1374254c12dd59064cb30b350c23cd30bb2dd595dc2dcb18ac847b3e2fc2dcbeaeeab89c9591775756716329231659c4786096eae860af21a550cc28bc8b75755919b2ba152c2854b2ab4a9e61828e17e32d8d37a46855ca193f63457d9d2b4234dd5a4634b39931852dc6359d32a1da2dc2358d1bad2ab215a675792ea98a22738e3 0x5223)))))
(br 156
(br 137
(k 9 14 0xbd836cbe98f55d0b0b78af185594aba1614a2e49aa9e17a36cd331c36c9b8d32fc418a75bc66cb195e21613665d6325c4d44d4c9b02638be853b1ea58c784797a6986054f17331c54ca795252d370aeac652c1813a45f45f56f5e4a30bea96c9a9e34d770a58c7065a6a578568af34d4f59ccf033ca312e1c6538ba96528a5795210d316ab8a7853ccb30eab8a795730caf19e2fa6545ad5b0cb09319622d6b132d78b09633025948f16663a169785954b18e1261672b257829d6552cc30c32cc594a295d2ec2962968896530c9b04ca9e604b298ebd8ad85a4bb146c3856d9758c30d7b033d6328d4f0af17b4ec65d6551433c6196552ca90ac8b3976bd8c397714f28c5f4889862b257ade12e32a5e51131e29ec08af58c2b6564b39862f267a962f26042fec0ace63a6a7f8a788f14f4345989aace172bc8b50be98953c17a4baf2a586194f0c30cb53c975ec32aae89710229c4999630c6d95205dccb53c9714e858869790db2ee478ad97e4daae11e55cbc8c355c55d6728a2aea795211e1793055742c152bca9608f58c186a5ace9a80f62b4c359ca785e8c355c3752f15921626cd5059d59574bc982bd95e0dd172a784caae17959c19e479672f256d4f4d44d429e4d9862b6c18ab855c9b53c935ec58c6fd7b2b655c7f060aae8598e15b63c63d6719e17914ec7aee16308f15a32d6761431cca836d9308f6156943455c55c8f5742e5791795154f34ce7 0x5223)
(br 133
(br 167
(k 8 15 0xc30b7a6e25e32c5dcc31b6ab93f1a6578698c7ac604b996be8c30e34dc69aae19518518563c9d95717a5c8cd34c55d5d0bd36d3f2dc32c5ec5ecc12bc182bc8bc9461b32f2bb95e097182bea86ab93f3bc1f42dccd14a14a9a8a98578478af25d6327e15e69b021a616130a52862cb728657ac6c7865c08363cb725d6316328ccb04bac628c5646d8b716286b2a2b26cc69aba51410d25c5b1b322c32c4d85b906b18b194328d7d2bc15a2f465838c7d2bc17958c9750c2f48b0ad0fa51afa1621c6136b18a35f42ee7188b0e32c622c51afa57a1a52828c3e8369161461b46592e2b57d17d574294585352f4c3022ca310a7184297d15e4d81a57d2b416c6988529ccd55ccf0b18be99e36c9727e17721a10d25d7b34c34c2f46996e5f5631690b56153f2e44fc4fd4302e4d55a49fac60b958cc119e15a06b25cb708923cd32bce7 0x5223)
(k 9 16 0x2ec3bca30bb1465b8678b719d3bd5d12f16b16e16ebc9de3262ba5199e32c55cd329c25e2dc294cf55cc304d84d8fa55c2ca4d9166781f5412ba5e4c70698b2a829f8fb15b27e60421aa0ae65bc594b9abe1874bd5731c5041b69f8c12fa7d83053f2d4ab9ce5c89781ece72ee1ce6092357c66863c73866acaa08b52ba9f8458cd30eab95e15e32262c59438c2b8af91e25e62c975f49e99eab86596e2e617d17d23d5733cc730d6302b4658d355c32cb5224674990cab8232abf98b30a0cb18e868bd9664c84a96e7498b1665f4ba98209a55c46b3aae860860a6e26e2c632ec28c9af6326bfa7e15ab798e34cfb0e709b869a7e31c29d5743429d7d65415e39c5b95a26e1ce30a63a7e869f62ae0deaca55cb74fc4f4ef5acb90ab99e19e3bcb71652ea574ce98e2ea0ab912678c71de1722accea7eca8ab867b3aae8c129ccd0af17331c2fe5ccc599e0cd33d7d0cd5ac33cceabaab857433c34b2aab8246abb2a67c55c63aba57a6e61ab204b996b786598e18e5dcaf16f61c304304b10c12dc5f46457730c2dc4d8c3986ad853856af22f22f2bead62fa29c5ccbe8835ac9b17d5740fab595d14e668bc86f2b232a5287c97d23c60420d730cbade23d7d1dc0fa2349732cc30c09730cfae6be9860975f4539735e462cb9aba2f2d795e67aae0d1acab196f1632bc33c2bcbbaca2fa674b498eb98362beae62e661d9d0b58af33d8b17719e30d9155d2f0478ca94e2b633c9b0af5745e4be972ab9cea2813269b2a30a5954130e1c6ae8bf820cb715d2bc2b45c8b334d3f17d57ce70b195738c2ae579960af30c970c58b2a7e718bb18632ca74bc25c17a14e66860afabc84d5772f256cc317932630cadabaab8574d51723045dccd17718261af630a5753f3bd3b 0x5223))
(br 145
(k 9 14 0x5a89d80b65b8972e46685b95e718ac8e331c67a7e05cacab1855c7dabeaca6e0af30c186ceaba2ea7689e8bd19a1732ca5caba3ec274518d309d5eca59862fe5cc2659d13730c7d95eac825d6f27e12e5dd7b4ecef15f2f62b6b18b1ab22be9f861861b0e13663a962ce31c59d9d30e33a30ebe8ceaea33abc8beb02af9630b396f2f67dab216e61c31c3bca35bcbdaba5785ecab1672d2678678ab2d45ac5bcef18157cc70af98e52cc3057d8731cbd8ac9762ba33a42a7e5b858ca59861862dcc38c12d4182618b70b72d4c724c30c58c9fb620afaee61ad20c35dd4316319d4fcb70c133a5746e8618b73357b0c396e6395eb2811e1f4cd5dd6933d792ecceaba58cce87d1435d4cd5dc638d219d574c291a063b3a6155d2d6ac8bc85dc31d9d57d7d16b61457cceaba2ee6755930c52c18e9a8a5af62dd672d658c2c4639352faaf8638b72d633a4cab2c08ae865cc330eb48b517f5ec4fd6b0a5af22d54318e1764fcb18c716a5baca5e82bcdd0af08d2ec166ae96e668a34ecff 0x5223)
(br 136
(k 9 16 0x58d790fa5ecb38b19950c760cdb28618229c3054f06e98e53c990ab1a60faae96aac85ed6712f1692ba869671675e4a195958c2865e5631795dd5717d09a98e0fa30ac099525d631ab0891bab195e1675f4ac97952c564565c12865e57b53cc30ae94330a6185bcc32bace830d7d0608c397b614ae97d30d7953c1963e8abaf233e5ec2fabcaae61a76778a519a0b556c6256915b57c638c196753c09553ca30ad9865d853d3560c28d4314f31d6f02ccbb33c16abe8dd30aa795d25db10a192e2861865e47f38d9f0bb19e1435f421a4bb2a614c305daf21bac296eb485943357d32aa18b52b257865c5ba9e0dd53d3504bafaa19460a795a5b8b32be63ac60a331c65c31d890bb57d8315f15f16eae966063b2e5b8b3b1257d630b2ad2a1a7e1872d45a45a559169594c318916a31cb4a9e0c131c604b52d22ee51850d6917728c638678fade831d352942caa199abca9636a15b595ad1af32252d7d33a34653d8514f0c716a29e61afa18eb5858d8534aaeab230a5d4a514f2b614358c638cdab2868adb3a28653d7d10d18e67459aba18e5fb2a07d2ec2a4e30b714b2a40da568ee1f471863966618468a92fccd5ecff 0x5223)
(k 9 15 0x30d375642dc618c0a5ea795e0bf1a69fa761696f4be8574b0a7e5a44485699eca8ca82cd5d2645f44ca9e32a4e84c96aac834c2c4ab53d810c70b313f26d7b15727ea18ba95d2faaf86d8c998e3f86155d17b2aeca9a627e6f45ed5d0b761457463d9534c16665afa2a857857afa12650c6d8feaf8b357c5998e2b6ab8970932b231d3f26c5d42d5952f211eae9a616a097204cb2a5630ac93f17755c29c498b75a42d55b34c5e434d692ba1a6c297d25c6d84b98ea79721a60b715abd8995642e4be8afab26054b0beb2a2e43f92f302306286ca8b3afe286be854a5e57c930b915a0fe549da11e2b44c9b630a34ca18be95d57d5958cc30be92f2beb1869a7e0c3166374af16734c6542dcd34fd7b0d31b62f24d84d97957460456d792e4beaae9d9ce0b756cbd9592ce53c12e31d7b58c31d4b05b98e4fd5f18916750c50cb71412ba61c5b86d98167c604b50b731d5f0cd14b604acaf627e286a58a5ace0cd61cc097957cae84c9435659d2bc15e16a25d430fe2d257d4b1632ec25c2b24c85c8f65d82ccad2bc5baf6618172b4a966d89f85c83f95a15a4dabe18114f6542cd595ec4fd832dcc739c2f6304304a337428cdb1761522dccd4ecff 0x5223)))))
(br 159
(br 127
(k 9 14 0x1362be678c08cf2dc31cbb02dd5d2d216eb285da76b59822be304d2b1a9d8b1344af0af6042bcbb38c518689660e62ac518bb97632a605892f6b996eb085a42c2d296e16e2ed7b0b703e96e5daea6885b99a30e34aad85dace1dac098e9782cccf0cd2acb98564d12d233aba96519e19e1c6bb867aceca95e1a20a79262bcd159428d732dc156156b395e2dc1d45b96616e539cea186798d0bd19eac9490b319eb48675592862beae9822e615f5a44ed595aca4838d8d16c5997b50cc0aca574b716919e594574b2982286594ae96ec48678c118eba833c5dad60c4ad6a4a7a08d634ceab216b525750cf0fb31ca78638b717a5aaca74a4607d16a10a5399e16e50ccd06c4baaca0b72ceacb1a312ae9a203dac65b8b1a86678286c69a2574ef2ac12620d830b713ab98d799758c2f65b8931063f84c8a728c16ec18a326cc70af85ad5f5745b98e19525c564528ac96e235a5152574d10b395d2a4af9430549a25b99e2d229c14a5b98e669662ba29c0c7625832e64d8b38c117a07f29ccd2a453c19a2b56529d4336c34416ead9616542dcbbaba5ac29d3b15f2f6668654c69752b22ea594ac96e16eae9a216e668274b731d830c70d12dc18e137654d114e5b96b5cc4985b8c728c57cbd99ad18668a90ad18b31a6896e09716e4dcd15ed632ed11 0x5223)
(br 119
(k 9 17 0x48cc99d25c9a531a584b48b58c8aca2cab0a861aa2462bce914ac28b08579d2ae8b082d6ba8bdac216e5ad651755759d0a0aca30634c91aea2c25cd5d47c5843456910b595435dccd1651f633450c594675492c21732dd1f1912c25254317555ccd5dd950579d22ee2162165baae0ed6752f076ac253cc13342c26692f0cd30474972c08c684c82656524c354bd0b72867385aca7a16ab9720b707d07d5d4d5574222ae85baae5841f43063eababa9a230628c699d21a50a5634ba9a2a18c68e953c304a19233ecaf0574b59aa216326b59832465b857982ce85dc6aaea4785941a257b3a85a8666ab229e2ea60ce719e2d2574ba8e904995eaba8e183156bf861cd1946322b98d31c6ab8a39d250d7725e2ee2756b014657a8ebf83a4a35dc51cbbaea292b592f21c574978c11652b23eca796b187574d50e315d64ccf1570a76745aca7a8666a16a28519d537e30615e53ca32dca18a392f0fb3545596b64c2d6c99a638c274cd0a3053aea18eb5b2634c874c42d6444abb1a51413688888b265acababa0912dc25cfb0bf24c2dc48c9707357464cae95e4d8cf97b28a2b2c68398af2d648d5d2acd50b706a92e2bc7d26271842cd12ec17f29cd506a9c6ab83ea5e176b099a2d63a4584b48b4aba8895734d3b 0x5223)
(br 133
(br 157
(k 7 11 0x19d2ba634b09a25b857828c8515d14f20c732dcd50a73342c23e92e71830256557157574316b3ad20b4abaab8ab96961d9d0ae9d2245892dc28c29c62cbd9c318d5a54f28218b5a55d2dd6134c55c1a6ab8b097f35559073083584ab8568ab94e31629eab9722bcd304895d584b32dce7 0x5223)
(br 162
(k 8 13 0x31d4923e2926785386796e38c38cb198731d5705bb1a13a6389716e55cd31932ea34ce70a738c47c594e736c2c6ab98e568ab84c8c11a6c08e74f4b90a315719319355cc0ad6638b59572ec31cb59572dc2ba7485b9935ac5ad43193302ab99e1aa60c5b8a1b261931f66aaea739360d528616e498a194eb2853ccf0a72dd571750b494ea1a3e668c896f1656045dc5d5592d22ae326a1aca538c396f16532ac9869b025a8979f61d2a085954315733438d8153c55c55d9d574af 0x5223)
(k 9 15 0xb29a65042f4a09b615a34c5a42bd614f4d12dc2bc970d10973ed1f05b8b0b2aab8c08c9aaeb598e0db50c63ca1ac215b65557068993302b09572865b8b093d304e71690c716e688b48d15942dd410c15742c2574b296e1a27185756933c34c63d650a50ab96534cb72d6b08b5aba53aee10d58458429c63acab585babac099a1822d60fad29950c5ad6ab855c71ad631d812dc64c2eec696532a16eb4a8615a4f56118d55c15a7d84296e6557539c604434fcb3ac98c9961634d50ba969354e31930a739d4309131a0b08c2569a25b8ce8bb891674c2afe6a8ab98219d07d694d5182ba85dcb709133c609d2ae8584bd9690e32c21ce58593634d12badf8c98304d117208d304ad584749f657833c2b4d12bc6046fcaf19e608a18bbb3a286ca8e9132524345573465acb7294146678ab9a216e344c70344b7182ababa0c133c34cb70ceb2a1dc2dd5d55c2dc9329c50c1a65b9a2182ae95e66ab20b4b0a15955c302b097ac696e0b096725cd310d30a0c0ac255cb59a6c68185185612d66997a2c247cab8d298d594db2dc31a2f5a53020aca1a59cd355c2dd7f0b706125d4339cb90b08b38a347c584bd634584b3b0a6785aca18594d355c0c215a6d8d1634ae86dacab096e17a24c16e55cb29a68f94e09b15a08528ca76342eeababa15a26c53aca6799a0b2a1a7188f04dce3306bf8bf9460ac9c658d7f163306b296e7484dc574a338c61c5dcd31a51c6bd96e58d611612b22c636c214bb9c62c6668c39a6b28e334a335ab1ab322b298b2f62d2b1866cc78e3694c0ac21776ac34d8b2f6acb1a18b38d5d55c1776955916119b2eec6ad21c62fe5dcb73062d2668bbac231a33591595432bd4f 0x5223)))
(br 125
(k 7 14 0x8f853d8931c169634614bd0db34cb913157c1d47c8afa622b2c98bb8db28ea28ac85fa7658cb295d5fc53c7386da624ed8926c29d3b1a65393614526d4717b2be34c910d321c2ed672fc4c4c75acd50a51ce2bc18f39cb958c0c7634b90e72bd5908c9ce1465f815ec6a3260a76b0831c58cbf26c28a2fc5796736cd32be74853c305591b663caf0c78fe558bb94529c63cbb50c15f2fd8d2ca17e39c57a625152f 0x5223)
(br 113
(k 6 9 0x19e31c594b717b06aabaab8caa8657ab219763463ccbaca1aa57857b1eb296962415e63d6550c05b95ec4aaeaea9e31a2d25b81225a5892dc2dd8159419d2dd575753b 0x4323)
(k 9 16 0x2ae514515190c9aae5ac6255d26c574b09570d5157594baa8a6984d8b396b2d22d660d6553c16153ca50a7aba5cb162ba53caf2dc1a6b08aba8a29e34d653342ca5acabb262d2a58d287f2e62bc6946954f2d6398ba9733345acbb2dc2aec49412a4594ab9690a3a82ba9a6988a38355191360d52cab09a65387f0b9afe64c584a30d529c870a72fc31a695611a516b28c122b0b1a6a8b58a79416356528a34ab496e9d85acb714506694f5156529d430d31a518b5ec3551964c31e60cd12dc60d670c99a63265b8305932cc64d6305babec1aba16311964c598c59772f669a223045742c2559a25bb7e1a60d2b3663cdfb2637e5b9a232a53a8628658cc18b71832862864c821a4db2650cd51433043441ad832dcab0991611952d2a196518f56459d812b42b44996e69a9e2ba29ca790a569a62fc634ae9a2488bb06db1a0d35849119d564345690489a6ae9aa0ad29c34c5396e2fc53cae95e32a594ae936ab85998215e16e5da5e9d824cbb07d16926c13656aea8c8569a629e16eaeaae4bc26c5a82a4af1652ea16e2bd5964cd11da136a7a86a282d476a222ea0a7434d52dc21a8892f2a4608594ab88889b2b455cb734dc11752d20c9956b29691a6a782d26a9362ae2b4d30d32dcb512f2eaa08ed62426c14eab864c5b94e2bd6505b96ab496765436cac9452d2a78655593b54309b1593b4a0abe9888fb26574d32d2d297b4ecc082ba8fac65ed770399b634d8b0ed56418b2cec695d34d4f0911a612e175564d32b415a48969564a29a23b416563cd32d2a796e1da53cdb50c564b0aca584ac9a221a16e68ad21a2488b4a821a61a648a9e31234caf8aca865a82b4baa320b72ceca94f50d450d30db624afaba6a86a88694f1aa126126a795a2d4434a713210d2dd5d34c6daae2c62ea5949e966514464464ab354464c70c71673b4bb4bc53c1b68c95f57458ced2864f4c12e4e7 0x5223))))))
(br 165
(br 127
(br 136
(k 9 19 0x5fd693162f6669610ef17750d595f45a45ecaf1692d463aca3062c2c496316959c2ed771615f4b28bd9435658d0baa925f457cadac21de1a725d7b18eb28a361c2b65bc479865a4594cf2ca61861afa38c6d8a719a31a678624a197b30c669225a4970c318d23c53873ad22febd9762c6564b49460ef2ca618a731c176c68c6867a864b8acaf628eb488698e6880eead9864c430d690a312e22ccf17f2be6396ad18b08a1ab23129a84bcc70afb025aaca18e2c24bcbf84ba86bead2a782ee2beb4b3a4785a4c691eba8e78c6982c489a8c714e0b52d2af91e1762f66191a16f2ee619dedd8c6877b7a1562ec634c32d4344668e35ec57c634ef2fab48778b4afa5ecaf8c69814d4c75fc634be97b1634d4c494609730c9885193166431a2d451aee678675652fab48b384b8a35dc594bead260a86bc8ce8bb8b5624a79471de61c5dcc497b0c72f6a38b4abe2d2b3bc614f30c5d838c5aabe5394714728c28d870e7146bdb9e1861c64b86196a1674d4c709a9ba26a6784daee5195f0e31a530d7b69c37a564d119a14e6d8c705f5bd3029a8a914e2fa31cef30c1bd5f5350c35ec56cef2ac1b6c18bb0b512e618679691ba2d2c198e15e31cbea264d81de4b9220af57d690975ece35fd5d 0x5223)
(k 8 17 0x28a618e30e2b29f629dbf19e1f6719415dc2b4ce8c114ebc95e15e29e564a728c5a4186ceaee1c633c60aca4b85949769c5a4bb8ac9692bc609ce15e2f45942d25159d312312b29792bcc31ce36c2bccf59c19d2bd6916925c518cf0a31865943bc3024698631c3bca35ec0458e26198e17f60caf0c315e898bb57c14eb496750cc15842d2618669760ab39c5d8b4965097624c32a456c60d691875cc302b0946594ef0619ce262578594e35dc39c2cabb98653a869782ca4b859caf12e3b93730c34e5fcc70ae9a72ca4b847ca78375a5595a72fe6385757d5dd8926c0bc8ee5dcaf0ce618db08b33c186d397f12326cc709198e5dabe0c35fc2ba31a304aeafe5eb56312c79730db1872ba5e4c75d45e59d4d430c5fcc18a3246639de0af59c18638c9715e33d7750ce9 0x5223))
(br 137
(k 9 14 0x2bc2c46a90e24d470c9a8e558c32a655c3a4575111855844d5750b09112febc97531c3b44443557529cd317532c29c2d45fd5d14e51829cb51ec604cb2bc34e31cbb8c49794d431d7f0ad34ce934ec0959165624bc9690c4ace326bc85a8a35dd5d0e0b024d4bcafa8883a4d35854f08f16732c32c5758151d5f33c31e578b282cabcac231a5dcb2a228c8b98bca22222c99754d4cf4dc262af867aba1a617524c5fd472b2af869b26126c49aa33e0af2f2cface26a2ce0d14d5472bd7f17963c15e9a8971352f2b38bc9362ce6999e14e23c23c9b08b11e598cb96732c678635a12f24c4575692bd5f15918959464c33c60af231265831d795fd5d17d2f2b4a9e888658af0a70d5182578c318d2d265abe2be2ce6782d48f0b95e465a8e2b2a79a6b0853863d4714e30cd30bc98f6cc34d472bc5ed7f05f48b11e6184999631c31e30ca91365786d5772b669a9e2f208f32c29d3115e458182769166185d53134d5f55ce7 0x5223)
(br 125
(k 7 10 0x54cef1310e75655f05a4af39d4f28e4dc36ca3818639d4f305611d263839d3107392e618ba82fa61ad21ceb08b4acaa795e5152f0d09935145d5310a512613623d8953c64d4536ca39d20d357c6d8e72c6b089889897630a1dea298612e39d4f4bd1f 0x4223)
(br 119
(k 8 13 0x97aee51c53cba96533c53cbaa4629e16918ebca46578be98d0a0aea6694a286286a79722462ba2fe14a888bbaaebc8b4a86a79861935e4444ab97d30c2ca74a461964bcb099ac09372ee61861afe2bc305570d50af0ae95ecea2229eab8fa2fece97f1115f4b09753442ee8885f4c355c55d755748f0618668c333d57061923634ae9aa15ebaa46abaee56cbe828d8d29434abe98d14a608bb8a50951232b4c10c10e330d812bd115e41f44c89b96129e57cbf8bfaee55cc33a40af5ddbf34653c30c0ad634c35dc91af2a1ab2292186578cb060aba53c594a9af20af5dcc30af51d570b4aa61972fe63d5333c55cb29694bc50c5d8d3186738c18af1530c71ec6794619e69a8e8fa8a25e021c8b31c67a2215722c6698230a514459aabc8b4979169088b1abca461115e55930c4446592f179159635573b46143357531aa0850d8d53d31 0x5223)
(k 9 17 0x11909b19eab851969067a8628cc995e34eab94e3264385282e56531a8c85a51126c23c5196134c30469aae63867833ce90cf55cd30ba860af26aa322ca306b4a86a2869869b1a62428274b0a0b3996a0aea98847c978af2a44d88f8af50c2d4a19a613663834d5f0b3177574c9a2255cbc9364d45e4ba9610bbaf2ab9a60c15e5432bd5916923e2825a52f0cb8aeafe8f92f0af5dc4bd692ce88888982312b08a195f564c30a913650c30433c608d525e5582c255b4a635432bc2b61aaab97269856824c8d15250d2f0c715250cc12ae1bd1bd69434aa1ab2be82a56560419c624a92f6ae8ae9794d5110524972d4b495732cc353c5a423e698bcabeba857ca79a6ab8c115b0d9acea097f2ae65857c5e4b55d455cb3b1a3b4a7a222d2504ba857cd2989504505752a52f0a7b1a14163569169674c49792eaa1a62030c97176979521964d85da861aa5e464cb4a8669a8a7386994f098a225d4ab95957c5d416a5e531186ab8658aeb4e64c17d2ca4bb2e34cbc93555c65cabafe31e5a45a57950d4f33ce3 0x5223)))))
(br 143
(br 171
(k 8 14 0x1730d534c28c5e5432e617913a5d81ddd30af5cca330c3b4d30d351c20c1d72ec8330c518c8ae65baee1462eab985d97330d2f17530257418618666b5ebc8678c09860a530ccd5dc5dc3225e4cf1264db26a9864c69b3619b5f4c30375872ba5e4d3594575470d32f2a99b62fa5e418e30d6512e322326ca9812e65b831cb70a312e618db05b92e65afaad830c6daca2cac086db36684c10b98be92e618604cd2fa5b832a59499165304c331c0e9132ca94f604a53740ad1bc5888b30c519810a33354f14e2d57d19d1861a666851856986146c985499abe854b4254d790c9864cad5f4970c30792945a9762a65cc69b0229e29c29cad18634c6a8be94666b2a2e62e630d7d574cf0b70a733414328d8730c2bc25ca30a329e6695d09730ccf04d99e0cf26cb71723345f45b986186146c38cf294bb19d18656c54c58cc364450d4f2ba658c082dcaf64c2dd5d0ceb02574c30a7334d35dd0b 0x5223)
(k 9 15 0x42c59ce70e715b42c36c5055315b2a6634e715b2a62cea0a16c998e1b660c36d530a990e77ade1672dc25c989ce698b39910b905c95a634d11da73ac62f261c56d7b17958cb78c988cac65bc39d7b1de36d650ce95b2c64e8a986994764c25c698498db2ed5b0af59d7b23234cbc90b034d772dcfb58cad0db0af42d6f1530db504cd5d41cebd8db1473bd5d35425c5f41865db0e2c6ae85e4db0c719b3fcc35bd3515d0c730e619de1732c67faf62a658cc69670ff2162ce6d8cf2b42ec5e45dcfb58cb715b5f5750fb1a60bb3ec2c62c651b06638cb13b34cb70bb15d0b7504cb0b934d0b0b1a16678568a31a62ec59cbc8d32ba594af2162e61326996e6db2674829e6dade2ea1b6b485a4c312e2f25a4db5bd530bb06d826d8f39c36cb764cd30c794e14e618970db3fd6f5945dc53ccb8a799e32ebc86c57730c9730e0cb92e17d31ad797309728cc8aee619fe0b932c2d4bb05dd952f24b8732cc3045d98631e18f25d7734ce758d430594b7a165d81f6b38e71673fc3ed6f0b99de3ec738ff594bb5ec0a9196cbade2dea18b98a30fb2ec5990b14f32d7b2bc025d415d4be96964c36664d6761c59d832e6858b7085aca14142c2ccff59ca7af66386442e57b25c5d8c317d1736545f4b4a9e61c294678be98661c374c76450b0d0af6152186a18bb644ff58d2f 0x5223))
(br 133
(br 151
(k 8 12 0xc996916519a30e685810b299d6cd9359c5cc182c08cb59c35ec9a92b582e6658c7594af173674c59912e65a424c65ace2ce5ac5cd6931d7b09318b30c1321865b926b393b15ec39760c759431cb2a921655dc6395eb78654cb0504a792e2bccb04c9962bcb99865b8322be8a532c62caf0af5cccf1691962e6b284cb2263ac619d17764467aca16b2b4c398d1a1335750e314f0a52dc578a70970c12bcc332c3746098e2de5cc5394a15a578cd65430cb50831865cd6b0c319a2bd4f33d7d06098638666cd7857ae6658ce8b39826386bce309730ccd9930c35cccf60557 0x5223)
(k 9 18 0x2e42eca1b1e33c5e42e46091e12e294668c98a35e469830466af20cd5e460936458458d308f2ce0ee59ca52ed6b05ad7d32c9e96a0a326d5d0c08bb0972c4e91822ce34cad05882b95a5d8a523c2ec6a85f4b39765695d0ad6042f2e19432e6b78ee28c2c6be8a31065cccb30ccf0b51822ca2cac78b50bb9655e43a40ded78972ded8afa618605793265386b2b471841afa1520de568fa22c1c664cad2d428cc099329c2b4cd654cf30e2ee3a43265f4cf3055d2bc03baf25aca50772440ee45936574cf02d5792ba6795e5b8478578539aa0b1ad628c7d037aca6186196a5685389b304cf31d5703051325c55cb4a862bc574d3025ce75f4bc96b1a62d632d6f1911b75e434d811671b70d3605af1776458d08b0c316332c3a448857b6271835b023025192e0a318b58c9b0ad30c2865695e54afa2fa19b5f4c31a6b78146beb1659cbcaba15e1772bc6995a66aae67a9e16b2825247d84b9762bc50cc318eb78ba828d775ad7b17761c5bd4f0cb0b731c25ca304b96e30e25c25ca70e32bcd55dc61cb98bb0cd08b5cd5b30c5e45bcc082dcbb0832e657aee6182ed6b29e6585dd7928666829ccd196c994a05daeeb58519360832b4518418a326d79179286a78518a7a866686a8c70a5041afa5acbc95a50c2b48f2ec5198667861cd78be97930e5798664c5e5530e90af30d7302bcc35f4c394f50cc155cef 0x5223))
(k 9 13 0x6aa8e15b03354731d7f0cb17227657ade6a8a484489d1962f2569a62ed6b0b718613a6a8b28594ad2ec5184e871177674c316f0c3334d51f433c1065baee2ee61861aba17733d6b23c1a64d8cd33cbb95a0cf2b4c30e31462ee6196e1461066193b2a660af2ab9de17f05fc9726c27431a49afe57b261725d9aa2d259c6fc5e57f16953c5daf62ca5f4bf87f1762ce579770c8a9ec7ac6a185d4be92e1651815dd8d2faa7825cad5e4ae86082649b5745c97612e2643e4ad9772dc3746795a0f92dc33cad5e42dd5d0a78e225c235791522f25d85d88b574c130d5739c0cf64ce909a98e34d6b064d3531c15d31ce92ea578ae865ad61aa32d7534d470c70db0db51cd355c2c65ed75069ace2fe33cc794729e6ab2612e2bc2b4d31aa30429ebe9790c1575190dd1aa1ba568bc982bdaae73859415d5cd352cabf96b3a4ff0cf0ba97339d5708d0af2ca618b296714e5d8c70abb020c8ac64b85995e304a939d7b4bd13 0x5223)))))))
(br 153
(br 102
(br 119
(br 186
(k 9 20 0x28442c5b8af4fc8595e60427ca141c54c4f8773057119357413e838d52f59d0db0509825a48393e3545750b5cc1af55cb598f10b57ca3b3a39eb9a8633654d5b03048395e688a98a9a0e0a341c9f1aa5e8a39532ae5cc2e436c6a9422f4c1575790ad9aa2dc15e79855cf327c244d541c0cb41daf08910735e52b3a56d535242aebc89f8a39732bee5a861420d098221683a8656cbd13f15256c2a441d8f55c30433683952a38ad9412059d7f418e3228397aa982bcc50abaf2a98bcba60af41ca98a9aae21657d3f282ce85a54715931eab89f96916eaf8c790ea19a23023c228e57dd110b684a0b3a10b2dc4f89f90721cc515320e57cabaf2ae82c435466cb13cc5b831eab9e651c9f2a683843a7ea4ada0abaa6b69470d131e1a2af947564354a096910e564a3a7e2ae4b854c62ada0af42d430cb1a6a38408a397aaca0e2ae28254d9f3027c836d592d618ea995f56c11e28e3d8870579e6a18588875e5070798acb3660d0727c1a683aa6a49ea2a61f26a84e96e33a14261d5341c32c51c10ea4aa62a6b5a0ed7879a8618f28e1a6a9a0ebc90b5145c41a6cd8c782bd83336a396f5640e195ec782bb3679aae838ab9495ac354a18cb57d3113f15d18317156caea0ee88292638bf95e798e316936c56cb49622d22ba565072b64fb36504ff1911914942b492991284a18b48a39f2bc93117927e17955caca62da85653f08f0ad2a5690890c71844284505d2a53115f2861524fd572d254c54d5b1813622b2de9934dd711812d20b254856879885164791310612622ae548abad2b89121575c426e798ff56c4c55f15b54ca10529421311841856903d2a4892f5d513f2b655cd114328a15ea384dabe17951d690cb54cf96751d 0x5223)
(br 156
(k 6 12 0xa7afa2b2d782e6ae97d304515796842baacb26153654bc98f53c2d6bcb023fd8d0448816746098d56453c366bcaaebe85e54f5142e6bc99d575692b60d9af2a997d0bd863cbd5bd912b616e63d7356507 0x5222)
(br 174
(k 8 12 0x16919d1375ccb6982142302674af2927985b56916e12e53db114f2da9f85e56d29e2e613ea78af9475b4a10b7314c10b69814fc5e454c5e5475b4c1675570b6afe6745cd6b16d18227e5659d2b6ab9aa15318153d69066cbca8e608aba9ed0860860a9ec986356d0b71e6c098316d302bf8c0ae6306a7a7e92832d7f17f604a48a3af25cc55ca485e56f0f32a6c98c6ad62f2c1b3a3bab9ab22925e4bf97308d3cc28cb993e13e5acbb14926e619fe33651d570bf5fc6958317167c336ab97f5ad9d1573142fe4d99f2aebc9735b507 0x5222)
(k 9 15 0x2a655c182928284ad24a305715642b22e6675573057d1572d62b220eb58f32ae56a9216220ecd93f0aba7e27e2952557cad86089f8c54954f0ab99d34c57cc154c19b14734c5baae61c9fb3aa4ada1821a1326c7aae28655d3f0e890b50c55c92850d0b3045b8b58b73553f57c41d5303054f0c341c54cc7aaeb8a622ae2b42f42dace97955cc10c10bd27eb59aa34e31e3055716ea18578d30af0af5e4659820c1b3a7f96b15730cbd16d3225e55304dd6f30469885a7e55c4dd8f5c50756450d4163450cca8564afa8652c56553674c086546958f3154f17929633a6ac5655750c3cc5683145fcf3286578cb3054f5f43541f2bcb2a31415731ea7973314bca4a2fe5e42aebc95abe8bf9870c3af2ab86a828caf17332c6cc8b1a6aba8e1475fc56cf315f55d3f6751d17f2962f2a981b34951d5e55719d20eac8ac96b0b755d31179042d8f5e55753c56455cc3a9e2ae83a86c682dd5f15f4fca0820525286a7840902684cd8c142c5cd592fa63d5719d09f30469aa6060aa62aea3a0e0cda8e63d07061a0ea9b3a2aea1827d5715763c55d5f15353c61caba869295217f10b55c62860caf90aa1b8a17955cb98cb3045cc66c85aae2e66298f2a692830ea18cb57c57cbe98f336ab827ccda0e19b41cb151ca08ab8ab9a6182b7869b1ea9b3a6886754710b28e31e34d5355c564ab830457b3a34d4741c51cc1860abe33abea8615367457d432f29297ab6ad22e23e4a48a48524874fc5ccc7028c87284c117351c304b714732d6b16b16f67461d793cc16f69c18742d4f2b2c792e21653825ccb15e524b750c64cce97f19d5cc5ccd504d87c8c32ec2ec4da7ea48659820c3986a49a6b58c38bc8ff63c5a4b69812f2b5ab61814fc354d30af63cb98ad83ccd32163556f2e6ce8b98d11735c4c156431e4e821d8f34c087644d35bcbf8c109f61d5341d45 0x5223))))
(br 127
(k 9 16 0x16927e628c695231aa18b4ada88831ea7ad292856d5f4e42da2a4c717b0c15645d5712da12e18753c9f96e2b2638a397eb4a2204198e5dc5586297eba8674b74fc41c8b52444451c574b6a7e25c8f142055ada688a11fc26ead95d1754fc4456931465ca3a866d9e61420c521a33a54b025b46755d3cc2a46357b0a95f4ae95f4e4186b68a396d2fcc685659d2fa63433ab6aba3f8538c717eaf8815dc9f9630d2aba5f54f1872ba5f55b173524af96d2dc2dab497d315110af18b4fc2bd4529231657451ca48bbab6ce8ac942bd8ae98a18e15e6286297e28a618a3b16b6a0e2d22c66d83d8b330c4e4b488ea7e2226186750d304a728e13e0f3564675692bd070ac963444b98b9abe524b750cdd047a9e2ee88856856ad61ec4e48f08f1771ed1157c12ec39773cc1476746056d17b166a48bd96d5641162bd5d5a452d8d4445b4382b6abe5e453cb6b025642bcb18afa7eaea4a4685a4bb8f311e57d3904fa725685785b4f553c29cb495d15d1dc57a7e2d25e45eab69282eeae96d25c524a52daa38971475dc578bd85dd475b5872c629eae95f296b484f87992e0975d4a107b2cd5b444a915f16d2e229cdd05389765c2cc53abeb48ba9692be9f815e888bdb3ab4a8e15e524a595f15f156b18afa7e2d2a38a59752922eac793f29c081564af1593d4b18b1969444a492ebba867180c12a56d16d2342f4b719d2da0b75dc66d6d5d54918a17730d4341c2b65ea722b60d117a17abbaeaac830cbb8b757d8119b14f28ec089f95b27c618d28bd5dd6d494ed 0x5223)
(br 131
(br 118
(k 7 12 0x2fa604ae8ae8d9aee54d750a28c7ab22babbb4a5246196e1e64fc3cd771860f33044ea8e2eaa48b75dc5259b15928a5244e56330cbf14515b18752577026d495d46093f564524ceaba4faf61875245cc22d7731eba8a39824f8609775bccb15709f32c304a2aee262a497e31c2c6c88b198ea9826cc129261ada08b08b27cb78bb946618479762dd43 0x5223)
(k 9 16 0x2c69cafa1966356903f9962dc4f834d672bc15e5b986a285bc5795613a2c4cb1472165b46393e1492b24f84fada2bc2bd4330c2ac564c31492b24f8aca1628aa185244588930c5eada2a617a8598e6a856429d8f4fca38a38fe2b21aaa38354b3959292438635dcaf056c7f14529257aee5ac2b2a2857aeaa3956156a98a996b0a295ebb98616751c51463d4918628a2ad8d28eb585ad450a3ace272ac956bb84e5592922b25a4a28a4adaa38c321c5bc272c79912ac324c354c8f34cf50b395e05fa166955d2722a650d695dc4fc5742f6ae9824f8a195eac816e3e95e2b2a18b397b34a658bd9435254505f9026042d260860b0204527cad2a461cd2ae230250d4909f90232460abab68b88292cea8abd8ac863a165257509b5740c755d5d2922b24fada2b25a4baa866a830577032c5b982b498727eb685b432d5d3055906297e5dc31ca4854d111ea55ada2ee5b8d796732d750850cb16e11654aea16e9f8b6982a29a22b214918f5dca991e26267c345594fc17c5647f12e23ca4ade2fd751492ce33e5dd7904baae6058b57455c1675dc6a8f95d4ae8ae97162d4717752433aaeab2578a498f2dea49713222de63c31e23d6f3d579191272c0b9a262658b395e27e2f6a482748f17ec78b39962ce204ac95eee8156c794923c3d4524ad0873456f0871369f8bf0bf32c2a44095ece8674af575450b49026042eaa994527e2fca907a957196ba82fdb35a4d108128e55caf187181695710af16a1472bd7b0c532d5d0c0ade0d5694c0b1e17963d875256d34cf3 0x5223))
(k 9 17 0x1772d657c464549b604295e2eeba95f1110ed196ba9a65f8db51c36cb713927e06da7eab96e2fd0b04454f2ae6d96b1750ba9966d8d516ea385653f13f3550b31c2949889d1312bc294b4ada1875a49898a30e5b8548c3a9e2bc2c47f0af32259cd896b09b675770af3144948d282bd82a59d2fe55c928d51912924c4a08d53425a5750bb9a260ada5f8b692512521c499a60d35dc28c9291a29e588f92dd4704eaae18134a5b5570cfaae4bb1e59c574bf86498f1a6315572ce2f6192b68d32163b9495dc19d2eabd949086b1e284a49575b57751c5d463d6d15e30e59cbb9a642c8700a15754f65c21d6d15e5482b243aea336c08af31455d0b31c15d53c26cc3a164285a47707734eba8675a5575770f91a52d2a789b24c162ba8d294f575112921572ce698c38dd9a6c08c38c790634d691a51a6ae82f88e91e6d95e5ba7e0abafa564b71591772925b90b5d417e16e564a4afa6eb020b8a9e2fd57292ae8ac8b7ab660456d4f1950c5564a79814fcc74dcf3 0x5223))))
(br 131
(br 110
(k 7 11 0x18109d126a28524c7a8a28a4fd8126cb682fcc35642742c65757728e4d45b8c7956bb849a8e0da2145749d06f2a4f359d4509cb7e2ee3cc3ccc359c5bab257842c55cc35bc5f8af44c5642b2c2aee54c04a986c68932745e8618f32bd6905ead22d25796d2a450c50caf31615e2a66382bcab2ed671672d612a378565672bcc3514f5 0x5223)
(br 119
(k 7 12 0xab9825bc2a6b68e705eb02ce96d54c61454a8eb48ce9810c3b025bd5318d2f2aba727a85a4b7a8e2d2a98a3aea2a6c68608b4b7eb6a620b7b3a4497b57439c3cca38aeaa64e87984793139cc11811bf5a42f2ababa6180ad2e4e717b2e657b1e186b785797b2ae5bcbd4e5591590e956ca38b7ad616b2c430cc116935426c5783783d5a75bcc32b456454d872f65cc4e430d6f5e48d67431ea9b1a057a8e54d8f07ab7eb5ada2a65ac2bd4757545 0x5223)
(br 122
(k 8 14 0x54c4fd6b312b681765e8bd292858f31492ad6f6f424ac08bb1535bc2f4cc96f59d6d15363428e524bd33a2a639c51ca9ace28e54cb39772f56d2a42042a42ad6f2f4c699d2757516f0c30bd23d530e72165ad3f19d17aa38ab9430c32daad8b7aa62daa396a27e50cc294713f56c2547c96f18a2de12262b0a2f451ca967439c9f86456f54d8d275690b5b82204a48d88d51672d6172ac8c0aa610a5493a2c65642ec4d56f302b395ac683e4791592644882de4e97b5a4950a934456b3a0912041b4d106d15a30ca91750b7b1eb38479bf19f59d6b2d466431c6d3556d514312ab9591672b237e5eaee2b654cac86195a11154cacb1a2ee2ee30da10c369ccd9532b25eade30a2862b2b38bc8d5aeea9b1a11e09b23c9d1592bd9d08f05e58d23d572b656430262cb187358b5d48f1b3635531572bcbd63d39 0x5223)
(k 9 16 0xb72a62a6156a4936a293a30c5242e65d85c4cea92b784d8c3605450b897244c10a55936ba9392b46042dea28b8b02b38a991355c2dca094558c16e609395658d0a3a2617744cb39561565c822d4917755cc316eae8514ae9571752aea38b38deaba292b195915d2da675455dd392c655cb48b1b1a59c5d55916758c4e5692f42ceacb1a5c85a8b95b431a366b69722da59c875158f23c2ceba96d1671692eaac8c5aba5c859d5921c62c605a71592da302d38d396e5c95d18d2dac7ac616718d3025696d2ba5c8568569725b469d5d62d454fc574ab84455d5dcc339c2dc2742dd39564ab9672ba28a2ea15a9c8568204ad4e59d56433a5baba2ba18f2dc63cab4e5675dc5ec2aeacb3e19f58db30565574fcbdb362b22cea28515675740bd19931539564272d597b515bf0cea8a58c5155905659d2eaa2acecfaee2c659c4e55702b48117a9cab21575a45aada2726344e567167674345690d15b54563ce70b3aba16d694156564bdb16ae8598ae97ac08b69527385d4e709d0b3354574d16754551caf0baac6604282b1b1a16a2753118f2c659d45015326ce927457a8ace9f21820c16756909f8cb5745754906093621c2b64d93a5745bcc36741aab38ad17b3166755d2bd450c1061982ce86085bd9d30256a8a18a5bd3918522255c6158109d674a484e99b15ebc84e4af2aec5abaac86086485ed3f3053102fca915eb48bdaba2d4c30b798626c39cc09721ce32cc10932bd455b4f3 0x5223))))
(br 119
(k 8 15 0x15f2de09d31c604c296939c5e5571795bcc117213913ab493f2bc157304b49862e56d050c9297a5b59d32a549bd18505ea4ace93a15331eab95f6356904e8bd5a457d395d4f50871b60c1674f316f5ac3553f514988b68ab9695e44e457c12e5798a635690c55752553c57c57c51ccb4c4a9898ab631e1aaab89f8bcaae7997524a0853cc55cd524aa782a67c9e629e929520c553c26c63d4f55c3e54732d691790a9aae5bc971812d655cb98aba9e9faba2b63cc28eb9ad628e659435151d 0x5223)
(br 115
(br 159
(k 8 12 0x1250afaea8896a302564565753042e5450ba8b1a225c88ea4aae8a28222c492217abaa6224a12274a3a13a13a474b69822a434ec5963574b91a51a74954f2dc35e15a2f8b699d35462ad2538ae96d53d1d0e912e31653d5d0ac93a5d85a8e91113158105698a5495e1aa3142ce5695216d6049285658d444b53d432a6958b0c5ad25c58d1590a95b5810c11810812ecb505f2a57516d1a70af66d8b17753d5d18b34e5b4aeace5caae17b177336b487a952316305716340b93058d5b4071b1e5dac62bc5a58b1c934abb88e952ba859cd78b1b1e34ac599b25c0eeb19672ee5d8c7952a2a861671675ec63d4f2eeb482b59d15908756d1d2ce152b6aea1ea33a314af17708756d1d0b498ab68b6972c082eea797259c59caf574f3 0x5223)
(br 167
(k 9 18 0x4788b16eae847a9630ad28aeb022ba2ba52cd2a3a5b45b49ab027981962dca9694bc9810b894b3025e4c10b75e4c59a31824a8304bd6d47a8da8d99ea6584b94b3545dc7258f29656ad2c6834a549811c9305695b4366d79790e316ec59a309766c5e4628d55a43145dd7956c2cec499b2e262cc08ac9a15e46842f8b75dcc157557047456cb955c79aee12ebc985055d77342ae8a59570b931262d5d5c459d852f260855cc12bac094569c2b60cb16e614bd2b64e862d4b19b25d1d14b1cf12e2e2ab8b72758d5a42156d09705cad2c684d4b4986635812da60869c4e92e30a604302b38abb16e18d0916608694e956d5d4945b41792e2a58a92d260b1a0f95c4634d2aee5a4b6a8aa182b2c285dd850cb16e12ed29775a4bcb7a5e8bd9790bdab2c2815247b661724e853854972608bd16716763cbc95ab4825daf157704b39910b70b9305791676147caeec68ed0c28e918abb85c8c55ec356c2ace0c123c304c55a42e42e4c10b966d7957539 0x5223)
(br 175
(k 8 13 0x26222611e8e99615b5b498a221f2a18c28c695a2f42ae8982cd9d5646158127411e9285496e32d1d068a2232ca1adab4857891302474b184f85baf632d691a122255c1662dd852cebaaeeae856cb48b4aba928c695d15d5a51108ead2574b68b6a62ab8488f50b3564274ae9722b6b685995b474564475470cb2f4888b74c42623e4abb021576348ea962eeae95eba8474bbaea262b68474b1966c6a865a8bb91d13128643832c33a22262aba2616eab996a5a2658c438ba86296757455d6d2e45b5430b3a96988fe2ba0cb575811725b455d591752da988c28989268e8be24a2ba4c422c3f8d6112418a755c5b94330c574634ae8b758c5b4baa6215917c50c87474172a3859d4b4445755744c55c308448b552cc323cc109a98d6041dabb8f95d415e15ebb96617a5756905c966ad8ae98230d590b358d39 0x5223)
(k 9 13 0x5d57715d44c9891d0a91f226ac08aca723362ee9c91d5a41c6bbaba5784c5a5634b69751c625c5dd5b0b526a7cb021a319b5b48f09f5e4adaba2262ea186bc8d09775b48f3059f0c59695d42f45a49718d12e5c8c6982ac8635692721694e4ba92e33a2ea5e9f256cf505c9822d2baa261825dc23d692262ee57ada2ea5b45dc62ccead2a5a3ac7832c2dd134e467c89a961964e5450bb28a2265154b04b97a635392da5c8ab9392ee9c8c0ad27a8bba9651439ea59570bd31a9ca261535d452cc128a296aeb3e2862a631a9c9815641dac0a8a575af23c2442d25d8abb025145dd393d451463d4b0cb16e69d3918f55d1327c3449289cb0a31e55c5dd3917750d8d12508f4e4ab9432f45a45a559674b68c09395141e6b4977574af59c1eabb85d5772d28e8bba8a085296baa2611d55c3ccab97567c52c5d5110e7aeacf8c087c969182c78bbabaaba26478ae8cf8d798f32d751751755b45b5691af57557175060b1633e98aae3169288ea86488bb84b8a90a967c55d8b5d4a2855d1115732c92b027a93e12e4c47c8ae83e56955c1665a8f9112ba91e166928ba96907c91eab95d2dc152ce9450b55b4ae9e611d5d5432bd47 0x5223))))
(k 8 13 0xbf28c36c438af96f31c8f2862ce5bc5bd751852f26456b15d3b51106928c222438e35ac1dab59965f81b65f93eaba2616730432d450c74c47a9e60a93cc518cb2ae36c23ce30dd31caf11d04b8609575dd8f2d2574b904897e89889abe1e65796e0604c11575a4f303d498ab6302574c13cd890ab9b657ca9a7238c7d98ea78858db0af2ce0812bc575115dc2bd4708f15944466caf1455248714717563cb397755cf31c62bea499b2e611eaf851a8e42cfb524c3ab256cf51592ba578475595ecb38d3a9e798b38a79e6ab81e6495c721c355635ac7198e1d255c2ea55c5a9d25782d2bb95d28a48848a9e2ee6ec302748dd5ecaf3cc604152ba84755715eb494515715eae9e638cb92dd3f 0x5223)))))
(br 131
(br 162
(k 8 12 0x15915d33c42c6bccf58c778d09356ac5a4334b2af216a0dd5058b58cb9844d7956d8f0778af63caeaf60af18d2b42bd9d0c3335790ce8c795ac98dd50439cb18cd95eae81ceae95ebdace074a16b19670f317754c5786d953594ad857ac6c78b28499632cec78af2fc186126c0aa637e1b6d3ae613656d8f061aa6bb8a986d98633565153186ae9dec3832ab998b604cf30e19ebcb9e2e619abc8c09790b129d77061aeec38a9aba77819a54d7922c3cc739322f224c9a96ad785a9a310b1b659d870db1e61e642c67b5e37a1b666b22bcb1eab83cd770ab1e629cad56dcd1ad6443cd3d2d462cc8a820cd1ea40af2c78bb98614e19d3225ccef1ea61ab207495a3744e9862cec38b51731baae87aaf29a8ab8608dd59455cc31790b95042a44e9867a8619792ba594cd36d6f 0x5223)
(br 122
(k 9 16 0xb385bd53504ba86144c96f54caf8498c2aca46861ab2c68de9751652ea55c54d85316478c398554cc596718b55c8f0c35658d16550cad0c398b2ce2c82ced785a45919ec58458c5b1e59a4a16f28cb388f30c9512514330ca94f409d2be564ab94e08b2344e84e9526184e8afb165dd41674c508f1267cad2564b39850ef13d5bc5a55f2a430a0f9595a513ac398d264594c69530b2ade6191619d5dc2ce6cd9158caf965177615410c5b4a6046146256915760416eaf8adb02d292256456cc582a648b1e57c63ca9aceb19595d434ab18625635d457d8116361426cc2ab24ea4a5e8604990af18d57c4c861cab8c757c9d0a195f6344c89e9852756f30c2cec2a826e82e44d4c523455c598c38ba8c39636147355b2f4366a9a6a2a65bcb395b2c6d69722c626c8104c89222c675673149d08131a0a356c22c3788155c3165dcb191ea997a31a4695231e5dcb78c0ace0bd5a461cbb9de33c5dd6f54c246b78cf58c61c56d813165ecb1abe18d2a44099d045b1a204bd55cad5e414617aabb1e15618b54cf91525382b58d0db2f65a4ac9122d255caf952618b28ad98b57c63c2f46dacaab8c59650db5e433a54ad2a98224bd2f6aca4a66854cbcac65dc2ce48b022ee6047059505c91abcaca1772eaa183e56562cad862d532c6c2854d855e5cd15f2ce5bc1635bc6bd8f2eec2817ac0b0eb385e96f2ee58d7918762d5315f3169f8b39751875e5431770c0af2af8afb1e0815e56f27eadb5a31631e32a6056f17761cc5aa6316b38afa7e0e71792f46f15f30c0f2bc99eabb1a1675bc5dcc7aae56c55c31ec5abe56d6904ab2a2f65585dcab91e2ee31e4aa86d18d8ace15359cc5b0e56d654f4b5 0x5223)
(k 8 13 0x3025684891a618d6a825c89e8b92d430d5d3a457c5dc9f8a0b1e2baaf972738604cf2be6e8618ae9d2374af0314315652d4594dd1de1863bd5d0ef29d77334614c99672e61d2c584456f17309562cd1aae2ba2aec6abe37e59cb797a618618c565455cae84e96f1ce5e8ad18133a62cb398217b2ae5e96f2e5250b789d494568468e757449431e928ab15730ce72f430ce90c699d59cdd2bc63419d2f4ef494ae8ae94e66ab20af31e748c7ab618f3a5570cf057b2a5e4b195b0adac66354163ce70c695d3a430d590ab986574dd5bd13 0x5223)))
(br 119
(k 9 16 0xba8a70b094eb286756157421d9d1824444f4c69720c730cbd5bc0e75ecc331a0bd30cc757c0c517a3889d038a4a5ecc130d5718d0ce98d6fcc30b7986ae8ed5dc5ec5c87da7e0b999e5a4bb986ab9360972466a85dd233142be55d252f4af0bd09704e97a63d574945395d3355915b091aa656d7927e2f2ab8c386396954c136678c31f2ab93f091af2af91e12e6284c8568bd5e41225e8a93b42d2449869e94333a2a650d7519d59454d851532be5957919d56d230bdb0a594ba8ed175334c55dc326bb85e57756c2b631cc32eeb78b29790c32b4548bc9723142a4cd55c244bb8b794655cb48c717717733462b0ea9b2a2de5dcab85a55f06193ab79570ed5dc4fd8518d3348f15f27e55d430cd315593d469c5ecae8ae97b5a5770ceaf631abc8a19221227d8a18c787c98514348da71fc3ecc289198a2c2a192253816cc12462b231aae9222babdb2e091af2c6aee2ba50409f304ad13a3346ecbbaba53ad2b78b095b0cb91ec68c9ae61612e6c6ad65a4575771611d25657b4fc2c25e8cd0c7ad2ce819a47b22b5892943634584ed0ceb265dc768254c306d91e4d8b9304adaf20975e55d55d3b0c51da56419a62b020974ec3a4e72be63d7b062b02614c6ad637a2b2aead20b5b1ab4a86a7945 0x5223)
(br 115
(br 159
(k 8 13 0x326ae8bb98f18f1952ad7b18f2eec9a9e29ec08e484d956b1831ac4866d696154f30a635a131e29e5ba8228253d770db2c62dd5d063d4f16e8689298aca863d4f16ec0819334ec29a14354f10d0e32d59517a17734ac2abaac9721776345645c9e617b565931251955655717336c274ae85ec911728685d8e32b6b38a70a72b65996e2ee5ec5ed953b53b07685bab613b56c69d5f2c62996614156c76973314a782dcc0abe564b194f2eeb38b296950cf5 0x5223)
(br 171
(k 8 14 0x18f1a332a17aa78ceabac4857ae6047a7ad199529e2c23a55d0a709b53c5c8af43430ced15d67577047aee11e4d9452c62762f27a98f2ee4f8564a294e30c3025ea4a574af02e56110d634caaee514172d98d9b1ec68ed28abbaf217a494628ad05e8b96342e5954356917b086b461c6d78d2af266d771775a55d53c9708f2be2ba5c89a8b92baa78c098d2d2302af98616a63c2f46d8a953d1330429eca8a78f517ac094505794f4949105dd8d28aa798f0c529d1304ea9e619f213624a2f4ae95e5dc2bd631950bd6045a9631da2c62f5790ca96a3b5773d4654c09772c66185a95d514624c785e8c689b435770c7a1abc9670bc9af5dd5d53ccf 0x5223)
(k 9 14 0x1631592243e5770ada264ec2769285b99328aae95e08f575636bc3b4d98af1ad07f2f22bd4b2b6898ceab231a2b5452c6c7856876aee2ba2f2504ae91e50d6315d0c323d130b91b32bc768c9abaac84785ab26a299e07c96633cbc8ce98d5a54b15b0ed5ec664bd96a182618d299d1255d569169634aeab22ba0a93b4f5186bb89e95d13d5a47685a9412ba30c7699e0a63b4b31f22ba60ac62ba0b359c1fccb5ed3b57c16ab084356128a56d810748c56955d0cf0c098e2d55b1820b52e55d5e419ecd89a98f6f58515e5c8cf634ae9221ea2e43e4af0ab33cb50c10ed36666ccf2a6638bca8ab38b398f17934a16a63c2e5a508f15e2dc9d6150d28a16e24c6cd590ad1722b25e90617a2e4db3421b62e4c16342dc6955910d36d5d5a41ea278d23b4d0a1aad89919caf84884894522c2e4ae9522f4c106b31c3662acbd2bc16e4e84e96763413ac08adb2a869f20e366c435b331e0912b4434e9106435a52e43545c9c65b8cb0379962bcc5055a1aa192ebd8ad86255b15b6157b05c9bd19e3d585302b38d09a531a604634c2ab2bb8568578db63436cbd0578b96341592bdb36146155b4356915b2d233c5a58d182bca961851851852d58f584c497b0c70b90d3a6a6399e6142d4c15e430a0b964db3434ad862982b494519530a57d5d58d4f 0x5223)))
(br 159
(k 9 13 0x2f42bd5d19a1772d6654ac8b396a5b8af96b15f2dd8b3d41673d45e95d2dcc58bd95e9d832eae96a2ba434b90ed0b72ae5a9952d4b295d56421a504aeaee578bb887604cd1724d8af2ae59c2d5770bbaae564ad96e2b2314c73d46541253358124c15966c5a58f65418e86b0a574af1693d54f0ab92659c59cab9a556cb78e99972ba594694cb96756cb70c38c399d59c932de57a767984b96710e19e1ba7995e0b92ce6dac6302a7828c970a329cb3a767d838cd51d21e631a38d5753c53c2f6ac9d258cb71630c298d5645eaca2b2c08b1aae05b95e29d8f10d55c5ea9e5c85e8654e32baab8f32ca0719465395e6685b82f46755d2dce31d20e31853a4b712e5c8bb98716e4385b99a29c03b96a5b9d216e7985b95d28c3a5572bd3b177062ac66382d59718e16a31ca791e4385045699e4b8638c6a9e4f8bb84aad631c6354f29c2f6ac96329e32aab9872bc53c2d56315762c5ac5a44f55962c9515761c5989dab613b56cb2959674b73d50b 0x5223)
(k 9 16 0x35e26d7919563c1aaca95d15d2e416ac799a30d5928a17232a668c52f22be2bce33d4b186056b15e5e4ae8568c50e324a5c8b55642f22f274972b1827c519c622c628bb94e3cccd04a9d21d2458f917a334c302f52518d2d5910488b94f4c685a48f32a2045658d2d4204cd16b2f58b0bd6741722045eb1a0f214e4095a17a66af233a334c53d50b0b584b9ea89810a5397226c5e46dcabb02498c49791955dc5e4b494b63cb7843593336c095e18e0748ab2dcbc8a764d8f17a8983365798563c6358959c336b3ade326bb8334c6b2637ab396f5ac6281e42dc6290246823d8d14e66af2899ea19a322b39790c098e574bd15e7185b96f0b59c65e85e86144d4bd2dd6314533428cd396b634f50bc85a92a354748d7b1e4a85b90236c5495ac685e4e918930231eb489a9a532abb85399566caf43438c5a4f52f40d2868db28a21a21a5385ace35e58d18a668bb857ad215ecd8cd5755742ccf064c5b99e5793b3ed4f 0x5223)))))))))))))))))
(vacT 275)))

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro c e0 e1 e2 e3 e4 hl hr h0 hne hav
  exact useT (by decide) closed0 (by simp [e0, e1, e2, e3, e4]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
